// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Ext
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Ext import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_fill(lean_object*);
lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExtIff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtExtIff___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtExtIff___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtExtIff___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExtIff___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtExtIff___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_Lean_Fmt_fmtExtIff___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtExtIff___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtExtIff___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "extIff"};
static const lean_object* l_Lean_Fmt_fmtExtIff___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtExtIff___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtExtIff___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtIff___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtIff___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtIff___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 87, 43, 146, 87, 18, 162, 246)}};
static const lean_object* l_Lean_Fmt_fmtExtIff___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtExtIff___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtIff(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtIff___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtExtIff"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(65, 25, 65, 213, 61, 62, 234, 76)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExtFlat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "extFlat"};
static const lean_object* l_Lean_Fmt_fmtExtFlat___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExtFlat___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExtFlat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtFlat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtFlat___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtFlat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtFlat___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtFlat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtFlat___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExtFlat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 244, 20, 128, 134, 196, 58, 22)}};
static const lean_object* l_Lean_Fmt_fmtExtFlat___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExtFlat___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtFlat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtFlat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtExtFlat"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 214, 122, 133, 190, 6, 120, 238)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExtAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ext"};
static const lean_object* l_Lean_Fmt_fmtExtAttr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExtAttr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExtAttr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtAttr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtAttr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtAttr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtAttr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__2_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Fmt_fmtExtAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExtAttr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExtAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 19, 191, 105, 197, 110, 148, 94)}};
static const lean_object* l_Lean_Fmt_fmtExtAttr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExtAttr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtAttr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtExtAttr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 20, 126, 179, 89, 53, 55, 193)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticExt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Fmt_fmtTacticExt___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtTacticExt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtTacticExt___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtTacticExt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Ext"};
static const lean_object* l_Lean_Fmt_fmtTacticExt___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 70, 231, 255, 233, 213, 189, 46)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__3_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtExtAttr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 8, 190, 90, 148, 21, 56, 73)}};
static const lean_object* l_Lean_Fmt_fmtTacticExt___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtTacticExt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtTacticExt___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__4_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtTacticExt___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtTacticExt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 1, 50, 91, 185, 198, 135, 105)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTacticExt1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "tacticExt1___"};
static const lean_object* l_Lean_Fmt_fmtTacticExt1___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt1___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__1_value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTacticExt___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 70, 231, 255, 233, 213, 189, 46)}};
static const lean_ctor_object l_Lean_Fmt_fmtTacticExt1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTacticExt1___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtTacticExt1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 111, 128, 11, 149, 239, 35, 35)}};
static const lean_object* l_Lean_Fmt_fmtTacticExt1___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTacticExt1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtTacticExt1"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExtIff___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 222, 190, 11, 75, 115, 13, 38)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtIff(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtExtIff___closed__4));
lean_inc(v_x_10_);
v___x_14_ = l_Lean_Syntax_isOfKind(v_x_10_, v___x_13_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; lean_object* v___x_16_; 
lean_dec(v_x_10_);
v___x_15_ = l_Lean_Fmt_Error_partialFormatter;
v___x_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v_a_12_);
return v___x_16_;
}
else
{
lean_object* v___x_17_; lean_object* v_lbTk_18_; lean_object* v___x_19_; lean_object* v_iffTk_20_; lean_object* v___x_21_; lean_object* v_colonEqTk_22_; lean_object* v___x_23_; lean_object* v_falseTk_24_; lean_object* v___x_25_; lean_object* v_rbTk_26_; lean_object* v___x_27_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v_lbTk_18_ = l_Lean_Syntax_getArg(v_x_10_, v___x_17_);
v___x_19_ = lean_unsigned_to_nat(1u);
v_iffTk_20_ = l_Lean_Syntax_getArg(v_x_10_, v___x_19_);
v___x_21_ = lean_unsigned_to_nat(2u);
v_colonEqTk_22_ = l_Lean_Syntax_getArg(v_x_10_, v___x_21_);
v___x_23_ = lean_unsigned_to_nat(3u);
v_falseTk_24_ = l_Lean_Syntax_getArg(v_x_10_, v___x_23_);
v___x_25_ = lean_unsigned_to_nat(4u);
v_rbTk_26_ = l_Lean_Syntax_getArg(v_x_10_, v___x_25_);
lean_dec(v_x_10_);
v___x_27_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_18_, v_iffTk_20_, v_colonEqTk_22_, v_falseTk_24_, v_rbTk_26_, v_a_11_, v_a_12_);
return v___x_27_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtIff___boxed(lean_object* v_x_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_Fmt_fmtExtIff(v_x_28_, v_a_29_, v_a_30_);
lean_dec_ref(v_a_29_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1(){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_39_ = l_Lean_Fmt_fmtAttribute;
v___x_40_ = ((lean_object*)(l_Lean_Fmt_fmtExtIff___closed__4));
v___x_41_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___closed__2));
v___x_42_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExtIff___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_39_, v___x_40_, v___x_41_, v___x_42_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___boxed(lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1();
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtFlat(lean_object* v_x_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_56_ = ((lean_object*)(l_Lean_Fmt_fmtExtFlat___closed__1));
lean_inc(v_x_53_);
v___x_57_ = l_Lean_Syntax_isOfKind(v_x_53_, v___x_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; lean_object* v___x_59_; 
lean_dec(v_x_53_);
v___x_58_ = l_Lean_Fmt_Error_partialFormatter;
v___x_59_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
lean_ctor_set(v___x_59_, 1, v_a_55_);
return v___x_59_;
}
else
{
lean_object* v___x_60_; lean_object* v_lbTk_61_; lean_object* v___x_62_; lean_object* v_flatTk_63_; lean_object* v___x_64_; lean_object* v_colonEqTk_65_; lean_object* v___x_66_; lean_object* v_falseTk_67_; lean_object* v___x_68_; lean_object* v_rbTk_69_; lean_object* v___x_70_; 
v___x_60_ = lean_unsigned_to_nat(0u);
v_lbTk_61_ = l_Lean_Syntax_getArg(v_x_53_, v___x_60_);
v___x_62_ = lean_unsigned_to_nat(1u);
v_flatTk_63_ = l_Lean_Syntax_getArg(v_x_53_, v___x_62_);
v___x_64_ = lean_unsigned_to_nat(2u);
v_colonEqTk_65_ = l_Lean_Syntax_getArg(v_x_53_, v___x_64_);
v___x_66_ = lean_unsigned_to_nat(3u);
v_falseTk_67_ = l_Lean_Syntax_getArg(v_x_53_, v___x_66_);
v___x_68_ = lean_unsigned_to_nat(4u);
v_rbTk_69_ = l_Lean_Syntax_getArg(v_x_53_, v___x_68_);
lean_dec(v_x_53_);
v___x_70_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_61_, v_flatTk_63_, v_colonEqTk_65_, v_falseTk_67_, v_rbTk_69_, v_a_54_, v_a_55_);
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtFlat___boxed(lean_object* v_x_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Lean_Fmt_fmtExtFlat(v_x_71_, v_a_72_, v_a_73_);
lean_dec_ref(v_a_72_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1(){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_81_ = l_Lean_Fmt_fmtAttribute;
v___x_82_ = ((lean_object*)(l_Lean_Fmt_fmtExtFlat___closed__1));
v___x_83_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___closed__1));
v___x_84_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExtFlat___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_81_, v___x_82_, v___x_83_, v___x_84_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___boxed(lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1();
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtAttr(lean_object* v_x_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v___x_98_; uint8_t v___x_99_; lean_object* v___y_101_; lean_object* v___y_102_; lean_object* v___y_103_; lean_object* v___y_104_; lean_object* v___y_105_; lean_object* v___y_106_; lean_object* v___y_127_; lean_object* v___y_128_; lean_object* v___y_129_; lean_object* v___y_130_; lean_object* v___y_131_; lean_object* v___y_132_; lean_object* v___y_148_; lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v___y_153_; 
v___x_98_ = ((lean_object*)(l_Lean_Fmt_fmtExtAttr___closed__1));
lean_inc(v_x_95_);
v___x_99_ = l_Lean_Syntax_isOfKind(v_x_95_, v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_169_; 
lean_dec(v_x_95_);
v___x_168_ = l_Lean_Fmt_Error_partialFormatter;
v___x_169_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
lean_ctor_set(v___x_169_, 1, v_a_97_);
return v___x_169_;
}
else
{
lean_object* v___x_170_; lean_object* v_extTk_171_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v_prio_x3f_175_; lean_object* v___y_176_; lean_object* v___y_177_; lean_object* v___x_192_; lean_object* v___y_194_; lean_object* v_extFlat_x3f_195_; lean_object* v___y_196_; lean_object* v___y_197_; lean_object* v_extIff_x3f_208_; lean_object* v___y_209_; lean_object* v___y_210_; lean_object* v___x_224_; uint8_t v___x_225_; 
v___x_170_ = lean_unsigned_to_nat(0u);
v_extTk_171_ = l_Lean_Syntax_getArg(v_x_95_, v___x_170_);
v___x_192_ = lean_unsigned_to_nat(1u);
v___x_224_ = l_Lean_Syntax_getArg(v_x_95_, v___x_192_);
v___x_225_ = l_Lean_Syntax_isNone(v___x_224_);
if (v___x_225_ == 0)
{
uint8_t v___x_226_; 
lean_inc(v___x_224_);
v___x_226_ = l_Lean_Syntax_matchesNull(v___x_224_, v___x_192_);
if (v___x_226_ == 0)
{
lean_object* v___x_227_; lean_object* v___x_228_; 
lean_dec(v___x_224_);
lean_dec(v_extTk_171_);
lean_dec(v_x_95_);
v___x_227_ = l_Lean_Fmt_Error_partialFormatter;
v___x_228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_228_, 0, v___x_227_);
lean_ctor_set(v___x_228_, 1, v_a_97_);
return v___x_228_;
}
else
{
lean_object* v_extIff_x3f_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v_extIff_x3f_229_ = l_Lean_Syntax_getArg(v___x_224_, v___x_170_);
lean_dec(v___x_224_);
v___x_230_ = ((lean_object*)(l_Lean_Fmt_fmtExtIff___closed__4));
lean_inc(v_extIff_x3f_229_);
v___x_231_ = l_Lean_Syntax_isOfKind(v_extIff_x3f_229_, v___x_230_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; 
lean_dec(v_extIff_x3f_229_);
lean_dec(v_extTk_171_);
lean_dec(v_x_95_);
v___x_232_ = l_Lean_Fmt_Error_partialFormatter;
v___x_233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v_a_97_);
return v___x_233_;
}
else
{
lean_object* v___x_234_; 
v___x_234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_234_, 0, v_extIff_x3f_229_);
v_extIff_x3f_208_ = v___x_234_;
v___y_209_ = v_a_96_;
v___y_210_ = v_a_97_;
goto v___jp_207_;
}
}
}
else
{
lean_object* v___x_235_; 
lean_dec(v___x_224_);
v___x_235_ = lean_box(0);
v_extIff_x3f_208_ = v___x_235_;
v___y_209_ = v_a_96_;
v___y_210_ = v_a_97_;
goto v___jp_207_;
}
v___jp_172_:
{
lean_object* v___x_178_; 
v___x_178_ = l_Lean_Fmt_fmt(v_extTk_171_, v___y_176_, v___y_177_);
if (lean_ptr_tag(v___x_178_) == 0)
{
if (!lean_is_scalar(v___y_174_))
{
lean_object* v_a_182_; lean_object* v_a_183_; lean_object* v_val_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_191_; 
v_a_182_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_182_);
v_a_183_ = lean_ctor_get(v___x_178_, 1);
lean_inc(v_a_183_);
lean_dec_ref_known(v___x_178_, 2);
v_val_184_ = lean_ctor_get(v___y_174_, 0);
v_isSharedCheck_191_ = !lean_is_exclusive(v___y_174_);
if (v_isSharedCheck_191_ == 0)
{
v___x_186_ = v___y_174_;
v_isShared_187_ = v_isSharedCheck_191_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_val_184_);
lean_dec(v___y_174_);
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
v_reuseFailAlloc_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_val_184_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
v___y_148_ = v___y_176_;
v___y_149_ = v_prio_x3f_175_;
v___y_150_ = v___y_173_;
v___y_151_ = v_a_182_;
v___y_152_ = v_a_183_;
v___y_153_ = v___x_189_;
goto v___jp_147_;
}
}
}
else
{
lean_object* v_a_179_; lean_object* v_a_180_; lean_object* v___x_181_; 
v_a_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_a_179_);
v_a_180_ = lean_ctor_get(v___x_178_, 1);
lean_inc(v_a_180_);
lean_dec_ref_known(v___x_178_, 2);
v___x_181_ = lean_box(0);
v___y_148_ = v___y_176_;
v___y_149_ = v_prio_x3f_175_;
v___y_150_ = v___y_173_;
v___y_151_ = v_a_179_;
v___y_152_ = v_a_180_;
v___y_153_ = v___x_181_;
goto v___jp_147_;
}
}
else
{
lean_dec(v_prio_x3f_175_);
lean_dec(v___y_174_);
lean_dec(v___y_173_);
return v___x_178_;
}
}
v___jp_193_:
{
lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v___x_198_ = lean_unsigned_to_nat(3u);
v___x_199_ = l_Lean_Syntax_getArg(v_x_95_, v___x_198_);
lean_dec(v_x_95_);
v___x_200_ = l_Lean_Syntax_isNone(v___x_199_);
if (v___x_200_ == 0)
{
uint8_t v___x_201_; 
lean_inc(v___x_199_);
v___x_201_ = l_Lean_Syntax_matchesNull(v___x_199_, v___x_192_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; lean_object* v___x_203_; 
lean_dec(v___x_199_);
lean_dec(v_extFlat_x3f_195_);
lean_dec(v___y_194_);
lean_dec(v_extTk_171_);
v___x_202_ = l_Lean_Fmt_Error_partialFormatter;
v___x_203_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_203_, 0, v___x_202_);
lean_ctor_set(v___x_203_, 1, v___y_197_);
return v___x_203_;
}
else
{
lean_object* v_prio_x3f_204_; lean_object* v___x_205_; 
v_prio_x3f_204_ = l_Lean_Syntax_getArg(v___x_199_, v___x_170_);
lean_dec(v___x_199_);
v___x_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_205_, 0, v_prio_x3f_204_);
v___y_173_ = v_extFlat_x3f_195_;
v___y_174_ = v___y_194_;
v_prio_x3f_175_ = v___x_205_;
v___y_176_ = v___y_196_;
v___y_177_ = v___y_197_;
goto v___jp_172_;
}
}
else
{
lean_object* v___x_206_; 
lean_dec(v___x_199_);
v___x_206_ = lean_box(0);
v___y_173_ = v_extFlat_x3f_195_;
v___y_174_ = v___y_194_;
v_prio_x3f_175_ = v___x_206_;
v___y_176_ = v___y_196_;
v___y_177_ = v___y_197_;
goto v___jp_172_;
}
}
v___jp_207_:
{
lean_object* v___x_211_; lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_211_ = lean_unsigned_to_nat(2u);
v___x_212_ = l_Lean_Syntax_getArg(v_x_95_, v___x_211_);
v___x_213_ = l_Lean_Syntax_isNone(v___x_212_);
if (v___x_213_ == 0)
{
uint8_t v___x_214_; 
lean_inc(v___x_212_);
v___x_214_ = l_Lean_Syntax_matchesNull(v___x_212_, v___x_192_);
if (v___x_214_ == 0)
{
lean_object* v___x_215_; lean_object* v___x_216_; 
lean_dec(v___x_212_);
lean_dec(v_extIff_x3f_208_);
lean_dec(v_extTk_171_);
lean_dec(v_x_95_);
v___x_215_ = l_Lean_Fmt_Error_partialFormatter;
v___x_216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
lean_ctor_set(v___x_216_, 1, v___y_210_);
return v___x_216_;
}
else
{
lean_object* v_extFlat_x3f_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v_extFlat_x3f_217_ = l_Lean_Syntax_getArg(v___x_212_, v___x_170_);
lean_dec(v___x_212_);
v___x_218_ = ((lean_object*)(l_Lean_Fmt_fmtExtFlat___closed__1));
lean_inc(v_extFlat_x3f_217_);
v___x_219_ = l_Lean_Syntax_isOfKind(v_extFlat_x3f_217_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; 
lean_dec(v_extFlat_x3f_217_);
lean_dec(v_extIff_x3f_208_);
lean_dec(v_extTk_171_);
lean_dec(v_x_95_);
v___x_220_ = l_Lean_Fmt_Error_partialFormatter;
v___x_221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v___y_210_);
return v___x_221_;
}
else
{
lean_object* v___x_222_; 
v___x_222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_222_, 0, v_extFlat_x3f_217_);
v___y_194_ = v_extIff_x3f_208_;
v_extFlat_x3f_195_ = v___x_222_;
v___y_196_ = v___y_209_;
v___y_197_ = v___y_210_;
goto v___jp_193_;
}
}
}
else
{
lean_object* v___x_223_; 
lean_dec(v___x_212_);
v___x_223_ = lean_box(0);
v___y_194_ = v_extIff_x3f_208_;
v_extFlat_x3f_195_ = v___x_223_;
v___y_196_ = v___y_209_;
v___y_197_ = v___y_210_;
goto v___jp_193_;
}
}
}
v___jp_100_:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_Fmt_fmt_x3f(v___y_106_, v___y_101_, v___y_102_);
if (lean_ptr_tag(v___x_107_) == 0)
{
lean_object* v_a_108_; lean_object* v_a_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_125_; 
v_a_108_ = lean_ctor_get(v___x_107_, 0);
v_a_109_ = lean_ctor_get(v___x_107_, 1);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_107_);
if (v_isSharedCheck_125_ == 0)
{
v___x_111_ = v___x_107_;
v_isShared_112_ = v_isSharedCheck_125_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_a_109_);
lean_inc(v_a_108_);
lean_dec(v___x_107_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_125_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_123_; 
v___x_113_ = lean_unsigned_to_nat(4u);
v___x_114_ = lean_mk_empty_array_with_capacity(v___x_113_);
v___x_115_ = lean_array_push(v___x_114_, v___y_104_);
v___x_116_ = lean_array_push(v___x_115_, v___y_103_);
v___x_117_ = lean_array_push(v___x_116_, v___y_105_);
v___x_118_ = lean_array_push(v___x_117_, v_a_108_);
v___x_119_ = 0;
v___x_120_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_120_, 0, v___x_99_);
lean_ctor_set_uint8(v___x_120_, 1, v___x_119_);
lean_ctor_set_uint8(v___x_120_, 2, v___x_119_);
lean_ctor_set_uint8(v___x_120_, 3, v___x_119_);
v___x_121_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_118_, v___x_120_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 0, v___x_121_);
v___x_123_ = v___x_111_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v___x_121_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_a_109_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
return v___x_123_;
}
}
}
else
{
lean_dec_ref(v___y_105_);
lean_dec_ref(v___y_104_);
lean_dec_ref(v___y_103_);
return v___x_107_;
}
}
v___jp_126_:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_Fmt_fmt_x3f(v___y_132_, v___y_128_, v___y_127_);
if (lean_ptr_tag(v___x_133_) == 0)
{
if (!lean_is_scalar(v___y_129_))
{
lean_object* v_a_137_; lean_object* v_a_138_; lean_object* v_val_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_146_; 
v_a_137_ = lean_ctor_get(v___x_133_, 0);
lean_inc(v_a_137_);
v_a_138_ = lean_ctor_get(v___x_133_, 1);
lean_inc(v_a_138_);
lean_dec_ref_known(v___x_133_, 2);
v_val_139_ = lean_ctor_get(v___y_129_, 0);
v_isSharedCheck_146_ = !lean_is_exclusive(v___y_129_);
if (v_isSharedCheck_146_ == 0)
{
v___x_141_ = v___y_129_;
v_isShared_142_ = v_isSharedCheck_146_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_val_139_);
lean_dec(v___y_129_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_146_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_144_; 
if (v_isShared_142_ == 0)
{
v___x_144_ = v___x_141_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v_val_139_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
v___y_101_ = v___y_128_;
v___y_102_ = v_a_138_;
v___y_103_ = v___y_130_;
v___y_104_ = v___y_131_;
v___y_105_ = v_a_137_;
v___y_106_ = v___x_144_;
goto v___jp_100_;
}
}
}
else
{
lean_object* v_a_134_; lean_object* v_a_135_; lean_object* v___x_136_; 
v_a_134_ = lean_ctor_get(v___x_133_, 0);
lean_inc(v_a_134_);
v_a_135_ = lean_ctor_get(v___x_133_, 1);
lean_inc(v_a_135_);
lean_dec_ref_known(v___x_133_, 2);
v___x_136_ = lean_box(0);
v___y_101_ = v___y_128_;
v___y_102_ = v_a_135_;
v___y_103_ = v___y_130_;
v___y_104_ = v___y_131_;
v___y_105_ = v_a_134_;
v___y_106_ = v___x_136_;
goto v___jp_100_;
}
}
else
{
lean_dec_ref(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
return v___x_133_;
}
}
v___jp_147_:
{
lean_object* v___x_154_; 
v___x_154_ = l_Lean_Fmt_fmt_x3f(v___y_153_, v___y_148_, v___y_152_);
if (lean_ptr_tag(v___x_154_) == 0)
{
if (!lean_is_scalar(v___y_150_))
{
lean_object* v_a_158_; lean_object* v_a_159_; lean_object* v_val_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_167_; 
v_a_158_ = lean_ctor_get(v___x_154_, 0);
lean_inc(v_a_158_);
v_a_159_ = lean_ctor_get(v___x_154_, 1);
lean_inc(v_a_159_);
lean_dec_ref_known(v___x_154_, 2);
v_val_160_ = lean_ctor_get(v___y_150_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v___y_150_);
if (v_isSharedCheck_167_ == 0)
{
v___x_162_ = v___y_150_;
v_isShared_163_ = v_isSharedCheck_167_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_val_160_);
lean_dec(v___y_150_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_167_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_165_; 
if (v_isShared_163_ == 0)
{
v___x_165_ = v___x_162_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_val_160_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
v___y_127_ = v_a_159_;
v___y_128_ = v___y_148_;
v___y_129_ = v___y_149_;
v___y_130_ = v_a_158_;
v___y_131_ = v___y_151_;
v___y_132_ = v___x_165_;
goto v___jp_126_;
}
}
}
else
{
lean_object* v_a_155_; lean_object* v_a_156_; lean_object* v___x_157_; 
v_a_155_ = lean_ctor_get(v___x_154_, 0);
lean_inc(v_a_155_);
v_a_156_ = lean_ctor_get(v___x_154_, 1);
lean_inc(v_a_156_);
lean_dec_ref_known(v___x_154_, 2);
v___x_157_ = lean_box(0);
v___y_127_ = v_a_156_;
v___y_128_ = v___y_148_;
v___y_129_ = v___y_149_;
v___y_130_ = v_a_155_;
v___y_131_ = v___y_151_;
v___y_132_ = v___x_157_;
goto v___jp_126_;
}
}
else
{
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec(v___y_149_);
return v___x_154_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExtAttr___boxed(lean_object* v_x_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l_Lean_Fmt_fmtExtAttr(v_x_236_, v_a_237_, v_a_238_);
lean_dec_ref(v_a_237_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1(){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_246_ = l_Lean_Fmt_fmtAttribute;
v___x_247_ = ((lean_object*)(l_Lean_Fmt_fmtExtAttr___closed__1));
v___x_248_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___closed__1));
v___x_249_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExtAttr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_246_, v___x_247_, v___x_248_, v___x_249_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___boxed(lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1();
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt(lean_object* v_x_266_, lean_object* v_a_267_, lean_object* v_a_268_){
_start:
{
lean_object* v___x_269_; uint8_t v___x_270_; lean_object* v___y_272_; lean_object* v___y_273_; lean_object* v___y_274_; lean_object* v___y_275_; lean_object* v___y_276_; lean_object* v___y_277_; 
v___x_269_ = ((lean_object*)(l_Lean_Fmt_fmtTacticExt___closed__3));
lean_inc(v_x_266_);
v___x_270_ = l_Lean_Syntax_isOfKind(v_x_266_, v___x_269_);
if (v___x_270_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_299_; 
lean_dec(v_x_266_);
v___x_298_ = l_Lean_Fmt_Error_partialFormatter;
v___x_299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v_a_268_);
return v___x_299_;
}
else
{
lean_object* v___x_300_; lean_object* v_extTk_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v_colonTk_x3f_305_; lean_object* v_depth_x3f_306_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___x_339_; lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_300_ = lean_unsigned_to_nat(0u);
v_extTk_301_ = l_Lean_Syntax_getArg(v_x_266_, v___x_300_);
v___x_302_ = lean_unsigned_to_nat(1u);
v___x_303_ = l_Lean_Syntax_getArg(v_x_266_, v___x_302_);
v___x_339_ = lean_unsigned_to_nat(2u);
v___x_340_ = l_Lean_Syntax_getArg(v_x_266_, v___x_339_);
lean_dec(v_x_266_);
v___x_341_ = l_Lean_Syntax_isNone(v___x_340_);
if (v___x_341_ == 0)
{
uint8_t v___x_342_; 
lean_inc(v___x_340_);
v___x_342_ = l_Lean_Syntax_matchesNull(v___x_340_, v___x_339_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; lean_object* v___x_344_; 
lean_dec(v___x_340_);
lean_dec(v___x_303_);
lean_dec(v_extTk_301_);
v___x_343_ = l_Lean_Fmt_Error_partialFormatter;
v___x_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_343_);
lean_ctor_set(v___x_344_, 1, v_a_268_);
return v___x_344_;
}
else
{
lean_object* v_depth_x3f_345_; lean_object* v___x_346_; uint8_t v___x_347_; 
v_depth_x3f_345_ = l_Lean_Syntax_getArg(v___x_340_, v___x_302_);
v___x_346_ = ((lean_object*)(l_Lean_Fmt_fmtTacticExt___closed__5));
lean_inc(v_depth_x3f_345_);
v___x_347_ = l_Lean_Syntax_isOfKind(v_depth_x3f_345_, v___x_346_);
if (v___x_347_ == 0)
{
lean_object* v___x_348_; lean_object* v___x_349_; 
lean_dec(v_depth_x3f_345_);
lean_dec(v___x_340_);
lean_dec(v___x_303_);
lean_dec(v_extTk_301_);
v___x_348_ = l_Lean_Fmt_Error_partialFormatter;
v___x_349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_349_, 0, v___x_348_);
lean_ctor_set(v___x_349_, 1, v_a_268_);
return v___x_349_;
}
else
{
lean_object* v_colonTk_x3f_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_colonTk_x3f_350_ = l_Lean_Syntax_getArg(v___x_340_, v___x_300_);
lean_dec(v___x_340_);
v___x_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_351_, 0, v_colonTk_x3f_350_);
v___x_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_352_, 0, v_depth_x3f_345_);
v_colonTk_x3f_305_ = v___x_351_;
v_depth_x3f_306_ = v___x_352_;
v___y_307_ = v_a_267_;
v___y_308_ = v_a_268_;
goto v___jp_304_;
}
}
}
else
{
lean_object* v___x_353_; 
lean_dec(v___x_340_);
v___x_353_ = lean_box(0);
v_colonTk_x3f_305_ = v___x_353_;
v_depth_x3f_306_ = v___x_353_;
v___y_307_ = v_a_267_;
v___y_308_ = v_a_268_;
goto v___jp_304_;
}
v___jp_304_:
{
lean_object* v___x_309_; 
v___x_309_ = l_Lean_Fmt_fmt(v_extTk_301_, v___y_307_, v___y_308_);
if (lean_ptr_tag(v___x_309_) == 0)
{
lean_object* v_a_310_; lean_object* v_a_311_; lean_object* v_pats_312_; lean_object* v___x_313_; 
v_a_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_310_);
v_a_311_ = lean_ctor_get(v___x_309_, 1);
lean_inc(v_a_311_);
lean_dec_ref_known(v___x_309_, 2);
v_pats_312_ = l_Lean_Syntax_getArgs(v___x_303_);
lean_dec(v___x_303_);
v___x_313_ = l_Lean_Fmt_fmtArray___redArg(v_pats_312_, v___y_307_, v_a_311_);
if (lean_ptr_tag(v___x_313_) == 0)
{
lean_object* v_a_314_; lean_object* v_a_315_; lean_object* v___x_316_; 
v_a_314_ = lean_ctor_get(v___x_313_, 0);
lean_inc(v_a_314_);
v_a_315_ = lean_ctor_get(v___x_313_, 1);
lean_inc(v_a_315_);
lean_dec_ref_known(v___x_313_, 2);
v___x_316_ = l_Lean_Fmt_fmt_x3f(v_colonTk_x3f_305_, v___y_307_, v_a_315_);
if (lean_ptr_tag(v___x_316_) == 0)
{
if (!lean_is_scalar(v_depth_x3f_306_))
{
lean_object* v_a_320_; lean_object* v_a_321_; lean_object* v_val_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_329_; 
v_a_320_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_320_);
v_a_321_ = lean_ctor_get(v___x_316_, 1);
lean_inc(v_a_321_);
lean_dec_ref_known(v___x_316_, 2);
v_val_322_ = lean_ctor_get(v_depth_x3f_306_, 0);
v_isSharedCheck_329_ = !lean_is_exclusive(v_depth_x3f_306_);
if (v_isSharedCheck_329_ == 0)
{
v___x_324_ = v_depth_x3f_306_;
v_isShared_325_ = v_isSharedCheck_329_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_val_322_);
lean_dec(v_depth_x3f_306_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_329_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v___x_327_; 
if (v_isShared_325_ == 0)
{
v___x_327_ = v___x_324_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v_val_322_);
v___x_327_ = v_reuseFailAlloc_328_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
v___y_272_ = v_a_321_;
v___y_273_ = v___y_307_;
v___y_274_ = v_a_320_;
v___y_275_ = v_a_310_;
v___y_276_ = v_a_314_;
v___y_277_ = v___x_327_;
goto v___jp_271_;
}
}
}
else
{
lean_object* v_a_317_; lean_object* v_a_318_; lean_object* v___x_319_; 
v_a_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_317_);
v_a_318_ = lean_ctor_get(v___x_316_, 1);
lean_inc(v_a_318_);
lean_dec_ref_known(v___x_316_, 2);
v___x_319_ = lean_box(0);
v___y_272_ = v_a_318_;
v___y_273_ = v___y_307_;
v___y_274_ = v_a_317_;
v___y_275_ = v_a_310_;
v___y_276_ = v_a_314_;
v___y_277_ = v___x_319_;
goto v___jp_271_;
}
}
else
{
lean_dec(v_a_314_);
lean_dec(v_a_310_);
lean_dec(v_depth_x3f_306_);
return v___x_316_;
}
}
else
{
lean_object* v_a_330_; lean_object* v_a_331_; lean_object* v___x_333_; uint8_t v_isShared_334_; uint8_t v_isSharedCheck_338_; 
lean_dec(v_a_310_);
lean_dec(v_depth_x3f_306_);
lean_dec(v_colonTk_x3f_305_);
v_a_330_ = lean_ctor_get(v___x_313_, 0);
v_a_331_ = lean_ctor_get(v___x_313_, 1);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_338_ == 0)
{
v___x_333_ = v___x_313_;
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
else
{
lean_inc(v_a_331_);
lean_inc(v_a_330_);
lean_dec(v___x_313_);
v___x_333_ = lean_box(0);
v_isShared_334_ = v_isSharedCheck_338_;
goto v_resetjp_332_;
}
v_resetjp_332_:
{
lean_object* v___x_336_; 
if (v_isShared_334_ == 0)
{
v___x_336_ = v___x_333_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_a_330_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_a_331_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
}
else
{
lean_dec(v_depth_x3f_306_);
lean_dec(v_colonTk_x3f_305_);
lean_dec(v___x_303_);
return v___x_309_;
}
}
}
v___jp_271_:
{
lean_object* v___x_278_; 
v___x_278_ = l_Lean_Fmt_fmt_x3f(v___y_277_, v___y_273_, v___y_272_);
if (lean_ptr_tag(v___x_278_) == 0)
{
lean_object* v_a_279_; lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_297_; 
v_a_279_ = lean_ctor_get(v___x_278_, 0);
v_a_280_ = lean_ctor_get(v___x_278_, 1);
v_isSharedCheck_297_ = !lean_is_exclusive(v___x_278_);
if (v_isSharedCheck_297_ == 0)
{
v___x_282_ = v___x_278_;
v_isShared_283_ = v_isSharedCheck_297_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_inc(v_a_279_);
lean_dec(v___x_278_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_297_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; uint8_t v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_284_ = l_Lean_Fmt_Layouts_fill(v___y_276_);
lean_dec_ref(v___y_276_);
v___x_285_ = 0;
v___x_286_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_286_, 0, v___x_270_);
lean_ctor_set_uint8(v___x_286_, 1, v___x_285_);
lean_ctor_set_uint8(v___x_286_, 2, v___x_270_);
lean_ctor_set_uint8(v___x_286_, 3, v___x_270_);
v___x_287_ = l_Lean_Fmt_Layouts_typeAscription(v___x_284_, v___y_274_, v_a_279_, v___x_286_);
lean_dec_ref_known(v___x_286_, 0);
v___x_288_ = lean_unsigned_to_nat(2u);
v___x_289_ = lean_mk_empty_array_with_capacity(v___x_288_);
v___x_290_ = lean_array_push(v___x_289_, v___y_275_);
v___x_291_ = lean_array_push(v___x_290_, v___x_287_);
v___x_292_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_292_, 0, v___x_270_);
lean_ctor_set_uint8(v___x_292_, 1, v___x_285_);
lean_ctor_set_uint8(v___x_292_, 2, v___x_285_);
lean_ctor_set_uint8(v___x_292_, 3, v___x_285_);
v___x_293_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_291_, v___x_292_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v___x_293_);
v___x_295_ = v___x_282_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_a_280_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
else
{
lean_dec_ref(v___y_276_);
lean_dec_ref(v___y_275_);
lean_dec_ref(v___y_274_);
return v___x_278_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt___boxed(lean_object* v_x_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Lean_Fmt_fmtTacticExt(v_x_354_, v_a_355_, v_a_356_);
lean_dec_ref(v_a_355_);
return v_res_357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1(){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_364_ = l_Lean_Fmt_fmtAttribute;
v___x_365_ = ((lean_object*)(l_Lean_Fmt_fmtTacticExt___closed__3));
v___x_366_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___closed__1));
v___x_367_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticExt___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_364_, v___x_365_, v___x_366_, v___x_367_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___boxed(lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1();
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt1(lean_object* v_x_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = ((lean_object*)(l_Lean_Fmt_fmtTacticExt1___closed__1));
lean_inc(v_x_379_);
v___x_383_ = l_Lean_Syntax_isOfKind(v_x_379_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_385_; 
lean_dec(v_x_379_);
v___x_384_ = l_Lean_Fmt_Error_partialFormatter;
v___x_385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v_a_381_);
return v___x_385_;
}
else
{
lean_object* v___x_386_; lean_object* v_ext1Tk_387_; lean_object* v___x_388_; 
v___x_386_ = lean_unsigned_to_nat(0u);
v_ext1Tk_387_ = l_Lean_Syntax_getArg(v_x_379_, v___x_386_);
v___x_388_ = l_Lean_Fmt_fmt(v_ext1Tk_387_, v_a_380_, v_a_381_);
if (lean_ptr_tag(v___x_388_) == 0)
{
lean_object* v_a_389_; lean_object* v_a_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v_pats_393_; lean_object* v___x_394_; 
v_a_389_ = lean_ctor_get(v___x_388_, 0);
lean_inc(v_a_389_);
v_a_390_ = lean_ctor_get(v___x_388_, 1);
lean_inc(v_a_390_);
lean_dec_ref_known(v___x_388_, 2);
v___x_391_ = lean_unsigned_to_nat(1u);
v___x_392_ = l_Lean_Syntax_getArg(v_x_379_, v___x_391_);
lean_dec(v_x_379_);
v_pats_393_ = l_Lean_Syntax_getArgs(v___x_392_);
lean_dec(v___x_392_);
v___x_394_ = l_Lean_Fmt_fmtArray___redArg(v_pats_393_, v_a_380_, v_a_390_);
if (lean_ptr_tag(v___x_394_) == 0)
{
lean_object* v_a_395_; lean_object* v_a_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_409_; 
v_a_395_ = lean_ctor_get(v___x_394_, 0);
v_a_396_ = lean_ctor_get(v___x_394_, 1);
v_isSharedCheck_409_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_409_ == 0)
{
v___x_398_ = v___x_394_;
v_isShared_399_ = v_isSharedCheck_409_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_a_396_);
lean_inc(v_a_395_);
lean_dec(v___x_394_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_409_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_400_ = lean_mk_empty_array_with_capacity(v___x_391_);
v___x_401_ = lean_array_push(v___x_400_, v_a_389_);
v___x_402_ = l_Array_append___redArg(v___x_401_, v_a_395_);
lean_dec(v_a_395_);
v___x_403_ = 0;
v___x_404_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_404_, 0, v___x_383_);
lean_ctor_set_uint8(v___x_404_, 1, v___x_403_);
lean_ctor_set_uint8(v___x_404_, 2, v___x_403_);
lean_ctor_set_uint8(v___x_404_, 3, v___x_403_);
v___x_405_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_402_, v___x_404_);
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v___x_405_);
v___x_407_ = v___x_398_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v_a_396_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
else
{
lean_object* v_a_410_; lean_object* v_a_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_418_; 
lean_dec(v_a_389_);
v_a_410_ = lean_ctor_get(v___x_394_, 0);
v_a_411_ = lean_ctor_get(v___x_394_, 1);
v_isSharedCheck_418_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_418_ == 0)
{
v___x_413_ = v___x_394_;
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_a_411_);
lean_inc(v_a_410_);
lean_dec(v___x_394_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_418_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_416_; 
if (v_isShared_414_ == 0)
{
v___x_416_ = v___x_413_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_a_410_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v_a_411_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
else
{
lean_dec(v_x_379_);
return v___x_388_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTacticExt1___boxed(lean_object* v_x_419_, lean_object* v_a_420_, lean_object* v_a_421_){
_start:
{
lean_object* v_res_422_; 
v_res_422_ = l_Lean_Fmt_fmtTacticExt1(v_x_419_, v_a_420_, v_a_421_);
lean_dec_ref(v_a_420_);
return v_res_422_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1(){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_429_ = l_Lean_Fmt_fmtAttribute;
v___x_430_ = ((lean_object*)(l_Lean_Fmt_fmtTacticExt1___closed__1));
v___x_431_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___closed__1));
v___x_432_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTacticExt1___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_429_, v___x_430_, v___x_431_, v___x_432_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___boxed(lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1();
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
return v_res_436_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Ext(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtIff___regBuiltin_Lean_Fmt_fmtExtIff__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtFlat___regBuiltin_Lean_Fmt_fmtExtFlat__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtExtAttr___regBuiltin_Lean_Fmt_fmtExtAttr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt___regBuiltin_Lean_Fmt_fmtTacticExt__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Ext_0__Lean_Fmt_fmtTacticExt1___regBuiltin_Lean_Fmt_fmtTacticExt1__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Ext(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Ext(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Ext(builtin);
}
#ifdef __cplusplus
}
#endif
