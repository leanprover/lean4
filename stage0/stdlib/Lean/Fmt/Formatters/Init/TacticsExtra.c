// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.TacticsExtra
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.TacticsExtra import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtRwLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtIterate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtIterate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtIterate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtIterate___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "tacticIterate____"};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIterate___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIterate___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIterate___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__3_value),LEAN_SCALAR_PTR_LITERAL(237, 47, 56, 55, 14, 165, 150, 141)}};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtIterate___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIterate___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIterate___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtIterate___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtIterate___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtIterate___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__7_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtIterate___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtIterate___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIterate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIterate___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtIterate"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(160, 171, 117, 100, 130, 108, 111, 191)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRwModCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "tacticRw_mod_cast___"};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 49, 244, 227, 69, 23, 138, 35)}};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtRwModCast___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtRwModCast___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rwRuleSeq"};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__4_value),LEAN_SCALAR_PTR_LITERAL(170, 212, 96, 120, 212, 17, 101, 100)}};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtRwModCast___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "location"};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__7_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__7_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtRwModCast___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__7_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__6_value),LEAN_SCALAR_PTR_LITERAL(124, 82, 43, 228, 241, 102, 135, 24)}};
static const lean_object* l_Lean_Fmt_fmtRwModCast___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtRwModCast___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRwModCast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRwModCast___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtRwModCast"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 201, 7, 78, 200, 207, 35, 54)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExactModCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticExact_mod_cast_"};
static const lean_object* l_Lean_Fmt_fmtExactModCast___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExactModCast___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExactModCast___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtExactModCast___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExactModCast___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtExactModCast___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExactModCast___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtExactModCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtExactModCast___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtExactModCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(112, 115, 207, 153, 244, 77, 215, 161)}};
static const lean_object* l_Lean_Fmt_fmtExactModCast___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExactModCast___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExactModCast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExactModCast___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtExactModCast"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 222, 206, 80, 153, 182, 7, 224)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtApplyModCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "tacticApply_mod_cast_"};
static const lean_object* l_Lean_Fmt_fmtApplyModCast___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtApplyModCast___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtApplyModCast___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtApplyModCast___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtApplyModCast___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtApplyModCast___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtApplyModCast___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtApplyModCast___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtApplyModCast___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtApplyModCast___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 137, 51, 123, 254, 235, 255, 128)}};
static const lean_object* l_Lean_Fmt_fmtApplyModCast___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtApplyModCast___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtApplyModCast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtApplyModCast___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtApplyModCast"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtIterate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(73, 56, 78, 222, 7, 80, 166, 155)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIterate(lean_object* v_x_19_, lean_object* v_a_20_, lean_object* v_a_21_){
_start:
{
lean_object* v___x_22_; uint8_t v___x_23_; lean_object* v___y_25_; lean_object* v___y_26_; lean_object* v___y_27_; lean_object* v___y_28_; lean_object* v___y_29_; lean_object* v___y_30_; 
v___x_22_ = ((lean_object*)(l_Lean_Fmt_fmtIterate___closed__4));
lean_inc(v_x_19_);
v___x_23_ = l_Lean_Syntax_isOfKind(v_x_19_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_52_; lean_object* v___x_53_; 
lean_dec(v_x_19_);
v___x_52_ = l_Lean_Fmt_Error_partialFormatter;
v___x_53_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
lean_ctor_set(v___x_53_, 1, v_a_21_);
return v___x_53_;
}
else
{
lean_object* v___x_54_; lean_object* v_iterateTk_55_; lean_object* v_n_x3f_57_; lean_object* v___y_58_; lean_object* v___y_59_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_54_ = lean_unsigned_to_nat(0u);
v_iterateTk_55_ = l_Lean_Syntax_getArg(v_x_19_, v___x_54_);
v___x_80_ = lean_unsigned_to_nat(1u);
v___x_81_ = l_Lean_Syntax_getArg(v_x_19_, v___x_80_);
v___x_82_ = l_Lean_Syntax_isNone(v___x_81_);
if (v___x_82_ == 0)
{
uint8_t v___x_83_; 
lean_inc(v___x_81_);
v___x_83_ = l_Lean_Syntax_matchesNull(v___x_81_, v___x_80_);
if (v___x_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_85_; 
lean_dec(v___x_81_);
lean_dec(v_iterateTk_55_);
lean_dec(v_x_19_);
v___x_84_ = l_Lean_Fmt_Error_partialFormatter;
v___x_85_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v_a_21_);
return v___x_85_;
}
else
{
lean_object* v_n_x3f_86_; lean_object* v___x_87_; uint8_t v___x_88_; 
v_n_x3f_86_ = l_Lean_Syntax_getArg(v___x_81_, v___x_54_);
lean_dec(v___x_81_);
v___x_87_ = ((lean_object*)(l_Lean_Fmt_fmtIterate___closed__8));
lean_inc(v_n_x3f_86_);
v___x_88_ = l_Lean_Syntax_isOfKind(v_n_x3f_86_, v___x_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; lean_object* v___x_90_; 
lean_dec(v_n_x3f_86_);
lean_dec(v_iterateTk_55_);
lean_dec(v_x_19_);
v___x_89_ = l_Lean_Fmt_Error_partialFormatter;
v___x_90_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
lean_ctor_set(v___x_90_, 1, v_a_21_);
return v___x_90_;
}
else
{
lean_object* v___x_91_; 
v___x_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_91_, 0, v_n_x3f_86_);
v_n_x3f_57_ = v___x_91_;
v___y_58_ = v_a_20_;
v___y_59_ = v_a_21_;
goto v___jp_56_;
}
}
}
else
{
lean_object* v___x_92_; 
lean_dec(v___x_81_);
v___x_92_ = lean_box(0);
v_n_x3f_57_ = v___x_92_;
v___y_58_ = v_a_20_;
v___y_59_ = v_a_21_;
goto v___jp_56_;
}
v___jp_56_:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v___x_60_ = lean_unsigned_to_nat(2u);
v___x_61_ = l_Lean_Syntax_getArg(v_x_19_, v___x_60_);
lean_dec(v_x_19_);
v___x_62_ = ((lean_object*)(l_Lean_Fmt_fmtIterate___closed__6));
lean_inc(v___x_61_);
v___x_63_ = l_Lean_Syntax_isOfKind(v___x_61_, v___x_62_);
if (v___x_63_ == 0)
{
lean_object* v___x_64_; lean_object* v___x_65_; 
lean_dec(v___x_61_);
lean_dec(v_n_x3f_57_);
lean_dec(v_iterateTk_55_);
v___x_64_ = l_Lean_Fmt_Error_partialFormatter;
v___x_65_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
lean_ctor_set(v___x_65_, 1, v___y_59_);
return v___x_65_;
}
else
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Fmt_fmt(v_iterateTk_55_, v___y_58_, v___y_59_);
if (lean_ptr_tag(v___x_66_) == 0)
{
if (!lean_is_scalar(v_n_x3f_57_))
{
lean_object* v_a_70_; lean_object* v_a_71_; lean_object* v_val_72_; lean_object* v___x_74_; uint8_t v_isShared_75_; uint8_t v_isSharedCheck_79_; 
v_a_70_ = lean_ctor_get(v___x_66_, 0);
lean_inc(v_a_70_);
v_a_71_ = lean_ctor_get(v___x_66_, 1);
lean_inc(v_a_71_);
lean_dec_ref_known(v___x_66_, 2);
v_val_72_ = lean_ctor_get(v_n_x3f_57_, 0);
v_isSharedCheck_79_ = !lean_is_exclusive(v_n_x3f_57_);
if (v_isSharedCheck_79_ == 0)
{
v___x_74_ = v_n_x3f_57_;
v_isShared_75_ = v_isSharedCheck_79_;
goto v_resetjp_73_;
}
else
{
lean_inc(v_val_72_);
lean_dec(v_n_x3f_57_);
v___x_74_ = lean_box(0);
v_isShared_75_ = v_isSharedCheck_79_;
goto v_resetjp_73_;
}
v_resetjp_73_:
{
lean_object* v___x_77_; 
if (v_isShared_75_ == 0)
{
v___x_77_ = v___x_74_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v_val_72_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
v___y_25_ = v_a_71_;
v___y_26_ = v___x_61_;
v___y_27_ = v_a_70_;
v___y_28_ = v___x_60_;
v___y_29_ = v___y_58_;
v___y_30_ = v___x_77_;
goto v___jp_24_;
}
}
}
else
{
lean_object* v_a_67_; lean_object* v_a_68_; lean_object* v___x_69_; 
v_a_67_ = lean_ctor_get(v___x_66_, 0);
lean_inc(v_a_67_);
v_a_68_ = lean_ctor_get(v___x_66_, 1);
lean_inc(v_a_68_);
lean_dec_ref_known(v___x_66_, 2);
v___x_69_ = lean_box(0);
v___y_25_ = v_a_68_;
v___y_26_ = v___x_61_;
v___y_27_ = v_a_67_;
v___y_28_ = v___x_60_;
v___y_29_ = v___y_58_;
v___y_30_ = v___x_69_;
goto v___jp_24_;
}
}
else
{
lean_dec(v___x_61_);
lean_dec(v_n_x3f_57_);
return v___x_66_;
}
}
}
}
v___jp_24_:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Fmt_fmt_x3f(v___y_30_, v___y_29_, v___y_25_);
if (lean_ptr_tag(v___x_31_) == 0)
{
lean_object* v_a_32_; lean_object* v_a_33_; uint8_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v_a_32_ = lean_ctor_get(v___x_31_, 0);
lean_inc(v_a_32_);
v_a_33_ = lean_ctor_get(v___x_31_, 1);
lean_inc(v_a_33_);
lean_dec_ref_known(v___x_31_, 2);
v___x_34_ = 0;
v___x_35_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_35_, 0, v___x_23_);
lean_ctor_set_uint8(v___x_35_, 1, v___x_34_);
lean_ctor_set_uint8(v___x_35_, 2, v___x_34_);
lean_ctor_set_uint8(v___x_35_, 3, v___x_34_);
v___x_36_ = l_Lean_Fmt_fmt(v___y_26_, v___y_29_, v_a_33_);
if (lean_ptr_tag(v___x_36_) == 0)
{
lean_object* v_a_37_; lean_object* v_a_38_; lean_object* v___x_40_; uint8_t v_isShared_41_; uint8_t v_isSharedCheck_51_; 
v_a_37_ = lean_ctor_get(v___x_36_, 0);
v_a_38_ = lean_ctor_get(v___x_36_, 1);
v_isSharedCheck_51_ = !lean_is_exclusive(v___x_36_);
if (v_isSharedCheck_51_ == 0)
{
v___x_40_ = v___x_36_;
v_isShared_41_ = v_isSharedCheck_51_;
goto v_resetjp_39_;
}
else
{
lean_inc(v_a_38_);
lean_inc(v_a_37_);
lean_dec(v___x_36_);
v___x_40_ = lean_box(0);
v_isShared_41_ = v_isSharedCheck_51_;
goto v_resetjp_39_;
}
v_resetjp_39_:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; uint8_t v___x_46_; lean_object* v___x_47_; lean_object* v___x_49_; 
v___x_42_ = lean_mk_empty_array_with_capacity(v___y_28_);
v___x_43_ = lean_array_push(v___x_42_, v___y_27_);
v___x_44_ = lean_array_push(v___x_43_, v_a_32_);
v___x_45_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_44_, v___x_35_);
v___x_46_ = 1;
v___x_47_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v___x_45_, v_a_37_, v___x_46_);
if (v_isShared_41_ == 0)
{
lean_ctor_set(v___x_40_, 0, v___x_47_);
v___x_49_ = v___x_40_;
goto v_reusejp_48_;
}
else
{
lean_object* v_reuseFailAlloc_50_; 
v_reuseFailAlloc_50_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_50_, 0, v___x_47_);
lean_ctor_set(v_reuseFailAlloc_50_, 1, v_a_38_);
v___x_49_ = v_reuseFailAlloc_50_;
goto v_reusejp_48_;
}
v_reusejp_48_:
{
return v___x_49_;
}
}
}
else
{
lean_dec_ref_known(v___x_35_, 0);
lean_dec(v_a_32_);
lean_dec_ref(v___y_27_);
return v___x_36_;
}
}
else
{
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
return v___x_31_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtIterate___boxed(lean_object* v_x_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Lean_Fmt_fmtIterate(v_x_93_, v_a_94_, v_a_95_);
lean_dec_ref(v_a_94_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1(){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_104_ = l_Lean_Fmt_fmtAttribute;
v___x_105_ = ((lean_object*)(l_Lean_Fmt_fmtIterate___closed__4));
v___x_106_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___closed__2));
v___x_107_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtIterate___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_104_, v___x_105_, v___x_106_, v___x_107_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___boxed(lean_object* v_a_110_){
_start:
{
lean_object* v_res_111_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1();
v_res_111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_111_, 0, _res.v0);
}
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRwModCast(lean_object* v_x_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = ((lean_object*)(l_Lean_Fmt_fmtRwModCast___closed__1));
lean_inc(v_x_136_);
v___x_140_ = l_Lean_Syntax_isOfKind(v_x_136_, v___x_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; lean_object* v___x_142_; 
lean_dec(v_x_136_);
v___x_141_ = l_Lean_Fmt_Error_partialFormatter;
v___x_142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v_a_138_);
return v___x_142_;
}
else
{
lean_object* v___x_143_; lean_object* v_cfg_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_143_ = lean_unsigned_to_nat(1u);
v_cfg_144_ = l_Lean_Syntax_getArg(v_x_136_, v___x_143_);
v___x_145_ = ((lean_object*)(l_Lean_Fmt_fmtRwModCast___closed__3));
lean_inc(v_cfg_144_);
v___x_146_ = l_Lean_Syntax_isOfKind(v_cfg_144_, v___x_145_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; lean_object* v___x_148_; 
lean_dec(v_cfg_144_);
lean_dec(v_x_136_);
v___x_147_ = l_Lean_Fmt_Error_partialFormatter;
v___x_148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_148_, 0, v___x_147_);
lean_ctor_set(v___x_148_, 1, v_a_138_);
return v___x_148_;
}
else
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v___x_149_ = lean_unsigned_to_nat(2u);
v___x_150_ = l_Lean_Syntax_getArg(v_x_136_, v___x_149_);
v___x_151_ = ((lean_object*)(l_Lean_Fmt_fmtRwModCast___closed__5));
lean_inc(v___x_150_);
v___x_152_ = l_Lean_Syntax_isOfKind(v___x_150_, v___x_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; lean_object* v___x_154_; 
lean_dec(v___x_150_);
lean_dec(v_cfg_144_);
lean_dec(v_x_136_);
v___x_153_ = l_Lean_Fmt_Error_partialFormatter;
v___x_154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
lean_ctor_set(v___x_154_, 1, v_a_138_);
return v___x_154_;
}
else
{
lean_object* v___x_155_; lean_object* v_rwTk_156_; lean_object* v_loc_x3f_158_; lean_object* v___y_159_; lean_object* v___y_160_; lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_155_ = lean_unsigned_to_nat(0u);
v_rwTk_156_ = l_Lean_Syntax_getArg(v_x_136_, v___x_155_);
v___x_163_ = lean_unsigned_to_nat(3u);
v___x_164_ = l_Lean_Syntax_getArg(v_x_136_, v___x_163_);
lean_dec(v_x_136_);
v___x_165_ = l_Lean_Syntax_isNone(v___x_164_);
if (v___x_165_ == 0)
{
uint8_t v___x_166_; 
lean_inc(v___x_164_);
v___x_166_ = l_Lean_Syntax_matchesNull(v___x_164_, v___x_143_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; lean_object* v___x_168_; 
lean_dec(v___x_164_);
lean_dec(v_rwTk_156_);
lean_dec(v___x_150_);
lean_dec(v_cfg_144_);
v___x_167_ = l_Lean_Fmt_Error_partialFormatter;
v___x_168_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_167_);
lean_ctor_set(v___x_168_, 1, v_a_138_);
return v___x_168_;
}
else
{
lean_object* v_loc_x3f_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v_loc_x3f_169_ = l_Lean_Syntax_getArg(v___x_164_, v___x_155_);
lean_dec(v___x_164_);
v___x_170_ = ((lean_object*)(l_Lean_Fmt_fmtRwModCast___closed__7));
lean_inc(v_loc_x3f_169_);
v___x_171_ = l_Lean_Syntax_isOfKind(v_loc_x3f_169_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; 
lean_dec(v_loc_x3f_169_);
lean_dec(v_rwTk_156_);
lean_dec(v___x_150_);
lean_dec(v_cfg_144_);
v___x_172_ = l_Lean_Fmt_Error_partialFormatter;
v___x_173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v_a_138_);
return v___x_173_;
}
else
{
lean_object* v___x_174_; 
v___x_174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_174_, 0, v_loc_x3f_169_);
v_loc_x3f_158_ = v___x_174_;
v___y_159_ = v_a_137_;
v___y_160_ = v_a_138_;
goto v___jp_157_;
}
}
}
else
{
lean_object* v___x_175_; 
lean_dec(v___x_164_);
v___x_175_ = lean_box(0);
v_loc_x3f_158_ = v___x_175_;
v___y_159_ = v_a_137_;
v___y_160_ = v_a_138_;
goto v___jp_157_;
}
v___jp_157_:
{
lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_161_, 0, v_cfg_144_);
v___x_162_ = l_Lean_Fmt_fmtRwLike(v_rwTk_156_, v___x_161_, v___x_150_, v_loc_x3f_158_, v___y_159_, v___y_160_);
return v___x_162_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRwModCast___boxed(lean_object* v_x_176_, lean_object* v_a_177_, lean_object* v_a_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_Lean_Fmt_fmtRwModCast(v_x_176_, v_a_177_, v_a_178_);
lean_dec_ref(v_a_177_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1(){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_186_ = l_Lean_Fmt_fmtAttribute;
v___x_187_ = ((lean_object*)(l_Lean_Fmt_fmtRwModCast___closed__1));
v___x_188_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___closed__1));
v___x_189_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRwModCast___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_186_, v___x_187_, v___x_188_, v___x_189_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___boxed(lean_object* v_a_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1();
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExactModCast(lean_object* v_x_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_203_ = ((lean_object*)(l_Lean_Fmt_fmtExactModCast___closed__1));
lean_inc(v_x_200_);
v___x_204_ = l_Lean_Syntax_isOfKind(v_x_200_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; 
lean_dec(v_x_200_);
v___x_205_ = l_Lean_Fmt_Error_partialFormatter;
v___x_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
lean_ctor_set(v___x_206_, 1, v_a_202_);
return v___x_206_;
}
else
{
lean_object* v___x_207_; lean_object* v_exactTk_208_; lean_object* v___x_209_; 
v___x_207_ = lean_unsigned_to_nat(0u);
v_exactTk_208_ = l_Lean_Syntax_getArg(v_x_200_, v___x_207_);
v___x_209_ = l_Lean_Fmt_fmt(v_exactTk_208_, v_a_201_, v_a_202_);
if (lean_ptr_tag(v___x_209_) == 0)
{
lean_object* v_a_210_; lean_object* v_a_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v_a_210_ = lean_ctor_get(v___x_209_, 0);
lean_inc(v_a_210_);
v_a_211_ = lean_ctor_get(v___x_209_, 1);
lean_inc(v_a_211_);
lean_dec_ref_known(v___x_209_, 2);
v___x_212_ = lean_unsigned_to_nat(1u);
v___x_213_ = l_Lean_Syntax_getArg(v_x_200_, v___x_212_);
lean_dec(v_x_200_);
v___x_214_ = l_Lean_Fmt_fmt(v___x_213_, v_a_201_, v_a_211_);
if (lean_ptr_tag(v___x_214_) == 0)
{
lean_object* v_a_215_; lean_object* v_a_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_230_; 
v_a_215_ = lean_ctor_get(v___x_214_, 0);
v_a_216_ = lean_ctor_get(v___x_214_, 1);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_214_);
if (v_isSharedCheck_230_ == 0)
{
v___x_218_ = v___x_214_;
v_isShared_219_ = v_isSharedCheck_230_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_a_216_);
lean_inc(v_a_215_);
lean_dec(v___x_214_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_230_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_228_; 
v___x_220_ = lean_unsigned_to_nat(2u);
v___x_221_ = lean_mk_empty_array_with_capacity(v___x_220_);
v___x_222_ = lean_array_push(v___x_221_, v_a_210_);
v___x_223_ = lean_array_push(v___x_222_, v_a_215_);
v___x_224_ = 0;
v___x_225_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_225_, 0, v___x_204_);
lean_ctor_set_uint8(v___x_225_, 1, v___x_224_);
lean_ctor_set_uint8(v___x_225_, 2, v___x_224_);
lean_ctor_set_uint8(v___x_225_, 3, v___x_224_);
v___x_226_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_223_, v___x_225_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 0, v___x_226_);
v___x_228_ = v___x_218_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v_a_216_);
v___x_228_ = v_reuseFailAlloc_229_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
return v___x_228_;
}
}
}
else
{
lean_dec(v_a_210_);
return v___x_214_;
}
}
else
{
lean_dec(v_x_200_);
return v___x_209_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExactModCast___boxed(lean_object* v_x_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
v_res_234_ = l_Lean_Fmt_fmtExactModCast(v_x_231_, v_a_232_, v_a_233_);
lean_dec_ref(v_a_232_);
return v_res_234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1(){
_start:
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_241_ = l_Lean_Fmt_fmtAttribute;
v___x_242_ = ((lean_object*)(l_Lean_Fmt_fmtExactModCast___closed__1));
v___x_243_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___closed__1));
v___x_244_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExactModCast___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_241_, v___x_242_, v___x_243_, v___x_244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___boxed(lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1();
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtApplyModCast(lean_object* v_x_255_, lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_258_ = ((lean_object*)(l_Lean_Fmt_fmtApplyModCast___closed__1));
lean_inc(v_x_255_);
v___x_259_ = l_Lean_Syntax_isOfKind(v_x_255_, v___x_258_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; lean_object* v___x_261_; 
lean_dec(v_x_255_);
v___x_260_ = l_Lean_Fmt_Error_partialFormatter;
v___x_261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
lean_ctor_set(v___x_261_, 1, v_a_257_);
return v___x_261_;
}
else
{
lean_object* v___x_262_; lean_object* v_applyTk_263_; lean_object* v___x_264_; 
v___x_262_ = lean_unsigned_to_nat(0u);
v_applyTk_263_ = l_Lean_Syntax_getArg(v_x_255_, v___x_262_);
v___x_264_ = l_Lean_Fmt_fmt(v_applyTk_263_, v_a_256_, v_a_257_);
if (lean_ptr_tag(v___x_264_) == 0)
{
lean_object* v_a_265_; lean_object* v_a_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; 
v_a_265_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_a_265_);
v_a_266_ = lean_ctor_get(v___x_264_, 1);
lean_inc(v_a_266_);
lean_dec_ref_known(v___x_264_, 2);
v___x_267_ = lean_unsigned_to_nat(1u);
v___x_268_ = l_Lean_Syntax_getArg(v_x_255_, v___x_267_);
lean_dec(v_x_255_);
v___x_269_ = l_Lean_Fmt_fmt(v___x_268_, v_a_256_, v_a_266_);
if (lean_ptr_tag(v___x_269_) == 0)
{
lean_object* v_a_270_; lean_object* v_a_271_; lean_object* v___x_273_; uint8_t v_isShared_274_; uint8_t v_isSharedCheck_285_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
v_a_271_ = lean_ctor_get(v___x_269_, 1);
v_isSharedCheck_285_ = !lean_is_exclusive(v___x_269_);
if (v_isSharedCheck_285_ == 0)
{
v___x_273_ = v___x_269_;
v_isShared_274_ = v_isSharedCheck_285_;
goto v_resetjp_272_;
}
else
{
lean_inc(v_a_271_);
lean_inc(v_a_270_);
lean_dec(v___x_269_);
v___x_273_ = lean_box(0);
v_isShared_274_ = v_isSharedCheck_285_;
goto v_resetjp_272_;
}
v_resetjp_272_:
{
lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_275_ = lean_unsigned_to_nat(2u);
v___x_276_ = lean_mk_empty_array_with_capacity(v___x_275_);
v___x_277_ = lean_array_push(v___x_276_, v_a_265_);
v___x_278_ = lean_array_push(v___x_277_, v_a_270_);
v___x_279_ = 0;
v___x_280_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_280_, 0, v___x_259_);
lean_ctor_set_uint8(v___x_280_, 1, v___x_279_);
lean_ctor_set_uint8(v___x_280_, 2, v___x_279_);
lean_ctor_set_uint8(v___x_280_, 3, v___x_279_);
v___x_281_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_278_, v___x_280_);
if (v_isShared_274_ == 0)
{
lean_ctor_set(v___x_273_, 0, v___x_281_);
v___x_283_ = v___x_273_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_a_271_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
}
else
{
lean_dec(v_a_265_);
return v___x_269_;
}
}
else
{
lean_dec(v_x_255_);
return v___x_264_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtApplyModCast___boxed(lean_object* v_x_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l_Lean_Fmt_fmtApplyModCast(v_x_286_, v_a_287_, v_a_288_);
lean_dec_ref(v_a_287_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1(){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_296_ = l_Lean_Fmt_fmtAttribute;
v___x_297_ = ((lean_object*)(l_Lean_Fmt_fmtApplyModCast___closed__1));
v___x_298_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___closed__1));
v___x_299_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtApplyModCast___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_296_, v___x_297_, v___x_298_, v___x_299_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___boxed(lean_object* v_a_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1();
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
return v_res_303_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_TacticsExtra(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtIterate___regBuiltin_Lean_Fmt_fmtIterate__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtRwModCast___regBuiltin_Lean_Fmt_fmtRwModCast__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtExactModCast___regBuiltin_Lean_Fmt_fmtExactModCast__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_TacticsExtra_0__Lean_Fmt_fmtApplyModCast___regBuiltin_Lean_Fmt_fmtApplyModCast__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_TacticsExtra(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_TacticsExtra(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_TacticsExtra(builtin);
}
#ifdef __cplusplus
}
#endif
