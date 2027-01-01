// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Grind.Tactics
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Grind.Tactics import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_tacticOptConfigItems___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSimpLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGrindTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtGrindTactic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__3_value),LEAN_SCALAR_PTR_LITERAL(150, 98, 0, 78, 28, 79, 28, 100)}};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtGrindTactic___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__5_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtGrindTactic___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__7_value;
static const lean_string_object l_Lean_Fmt_fmtGrindTactic___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindSeq"};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__8_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__7_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTactic___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__9_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__8_value),LEAN_SCALAR_PTR_LITERAL(158, 229, 98, 59, 247, 194, 34, 174)}};
static const lean_object* l_Lean_Fmt_fmtGrindTactic___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtGrindTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(125, 182, 165, 136, 113, 83, 67, 114)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindTraceTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindTrace"};
static const lean_object* l_Lean_Fmt_fmtGrindTraceTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindTraceTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindTraceTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(208, 245, 239, 189, 189, 113, 196, 115)}};
static const lean_object* l_Lean_Fmt_fmtGrindTraceTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindTraceTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTraceTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTraceTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindTraceTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 77, 139, 109, 168, 248, 4, 24)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSymTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sym"};
static const lean_object* l_Lean_Fmt_fmtSymTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSymTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSymTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtSymTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSymTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtSymTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(207, 55, 232, 82, 57, 183, 116, 37)}};
static const lean_object* l_Lean_Fmt_fmtSymTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSymTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtSymTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 242, 38, 223, 249, 50, 110, 21)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCutsat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cutsat"};
static const lean_object* l_Lean_Fmt_fmtCutsat___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCutsat___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCutsat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCutsat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCutsat___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCutsat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCutsat___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtCutsat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCutsat___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtCutsat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 143, 41, 132, 162, 171, 243, 34)}};
static const lean_object* l_Lean_Fmt_fmtCutsat___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCutsat___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCutsat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCutsat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtCutsat"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 149, 184, 154, 25, 194, 186, 26)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLiaTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Fmt_fmtLiaTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLiaTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLiaTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtLiaTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLiaTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLiaTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(85, 74, 44, 139, 89, 35, 186, 8)}};
static const lean_object* l_Lean_Fmt_fmtLiaTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLiaTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtLiaTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 33, 88, 85, 206, 144, 141, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindOrder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "grind_order"};
static const lean_object* l_Lean_Fmt_fmtGrindOrder___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindOrder___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindOrder___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindOrder___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindOrder___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindOrder___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindOrder___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindOrder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindOrder___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindOrder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 44, 144, 70, 207, 54, 125, 88)}};
static const lean_object* l_Lean_Fmt_fmtGrindOrder___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindOrder___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindOrder(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindOrder___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtGrindOrder"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 91, 156, 131, 214, 45, 86, 156)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindLinarithTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "grind_linarith"};
static const lean_object* l_Lean_Fmt_fmtGrindLinarithTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindLinarithTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrindLinarithTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(63, 70, 60, 37, 53, 143, 147, 85)}};
static const lean_object* l_Lean_Fmt_fmtGrindLinarithTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindLinarithTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLinarithTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLinarithTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtGrindLinarithTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 48, 60, 176, 153, 23, 33, 247)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrobner___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "grobner"};
static const lean_object* l_Lean_Fmt_fmtGrobner___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrobner___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrobner___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrobner___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrobner___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrobner___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrobner___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrobner___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrobner___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtGrobner___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 188, 100, 211, 106, 33, 144, 166)}};
static const lean_object* l_Lean_Fmt_fmtGrobner___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrobner___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrobner(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrobner___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtGrobner"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(46, 15, 14, 18, 6, 212, 55, 101)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTactic(lean_object* v_x_24_, lean_object* v_a_25_, lean_object* v_a_26_){
_start:
{
lean_object* v___y_28_; lean_object* v___y_29_; lean_object* v___y_30_; lean_object* v___y_31_; lean_object* v___y_32_; lean_object* v___x_45_; uint8_t v___x_46_; 
v___x_45_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__4));
lean_inc(v_x_24_);
v___x_46_ = l_Lean_Syntax_isOfKind(v_x_24_, v___x_45_);
if (v___x_46_ == 0)
{
lean_object* v___x_47_; lean_object* v___x_48_; 
lean_dec(v_x_24_);
v___x_47_ = l_Lean_Fmt_Error_partialFormatter;
v___x_48_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_48_, 0, v___x_47_);
lean_ctor_set(v___x_48_, 1, v_a_26_);
return v___x_48_;
}
else
{
lean_object* v___x_49_; lean_object* v_cfg_50_; lean_object* v___y_52_; lean_object* v___y_53_; lean_object* v___y_54_; lean_object* v___y_55_; lean_object* v___y_56_; lean_object* v___y_57_; lean_object* v___y_58_; lean_object* v___y_59_; lean_object* v___y_60_; lean_object* v___y_61_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_49_ = lean_unsigned_to_nat(1u);
v_cfg_50_ = l_Lean_Syntax_getArg(v_x_24_, v___x_49_);
v___x_79_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_50_);
v___x_80_ = l_Lean_Syntax_isOfKind(v_cfg_50_, v___x_79_);
if (v___x_80_ == 0)
{
lean_object* v___x_81_; lean_object* v___x_82_; 
lean_dec(v_cfg_50_);
lean_dec(v_x_24_);
v___x_81_ = l_Lean_Fmt_Error_partialFormatter;
v___x_82_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v_a_26_);
return v___x_82_;
}
else
{
lean_object* v___x_83_; lean_object* v_grindTk_84_; lean_object* v___y_86_; lean_object* v___y_87_; lean_object* v___y_88_; lean_object* v___y_89_; lean_object* v_arrowTk_x3f_90_; lean_object* v_seq_x3f_91_; lean_object* v___y_92_; lean_object* v___y_93_; lean_object* v___x_105_; lean_object* v___y_107_; lean_object* v_lbTk_x3f_108_; lean_object* v_args_x3f_109_; lean_object* v_rbTk_x3f_110_; lean_object* v___y_111_; lean_object* v___y_112_; lean_object* v_only_x3f_129_; lean_object* v___y_130_; lean_object* v___y_131_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_83_ = lean_unsigned_to_nat(0u);
v_grindTk_84_ = l_Lean_Syntax_getArg(v_x_24_, v___x_83_);
v___x_105_ = lean_unsigned_to_nat(2u);
v___x_146_ = l_Lean_Syntax_getArg(v_x_24_, v___x_105_);
v___x_147_ = l_Lean_Syntax_isNone(v___x_146_);
if (v___x_147_ == 0)
{
uint8_t v___x_148_; 
lean_inc(v___x_146_);
v___x_148_ = l_Lean_Syntax_matchesNull(v___x_146_, v___x_49_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_dec(v___x_146_);
lean_dec(v_grindTk_84_);
lean_dec(v_cfg_50_);
lean_dec(v_x_24_);
v___x_149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v_a_26_);
return v___x_150_;
}
else
{
lean_object* v_only_x3f_151_; lean_object* v___x_152_; 
v_only_x3f_151_ = l_Lean_Syntax_getArg(v___x_146_, v___x_83_);
lean_dec(v___x_146_);
v___x_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_152_, 0, v_only_x3f_151_);
v_only_x3f_129_ = v___x_152_;
v___y_130_ = v_a_25_;
v___y_131_ = v_a_26_;
goto v___jp_128_;
}
}
else
{
lean_object* v___x_153_; 
lean_dec(v___x_146_);
v___x_153_ = lean_box(0);
v_only_x3f_129_ = v___x_153_;
v___y_130_ = v_a_25_;
v___y_131_ = v_a_26_;
goto v___jp_128_;
}
v___jp_85_:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_mk_empty_array_with_capacity(v___x_49_);
v___x_95_ = lean_array_push(v___x_94_, v_grindTk_84_);
v___x_96_ = lean_box(0);
if (!lean_is_scalar(v___y_86_))
{
lean_object* v_val_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_104_; 
v_val_97_ = lean_ctor_get(v___y_86_, 0);
v_isSharedCheck_104_ = !lean_is_exclusive(v___y_86_);
if (v_isSharedCheck_104_ == 0)
{
v___x_99_ = v___y_86_;
v_isShared_100_ = v_isSharedCheck_104_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_val_97_);
lean_dec(v___y_86_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_104_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v___x_102_; 
if (v_isShared_100_ == 0)
{
v___x_102_ = v___x_99_;
goto v_reusejp_101_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v_val_97_);
v___x_102_ = v_reuseFailAlloc_103_;
goto v_reusejp_101_;
}
v_reusejp_101_:
{
v___y_52_ = v_arrowTk_x3f_90_;
v___y_53_ = v___x_96_;
v___y_54_ = v___x_95_;
v___y_55_ = v___y_87_;
v___y_56_ = v___y_93_;
v___y_57_ = v___y_88_;
v___y_58_ = v___y_92_;
v___y_59_ = v___y_89_;
v___y_60_ = v_seq_x3f_91_;
v___y_61_ = v___x_102_;
goto v___jp_51_;
}
}
}
else
{
v___y_52_ = v_arrowTk_x3f_90_;
v___y_53_ = v___x_96_;
v___y_54_ = v___x_95_;
v___y_55_ = v___y_87_;
v___y_56_ = v___y_93_;
v___y_57_ = v___y_88_;
v___y_58_ = v___y_92_;
v___y_59_ = v___y_89_;
v___y_60_ = v_seq_x3f_91_;
v___y_61_ = v___x_96_;
goto v___jp_51_;
}
}
v___jp_106_:
{
lean_object* v___x_113_; lean_object* v___x_114_; uint8_t v___x_115_; 
v___x_113_ = lean_unsigned_to_nat(4u);
v___x_114_ = l_Lean_Syntax_getArg(v_x_24_, v___x_113_);
lean_dec(v_x_24_);
v___x_115_ = l_Lean_Syntax_isNone(v___x_114_);
if (v___x_115_ == 0)
{
uint8_t v___x_116_; 
lean_inc(v___x_114_);
v___x_116_ = l_Lean_Syntax_matchesNull(v___x_114_, v___x_105_);
if (v___x_116_ == 0)
{
lean_object* v___x_117_; lean_object* v___x_118_; 
lean_dec(v___x_114_);
lean_dec(v_rbTk_x3f_110_);
lean_dec(v_args_x3f_109_);
lean_dec(v_lbTk_x3f_108_);
lean_dec(v___y_107_);
lean_dec(v_grindTk_84_);
lean_dec(v_cfg_50_);
v___x_117_ = l_Lean_Fmt_Error_partialFormatter;
v___x_118_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v___y_112_);
return v___x_118_;
}
else
{
lean_object* v_seq_x3f_119_; lean_object* v___x_120_; uint8_t v___x_121_; 
v_seq_x3f_119_ = l_Lean_Syntax_getArg(v___x_114_, v___x_49_);
v___x_120_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__9));
lean_inc(v_seq_x3f_119_);
v___x_121_ = l_Lean_Syntax_isOfKind(v_seq_x3f_119_, v___x_120_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; 
lean_dec(v_seq_x3f_119_);
lean_dec(v___x_114_);
lean_dec(v_rbTk_x3f_110_);
lean_dec(v_args_x3f_109_);
lean_dec(v_lbTk_x3f_108_);
lean_dec(v___y_107_);
lean_dec(v_grindTk_84_);
lean_dec(v_cfg_50_);
v___x_122_ = l_Lean_Fmt_Error_partialFormatter;
v___x_123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v___y_112_);
return v___x_123_;
}
else
{
lean_object* v_arrowTk_x3f_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v_arrowTk_x3f_124_ = l_Lean_Syntax_getArg(v___x_114_, v___x_83_);
lean_dec(v___x_114_);
v___x_125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_125_, 0, v_arrowTk_x3f_124_);
v___x_126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_126_, 0, v_seq_x3f_119_);
v___y_86_ = v_args_x3f_109_;
v___y_87_ = v_rbTk_x3f_110_;
v___y_88_ = v___y_107_;
v___y_89_ = v_lbTk_x3f_108_;
v_arrowTk_x3f_90_ = v___x_125_;
v_seq_x3f_91_ = v___x_126_;
v___y_92_ = v___y_111_;
v___y_93_ = v___y_112_;
goto v___jp_85_;
}
}
}
else
{
lean_object* v___x_127_; 
lean_dec(v___x_114_);
v___x_127_ = lean_box(0);
v___y_86_ = v_args_x3f_109_;
v___y_87_ = v_rbTk_x3f_110_;
v___y_88_ = v___y_107_;
v___y_89_ = v_lbTk_x3f_108_;
v_arrowTk_x3f_90_ = v___x_127_;
v_seq_x3f_91_ = v___x_127_;
v___y_92_ = v___y_111_;
v___y_93_ = v___y_112_;
goto v___jp_85_;
}
}
v___jp_128_:
{
lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_132_ = lean_unsigned_to_nat(3u);
v___x_133_ = l_Lean_Syntax_getArg(v_x_24_, v___x_132_);
v___x_134_ = l_Lean_Syntax_isNone(v___x_133_);
if (v___x_134_ == 0)
{
uint8_t v___x_135_; 
lean_inc(v___x_133_);
v___x_135_ = l_Lean_Syntax_matchesNull(v___x_133_, v___x_132_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; 
lean_dec(v___x_133_);
lean_dec(v_only_x3f_129_);
lean_dec(v_grindTk_84_);
lean_dec(v_cfg_50_);
lean_dec(v_x_24_);
v___x_136_ = l_Lean_Fmt_Error_partialFormatter;
v___x_137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v___y_131_);
return v___x_137_;
}
else
{
lean_object* v_lbTk_x3f_138_; lean_object* v___x_139_; lean_object* v_rbTk_x3f_140_; lean_object* v_args_x3f_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_lbTk_x3f_138_ = l_Lean_Syntax_getArg(v___x_133_, v___x_83_);
v___x_139_ = l_Lean_Syntax_getArg(v___x_133_, v___x_49_);
v_rbTk_x3f_140_ = l_Lean_Syntax_getArg(v___x_133_, v___x_105_);
lean_dec(v___x_133_);
v_args_x3f_141_ = l_Lean_Syntax_getArgs(v___x_139_);
lean_dec(v___x_139_);
v___x_142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_142_, 0, v_lbTk_x3f_138_);
v___x_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_143_, 0, v_args_x3f_141_);
v___x_144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_144_, 0, v_rbTk_x3f_140_);
v___y_107_ = v_only_x3f_129_;
v_lbTk_x3f_108_ = v___x_142_;
v_args_x3f_109_ = v___x_143_;
v_rbTk_x3f_110_ = v___x_144_;
v___y_111_ = v___y_130_;
v___y_112_ = v___y_131_;
goto v___jp_106_;
}
}
else
{
lean_object* v___x_145_; 
lean_dec(v___x_133_);
v___x_145_ = lean_box(0);
v___y_107_ = v_only_x3f_129_;
v_lbTk_x3f_108_ = v___x_145_;
v_args_x3f_109_ = v___x_145_;
v_rbTk_x3f_110_ = v___x_145_;
v___y_111_ = v___y_130_;
v___y_112_ = v___y_131_;
goto v___jp_106_;
}
}
}
v___jp_51_:
{
lean_object* v___x_62_; 
lean_inc(v___y_53_);
v___x_62_ = l_Lean_Fmt_fmtSimpLike(v___y_54_, v_cfg_50_, v___y_53_, v___y_57_, v___y_59_, v___y_61_, v___y_55_, v___y_53_, v___y_58_, v___y_56_);
if (lean_ptr_tag(v___x_62_) == 0)
{
lean_object* v_a_63_; lean_object* v_a_64_; lean_object* v___x_65_; 
v_a_63_ = lean_ctor_get(v___x_62_, 0);
lean_inc(v_a_63_);
v_a_64_ = lean_ctor_get(v___x_62_, 1);
lean_inc(v_a_64_);
lean_dec_ref_known(v___x_62_, 2);
v___x_65_ = l_Lean_Fmt_fmt_x3f(v___y_52_, v___y_58_, v_a_64_);
if (lean_ptr_tag(v___x_65_) == 0)
{
if (!lean_is_scalar(v___y_60_))
{
lean_object* v_a_69_; lean_object* v_a_70_; lean_object* v_val_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_78_; 
v_a_69_ = lean_ctor_get(v___x_65_, 0);
lean_inc(v_a_69_);
v_a_70_ = lean_ctor_get(v___x_65_, 1);
lean_inc(v_a_70_);
lean_dec_ref_known(v___x_65_, 2);
v_val_71_ = lean_ctor_get(v___y_60_, 0);
v_isSharedCheck_78_ = !lean_is_exclusive(v___y_60_);
if (v_isSharedCheck_78_ == 0)
{
v___x_73_ = v___y_60_;
v_isShared_74_ = v_isSharedCheck_78_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_val_71_);
lean_dec(v___y_60_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_78_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_76_; 
if (v_isShared_74_ == 0)
{
v___x_76_ = v___x_73_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v_val_71_);
v___x_76_ = v_reuseFailAlloc_77_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
v___y_28_ = v_a_69_;
v___y_29_ = v_a_70_;
v___y_30_ = v___y_58_;
v___y_31_ = v_a_63_;
v___y_32_ = v___x_76_;
goto v___jp_27_;
}
}
}
else
{
lean_object* v_a_66_; lean_object* v_a_67_; lean_object* v___x_68_; 
v_a_66_ = lean_ctor_get(v___x_65_, 0);
lean_inc(v_a_66_);
v_a_67_ = lean_ctor_get(v___x_65_, 1);
lean_inc(v_a_67_);
lean_dec_ref_known(v___x_65_, 2);
v___x_68_ = lean_box(0);
v___y_28_ = v_a_66_;
v___y_29_ = v_a_67_;
v___y_30_ = v___y_58_;
v___y_31_ = v_a_63_;
v___y_32_ = v___x_68_;
goto v___jp_27_;
}
}
else
{
lean_dec(v_a_63_);
lean_dec(v___y_60_);
return v___x_65_;
}
}
else
{
lean_dec(v___y_60_);
lean_dec(v___y_52_);
return v___x_62_;
}
}
}
v___jp_27_:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Fmt_fmt_x3f(v___y_32_, v___y_30_, v___y_29_);
if (lean_ptr_tag(v___x_33_) == 0)
{
lean_object* v_a_34_; lean_object* v_a_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_44_; 
v_a_34_ = lean_ctor_get(v___x_33_, 0);
v_a_35_ = lean_ctor_get(v___x_33_, 1);
v_isSharedCheck_44_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_44_ == 0)
{
v___x_37_ = v___x_33_;
v_isShared_38_ = v_isSharedCheck_44_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_a_35_);
lean_inc(v_a_34_);
lean_dec(v___x_33_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_44_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
uint8_t v___x_39_; lean_object* v___x_40_; lean_object* v___x_42_; 
v___x_39_ = 0;
v___x_40_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___y_31_, v___y_28_, v_a_34_, v___x_39_);
if (v_isShared_38_ == 0)
{
lean_ctor_set(v___x_37_, 0, v___x_40_);
v___x_42_ = v___x_37_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v___x_40_);
lean_ctor_set(v_reuseFailAlloc_43_, 1, v_a_35_);
v___x_42_ = v_reuseFailAlloc_43_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
return v___x_42_;
}
}
}
else
{
lean_dec_ref(v___y_31_);
lean_dec_ref(v___y_28_);
return v___x_33_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTactic___boxed(lean_object* v_x_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v_res_157_; 
v_res_157_ = l_Lean_Fmt_fmtGrindTactic(v_x_154_, v_a_155_, v_a_156_);
lean_dec_ref(v_a_155_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1(){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_165_ = l_Lean_Fmt_fmtAttribute;
v___x_166_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__4));
v___x_167_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___closed__2));
v___x_168_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_165_, v___x_166_, v___x_167_, v___x_168_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___boxed(lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1();
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTraceTactic(lean_object* v_x_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_182_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTraceTactic___closed__1));
lean_inc(v_x_179_);
v___x_183_ = l_Lean_Syntax_isOfKind(v_x_179_, v___x_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; lean_object* v___x_185_; 
lean_dec(v_x_179_);
v___x_184_ = l_Lean_Fmt_Error_partialFormatter;
v___x_185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_184_);
lean_ctor_set(v___x_185_, 1, v_a_181_);
return v___x_185_;
}
else
{
lean_object* v___x_186_; lean_object* v_cfg_187_; lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_186_ = lean_unsigned_to_nat(1u);
v_cfg_187_ = l_Lean_Syntax_getArg(v_x_179_, v___x_186_);
v___x_188_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_187_);
v___x_189_ = l_Lean_Syntax_isOfKind(v_cfg_187_, v___x_188_);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; lean_object* v___x_191_; 
lean_dec(v_cfg_187_);
lean_dec(v_x_179_);
v___x_190_ = l_Lean_Fmt_Error_partialFormatter;
v___x_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
lean_ctor_set(v___x_191_, 1, v_a_181_);
return v___x_191_;
}
else
{
lean_object* v___x_192_; lean_object* v_grindTk_193_; lean_object* v___y_195_; lean_object* v_lbTk_x3f_196_; lean_object* v_args_x3f_197_; lean_object* v_rbTk_x3f_198_; lean_object* v___y_199_; lean_object* v___y_200_; lean_object* v___x_214_; lean_object* v_only_x3f_216_; lean_object* v___y_217_; lean_object* v___y_218_; lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_192_ = lean_unsigned_to_nat(0u);
v_grindTk_193_ = l_Lean_Syntax_getArg(v_x_179_, v___x_192_);
v___x_214_ = lean_unsigned_to_nat(2u);
v___x_233_ = l_Lean_Syntax_getArg(v_x_179_, v___x_214_);
v___x_234_ = l_Lean_Syntax_isNone(v___x_233_);
if (v___x_234_ == 0)
{
uint8_t v___x_235_; 
lean_inc(v___x_233_);
v___x_235_ = l_Lean_Syntax_matchesNull(v___x_233_, v___x_186_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; lean_object* v___x_237_; 
lean_dec(v___x_233_);
lean_dec(v_grindTk_193_);
lean_dec(v_cfg_187_);
lean_dec(v_x_179_);
v___x_236_ = l_Lean_Fmt_Error_partialFormatter;
v___x_237_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v_a_181_);
return v___x_237_;
}
else
{
lean_object* v_only_x3f_238_; lean_object* v___x_239_; 
v_only_x3f_238_ = l_Lean_Syntax_getArg(v___x_233_, v___x_192_);
lean_dec(v___x_233_);
v___x_239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_239_, 0, v_only_x3f_238_);
v_only_x3f_216_ = v___x_239_;
v___y_217_ = v_a_180_;
v___y_218_ = v_a_181_;
goto v___jp_215_;
}
}
else
{
lean_object* v___x_240_; 
lean_dec(v___x_233_);
v___x_240_ = lean_box(0);
v_only_x3f_216_ = v___x_240_;
v___y_217_ = v_a_180_;
v___y_218_ = v_a_181_;
goto v___jp_215_;
}
v___jp_194_:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_201_ = lean_mk_empty_array_with_capacity(v___x_186_);
v___x_202_ = lean_array_push(v___x_201_, v_grindTk_193_);
v___x_203_ = lean_box(0);
if (!lean_is_scalar(v_args_x3f_197_))
{
lean_object* v_val_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_213_; 
v_val_205_ = lean_ctor_get(v_args_x3f_197_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v_args_x3f_197_);
if (v_isSharedCheck_213_ == 0)
{
v___x_207_ = v_args_x3f_197_;
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_val_205_);
lean_dec(v_args_x3f_197_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_213_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_210_; 
if (v_isShared_208_ == 0)
{
v___x_210_ = v___x_207_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_val_205_);
v___x_210_ = v_reuseFailAlloc_212_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
lean_object* v___x_211_; 
v___x_211_ = l_Lean_Fmt_fmtSimpLike(v___x_202_, v_cfg_187_, v___x_203_, v___y_195_, v_lbTk_x3f_196_, v___x_210_, v_rbTk_x3f_198_, v___x_203_, v___y_199_, v___y_200_);
return v___x_211_;
}
}
}
else
{
lean_object* v___x_204_; 
v___x_204_ = l_Lean_Fmt_fmtSimpLike(v___x_202_, v_cfg_187_, v___x_203_, v___y_195_, v_lbTk_x3f_196_, v___x_203_, v_rbTk_x3f_198_, v___x_203_, v___y_199_, v___y_200_);
return v___x_204_;
}
}
v___jp_215_:
{
lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v___x_219_ = lean_unsigned_to_nat(3u);
v___x_220_ = l_Lean_Syntax_getArg(v_x_179_, v___x_219_);
lean_dec(v_x_179_);
v___x_221_ = l_Lean_Syntax_isNone(v___x_220_);
if (v___x_221_ == 0)
{
uint8_t v___x_222_; 
lean_inc(v___x_220_);
v___x_222_ = l_Lean_Syntax_matchesNull(v___x_220_, v___x_219_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; 
lean_dec(v___x_220_);
lean_dec(v_only_x3f_216_);
lean_dec(v_grindTk_193_);
lean_dec(v_cfg_187_);
v___x_223_ = l_Lean_Fmt_Error_partialFormatter;
v___x_224_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_224_, 0, v___x_223_);
lean_ctor_set(v___x_224_, 1, v___y_218_);
return v___x_224_;
}
else
{
lean_object* v_lbTk_x3f_225_; lean_object* v___x_226_; lean_object* v_rbTk_x3f_227_; lean_object* v_args_x3f_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; 
v_lbTk_x3f_225_ = l_Lean_Syntax_getArg(v___x_220_, v___x_192_);
v___x_226_ = l_Lean_Syntax_getArg(v___x_220_, v___x_186_);
v_rbTk_x3f_227_ = l_Lean_Syntax_getArg(v___x_220_, v___x_214_);
lean_dec(v___x_220_);
v_args_x3f_228_ = l_Lean_Syntax_getArgs(v___x_226_);
lean_dec(v___x_226_);
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v_lbTk_x3f_225_);
v___x_230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_230_, 0, v_args_x3f_228_);
v___x_231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_231_, 0, v_rbTk_x3f_227_);
v___y_195_ = v_only_x3f_216_;
v_lbTk_x3f_196_ = v___x_229_;
v_args_x3f_197_ = v___x_230_;
v_rbTk_x3f_198_ = v___x_231_;
v___y_199_ = v___y_217_;
v___y_200_ = v___y_218_;
goto v___jp_194_;
}
}
else
{
lean_object* v___x_232_; 
lean_dec(v___x_220_);
v___x_232_ = lean_box(0);
v___y_195_ = v_only_x3f_216_;
v_lbTk_x3f_196_ = v___x_232_;
v_args_x3f_197_ = v___x_232_;
v_rbTk_x3f_198_ = v___x_232_;
v___y_199_ = v___y_217_;
v___y_200_ = v___y_218_;
goto v___jp_194_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindTraceTactic___boxed(lean_object* v_x_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Lean_Fmt_fmtGrindTraceTactic(v_x_241_, v_a_242_, v_a_243_);
lean_dec_ref(v_a_242_);
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1(){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_251_ = l_Lean_Fmt_fmtAttribute;
v___x_252_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTraceTactic___closed__1));
v___x_253_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___closed__1));
v___x_254_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindTraceTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_251_, v___x_252_, v___x_253_, v___x_254_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___boxed(lean_object* v_a_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1();
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymTactic(lean_object* v_x_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_268_ = ((lean_object*)(l_Lean_Fmt_fmtSymTactic___closed__1));
lean_inc(v_x_265_);
v___x_269_ = l_Lean_Syntax_isOfKind(v_x_265_, v___x_268_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; lean_object* v___x_271_; 
lean_dec(v_x_265_);
v___x_270_ = l_Lean_Fmt_Error_partialFormatter;
v___x_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_271_, 0, v___x_270_);
lean_ctor_set(v___x_271_, 1, v_a_267_);
return v___x_271_;
}
else
{
lean_object* v___x_272_; lean_object* v_cfg_273_; lean_object* v___y_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_280_; lean_object* v___y_281_; lean_object* v___y_282_; lean_object* v___y_283_; lean_object* v___y_284_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_272_ = lean_unsigned_to_nat(1u);
v_cfg_273_ = l_Lean_Syntax_getArg(v_x_265_, v___x_272_);
v___x_303_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_273_);
v___x_304_ = l_Lean_Syntax_isOfKind(v_cfg_273_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; lean_object* v___x_306_; 
lean_dec(v_cfg_273_);
lean_dec(v_x_265_);
v___x_305_ = l_Lean_Fmt_Error_partialFormatter;
v___x_306_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_306_, 0, v___x_305_);
lean_ctor_set(v___x_306_, 1, v_a_267_);
return v___x_306_;
}
else
{
lean_object* v___x_307_; lean_object* v_symTk_308_; lean_object* v___y_310_; lean_object* v_lbTk_x3f_311_; lean_object* v_args_x3f_312_; lean_object* v_rbTk_x3f_313_; lean_object* v___y_314_; lean_object* v___y_315_; lean_object* v___x_335_; lean_object* v_only_x3f_337_; lean_object* v___y_338_; lean_object* v___y_339_; lean_object* v___x_354_; uint8_t v___x_355_; 
v___x_307_ = lean_unsigned_to_nat(0u);
v_symTk_308_ = l_Lean_Syntax_getArg(v_x_265_, v___x_307_);
v___x_335_ = lean_unsigned_to_nat(2u);
v___x_354_ = l_Lean_Syntax_getArg(v_x_265_, v___x_335_);
v___x_355_ = l_Lean_Syntax_isNone(v___x_354_);
if (v___x_355_ == 0)
{
uint8_t v___x_356_; 
lean_inc(v___x_354_);
v___x_356_ = l_Lean_Syntax_matchesNull(v___x_354_, v___x_272_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_358_; 
lean_dec(v___x_354_);
lean_dec(v_symTk_308_);
lean_dec(v_cfg_273_);
lean_dec(v_x_265_);
v___x_357_ = l_Lean_Fmt_Error_partialFormatter;
v___x_358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
lean_ctor_set(v___x_358_, 1, v_a_267_);
return v___x_358_;
}
else
{
lean_object* v_only_x3f_359_; lean_object* v___x_360_; 
v_only_x3f_359_ = l_Lean_Syntax_getArg(v___x_354_, v___x_307_);
lean_dec(v___x_354_);
v___x_360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_360_, 0, v_only_x3f_359_);
v_only_x3f_337_ = v___x_360_;
v___y_338_ = v_a_266_;
v___y_339_ = v_a_267_;
goto v___jp_336_;
}
}
else
{
lean_object* v___x_361_; 
lean_dec(v___x_354_);
v___x_361_ = lean_box(0);
v_only_x3f_337_ = v___x_361_;
v___y_338_ = v_a_266_;
v___y_339_ = v_a_267_;
goto v___jp_336_;
}
v___jp_309_:
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_316_ = lean_unsigned_to_nat(5u);
v___x_317_ = l_Lean_Syntax_getArg(v_x_265_, v___x_316_);
v___x_318_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__9));
lean_inc(v___x_317_);
v___x_319_ = l_Lean_Syntax_isOfKind(v___x_317_, v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; lean_object* v___x_321_; 
lean_dec(v___x_317_);
lean_dec(v_rbTk_x3f_313_);
lean_dec(v_args_x3f_312_);
lean_dec(v_lbTk_x3f_311_);
lean_dec(v___y_310_);
lean_dec(v_symTk_308_);
lean_dec(v_cfg_273_);
lean_dec(v_x_265_);
v___x_320_ = l_Lean_Fmt_Error_partialFormatter;
v___x_321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___y_315_);
return v___x_321_;
}
else
{
lean_object* v___x_322_; lean_object* v_arrowTk_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_322_ = lean_unsigned_to_nat(4u);
v_arrowTk_323_ = l_Lean_Syntax_getArg(v_x_265_, v___x_322_);
lean_dec(v_x_265_);
v___x_324_ = lean_mk_empty_array_with_capacity(v___x_272_);
v___x_325_ = lean_array_push(v___x_324_, v_symTk_308_);
v___x_326_ = lean_box(0);
if (!lean_is_scalar(v_args_x3f_312_))
{
lean_object* v_val_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_334_; 
v_val_327_ = lean_ctor_get(v_args_x3f_312_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v_args_x3f_312_);
if (v_isSharedCheck_334_ == 0)
{
v___x_329_ = v_args_x3f_312_;
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_val_327_);
lean_dec(v_args_x3f_312_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_val_327_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
v___y_275_ = v_lbTk_x3f_311_;
v___y_276_ = v___y_310_;
v___y_277_ = v___y_315_;
v___y_278_ = v___y_314_;
v___y_279_ = v_rbTk_x3f_313_;
v___y_280_ = v___x_317_;
v___y_281_ = v_arrowTk_323_;
v___y_282_ = v___x_326_;
v___y_283_ = v___x_325_;
v___y_284_ = v___x_332_;
goto v___jp_274_;
}
}
}
else
{
v___y_275_ = v_lbTk_x3f_311_;
v___y_276_ = v___y_310_;
v___y_277_ = v___y_315_;
v___y_278_ = v___y_314_;
v___y_279_ = v_rbTk_x3f_313_;
v___y_280_ = v___x_317_;
v___y_281_ = v_arrowTk_323_;
v___y_282_ = v___x_326_;
v___y_283_ = v___x_325_;
v___y_284_ = v___x_326_;
goto v___jp_274_;
}
}
}
v___jp_336_:
{
lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_340_ = lean_unsigned_to_nat(3u);
v___x_341_ = l_Lean_Syntax_getArg(v_x_265_, v___x_340_);
v___x_342_ = l_Lean_Syntax_isNone(v___x_341_);
if (v___x_342_ == 0)
{
uint8_t v___x_343_; 
lean_inc(v___x_341_);
v___x_343_ = l_Lean_Syntax_matchesNull(v___x_341_, v___x_340_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; lean_object* v___x_345_; 
lean_dec(v___x_341_);
lean_dec(v_only_x3f_337_);
lean_dec(v_symTk_308_);
lean_dec(v_cfg_273_);
lean_dec(v_x_265_);
v___x_344_ = l_Lean_Fmt_Error_partialFormatter;
v___x_345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_345_, 0, v___x_344_);
lean_ctor_set(v___x_345_, 1, v___y_339_);
return v___x_345_;
}
else
{
lean_object* v_lbTk_x3f_346_; lean_object* v___x_347_; lean_object* v_rbTk_x3f_348_; lean_object* v_args_x3f_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v_lbTk_x3f_346_ = l_Lean_Syntax_getArg(v___x_341_, v___x_307_);
v___x_347_ = l_Lean_Syntax_getArg(v___x_341_, v___x_272_);
v_rbTk_x3f_348_ = l_Lean_Syntax_getArg(v___x_341_, v___x_335_);
lean_dec(v___x_341_);
v_args_x3f_349_ = l_Lean_Syntax_getArgs(v___x_347_);
lean_dec(v___x_347_);
v___x_350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_350_, 0, v_lbTk_x3f_346_);
v___x_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_351_, 0, v_args_x3f_349_);
v___x_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_352_, 0, v_rbTk_x3f_348_);
v___y_310_ = v_only_x3f_337_;
v_lbTk_x3f_311_ = v___x_350_;
v_args_x3f_312_ = v___x_351_;
v_rbTk_x3f_313_ = v___x_352_;
v___y_314_ = v___y_338_;
v___y_315_ = v___y_339_;
goto v___jp_309_;
}
}
else
{
lean_object* v___x_353_; 
lean_dec(v___x_341_);
v___x_353_ = lean_box(0);
v___y_310_ = v_only_x3f_337_;
v_lbTk_x3f_311_ = v___x_353_;
v_args_x3f_312_ = v___x_353_;
v_rbTk_x3f_313_ = v___x_353_;
v___y_314_ = v___y_338_;
v___y_315_ = v___y_339_;
goto v___jp_309_;
}
}
}
v___jp_274_:
{
lean_object* v___x_285_; 
lean_inc(v___y_282_);
v___x_285_ = l_Lean_Fmt_fmtSimpLike(v___y_283_, v_cfg_273_, v___y_282_, v___y_276_, v___y_275_, v___y_284_, v___y_279_, v___y_282_, v___y_278_, v___y_277_);
if (lean_ptr_tag(v___x_285_) == 0)
{
lean_object* v_a_286_; lean_object* v_a_287_; lean_object* v___x_288_; 
v_a_286_ = lean_ctor_get(v___x_285_, 0);
lean_inc(v_a_286_);
v_a_287_ = lean_ctor_get(v___x_285_, 1);
lean_inc(v_a_287_);
lean_dec_ref_known(v___x_285_, 2);
v___x_288_ = l_Lean_Fmt_fmt(v___y_281_, v___y_278_, v_a_287_);
if (lean_ptr_tag(v___x_288_) == 0)
{
lean_object* v_a_289_; lean_object* v_a_290_; lean_object* v___x_291_; 
v_a_289_ = lean_ctor_get(v___x_288_, 0);
lean_inc(v_a_289_);
v_a_290_ = lean_ctor_get(v___x_288_, 1);
lean_inc(v_a_290_);
lean_dec_ref_known(v___x_288_, 2);
v___x_291_ = l_Lean_Fmt_fmt(v___y_280_, v___y_278_, v_a_290_);
if (lean_ptr_tag(v___x_291_) == 0)
{
lean_object* v_a_292_; lean_object* v_a_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_302_; 
v_a_292_ = lean_ctor_get(v___x_291_, 0);
v_a_293_ = lean_ctor_get(v___x_291_, 1);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_291_);
if (v_isSharedCheck_302_ == 0)
{
v___x_295_ = v___x_291_;
v_isShared_296_ = v_isSharedCheck_302_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_a_293_);
lean_inc(v_a_292_);
lean_dec(v___x_291_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_302_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
uint8_t v___x_297_; lean_object* v___x_298_; lean_object* v___x_300_; 
v___x_297_ = 0;
v___x_298_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_286_, v_a_289_, v_a_292_, v___x_297_);
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 0, v___x_298_);
v___x_300_ = v___x_295_;
goto v_reusejp_299_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_298_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_a_293_);
v___x_300_ = v_reuseFailAlloc_301_;
goto v_reusejp_299_;
}
v_reusejp_299_:
{
return v___x_300_;
}
}
}
else
{
lean_dec(v_a_289_);
lean_dec(v_a_286_);
return v___x_291_;
}
}
else
{
lean_dec(v_a_286_);
lean_dec(v___y_280_);
return v___x_288_;
}
}
else
{
lean_dec(v___y_281_);
lean_dec(v___y_280_);
return v___x_285_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSymTactic___boxed(lean_object* v_x_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_res_365_; 
v_res_365_ = l_Lean_Fmt_fmtSymTactic(v_x_362_, v_a_363_, v_a_364_);
lean_dec_ref(v_a_363_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1(){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_372_ = l_Lean_Fmt_fmtAttribute;
v___x_373_ = ((lean_object*)(l_Lean_Fmt_fmtSymTactic___closed__1));
v___x_374_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___closed__1));
v___x_375_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSymTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_372_, v___x_373_, v___x_374_, v___x_375_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___boxed(lean_object* v_a_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1();
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0(size_t v_sz_380_, size_t v_i_381_, lean_object* v_bs_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
uint8_t v___x_385_; 
v___x_385_ = lean_usize_dec_lt(v_i_381_, v_sz_380_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; 
v___x_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_386_, 0, v_bs_382_);
lean_ctor_set(v___x_386_, 1, v___y_384_);
return v___x_386_;
}
else
{
lean_object* v_v_387_; lean_object* v___x_388_; 
v_v_387_ = lean_array_uget_borrowed(v_bs_382_, v_i_381_);
lean_inc(v_v_387_);
v___x_388_ = l_Lean_Fmt_fmt(v_v_387_, v___y_383_, v___y_384_);
if (lean_ptr_tag(v___x_388_) == 0)
{
lean_object* v_a_389_; lean_object* v_a_390_; lean_object* v___x_391_; lean_object* v_bs_x27_392_; size_t v___x_393_; size_t v___x_394_; lean_object* v___x_395_; 
v_a_389_ = lean_ctor_get(v___x_388_, 0);
lean_inc(v_a_389_);
v_a_390_ = lean_ctor_get(v___x_388_, 1);
lean_inc(v_a_390_);
lean_dec_ref_known(v___x_388_, 2);
v___x_391_ = lean_unsigned_to_nat(0u);
v_bs_x27_392_ = lean_array_uset(v_bs_382_, v_i_381_, v___x_391_);
v___x_393_ = ((size_t)1ULL);
v___x_394_ = lean_usize_add(v_i_381_, v___x_393_);
v___x_395_ = lean_array_uset(v_bs_x27_392_, v_i_381_, v_a_389_);
v_i_381_ = v___x_394_;
v_bs_382_ = v___x_395_;
v___y_384_ = v_a_390_;
goto _start;
}
else
{
lean_object* v_a_397_; lean_object* v_a_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_405_; 
lean_dec_ref(v_bs_382_);
v_a_397_ = lean_ctor_get(v___x_388_, 0);
v_a_398_ = lean_ctor_get(v___x_388_, 1);
v_isSharedCheck_405_ = !lean_is_exclusive(v___x_388_);
if (v_isSharedCheck_405_ == 0)
{
v___x_400_ = v___x_388_;
v_isShared_401_ = v_isSharedCheck_405_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_a_398_);
lean_inc(v_a_397_);
lean_dec(v___x_388_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_405_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_403_; 
if (v_isShared_401_ == 0)
{
v___x_403_ = v___x_400_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_a_397_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_a_398_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0___boxed(lean_object* v_sz_406_, lean_object* v_i_407_, lean_object* v_bs_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
size_t v_sz_boxed_411_; size_t v_i_boxed_412_; lean_object* v_res_413_; 
v_sz_boxed_411_ = lean_unbox_usize(v_sz_406_);
lean_dec(v_sz_406_);
v_i_boxed_412_ = lean_unbox_usize(v_i_407_);
lean_dec(v_i_407_);
v_res_413_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0(v_sz_boxed_411_, v_i_boxed_412_, v_bs_408_, v___y_409_, v___y_410_);
lean_dec_ref(v___y_409_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCutsat(lean_object* v_x_420_, lean_object* v_a_421_, lean_object* v_a_422_){
_start:
{
lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_423_ = ((lean_object*)(l_Lean_Fmt_fmtCutsat___closed__1));
lean_inc(v_x_420_);
v___x_424_ = l_Lean_Syntax_isOfKind(v_x_420_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; lean_object* v___x_426_; 
lean_dec(v_x_420_);
v___x_425_ = l_Lean_Fmt_Error_partialFormatter;
v___x_426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
lean_ctor_set(v___x_426_, 1, v_a_422_);
return v___x_426_;
}
else
{
lean_object* v___x_427_; lean_object* v_cfg_428_; lean_object* v___x_429_; uint8_t v___x_430_; 
v___x_427_ = lean_unsigned_to_nat(1u);
v_cfg_428_ = l_Lean_Syntax_getArg(v_x_420_, v___x_427_);
v___x_429_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_428_);
v___x_430_ = l_Lean_Syntax_isOfKind(v_cfg_428_, v___x_429_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v___x_432_; 
lean_dec(v_cfg_428_);
lean_dec(v_x_420_);
v___x_431_ = l_Lean_Fmt_Error_partialFormatter;
v___x_432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
lean_ctor_set(v___x_432_, 1, v_a_422_);
return v___x_432_;
}
else
{
lean_object* v___x_433_; lean_object* v_tk_434_; lean_object* v___x_435_; 
v___x_433_ = lean_unsigned_to_nat(0u);
v_tk_434_ = l_Lean_Syntax_getArg(v_x_420_, v___x_433_);
lean_dec(v_x_420_);
v___x_435_ = l_Lean_Fmt_fmt(v_tk_434_, v_a_421_, v_a_422_);
if (lean_ptr_tag(v___x_435_) == 0)
{
lean_object* v_a_436_; lean_object* v_a_437_; lean_object* v___x_438_; 
v_a_436_ = lean_ctor_get(v___x_435_, 0);
lean_inc(v_a_436_);
v_a_437_ = lean_ctor_get(v___x_435_, 1);
lean_inc(v_a_437_);
lean_dec_ref_known(v___x_435_, 2);
v___x_438_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_428_, v_a_437_);
if (lean_ptr_tag(v___x_438_) == 0)
{
lean_object* v_a_439_; lean_object* v_a_440_; size_t v_sz_441_; size_t v___x_442_; lean_object* v___x_443_; 
v_a_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_439_);
v_a_440_ = lean_ctor_get(v___x_438_, 1);
lean_inc(v_a_440_);
lean_dec_ref_known(v___x_438_, 2);
v_sz_441_ = lean_array_size(v_a_439_);
v___x_442_ = ((size_t)0ULL);
v___x_443_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0(v_sz_441_, v___x_442_, v_a_439_, v_a_421_, v_a_440_);
if (lean_ptr_tag(v___x_443_) == 0)
{
lean_object* v_a_444_; lean_object* v_a_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_458_; 
v_a_444_ = lean_ctor_get(v___x_443_, 0);
v_a_445_ = lean_ctor_get(v___x_443_, 1);
v_isSharedCheck_458_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_458_ == 0)
{
v___x_447_ = v___x_443_;
v_isShared_448_ = v_isSharedCheck_458_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_a_445_);
lean_inc(v_a_444_);
lean_dec(v___x_443_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_458_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_456_; 
v___x_449_ = lean_mk_empty_array_with_capacity(v___x_427_);
v___x_450_ = lean_array_push(v___x_449_, v_a_436_);
v___x_451_ = l_Array_append___redArg(v___x_450_, v_a_444_);
lean_dec(v_a_444_);
v___x_452_ = 0;
v___x_453_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_453_, 0, v___x_430_);
lean_ctor_set_uint8(v___x_453_, 1, v___x_452_);
lean_ctor_set_uint8(v___x_453_, 2, v___x_452_);
lean_ctor_set_uint8(v___x_453_, 3, v___x_452_);
v___x_454_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_451_, v___x_453_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 0, v___x_454_);
v___x_456_ = v___x_447_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_454_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v_a_445_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
else
{
lean_object* v_a_459_; lean_object* v_a_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_dec(v_a_436_);
v_a_459_ = lean_ctor_get(v___x_443_, 0);
v_a_460_ = lean_ctor_get(v___x_443_, 1);
v_isSharedCheck_467_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_467_ == 0)
{
v___x_462_ = v___x_443_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_a_460_);
lean_inc(v_a_459_);
lean_dec(v___x_443_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_a_459_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_a_460_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
else
{
lean_object* v_a_468_; lean_object* v_a_469_; lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_476_; 
lean_dec(v_a_436_);
v_a_468_ = lean_ctor_get(v___x_438_, 0);
v_a_469_ = lean_ctor_get(v___x_438_, 1);
v_isSharedCheck_476_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_476_ == 0)
{
v___x_471_ = v___x_438_;
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
else
{
lean_inc(v_a_469_);
lean_inc(v_a_468_);
lean_dec(v___x_438_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_476_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_474_; 
if (v_isShared_472_ == 0)
{
v___x_474_ = v___x_471_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_a_468_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_a_469_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
}
else
{
lean_dec(v_cfg_428_);
return v___x_435_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCutsat___boxed(lean_object* v_x_477_, lean_object* v_a_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Lean_Fmt_fmtCutsat(v_x_477_, v_a_478_, v_a_479_);
lean_dec_ref(v_a_478_);
return v_res_480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1(){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___x_487_ = l_Lean_Fmt_fmtAttribute;
v___x_488_ = ((lean_object*)(l_Lean_Fmt_fmtCutsat___closed__1));
v___x_489_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___closed__1));
v___x_490_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCutsat___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_487_, v___x_488_, v___x_489_, v___x_490_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___boxed(lean_object* v_a_493_){
_start:
{
lean_object* v_res_494_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1();
v_res_494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_494_, 0, _res.v0);
}
return v_res_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaTactic(lean_object* v_x_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = ((lean_object*)(l_Lean_Fmt_fmtLiaTactic___closed__1));
lean_inc(v_x_501_);
v___x_505_ = l_Lean_Syntax_isOfKind(v_x_501_, v___x_504_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; lean_object* v___x_507_; 
lean_dec(v_x_501_);
v___x_506_ = l_Lean_Fmt_Error_partialFormatter;
v___x_507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
lean_ctor_set(v___x_507_, 1, v_a_503_);
return v___x_507_;
}
else
{
lean_object* v___x_508_; lean_object* v_cfg_509_; lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_508_ = lean_unsigned_to_nat(1u);
v_cfg_509_ = l_Lean_Syntax_getArg(v_x_501_, v___x_508_);
v___x_510_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_509_);
v___x_511_ = l_Lean_Syntax_isOfKind(v_cfg_509_, v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; lean_object* v___x_513_; 
lean_dec(v_cfg_509_);
lean_dec(v_x_501_);
v___x_512_ = l_Lean_Fmt_Error_partialFormatter;
v___x_513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
lean_ctor_set(v___x_513_, 1, v_a_503_);
return v___x_513_;
}
else
{
lean_object* v___x_514_; lean_object* v_tk_515_; lean_object* v_lbTk_x3f_517_; lean_object* v_args_x3f_518_; lean_object* v_rbTk_x3f_519_; lean_object* v___y_520_; lean_object* v___y_521_; lean_object* v___x_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v___x_514_ = lean_unsigned_to_nat(0u);
v_tk_515_ = l_Lean_Syntax_getArg(v_x_501_, v___x_514_);
v___x_535_ = lean_unsigned_to_nat(2u);
v___x_536_ = l_Lean_Syntax_getArg(v_x_501_, v___x_535_);
lean_dec(v_x_501_);
v___x_537_ = l_Lean_Syntax_isNone(v___x_536_);
if (v___x_537_ == 0)
{
lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_538_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_536_);
v___x_539_ = l_Lean_Syntax_matchesNull(v___x_536_, v___x_538_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; lean_object* v___x_541_; 
lean_dec(v___x_536_);
lean_dec(v_tk_515_);
lean_dec(v_cfg_509_);
v___x_540_ = l_Lean_Fmt_Error_partialFormatter;
v___x_541_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
lean_ctor_set(v___x_541_, 1, v_a_503_);
return v___x_541_;
}
else
{
lean_object* v_lbTk_x3f_542_; lean_object* v___x_543_; lean_object* v_rbTk_x3f_544_; lean_object* v_args_x3f_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v_lbTk_x3f_542_ = l_Lean_Syntax_getArg(v___x_536_, v___x_514_);
v___x_543_ = l_Lean_Syntax_getArg(v___x_536_, v___x_508_);
v_rbTk_x3f_544_ = l_Lean_Syntax_getArg(v___x_536_, v___x_535_);
lean_dec(v___x_536_);
v_args_x3f_545_ = l_Lean_Syntax_getArgs(v___x_543_);
lean_dec(v___x_543_);
v___x_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_546_, 0, v_lbTk_x3f_542_);
v___x_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_547_, 0, v_args_x3f_545_);
v___x_548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_548_, 0, v_rbTk_x3f_544_);
v_lbTk_x3f_517_ = v___x_546_;
v_args_x3f_518_ = v___x_547_;
v_rbTk_x3f_519_ = v___x_548_;
v___y_520_ = v_a_502_;
v___y_521_ = v_a_503_;
goto v___jp_516_;
}
}
else
{
lean_object* v___x_549_; 
lean_dec(v___x_536_);
v___x_549_ = lean_box(0);
v_lbTk_x3f_517_ = v___x_549_;
v_args_x3f_518_ = v___x_549_;
v_rbTk_x3f_519_ = v___x_549_;
v___y_520_ = v_a_502_;
v___y_521_ = v_a_503_;
goto v___jp_516_;
}
v___jp_516_:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_522_ = lean_mk_empty_array_with_capacity(v___x_508_);
v___x_523_ = lean_array_push(v___x_522_, v_tk_515_);
v___x_524_ = lean_box(0);
if (!lean_is_scalar(v_args_x3f_518_))
{
lean_object* v_val_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_534_; 
v_val_526_ = lean_ctor_get(v_args_x3f_518_, 0);
v_isSharedCheck_534_ = !lean_is_exclusive(v_args_x3f_518_);
if (v_isSharedCheck_534_ == 0)
{
v___x_528_ = v_args_x3f_518_;
v_isShared_529_ = v_isSharedCheck_534_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_val_526_);
lean_dec(v_args_x3f_518_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_534_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
lean_object* v___x_531_; 
if (v_isShared_529_ == 0)
{
v___x_531_ = v___x_528_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_val_526_);
v___x_531_ = v_reuseFailAlloc_533_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
lean_object* v___x_532_; 
v___x_532_ = l_Lean_Fmt_fmtSimpLike(v___x_523_, v_cfg_509_, v___x_524_, v___x_524_, v_lbTk_x3f_517_, v___x_531_, v_rbTk_x3f_519_, v___x_524_, v___y_520_, v___y_521_);
return v___x_532_;
}
}
}
else
{
lean_object* v___x_525_; 
v___x_525_ = l_Lean_Fmt_fmtSimpLike(v___x_523_, v_cfg_509_, v___x_524_, v___x_524_, v_lbTk_x3f_517_, v___x_524_, v_rbTk_x3f_519_, v___x_524_, v___y_520_, v___y_521_);
return v___x_525_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLiaTactic___boxed(lean_object* v_x_550_, lean_object* v_a_551_, lean_object* v_a_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_Lean_Fmt_fmtLiaTactic(v_x_550_, v_a_551_, v_a_552_);
lean_dec_ref(v_a_551_);
return v_res_553_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1(){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_560_ = l_Lean_Fmt_fmtAttribute;
v___x_561_ = ((lean_object*)(l_Lean_Fmt_fmtLiaTactic___closed__1));
v___x_562_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___closed__1));
v___x_563_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLiaTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_560_, v___x_561_, v___x_562_, v___x_563_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___boxed(lean_object* v_a_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1();
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindOrder(lean_object* v_x_574_, lean_object* v_a_575_, lean_object* v_a_576_){
_start:
{
lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_577_ = ((lean_object*)(l_Lean_Fmt_fmtGrindOrder___closed__1));
lean_inc(v_x_574_);
v___x_578_ = l_Lean_Syntax_isOfKind(v_x_574_, v___x_577_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v___x_580_; 
lean_dec(v_x_574_);
v___x_579_ = l_Lean_Fmt_Error_partialFormatter;
v___x_580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
lean_ctor_set(v___x_580_, 1, v_a_576_);
return v___x_580_;
}
else
{
lean_object* v___x_581_; lean_object* v_cfg_582_; lean_object* v___x_583_; uint8_t v___x_584_; 
v___x_581_ = lean_unsigned_to_nat(1u);
v_cfg_582_ = l_Lean_Syntax_getArg(v_x_574_, v___x_581_);
v___x_583_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_582_);
v___x_584_ = l_Lean_Syntax_isOfKind(v_cfg_582_, v___x_583_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; lean_object* v___x_586_; 
lean_dec(v_cfg_582_);
lean_dec(v_x_574_);
v___x_585_ = l_Lean_Fmt_Error_partialFormatter;
v___x_586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v_a_576_);
return v___x_586_;
}
else
{
lean_object* v___x_587_; lean_object* v_tk_588_; lean_object* v___x_589_; 
v___x_587_ = lean_unsigned_to_nat(0u);
v_tk_588_ = l_Lean_Syntax_getArg(v_x_574_, v___x_587_);
lean_dec(v_x_574_);
v___x_589_ = l_Lean_Fmt_fmt(v_tk_588_, v_a_575_, v_a_576_);
if (lean_ptr_tag(v___x_589_) == 0)
{
lean_object* v_a_590_; lean_object* v_a_591_; lean_object* v___x_592_; 
v_a_590_ = lean_ctor_get(v___x_589_, 0);
lean_inc(v_a_590_);
v_a_591_ = lean_ctor_get(v___x_589_, 1);
lean_inc(v_a_591_);
lean_dec_ref_known(v___x_589_, 2);
v___x_592_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_582_, v_a_591_);
if (lean_ptr_tag(v___x_592_) == 0)
{
lean_object* v_a_593_; lean_object* v_a_594_; size_t v_sz_595_; size_t v___x_596_; lean_object* v___x_597_; 
v_a_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_a_593_);
v_a_594_ = lean_ctor_get(v___x_592_, 1);
lean_inc(v_a_594_);
lean_dec_ref_known(v___x_592_, 2);
v_sz_595_ = lean_array_size(v_a_593_);
v___x_596_ = ((size_t)0ULL);
v___x_597_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0(v_sz_595_, v___x_596_, v_a_593_, v_a_575_, v_a_594_);
if (lean_ptr_tag(v___x_597_) == 0)
{
lean_object* v_a_598_; lean_object* v_a_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_612_; 
v_a_598_ = lean_ctor_get(v___x_597_, 0);
v_a_599_ = lean_ctor_get(v___x_597_, 1);
v_isSharedCheck_612_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_612_ == 0)
{
v___x_601_ = v___x_597_;
v_isShared_602_ = v_isSharedCheck_612_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_a_599_);
lean_inc(v_a_598_);
lean_dec(v___x_597_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_612_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_610_; 
v___x_603_ = lean_mk_empty_array_with_capacity(v___x_581_);
v___x_604_ = lean_array_push(v___x_603_, v_a_590_);
v___x_605_ = l_Array_append___redArg(v___x_604_, v_a_598_);
lean_dec(v_a_598_);
v___x_606_ = 0;
v___x_607_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_607_, 0, v___x_584_);
lean_ctor_set_uint8(v___x_607_, 1, v___x_606_);
lean_ctor_set_uint8(v___x_607_, 2, v___x_606_);
lean_ctor_set_uint8(v___x_607_, 3, v___x_606_);
v___x_608_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_605_, v___x_607_);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 0, v___x_608_);
v___x_610_ = v___x_601_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_a_599_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
}
else
{
lean_object* v_a_613_; lean_object* v_a_614_; lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_621_; 
lean_dec(v_a_590_);
v_a_613_ = lean_ctor_get(v___x_597_, 0);
v_a_614_ = lean_ctor_get(v___x_597_, 1);
v_isSharedCheck_621_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_621_ == 0)
{
v___x_616_ = v___x_597_;
v_isShared_617_ = v_isSharedCheck_621_;
goto v_resetjp_615_;
}
else
{
lean_inc(v_a_614_);
lean_inc(v_a_613_);
lean_dec(v___x_597_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_621_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_619_; 
if (v_isShared_617_ == 0)
{
v___x_619_ = v___x_616_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v_a_613_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_a_614_);
v___x_619_ = v_reuseFailAlloc_620_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
return v___x_619_;
}
}
}
}
else
{
lean_object* v_a_622_; lean_object* v_a_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_630_; 
lean_dec(v_a_590_);
v_a_622_ = lean_ctor_get(v___x_592_, 0);
v_a_623_ = lean_ctor_get(v___x_592_, 1);
v_isSharedCheck_630_ = !lean_is_exclusive(v___x_592_);
if (v_isSharedCheck_630_ == 0)
{
v___x_625_ = v___x_592_;
v_isShared_626_ = v_isSharedCheck_630_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_a_623_);
lean_inc(v_a_622_);
lean_dec(v___x_592_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_630_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_628_; 
if (v_isShared_626_ == 0)
{
v___x_628_ = v___x_625_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_a_622_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_a_623_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
else
{
lean_dec(v_cfg_582_);
return v___x_589_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindOrder___boxed(lean_object* v_x_631_, lean_object* v_a_632_, lean_object* v_a_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Lean_Fmt_fmtGrindOrder(v_x_631_, v_a_632_, v_a_633_);
lean_dec_ref(v_a_632_);
return v_res_634_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1(){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_641_ = l_Lean_Fmt_fmtAttribute;
v___x_642_ = ((lean_object*)(l_Lean_Fmt_fmtGrindOrder___closed__1));
v___x_643_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___closed__1));
v___x_644_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindOrder___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_641_, v___x_642_, v___x_643_, v___x_644_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___boxed(lean_object* v_a_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1();
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLinarithTactic(lean_object* v_x_655_, lean_object* v_a_656_, lean_object* v_a_657_){
_start:
{
lean_object* v___x_658_; uint8_t v___x_659_; 
v___x_658_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLinarithTactic___closed__1));
lean_inc(v_x_655_);
v___x_659_ = l_Lean_Syntax_isOfKind(v_x_655_, v___x_658_);
if (v___x_659_ == 0)
{
lean_object* v___x_660_; lean_object* v___x_661_; 
lean_dec(v_x_655_);
v___x_660_ = l_Lean_Fmt_Error_partialFormatter;
v___x_661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_661_, 0, v___x_660_);
lean_ctor_set(v___x_661_, 1, v_a_657_);
return v___x_661_;
}
else
{
lean_object* v___x_662_; lean_object* v_cfg_663_; lean_object* v___x_664_; uint8_t v___x_665_; 
v___x_662_ = lean_unsigned_to_nat(1u);
v_cfg_663_ = l_Lean_Syntax_getArg(v_x_655_, v___x_662_);
v___x_664_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_663_);
v___x_665_ = l_Lean_Syntax_isOfKind(v_cfg_663_, v___x_664_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; lean_object* v___x_667_; 
lean_dec(v_cfg_663_);
lean_dec(v_x_655_);
v___x_666_ = l_Lean_Fmt_Error_partialFormatter;
v___x_667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_667_, 0, v___x_666_);
lean_ctor_set(v___x_667_, 1, v_a_657_);
return v___x_667_;
}
else
{
lean_object* v___x_668_; lean_object* v_tk_669_; lean_object* v___x_670_; 
v___x_668_ = lean_unsigned_to_nat(0u);
v_tk_669_ = l_Lean_Syntax_getArg(v_x_655_, v___x_668_);
lean_dec(v_x_655_);
v___x_670_ = l_Lean_Fmt_fmt(v_tk_669_, v_a_656_, v_a_657_);
if (lean_ptr_tag(v___x_670_) == 0)
{
lean_object* v_a_671_; lean_object* v_a_672_; lean_object* v___x_673_; 
v_a_671_ = lean_ctor_get(v___x_670_, 0);
lean_inc(v_a_671_);
v_a_672_ = lean_ctor_get(v___x_670_, 1);
lean_inc(v_a_672_);
lean_dec_ref_known(v___x_670_, 2);
v___x_673_ = l_Lean_Fmt_tacticOptConfigItems___redArg(v_cfg_663_, v_a_672_);
if (lean_ptr_tag(v___x_673_) == 0)
{
lean_object* v_a_674_; lean_object* v_a_675_; size_t v_sz_676_; size_t v___x_677_; lean_object* v___x_678_; 
v_a_674_ = lean_ctor_get(v___x_673_, 0);
lean_inc(v_a_674_);
v_a_675_ = lean_ctor_get(v___x_673_, 1);
lean_inc(v_a_675_);
lean_dec_ref_known(v___x_673_, 2);
v_sz_676_ = lean_array_size(v_a_674_);
v___x_677_ = ((size_t)0ULL);
v___x_678_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCutsat_spec__0(v_sz_676_, v___x_677_, v_a_674_, v_a_656_, v_a_675_);
if (lean_ptr_tag(v___x_678_) == 0)
{
lean_object* v_a_679_; lean_object* v_a_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_693_; 
v_a_679_ = lean_ctor_get(v___x_678_, 0);
v_a_680_ = lean_ctor_get(v___x_678_, 1);
v_isSharedCheck_693_ = !lean_is_exclusive(v___x_678_);
if (v_isSharedCheck_693_ == 0)
{
v___x_682_ = v___x_678_;
v_isShared_683_ = v_isSharedCheck_693_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_a_680_);
lean_inc(v_a_679_);
lean_dec(v___x_678_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_693_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_691_; 
v___x_684_ = lean_mk_empty_array_with_capacity(v___x_662_);
v___x_685_ = lean_array_push(v___x_684_, v_a_671_);
v___x_686_ = l_Array_append___redArg(v___x_685_, v_a_679_);
lean_dec(v_a_679_);
v___x_687_ = 0;
v___x_688_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_688_, 0, v___x_665_);
lean_ctor_set_uint8(v___x_688_, 1, v___x_687_);
lean_ctor_set_uint8(v___x_688_, 2, v___x_687_);
lean_ctor_set_uint8(v___x_688_, 3, v___x_687_);
v___x_689_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_686_, v___x_688_);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 0, v___x_689_);
v___x_691_ = v___x_682_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_a_680_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
else
{
lean_object* v_a_694_; lean_object* v_a_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_702_; 
lean_dec(v_a_671_);
v_a_694_ = lean_ctor_get(v___x_678_, 0);
v_a_695_ = lean_ctor_get(v___x_678_, 1);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_678_);
if (v_isSharedCheck_702_ == 0)
{
v___x_697_ = v___x_678_;
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_a_695_);
lean_inc(v_a_694_);
lean_dec(v___x_678_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_700_; 
if (v_isShared_698_ == 0)
{
v___x_700_ = v___x_697_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_a_694_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_a_695_);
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
lean_object* v_a_703_; lean_object* v_a_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_711_; 
lean_dec(v_a_671_);
v_a_703_ = lean_ctor_get(v___x_673_, 0);
v_a_704_ = lean_ctor_get(v___x_673_, 1);
v_isSharedCheck_711_ = !lean_is_exclusive(v___x_673_);
if (v_isSharedCheck_711_ == 0)
{
v___x_706_ = v___x_673_;
v_isShared_707_ = v_isSharedCheck_711_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_a_704_);
lean_inc(v_a_703_);
lean_dec(v___x_673_);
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
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_a_703_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_a_704_);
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
else
{
lean_dec(v_cfg_663_);
return v___x_670_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLinarithTactic___boxed(lean_object* v_x_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
lean_object* v_res_715_; 
v_res_715_ = l_Lean_Fmt_fmtGrindLinarithTactic(v_x_712_, v_a_713_, v_a_714_);
lean_dec_ref(v_a_713_);
return v_res_715_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1(){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_722_ = l_Lean_Fmt_fmtAttribute;
v___x_723_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLinarithTactic___closed__1));
v___x_724_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___closed__1));
v___x_725_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindLinarithTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_722_, v___x_723_, v___x_724_, v___x_725_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___boxed(lean_object* v_a_728_){
_start:
{
lean_object* v_res_729_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1();
v_res_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_729_, 0, _res.v0);
}
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrobner(lean_object* v_x_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_739_ = ((lean_object*)(l_Lean_Fmt_fmtGrobner___closed__1));
lean_inc(v_x_736_);
v___x_740_ = l_Lean_Syntax_isOfKind(v_x_736_, v___x_739_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; lean_object* v___x_742_; 
lean_dec(v_x_736_);
v___x_741_ = l_Lean_Fmt_Error_partialFormatter;
v___x_742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
lean_ctor_set(v___x_742_, 1, v_a_738_);
return v___x_742_;
}
else
{
lean_object* v___x_743_; lean_object* v_cfg_744_; lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_743_ = lean_unsigned_to_nat(1u);
v_cfg_744_ = l_Lean_Syntax_getArg(v_x_736_, v___x_743_);
v___x_745_ = ((lean_object*)(l_Lean_Fmt_fmtGrindTactic___closed__6));
lean_inc(v_cfg_744_);
v___x_746_ = l_Lean_Syntax_isOfKind(v_cfg_744_, v___x_745_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; 
lean_dec(v_cfg_744_);
lean_dec(v_x_736_);
v___x_747_ = l_Lean_Fmt_Error_partialFormatter;
v___x_748_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_748_, 0, v___x_747_);
lean_ctor_set(v___x_748_, 1, v_a_738_);
return v___x_748_;
}
else
{
lean_object* v___x_749_; lean_object* v_tk_750_; lean_object* v_lbTk_x3f_752_; lean_object* v_args_x3f_753_; lean_object* v_rbTk_x3f_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___x_770_; lean_object* v___x_771_; uint8_t v___x_772_; 
v___x_749_ = lean_unsigned_to_nat(0u);
v_tk_750_ = l_Lean_Syntax_getArg(v_x_736_, v___x_749_);
v___x_770_ = lean_unsigned_to_nat(2u);
v___x_771_ = l_Lean_Syntax_getArg(v_x_736_, v___x_770_);
lean_dec(v_x_736_);
v___x_772_ = l_Lean_Syntax_isNone(v___x_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_771_);
v___x_774_ = l_Lean_Syntax_matchesNull(v___x_771_, v___x_773_);
if (v___x_774_ == 0)
{
lean_object* v___x_775_; lean_object* v___x_776_; 
lean_dec(v___x_771_);
lean_dec(v_tk_750_);
lean_dec(v_cfg_744_);
v___x_775_ = l_Lean_Fmt_Error_partialFormatter;
v___x_776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_776_, 0, v___x_775_);
lean_ctor_set(v___x_776_, 1, v_a_738_);
return v___x_776_;
}
else
{
lean_object* v_lbTk_x3f_777_; lean_object* v___x_778_; lean_object* v_rbTk_x3f_779_; lean_object* v_args_x3f_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v_lbTk_x3f_777_ = l_Lean_Syntax_getArg(v___x_771_, v___x_749_);
v___x_778_ = l_Lean_Syntax_getArg(v___x_771_, v___x_743_);
v_rbTk_x3f_779_ = l_Lean_Syntax_getArg(v___x_771_, v___x_770_);
lean_dec(v___x_771_);
v_args_x3f_780_ = l_Lean_Syntax_getArgs(v___x_778_);
lean_dec(v___x_778_);
v___x_781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_781_, 0, v_lbTk_x3f_777_);
v___x_782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_782_, 0, v_args_x3f_780_);
v___x_783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_783_, 0, v_rbTk_x3f_779_);
v_lbTk_x3f_752_ = v___x_781_;
v_args_x3f_753_ = v___x_782_;
v_rbTk_x3f_754_ = v___x_783_;
v___y_755_ = v_a_737_;
v___y_756_ = v_a_738_;
goto v___jp_751_;
}
}
else
{
lean_object* v___x_784_; 
lean_dec(v___x_771_);
v___x_784_ = lean_box(0);
v_lbTk_x3f_752_ = v___x_784_;
v_args_x3f_753_ = v___x_784_;
v_rbTk_x3f_754_ = v___x_784_;
v___y_755_ = v_a_737_;
v___y_756_ = v_a_738_;
goto v___jp_751_;
}
v___jp_751_:
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_757_ = lean_mk_empty_array_with_capacity(v___x_743_);
v___x_758_ = lean_array_push(v___x_757_, v_tk_750_);
v___x_759_ = lean_box(0);
if (!lean_is_scalar(v_args_x3f_753_))
{
lean_object* v_val_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_769_; 
v_val_761_ = lean_ctor_get(v_args_x3f_753_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v_args_x3f_753_);
if (v_isSharedCheck_769_ == 0)
{
v___x_763_ = v_args_x3f_753_;
v_isShared_764_ = v_isSharedCheck_769_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_val_761_);
lean_dec(v_args_x3f_753_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_769_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___x_766_; 
if (v_isShared_764_ == 0)
{
v___x_766_ = v___x_763_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_val_761_);
v___x_766_ = v_reuseFailAlloc_768_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
lean_object* v___x_767_; 
v___x_767_ = l_Lean_Fmt_fmtSimpLike(v___x_758_, v_cfg_744_, v___x_759_, v___x_759_, v_lbTk_x3f_752_, v___x_766_, v_rbTk_x3f_754_, v___x_759_, v___y_755_, v___y_756_);
return v___x_767_;
}
}
}
else
{
lean_object* v___x_760_; 
v___x_760_ = l_Lean_Fmt_fmtSimpLike(v___x_758_, v_cfg_744_, v___x_759_, v___x_759_, v_lbTk_x3f_752_, v___x_759_, v_rbTk_x3f_754_, v___x_759_, v___y_755_, v___y_756_);
return v___x_760_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrobner___boxed(lean_object* v_x_785_, lean_object* v_a_786_, lean_object* v_a_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_Lean_Fmt_fmtGrobner(v_x_785_, v_a_786_, v_a_787_);
lean_dec_ref(v_a_786_);
return v_res_788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1(){
_start:
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_795_ = l_Lean_Fmt_fmtAttribute;
v___x_796_ = ((lean_object*)(l_Lean_Fmt_fmtGrobner___closed__1));
v___x_797_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___closed__1));
v___x_798_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrobner___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_795_, v___x_796_, v___x_797_, v___x_798_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___boxed(lean_object* v_a_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1();
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
return v_res_802_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Tactics(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTactic___regBuiltin_Lean_Fmt_fmtGrindTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindTraceTactic___regBuiltin_Lean_Fmt_fmtGrindTraceTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtSymTactic___regBuiltin_Lean_Fmt_fmtSymTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtCutsat___regBuiltin_Lean_Fmt_fmtCutsat__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtLiaTactic___regBuiltin_Lean_Fmt_fmtLiaTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindOrder___regBuiltin_Lean_Fmt_fmtGrindOrder__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrindLinarithTactic___regBuiltin_Lean_Fmt_fmtGrindLinarithTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Tactics_0__Lean_Fmt_fmtGrobner___regBuiltin_Lean_Fmt_fmtGrobner__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Grind_Tactics(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Grind_Tactics(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Grind_Tactics(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Grind_Tactics(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Grind_Tactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Grind_Tactics(builtin);
}
#ifdef __cplusplus
}
#endif
