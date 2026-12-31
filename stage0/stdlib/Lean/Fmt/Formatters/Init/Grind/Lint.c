// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Grind.Lint
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Grind.Lint import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindLintCheck___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtGrindLintCheck___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtGrindLintCheck___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Fmt_fmtGrindLintCheck___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGrindLintCheck___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "grindLintCheck"};
static const lean_object* l_Lean_Fmt_fmtGrindLintCheck___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintCheck___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintCheck___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintCheck___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__2_value),LEAN_SCALAR_PTR_LITERAL(62, 113, 74, 13, 3, 158, 65, 234)}};
static const lean_object* l_Lean_Fmt_fmtGrindLintCheck___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__3_value;
static const lean_array_object l_Lean_Fmt_fmtGrindLintCheck___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtGrindLintCheck___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintCheck(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintCheck___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtGrindLintCheck"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(43, 88, 49, 65, 254, 215, 4, 205)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindLintInspect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "grindLintInspect"};
static const lean_object* l_Lean_Fmt_fmtGrindLintInspect___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintInspect___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintInspect___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintInspect___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintInspect___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintInspect___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintInspect___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindLintInspect___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 56, 130, 46, 162, 240, 182, 8)}};
static const lean_object* l_Lean_Fmt_fmtGrindLintInspect___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintInspect___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintInspect(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintInspect___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtGrindLintInspect"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 219, 219, 89, 185, 191, 123, 182)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindLintMute___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "grindLintMute"};
static const lean_object* l_Lean_Fmt_fmtGrindLintMute___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintMute___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintMute___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintMute___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintMute___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintMute___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintMute___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindLintMute___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 30, 63, 16, 186, 128, 138, 7)}};
static const lean_object* l_Lean_Fmt_fmtGrindLintMute___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintMute___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintMute(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintMute___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindLintMute"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 90, 171, 12, 46, 163, 30, 170)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGrindLintSkip___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "grindLintSkip"};
static const lean_object* l_Lean_Fmt_fmtGrindLintSkip___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintSkip___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintSkip___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintSkip___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintSkip___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Fmt_fmtGrindLintSkip___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtGrindLintSkip___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtGrindLintSkip___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 168, 241, 99, 13, 160, 45, 13)}};
static const lean_object* l_Lean_Fmt_fmtGrindLintSkip___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGrindLintSkip___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintSkip(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintSkip___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtGrindLintSkip"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGrindLintCheck___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(96, 78, 112, 193, 58, 38, 44, 156)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintCheck(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintCheck___closed__3));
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
lean_object* v___x_17_; lean_object* v_grindLintTk_18_; lean_object* v___x_19_; lean_object* v_checkTk_20_; lean_object* v___x_21_; lean_object* v___y_23_; lean_object* v___y_24_; lean_object* v___y_25_; lean_object* v___y_26_; lean_object* v___y_27_; lean_object* v___y_28_; lean_object* v___y_29_; lean_object* v___y_30_; lean_object* v___y_70_; lean_object* v___y_71_; lean_object* v___y_72_; lean_object* v___y_73_; lean_object* v___y_74_; lean_object* v___y_75_; lean_object* v___y_76_; lean_object* v___y_77_; lean_object* v___x_85_; lean_object* v_inTk_x3f_87_; lean_object* v_moduleTk_x3f_88_; lean_object* v_ids_x3f_89_; lean_object* v___y_90_; lean_object* v___y_91_; lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v_grindLintTk_18_ = l_Lean_Syntax_getArg(v_x_10_, v___x_17_);
v___x_19_ = lean_unsigned_to_nat(1u);
v_checkTk_20_ = l_Lean_Syntax_getArg(v_x_10_, v___x_19_);
v___x_21_ = lean_unsigned_to_nat(2u);
v___x_85_ = l_Lean_Syntax_getArg(v_x_10_, v___x_21_);
v___x_118_ = lean_unsigned_to_nat(3u);
v___x_119_ = l_Lean_Syntax_getArg(v_x_10_, v___x_118_);
lean_dec(v_x_10_);
v___x_120_ = l_Lean_Syntax_isNone(v___x_119_);
if (v___x_120_ == 0)
{
uint8_t v___x_121_; 
lean_inc(v___x_119_);
v___x_121_ = l_Lean_Syntax_matchesNull(v___x_119_, v___x_118_);
if (v___x_121_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; 
lean_dec(v___x_119_);
lean_dec(v___x_85_);
lean_dec(v_checkTk_20_);
lean_dec(v_grindLintTk_18_);
v___x_122_ = l_Lean_Fmt_Error_partialFormatter;
v___x_123_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v_a_12_);
return v___x_123_;
}
else
{
lean_object* v_inTk_x3f_124_; lean_object* v_moduleTk_x3f_126_; lean_object* v___y_127_; lean_object* v___y_128_; lean_object* v___x_134_; uint8_t v___x_135_; 
v_inTk_x3f_124_ = l_Lean_Syntax_getArg(v___x_119_, v___x_17_);
v___x_134_ = l_Lean_Syntax_getArg(v___x_119_, v___x_19_);
v___x_135_ = l_Lean_Syntax_isNone(v___x_134_);
if (v___x_135_ == 0)
{
uint8_t v___x_136_; 
lean_inc(v___x_134_);
v___x_136_ = l_Lean_Syntax_matchesNull(v___x_134_, v___x_19_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; lean_object* v___x_138_; 
lean_dec(v___x_134_);
lean_dec(v_inTk_x3f_124_);
lean_dec(v___x_119_);
lean_dec(v___x_85_);
lean_dec(v_checkTk_20_);
lean_dec(v_grindLintTk_18_);
v___x_137_ = l_Lean_Fmt_Error_partialFormatter;
v___x_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
lean_ctor_set(v___x_138_, 1, v_a_12_);
return v___x_138_;
}
else
{
lean_object* v_moduleTk_x3f_139_; lean_object* v___x_140_; 
v_moduleTk_x3f_139_ = l_Lean_Syntax_getArg(v___x_134_, v___x_17_);
lean_dec(v___x_134_);
v___x_140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_140_, 0, v_moduleTk_x3f_139_);
v_moduleTk_x3f_126_ = v___x_140_;
v___y_127_ = v_a_11_;
v___y_128_ = v_a_12_;
goto v___jp_125_;
}
}
else
{
lean_object* v___x_141_; 
lean_dec(v___x_134_);
v___x_141_ = lean_box(0);
v_moduleTk_x3f_126_ = v___x_141_;
v___y_127_ = v_a_11_;
v___y_128_ = v_a_12_;
goto v___jp_125_;
}
v___jp_125_:
{
lean_object* v___x_129_; lean_object* v_ids_x3f_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_129_ = l_Lean_Syntax_getArg(v___x_119_, v___x_21_);
lean_dec(v___x_119_);
v_ids_x3f_130_ = l_Lean_Syntax_getArgs(v___x_129_);
lean_dec(v___x_129_);
v___x_131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_131_, 0, v_inTk_x3f_124_);
v___x_132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_132_, 0, v_moduleTk_x3f_126_);
v___x_133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_133_, 0, v_ids_x3f_130_);
v_inTk_x3f_87_ = v___x_131_;
v_moduleTk_x3f_88_ = v___x_132_;
v_ids_x3f_89_ = v___x_133_;
v___y_90_ = v___y_127_;
v___y_91_ = v___y_128_;
goto v___jp_86_;
}
}
}
else
{
lean_object* v___x_142_; 
lean_dec(v___x_119_);
v___x_142_ = lean_box(0);
v_inTk_x3f_87_ = v___x_142_;
v_moduleTk_x3f_88_ = v___x_142_;
v_ids_x3f_89_ = v___x_142_;
v___y_90_ = v_a_11_;
v___y_91_ = v_a_12_;
goto v___jp_86_;
}
v___jp_22_:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Fmt_fmtArray___redArg(v___y_30_, v___y_23_, v___y_29_);
if (lean_ptr_tag(v___x_31_) == 0)
{
lean_object* v_a_32_; lean_object* v_a_33_; lean_object* v___x_35_; uint8_t v_isShared_36_; uint8_t v_isSharedCheck_59_; 
v_a_32_ = lean_ctor_get(v___x_31_, 0);
v_a_33_ = lean_ctor_get(v___x_31_, 1);
v_isSharedCheck_59_ = !lean_is_exclusive(v___x_31_);
if (v_isSharedCheck_59_ == 0)
{
v___x_35_ = v___x_31_;
v_isShared_36_ = v_isSharedCheck_59_;
goto v_resetjp_34_;
}
else
{
lean_inc(v_a_33_);
lean_inc(v_a_32_);
lean_dec(v___x_31_);
v___x_35_ = lean_box(0);
v_isShared_36_ = v_isSharedCheck_59_;
goto v_resetjp_34_;
}
v_resetjp_34_:
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; uint8_t v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_57_; 
v___x_37_ = lean_mk_empty_array_with_capacity(v___x_21_);
lean_inc_ref_n(v___x_37_, 2);
v___x_38_ = lean_array_push(v___x_37_, v___y_27_);
v___x_39_ = lean_array_push(v___x_38_, v___y_24_);
v___x_40_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_39_);
lean_dec_ref(v___x_39_);
v___x_41_ = lean_mk_empty_array_with_capacity(v___x_19_);
lean_inc_ref(v___x_41_);
v___x_42_ = lean_array_push(v___x_41_, v___x_40_);
v___x_43_ = l_Array_append___redArg(v___x_42_, v___y_26_);
lean_dec_ref(v___y_26_);
v___x_44_ = 0;
v___x_45_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_45_, 0, v___x_14_);
lean_ctor_set_uint8(v___x_45_, 1, v___x_44_);
lean_ctor_set_uint8(v___x_45_, 2, v___x_44_);
lean_ctor_set_uint8(v___x_45_, 3, v___x_44_);
lean_inc_ref_n(v___x_45_, 2);
v___x_46_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_43_, v___x_45_);
v___x_47_ = lean_array_push(v___x_37_, v___y_28_);
v___x_48_ = lean_array_push(v___x_47_, v___y_25_);
v___x_49_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_48_);
lean_dec_ref(v___x_48_);
v___x_50_ = lean_array_push(v___x_41_, v___x_49_);
v___x_51_ = l_Array_append___redArg(v___x_50_, v_a_32_);
lean_dec(v_a_32_);
v___x_52_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_51_, v___x_45_);
v___x_53_ = lean_array_push(v___x_37_, v___x_46_);
v___x_54_ = lean_array_push(v___x_53_, v___x_52_);
v___x_55_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_54_, v___x_45_);
if (v_isShared_36_ == 0)
{
lean_ctor_set(v___x_35_, 0, v___x_55_);
v___x_57_ = v___x_35_;
goto v_reusejp_56_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v___x_55_);
lean_ctor_set(v_reuseFailAlloc_58_, 1, v_a_33_);
v___x_57_ = v_reuseFailAlloc_58_;
goto v_reusejp_56_;
}
v_reusejp_56_:
{
return v___x_57_;
}
}
}
else
{
lean_object* v_a_60_; lean_object* v_a_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_68_; 
lean_dec_ref(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec_ref(v___y_25_);
lean_dec_ref(v___y_24_);
v_a_60_ = lean_ctor_get(v___x_31_, 0);
v_a_61_ = lean_ctor_get(v___x_31_, 1);
v_isSharedCheck_68_ = !lean_is_exclusive(v___x_31_);
if (v_isSharedCheck_68_ == 0)
{
v___x_63_ = v___x_31_;
v_isShared_64_ = v_isSharedCheck_68_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_a_61_);
lean_inc(v_a_60_);
lean_dec(v___x_31_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_68_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_66_; 
if (v_isShared_64_ == 0)
{
v___x_66_ = v___x_63_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_a_60_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v_a_61_);
v___x_66_ = v_reuseFailAlloc_67_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
return v___x_66_;
}
}
}
}
v___jp_69_:
{
lean_object* v___x_78_; 
v___x_78_ = l_Lean_Fmt_fmt_x3f(v___y_77_, v___y_70_, v___y_76_);
if (lean_ptr_tag(v___x_78_) == 0)
{
if (!lean_is_scalar(v___y_72_))
{
lean_object* v_a_82_; lean_object* v_a_83_; lean_object* v_val_84_; 
v_a_82_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_a_82_);
v_a_83_ = lean_ctor_get(v___x_78_, 1);
lean_inc(v_a_83_);
lean_dec_ref_known(v___x_78_, 2);
v_val_84_ = lean_ctor_get(v___y_72_, 0);
lean_inc(v_val_84_);
lean_dec_ref_known(v___y_72_, 1);
v___y_23_ = v___y_70_;
v___y_24_ = v___y_71_;
v___y_25_ = v_a_82_;
v___y_26_ = v___y_74_;
v___y_27_ = v___y_73_;
v___y_28_ = v___y_75_;
v___y_29_ = v_a_83_;
v___y_30_ = v_val_84_;
goto v___jp_22_;
}
else
{
lean_object* v_a_79_; lean_object* v_a_80_; lean_object* v___x_81_; 
v_a_79_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_a_79_);
v_a_80_ = lean_ctor_get(v___x_78_, 1);
lean_inc(v_a_80_);
lean_dec_ref_known(v___x_78_, 2);
v___x_81_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintCheck___closed__4));
v___y_23_ = v___y_70_;
v___y_24_ = v___y_71_;
v___y_25_ = v_a_79_;
v___y_26_ = v___y_74_;
v___y_27_ = v___y_73_;
v___y_28_ = v___y_75_;
v___y_29_ = v_a_80_;
v___y_30_ = v___x_81_;
goto v___jp_22_;
}
}
else
{
lean_dec_ref(v___y_75_);
lean_dec_ref(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
return v___x_78_;
}
}
v___jp_86_:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Fmt_fmt(v_grindLintTk_18_, v___y_90_, v___y_91_);
if (lean_ptr_tag(v___x_92_) == 0)
{
lean_object* v_a_93_; lean_object* v_a_94_; lean_object* v___x_95_; 
v_a_93_ = lean_ctor_get(v___x_92_, 0);
lean_inc(v_a_93_);
v_a_94_ = lean_ctor_get(v___x_92_, 1);
lean_inc(v_a_94_);
lean_dec_ref_known(v___x_92_, 2);
v___x_95_ = l_Lean_Fmt_fmt(v_checkTk_20_, v___y_90_, v_a_94_);
if (lean_ptr_tag(v___x_95_) == 0)
{
lean_object* v_a_96_; lean_object* v_a_97_; lean_object* v_cfgItems_98_; lean_object* v___x_99_; 
v_a_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_a_96_);
v_a_97_ = lean_ctor_get(v___x_95_, 1);
lean_inc(v_a_97_);
lean_dec_ref_known(v___x_95_, 2);
v_cfgItems_98_ = l_Lean_Syntax_getArgs(v___x_85_);
lean_dec(v___x_85_);
v___x_99_ = l_Lean_Fmt_fmtArray___redArg(v_cfgItems_98_, v___y_90_, v_a_97_);
if (lean_ptr_tag(v___x_99_) == 0)
{
lean_object* v_a_100_; lean_object* v_a_101_; lean_object* v___x_102_; 
v_a_100_ = lean_ctor_get(v___x_99_, 0);
lean_inc(v_a_100_);
v_a_101_ = lean_ctor_get(v___x_99_, 1);
lean_inc(v_a_101_);
lean_dec_ref_known(v___x_99_, 2);
v___x_102_ = l_Lean_Fmt_fmt_x3f(v_inTk_x3f_87_, v___y_90_, v_a_101_);
if (lean_ptr_tag(v___x_102_) == 0)
{
if (!lean_is_scalar(v_moduleTk_x3f_88_))
{
lean_object* v_a_106_; lean_object* v_a_107_; lean_object* v_val_108_; 
v_a_106_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_a_106_);
v_a_107_ = lean_ctor_get(v___x_102_, 1);
lean_inc(v_a_107_);
lean_dec_ref_known(v___x_102_, 2);
v_val_108_ = lean_ctor_get(v_moduleTk_x3f_88_, 0);
lean_inc(v_val_108_);
lean_dec_ref_known(v_moduleTk_x3f_88_, 1);
v___y_70_ = v___y_90_;
v___y_71_ = v_a_96_;
v___y_72_ = v_ids_x3f_89_;
v___y_73_ = v_a_93_;
v___y_74_ = v_a_100_;
v___y_75_ = v_a_106_;
v___y_76_ = v_a_107_;
v___y_77_ = v_val_108_;
goto v___jp_69_;
}
else
{
lean_object* v_a_103_; lean_object* v_a_104_; lean_object* v___x_105_; 
v_a_103_ = lean_ctor_get(v___x_102_, 0);
lean_inc(v_a_103_);
v_a_104_ = lean_ctor_get(v___x_102_, 1);
lean_inc(v_a_104_);
lean_dec_ref_known(v___x_102_, 2);
v___x_105_ = lean_box(0);
v___y_70_ = v___y_90_;
v___y_71_ = v_a_96_;
v___y_72_ = v_ids_x3f_89_;
v___y_73_ = v_a_93_;
v___y_74_ = v_a_100_;
v___y_75_ = v_a_103_;
v___y_76_ = v_a_104_;
v___y_77_ = v___x_105_;
goto v___jp_69_;
}
}
else
{
lean_dec(v_a_100_);
lean_dec(v_a_96_);
lean_dec(v_a_93_);
lean_dec(v_ids_x3f_89_);
lean_dec(v_moduleTk_x3f_88_);
return v___x_102_;
}
}
else
{
lean_object* v_a_109_; lean_object* v_a_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_117_; 
lean_dec(v_a_96_);
lean_dec(v_a_93_);
lean_dec(v_ids_x3f_89_);
lean_dec(v_moduleTk_x3f_88_);
lean_dec(v_inTk_x3f_87_);
v_a_109_ = lean_ctor_get(v___x_99_, 0);
v_a_110_ = lean_ctor_get(v___x_99_, 1);
v_isSharedCheck_117_ = !lean_is_exclusive(v___x_99_);
if (v_isSharedCheck_117_ == 0)
{
v___x_112_ = v___x_99_;
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_a_110_);
lean_inc(v_a_109_);
lean_dec(v___x_99_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_115_; 
if (v_isShared_113_ == 0)
{
v___x_115_ = v___x_112_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_a_109_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v_a_110_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
}
}
else
{
lean_dec(v_a_93_);
lean_dec(v_ids_x3f_89_);
lean_dec(v_moduleTk_x3f_88_);
lean_dec(v_inTk_x3f_87_);
lean_dec(v___x_85_);
return v___x_95_;
}
}
else
{
lean_dec(v_ids_x3f_89_);
lean_dec(v_moduleTk_x3f_88_);
lean_dec(v_inTk_x3f_87_);
lean_dec(v___x_85_);
lean_dec(v_checkTk_20_);
return v___x_92_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintCheck___boxed(lean_object* v_x_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l_Lean_Fmt_fmtGrindLintCheck(v_x_143_, v_a_144_, v_a_145_);
lean_dec_ref(v_a_144_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1(){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v___x_154_ = l_Lean_Fmt_fmtAttribute;
v___x_155_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintCheck___closed__3));
v___x_156_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___closed__2));
v___x_157_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindLintCheck___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_154_, v___x_155_, v___x_156_, v___x_157_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___boxed(lean_object* v_a_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1();
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintInspect(lean_object* v_x_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_170_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintInspect___closed__1));
lean_inc(v_x_167_);
v___x_171_ = l_Lean_Syntax_isOfKind(v_x_167_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; 
lean_dec(v_x_167_);
v___x_172_ = l_Lean_Fmt_Error_partialFormatter;
v___x_173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v_a_169_);
return v___x_173_;
}
else
{
lean_object* v___x_174_; lean_object* v_grindLintTk_175_; lean_object* v___x_176_; 
v___x_174_ = lean_unsigned_to_nat(0u);
v_grindLintTk_175_ = l_Lean_Syntax_getArg(v_x_167_, v___x_174_);
v___x_176_ = l_Lean_Fmt_fmt(v_grindLintTk_175_, v_a_168_, v_a_169_);
if (lean_ptr_tag(v___x_176_) == 0)
{
lean_object* v_a_177_; lean_object* v_a_178_; lean_object* v___x_179_; lean_object* v_inspectTk_180_; lean_object* v___x_181_; 
v_a_177_ = lean_ctor_get(v___x_176_, 0);
lean_inc(v_a_177_);
v_a_178_ = lean_ctor_get(v___x_176_, 1);
lean_inc(v_a_178_);
lean_dec_ref_known(v___x_176_, 2);
v___x_179_ = lean_unsigned_to_nat(1u);
v_inspectTk_180_ = l_Lean_Syntax_getArg(v_x_167_, v___x_179_);
v___x_181_ = l_Lean_Fmt_fmt(v_inspectTk_180_, v_a_168_, v_a_178_);
if (lean_ptr_tag(v___x_181_) == 0)
{
lean_object* v_a_182_; lean_object* v_a_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v_cfgItems_186_; lean_object* v___x_187_; 
v_a_182_ = lean_ctor_get(v___x_181_, 0);
lean_inc(v_a_182_);
v_a_183_ = lean_ctor_get(v___x_181_, 1);
lean_inc(v_a_183_);
lean_dec_ref_known(v___x_181_, 2);
v___x_184_ = lean_unsigned_to_nat(2u);
v___x_185_ = l_Lean_Syntax_getArg(v_x_167_, v___x_184_);
v_cfgItems_186_ = l_Lean_Syntax_getArgs(v___x_185_);
lean_dec(v___x_185_);
v___x_187_ = l_Lean_Fmt_fmtArray___redArg(v_cfgItems_186_, v_a_168_, v_a_183_);
if (lean_ptr_tag(v___x_187_) == 0)
{
lean_object* v_a_188_; lean_object* v_a_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v_ids_192_; lean_object* v___x_193_; 
v_a_188_ = lean_ctor_get(v___x_187_, 0);
lean_inc(v_a_188_);
v_a_189_ = lean_ctor_get(v___x_187_, 1);
lean_inc(v_a_189_);
lean_dec_ref_known(v___x_187_, 2);
v___x_190_ = lean_unsigned_to_nat(3u);
v___x_191_ = l_Lean_Syntax_getArg(v_x_167_, v___x_190_);
lean_dec(v_x_167_);
v_ids_192_ = l_Lean_Syntax_getArgs(v___x_191_);
lean_dec(v___x_191_);
v___x_193_ = l_Lean_Fmt_fmtArray___redArg(v_ids_192_, v_a_168_, v_a_189_);
if (lean_ptr_tag(v___x_193_) == 0)
{
lean_object* v_a_194_; lean_object* v_a_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_215_; 
v_a_194_ = lean_ctor_get(v___x_193_, 0);
v_a_195_ = lean_ctor_get(v___x_193_, 1);
v_isSharedCheck_215_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_215_ == 0)
{
v___x_197_ = v___x_193_;
v_isShared_198_ = v_isSharedCheck_215_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_a_195_);
lean_inc(v_a_194_);
lean_dec(v___x_193_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_215_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_199_ = lean_mk_empty_array_with_capacity(v___x_184_);
v___x_200_ = lean_array_push(v___x_199_, v_a_177_);
v___x_201_ = lean_array_push(v___x_200_, v_a_182_);
v___x_202_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_201_);
lean_dec_ref(v___x_201_);
v___x_203_ = lean_mk_empty_array_with_capacity(v___x_179_);
lean_inc_ref(v___x_203_);
v___x_204_ = lean_array_push(v___x_203_, v___x_202_);
v___x_205_ = l_Array_append___redArg(v___x_204_, v_a_188_);
lean_dec(v_a_188_);
v___x_206_ = 0;
v___x_207_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_207_, 0, v___x_171_);
lean_ctor_set_uint8(v___x_207_, 1, v___x_206_);
lean_ctor_set_uint8(v___x_207_, 2, v___x_206_);
lean_ctor_set_uint8(v___x_207_, 3, v___x_206_);
lean_inc_ref(v___x_207_);
v___x_208_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_205_, v___x_207_);
v___x_209_ = lean_array_push(v___x_203_, v___x_208_);
v___x_210_ = l_Array_append___redArg(v___x_209_, v_a_194_);
lean_dec(v_a_194_);
v___x_211_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_210_, v___x_207_);
if (v_isShared_198_ == 0)
{
lean_ctor_set(v___x_197_, 0, v___x_211_);
v___x_213_ = v___x_197_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v_a_195_);
v___x_213_ = v_reuseFailAlloc_214_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
return v___x_213_;
}
}
}
else
{
lean_object* v_a_216_; lean_object* v_a_217_; lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_224_; 
lean_dec(v_a_188_);
lean_dec(v_a_182_);
lean_dec(v_a_177_);
v_a_216_ = lean_ctor_get(v___x_193_, 0);
v_a_217_ = lean_ctor_get(v___x_193_, 1);
v_isSharedCheck_224_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_224_ == 0)
{
v___x_219_ = v___x_193_;
v_isShared_220_ = v_isSharedCheck_224_;
goto v_resetjp_218_;
}
else
{
lean_inc(v_a_217_);
lean_inc(v_a_216_);
lean_dec(v___x_193_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_224_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v___x_222_; 
if (v_isShared_220_ == 0)
{
v___x_222_ = v___x_219_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v_a_216_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_a_217_);
v___x_222_ = v_reuseFailAlloc_223_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
return v___x_222_;
}
}
}
}
else
{
lean_object* v_a_225_; lean_object* v_a_226_; lean_object* v___x_228_; uint8_t v_isShared_229_; uint8_t v_isSharedCheck_233_; 
lean_dec(v_a_182_);
lean_dec(v_a_177_);
lean_dec(v_x_167_);
v_a_225_ = lean_ctor_get(v___x_187_, 0);
v_a_226_ = lean_ctor_get(v___x_187_, 1);
v_isSharedCheck_233_ = !lean_is_exclusive(v___x_187_);
if (v_isSharedCheck_233_ == 0)
{
v___x_228_ = v___x_187_;
v_isShared_229_ = v_isSharedCheck_233_;
goto v_resetjp_227_;
}
else
{
lean_inc(v_a_226_);
lean_inc(v_a_225_);
lean_dec(v___x_187_);
v___x_228_ = lean_box(0);
v_isShared_229_ = v_isSharedCheck_233_;
goto v_resetjp_227_;
}
v_resetjp_227_:
{
lean_object* v___x_231_; 
if (v_isShared_229_ == 0)
{
v___x_231_ = v___x_228_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_a_225_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_a_226_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
}
else
{
lean_dec(v_a_177_);
lean_dec(v_x_167_);
return v___x_181_;
}
}
else
{
lean_dec(v_x_167_);
return v___x_176_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintInspect___boxed(lean_object* v_x_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_Fmt_fmtGrindLintInspect(v_x_234_, v_a_235_, v_a_236_);
lean_dec_ref(v_a_235_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1(){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_244_ = l_Lean_Fmt_fmtAttribute;
v___x_245_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintInspect___closed__1));
v___x_246_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___closed__1));
v___x_247_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindLintInspect___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_244_, v___x_245_, v___x_246_, v___x_247_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___boxed(lean_object* v_a_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1();
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintMute(lean_object* v_x_257_, lean_object* v_a_258_, lean_object* v_a_259_){
_start:
{
lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_260_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintMute___closed__1));
lean_inc(v_x_257_);
v___x_261_ = l_Lean_Syntax_isOfKind(v_x_257_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v___x_263_; 
lean_dec(v_x_257_);
v___x_262_ = l_Lean_Fmt_Error_partialFormatter;
v___x_263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_263_, 0, v___x_262_);
lean_ctor_set(v___x_263_, 1, v_a_259_);
return v___x_263_;
}
else
{
lean_object* v___x_264_; lean_object* v_grindLintTk_265_; lean_object* v___x_266_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v_grindLintTk_265_ = l_Lean_Syntax_getArg(v_x_257_, v___x_264_);
v___x_266_ = l_Lean_Fmt_fmt(v_grindLintTk_265_, v_a_258_, v_a_259_);
if (lean_ptr_tag(v___x_266_) == 0)
{
lean_object* v_a_267_; lean_object* v_a_268_; lean_object* v___x_269_; lean_object* v_muteTk_270_; lean_object* v___x_271_; 
v_a_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_a_267_);
v_a_268_ = lean_ctor_get(v___x_266_, 1);
lean_inc(v_a_268_);
lean_dec_ref_known(v___x_266_, 2);
v___x_269_ = lean_unsigned_to_nat(1u);
v_muteTk_270_ = l_Lean_Syntax_getArg(v_x_257_, v___x_269_);
v___x_271_ = l_Lean_Fmt_fmt(v_muteTk_270_, v_a_258_, v_a_268_);
if (lean_ptr_tag(v___x_271_) == 0)
{
lean_object* v_a_272_; lean_object* v_a_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v_ids_276_; lean_object* v___x_277_; 
v_a_272_ = lean_ctor_get(v___x_271_, 0);
lean_inc(v_a_272_);
v_a_273_ = lean_ctor_get(v___x_271_, 1);
lean_inc(v_a_273_);
lean_dec_ref_known(v___x_271_, 2);
v___x_274_ = lean_unsigned_to_nat(2u);
v___x_275_ = l_Lean_Syntax_getArg(v_x_257_, v___x_274_);
lean_dec(v_x_257_);
v_ids_276_ = l_Lean_Syntax_getArgs(v___x_275_);
lean_dec(v___x_275_);
v___x_277_ = l_Lean_Fmt_fmtArray___redArg(v_ids_276_, v_a_258_, v_a_273_);
if (lean_ptr_tag(v___x_277_) == 0)
{
lean_object* v_a_278_; lean_object* v_a_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_296_; 
v_a_278_ = lean_ctor_get(v___x_277_, 0);
v_a_279_ = lean_ctor_get(v___x_277_, 1);
v_isSharedCheck_296_ = !lean_is_exclusive(v___x_277_);
if (v_isSharedCheck_296_ == 0)
{
v___x_281_ = v___x_277_;
v_isShared_282_ = v_isSharedCheck_296_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_a_279_);
lean_inc(v_a_278_);
lean_dec(v___x_277_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_296_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_294_; 
v___x_283_ = lean_mk_empty_array_with_capacity(v___x_274_);
v___x_284_ = lean_array_push(v___x_283_, v_a_267_);
v___x_285_ = lean_array_push(v___x_284_, v_a_272_);
v___x_286_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_285_);
lean_dec_ref(v___x_285_);
v___x_287_ = lean_mk_empty_array_with_capacity(v___x_269_);
v___x_288_ = lean_array_push(v___x_287_, v___x_286_);
v___x_289_ = l_Array_append___redArg(v___x_288_, v_a_278_);
lean_dec(v_a_278_);
v___x_290_ = 0;
v___x_291_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_291_, 0, v___x_261_);
lean_ctor_set_uint8(v___x_291_, 1, v___x_290_);
lean_ctor_set_uint8(v___x_291_, 2, v___x_290_);
lean_ctor_set_uint8(v___x_291_, 3, v___x_290_);
v___x_292_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_289_, v___x_291_);
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 0, v___x_292_);
v___x_294_ = v___x_281_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_295_; 
v_reuseFailAlloc_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_295_, 0, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_295_, 1, v_a_279_);
v___x_294_ = v_reuseFailAlloc_295_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
return v___x_294_;
}
}
}
else
{
lean_object* v_a_297_; lean_object* v_a_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_305_; 
lean_dec(v_a_272_);
lean_dec(v_a_267_);
v_a_297_ = lean_ctor_get(v___x_277_, 0);
v_a_298_ = lean_ctor_get(v___x_277_, 1);
v_isSharedCheck_305_ = !lean_is_exclusive(v___x_277_);
if (v_isSharedCheck_305_ == 0)
{
v___x_300_ = v___x_277_;
v_isShared_301_ = v_isSharedCheck_305_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_a_298_);
lean_inc(v_a_297_);
lean_dec(v___x_277_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_305_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_303_; 
if (v_isShared_301_ == 0)
{
v___x_303_ = v___x_300_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_a_297_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_a_298_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
return v___x_303_;
}
}
}
}
else
{
lean_dec(v_a_267_);
lean_dec(v_x_257_);
return v___x_271_;
}
}
else
{
lean_dec(v_x_257_);
return v___x_266_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintMute___boxed(lean_object* v_x_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Lean_Fmt_fmtGrindLintMute(v_x_306_, v_a_307_, v_a_308_);
lean_dec_ref(v_a_307_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1(){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_316_ = l_Lean_Fmt_fmtAttribute;
v___x_317_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintMute___closed__1));
v___x_318_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___closed__1));
v___x_319_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindLintMute___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_316_, v___x_317_, v___x_318_, v___x_319_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___boxed(lean_object* v_a_322_){
_start:
{
lean_object* v_res_323_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1();
v_res_323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_323_, 0, _res.v0);
}
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintSkip(lean_object* v_x_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_332_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintSkip___closed__1));
lean_inc(v_x_329_);
v___x_333_ = l_Lean_Syntax_isOfKind(v_x_329_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; lean_object* v___x_335_; 
lean_dec(v_x_329_);
v___x_334_ = l_Lean_Fmt_Error_partialFormatter;
v___x_335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
lean_ctor_set(v___x_335_, 1, v_a_331_);
return v___x_335_;
}
else
{
lean_object* v___x_336_; lean_object* v_grindLintTk_337_; lean_object* v___x_338_; lean_object* v_skipTk_339_; lean_object* v_suffixTk_x3f_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v___x_336_ = lean_unsigned_to_nat(0u);
v_grindLintTk_337_ = l_Lean_Syntax_getArg(v_x_329_, v___x_336_);
v___x_338_ = lean_unsigned_to_nat(1u);
v_skipTk_339_ = l_Lean_Syntax_getArg(v_x_329_, v___x_338_);
v___x_386_ = lean_unsigned_to_nat(2u);
v___x_387_ = l_Lean_Syntax_getArg(v_x_329_, v___x_386_);
v___x_388_ = l_Lean_Syntax_isNone(v___x_387_);
if (v___x_388_ == 0)
{
uint8_t v___x_389_; 
lean_inc(v___x_387_);
v___x_389_ = l_Lean_Syntax_matchesNull(v___x_387_, v___x_338_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; lean_object* v___x_391_; 
lean_dec(v___x_387_);
lean_dec(v_skipTk_339_);
lean_dec(v_grindLintTk_337_);
lean_dec(v_x_329_);
v___x_390_ = l_Lean_Fmt_Error_partialFormatter;
v___x_391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_391_, 0, v___x_390_);
lean_ctor_set(v___x_391_, 1, v_a_331_);
return v___x_391_;
}
else
{
lean_object* v_suffixTk_x3f_392_; lean_object* v___x_393_; 
v_suffixTk_x3f_392_ = l_Lean_Syntax_getArg(v___x_387_, v___x_336_);
lean_dec(v___x_387_);
v___x_393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_393_, 0, v_suffixTk_x3f_392_);
v_suffixTk_x3f_341_ = v___x_393_;
v___y_342_ = v_a_330_;
v___y_343_ = v_a_331_;
goto v___jp_340_;
}
}
else
{
lean_object* v___x_394_; 
lean_dec(v___x_387_);
v___x_394_ = lean_box(0);
v_suffixTk_x3f_341_ = v___x_394_;
v___y_342_ = v_a_330_;
v___y_343_ = v_a_331_;
goto v___jp_340_;
}
v___jp_340_:
{
lean_object* v___x_344_; 
v___x_344_ = l_Lean_Fmt_fmt(v_grindLintTk_337_, v___y_342_, v___y_343_);
if (lean_ptr_tag(v___x_344_) == 0)
{
lean_object* v_a_345_; lean_object* v_a_346_; lean_object* v___x_347_; 
v_a_345_ = lean_ctor_get(v___x_344_, 0);
lean_inc(v_a_345_);
v_a_346_ = lean_ctor_get(v___x_344_, 1);
lean_inc(v_a_346_);
lean_dec_ref_known(v___x_344_, 2);
v___x_347_ = l_Lean_Fmt_fmt(v_skipTk_339_, v___y_342_, v_a_346_);
if (lean_ptr_tag(v___x_347_) == 0)
{
lean_object* v_a_348_; lean_object* v_a_349_; lean_object* v___x_350_; 
v_a_348_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_a_348_);
v_a_349_ = lean_ctor_get(v___x_347_, 1);
lean_inc(v_a_349_);
lean_dec_ref_known(v___x_347_, 2);
v___x_350_ = l_Lean_Fmt_fmt_x3f(v_suffixTk_x3f_341_, v___y_342_, v_a_349_);
if (lean_ptr_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v_a_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v_ids_355_; lean_object* v___x_356_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
lean_inc(v_a_351_);
v_a_352_ = lean_ctor_get(v___x_350_, 1);
lean_inc(v_a_352_);
lean_dec_ref_known(v___x_350_, 2);
v___x_353_ = lean_unsigned_to_nat(3u);
v___x_354_ = l_Lean_Syntax_getArg(v_x_329_, v___x_353_);
lean_dec(v_x_329_);
v_ids_355_ = l_Lean_Syntax_getArgs(v___x_354_);
lean_dec(v___x_354_);
v___x_356_ = l_Lean_Fmt_fmtArray___redArg(v_ids_355_, v___y_342_, v_a_352_);
if (lean_ptr_tag(v___x_356_) == 0)
{
lean_object* v_a_357_; lean_object* v_a_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_376_; 
v_a_357_ = lean_ctor_get(v___x_356_, 0);
v_a_358_ = lean_ctor_get(v___x_356_, 1);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_376_ == 0)
{
v___x_360_ = v___x_356_;
v_isShared_361_ = v_isSharedCheck_376_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_a_358_);
lean_inc(v_a_357_);
lean_dec(v___x_356_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_376_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; uint8_t v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_362_ = lean_mk_empty_array_with_capacity(v___x_353_);
v___x_363_ = lean_array_push(v___x_362_, v_a_345_);
v___x_364_ = lean_array_push(v___x_363_, v_a_348_);
v___x_365_ = lean_array_push(v___x_364_, v_a_351_);
v___x_366_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_365_);
lean_dec_ref(v___x_365_);
v___x_367_ = lean_mk_empty_array_with_capacity(v___x_338_);
v___x_368_ = lean_array_push(v___x_367_, v___x_366_);
v___x_369_ = l_Array_append___redArg(v___x_368_, v_a_357_);
lean_dec(v_a_357_);
v___x_370_ = 0;
v___x_371_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_371_, 0, v___x_333_);
lean_ctor_set_uint8(v___x_371_, 1, v___x_370_);
lean_ctor_set_uint8(v___x_371_, 2, v___x_370_);
lean_ctor_set_uint8(v___x_371_, 3, v___x_370_);
v___x_372_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_369_, v___x_371_);
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 0, v___x_372_);
v___x_374_ = v___x_360_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_372_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_a_358_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
else
{
lean_object* v_a_377_; lean_object* v_a_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_385_; 
lean_dec(v_a_351_);
lean_dec(v_a_348_);
lean_dec(v_a_345_);
v_a_377_ = lean_ctor_get(v___x_356_, 0);
v_a_378_ = lean_ctor_get(v___x_356_, 1);
v_isSharedCheck_385_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_385_ == 0)
{
v___x_380_ = v___x_356_;
v_isShared_381_ = v_isSharedCheck_385_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_a_378_);
lean_inc(v_a_377_);
lean_dec(v___x_356_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_385_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
lean_object* v___x_383_; 
if (v_isShared_381_ == 0)
{
v___x_383_ = v___x_380_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v_a_377_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_a_378_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
}
}
else
{
lean_dec(v_a_348_);
lean_dec(v_a_345_);
lean_dec(v_x_329_);
return v___x_350_;
}
}
else
{
lean_dec(v_a_345_);
lean_dec(v_suffixTk_x3f_341_);
lean_dec(v_x_329_);
return v___x_347_;
}
}
else
{
lean_dec(v_suffixTk_x3f_341_);
lean_dec(v_skipTk_339_);
lean_dec(v_x_329_);
return v___x_344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGrindLintSkip___boxed(lean_object* v_x_395_, lean_object* v_a_396_, lean_object* v_a_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l_Lean_Fmt_fmtGrindLintSkip(v_x_395_, v_a_396_, v_a_397_);
lean_dec_ref(v_a_396_);
return v_res_398_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1(){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_405_ = l_Lean_Fmt_fmtAttribute;
v___x_406_ = ((lean_object*)(l_Lean_Fmt_fmtGrindLintSkip___closed__1));
v___x_407_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___closed__1));
v___x_408_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGrindLintSkip___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_405_, v___x_406_, v___x_407_, v___x_408_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___boxed(lean_object* v_a_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1();
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
return v_res_412_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Lint(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintCheck___regBuiltin_Lean_Fmt_fmtGrindLintCheck__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintInspect___regBuiltin_Lean_Fmt_fmtGrindLintInspect__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintMute___regBuiltin_Lean_Fmt_fmtGrindLintMute__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Grind_Lint_0__Lean_Fmt_fmtGrindLintSkip___regBuiltin_Lean_Fmt_fmtGrindLintSkip__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Grind_Lint(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Grind_Lint(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Grind_Lint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Grind_Lint(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Grind_Lint(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Lint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Grind_Lint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Grind_Lint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Grind_Lint(builtin);
}
#ifdef __cplusplus
}
#endif
