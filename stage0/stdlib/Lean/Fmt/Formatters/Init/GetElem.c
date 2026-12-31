// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.GetElem
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.GetElem import Init.Data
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGetElem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term__[_]"};
static const lean_object* l_Lean_Fmt_fmtGetElem___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGetElem___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGetElem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGetElem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 68, 146, 84, 128, 183, 70, 246)}};
static const lean_object* l_Lean_Fmt_fmtGetElem___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGetElem___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElem(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElem___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtGetElem"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 8, 143, 217, 49, 17, 212, 165)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGetElemQuestion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "term__[_]_\?"};
static const lean_object* l_Lean_Fmt_fmtGetElemQuestion___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGetElemQuestion___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGetElemQuestion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGetElemQuestion___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 178, 109, 68, 161, 229, 23, 17)}};
static const lean_object* l_Lean_Fmt_fmtGetElemQuestion___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGetElemQuestion___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtGetElemQuestion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Fmt_fmtGetElemQuestion___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtGetElemQuestion___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtGetElemQuestion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGetElemQuestion___closed__2_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Fmt_fmtGetElemQuestion___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtGetElemQuestion___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemQuestion(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemQuestion___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtGetElemQuestion"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 40, 100, 211, 245, 107, 245, 58)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGetElemExclamation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "term__[_]_!"};
static const lean_object* l_Lean_Fmt_fmtGetElemExclamation___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGetElemExclamation___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGetElemExclamation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGetElemExclamation___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 145, 92, 47, 59, 8, 18, 13)}};
static const lean_object* l_Lean_Fmt_fmtGetElemExclamation___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGetElemExclamation___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemExclamation(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemExclamation___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtGetElemExclamation"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 161, 131, 253, 189, 203, 160, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtGetElemProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "term__[_]'_"};
static const lean_object* l_Lean_Fmt_fmtGetElemProof___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtGetElemProof___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtGetElemProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtGetElemProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 98, 175, 4, 199, 28, 246, 201)}};
static const lean_object* l_Lean_Fmt_fmtGetElemProof___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtGetElemProof___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemProof(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemProof___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtGetElemProof"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 141, 105, 237, 75, 49, 81, 213)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElem(lean_object* v_x_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_7_; uint8_t v___x_8_; 
v___x_7_ = ((lean_object*)(l_Lean_Fmt_fmtGetElem___closed__1));
lean_inc(v_x_4_);
v___x_8_ = l_Lean_Syntax_isOfKind(v_x_4_, v___x_7_);
if (v___x_8_ == 0)
{
lean_object* v___x_9_; lean_object* v___x_10_; 
lean_dec(v_x_4_);
v___x_9_ = l_Lean_Fmt_Error_partialFormatter;
v___x_10_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v_a_6_);
return v___x_10_;
}
else
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_11_ = lean_unsigned_to_nat(0u);
v___x_12_ = l_Lean_Syntax_getArg(v_x_4_, v___x_11_);
v___x_13_ = l_Lean_Fmt_fmt(v___x_12_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v_a_15_; lean_object* v___x_16_; lean_object* v_lbTk_17_; lean_object* v___x_18_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
v_a_15_ = lean_ctor_get(v___x_13_, 1);
lean_inc(v_a_15_);
lean_dec_ref_known(v___x_13_, 2);
v___x_16_ = lean_unsigned_to_nat(1u);
v_lbTk_17_ = l_Lean_Syntax_getArg(v_x_4_, v___x_16_);
v___x_18_ = l_Lean_Fmt_fmt(v_lbTk_17_, v_a_5_, v_a_15_);
if (lean_ptr_tag(v___x_18_) == 0)
{
lean_object* v_a_19_; lean_object* v_a_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; 
v_a_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_19_);
v_a_20_ = lean_ctor_get(v___x_18_, 1);
lean_inc(v_a_20_);
lean_dec_ref_known(v___x_18_, 2);
v___x_21_ = lean_unsigned_to_nat(2u);
v___x_22_ = l_Lean_Syntax_getArg(v_x_4_, v___x_21_);
v___x_23_ = l_Lean_Fmt_fmt(v___x_22_, v_a_5_, v_a_20_);
if (lean_ptr_tag(v___x_23_) == 0)
{
lean_object* v_a_24_; lean_object* v_a_25_; lean_object* v___x_26_; lean_object* v_rbTk_27_; lean_object* v___x_28_; 
v_a_24_ = lean_ctor_get(v___x_23_, 0);
lean_inc(v_a_24_);
v_a_25_ = lean_ctor_get(v___x_23_, 1);
lean_inc(v_a_25_);
lean_dec_ref_known(v___x_23_, 2);
v___x_26_ = lean_unsigned_to_nat(3u);
v_rbTk_27_ = l_Lean_Syntax_getArg(v_x_4_, v___x_26_);
lean_dec(v_x_4_);
v___x_28_ = l_Lean_Fmt_fmt(v_rbTk_27_, v_a_5_, v_a_25_);
if (lean_ptr_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v_a_30_; lean_object* v___x_32_; uint8_t v_isShared_33_; uint8_t v_isSharedCheck_45_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
v_a_30_ = lean_ctor_get(v___x_28_, 1);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_28_);
if (v_isSharedCheck_45_ == 0)
{
v___x_32_ = v___x_28_;
v_isShared_33_ = v_isSharedCheck_45_;
goto v_resetjp_31_;
}
else
{
lean_inc(v_a_30_);
lean_inc(v_a_29_);
lean_dec(v___x_28_);
v___x_32_ = lean_box(0);
v_isShared_33_ = v_isSharedCheck_45_;
goto v_resetjp_31_;
}
v_resetjp_31_:
{
uint8_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_43_; 
v___x_34_ = 0;
v___x_35_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_35_, 0, v___x_34_);
lean_ctor_set_uint8(v___x_35_, 1, v___x_8_);
v___x_36_ = l_Lean_Fmt_Layouts_bracketed(v_a_19_, v_a_24_, v_a_29_, v___x_35_);
v___x_37_ = lean_mk_empty_array_with_capacity(v___x_21_);
v___x_38_ = lean_array_push(v___x_37_, v_a_14_);
v___x_39_ = lean_array_push(v___x_38_, v___x_36_);
v___x_40_ = l_Lean_Fmt_Layouts_atomic(v___x_39_);
lean_dec_ref(v___x_39_);
v___x_41_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_40_, v___x_34_);
if (v_isShared_33_ == 0)
{
lean_ctor_set(v___x_32_, 0, v___x_41_);
v___x_43_ = v___x_32_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v___x_41_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v_a_30_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
return v___x_43_;
}
}
}
else
{
lean_dec(v_a_24_);
lean_dec(v_a_19_);
lean_dec(v_a_14_);
return v___x_28_;
}
}
else
{
lean_dec(v_a_19_);
lean_dec(v_a_14_);
lean_dec(v_x_4_);
return v___x_23_;
}
}
else
{
lean_dec(v_a_14_);
lean_dec(v_x_4_);
return v___x_18_;
}
}
else
{
lean_dec(v_x_4_);
return v___x_13_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElem___boxed(lean_object* v_x_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_Fmt_fmtGetElem(v_x_46_, v_a_47_, v_a_48_);
lean_dec_ref(v_a_47_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1(){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_58_ = l_Lean_Fmt_fmtAttribute;
v___x_59_ = ((lean_object*)(l_Lean_Fmt_fmtGetElem___closed__1));
v___x_60_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___closed__3));
v___x_61_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGetElem___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_58_, v___x_59_, v___x_60_, v___x_61_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___boxed(lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1();
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemQuestion(lean_object* v_stx_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_75_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemQuestion___closed__1));
lean_inc(v_stx_72_);
v___x_76_ = l_Lean_Syntax_isOfKind(v_stx_72_, v___x_75_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; lean_object* v___x_78_; 
lean_dec(v_stx_72_);
v___x_77_ = l_Lean_Fmt_Error_partialFormatter;
v___x_78_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
lean_ctor_set(v___x_78_, 1, v_a_74_);
return v___x_78_;
}
else
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v___x_79_ = lean_unsigned_to_nat(1u);
v___x_80_ = l_Lean_Syntax_getArg(v_stx_72_, v___x_79_);
v___x_81_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemQuestion___closed__3));
v___x_82_ = l_Lean_Syntax_isOfKind(v___x_80_, v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; lean_object* v___x_84_; 
lean_dec(v_stx_72_);
v___x_83_ = l_Lean_Fmt_Error_partialFormatter;
v___x_84_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v_a_74_);
return v___x_84_;
}
else
{
lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_85_ = lean_unsigned_to_nat(5u);
v___x_86_ = l_Lean_Syntax_getArg(v_stx_72_, v___x_85_);
v___x_87_ = l_Lean_Syntax_isOfKind(v___x_86_, v___x_81_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; lean_object* v___x_89_; 
lean_dec(v_stx_72_);
v___x_88_ = l_Lean_Fmt_Error_partialFormatter;
v___x_89_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set(v___x_89_, 1, v_a_74_);
return v___x_89_;
}
else
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(4u);
v___x_91_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_72_, v___x_90_, v_a_74_);
if (lean_ptr_tag(v___x_91_) == 0)
{
lean_object* v_a_92_; lean_object* v_a_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v_a_92_ = lean_ctor_get(v___x_91_, 0);
lean_inc(v_a_92_);
v_a_93_ = lean_ctor_get(v___x_91_, 1);
lean_inc(v_a_93_);
lean_dec_ref_known(v___x_91_, 2);
v___x_94_ = lean_unsigned_to_nat(6u);
v___x_95_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_72_, v___x_94_, v_a_93_);
if (lean_ptr_tag(v___x_95_) == 0)
{
lean_object* v_a_96_; lean_object* v_a_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v_a_96_ = lean_ctor_get(v___x_95_, 0);
lean_inc(v_a_96_);
v_a_97_ = lean_ctor_get(v___x_95_, 1);
lean_inc(v_a_97_);
lean_dec_ref_known(v___x_95_, 2);
v___x_98_ = lean_unsigned_to_nat(0u);
v___x_99_ = l_Lean_Syntax_getArg(v_stx_72_, v___x_98_);
v___x_100_ = l_Lean_Fmt_fmt(v___x_99_, v_a_73_, v_a_97_);
if (lean_ptr_tag(v___x_100_) == 0)
{
lean_object* v_a_101_; lean_object* v_a_102_; lean_object* v___x_103_; lean_object* v_lbTk_104_; lean_object* v___x_105_; 
v_a_101_ = lean_ctor_get(v___x_100_, 0);
lean_inc(v_a_101_);
v_a_102_ = lean_ctor_get(v___x_100_, 1);
lean_inc(v_a_102_);
lean_dec_ref_known(v___x_100_, 2);
v___x_103_ = lean_unsigned_to_nat(2u);
v_lbTk_104_ = l_Lean_Syntax_getArg(v_stx_72_, v___x_103_);
v___x_105_ = l_Lean_Fmt_fmt(v_lbTk_104_, v_a_73_, v_a_102_);
if (lean_ptr_tag(v___x_105_) == 0)
{
lean_object* v_a_106_; lean_object* v_a_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v_a_106_ = lean_ctor_get(v___x_105_, 0);
lean_inc(v_a_106_);
v_a_107_ = lean_ctor_get(v___x_105_, 1);
lean_inc(v_a_107_);
lean_dec_ref_known(v___x_105_, 2);
v___x_108_ = lean_unsigned_to_nat(3u);
v___x_109_ = l_Lean_Syntax_getArg(v_stx_72_, v___x_108_);
lean_dec(v_stx_72_);
v___x_110_ = l_Lean_Fmt_fmt(v___x_109_, v_a_73_, v_a_107_);
if (lean_ptr_tag(v___x_110_) == 0)
{
lean_object* v_a_111_; lean_object* v_a_112_; lean_object* v___x_113_; 
v_a_111_ = lean_ctor_get(v___x_110_, 0);
lean_inc(v_a_111_);
v_a_112_ = lean_ctor_get(v___x_110_, 1);
lean_inc(v_a_112_);
lean_dec_ref_known(v___x_110_, 2);
v___x_113_ = l_Lean_Fmt_fmt(v_a_92_, v_a_73_, v_a_112_);
if (lean_ptr_tag(v___x_113_) == 0)
{
lean_object* v_a_114_; lean_object* v_a_115_; lean_object* v___x_116_; 
v_a_114_ = lean_ctor_get(v___x_113_, 0);
lean_inc(v_a_114_);
v_a_115_ = lean_ctor_get(v___x_113_, 1);
lean_inc(v_a_115_);
lean_dec_ref_known(v___x_113_, 2);
v___x_116_ = l_Lean_Fmt_fmt(v_a_96_, v_a_73_, v_a_115_);
if (lean_ptr_tag(v___x_116_) == 0)
{
lean_object* v_a_117_; lean_object* v_a_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_134_; 
v_a_117_ = lean_ctor_get(v___x_116_, 0);
v_a_118_ = lean_ctor_get(v___x_116_, 1);
v_isSharedCheck_134_ = !lean_is_exclusive(v___x_116_);
if (v_isSharedCheck_134_ == 0)
{
v___x_120_ = v___x_116_;
v_isShared_121_ = v_isSharedCheck_134_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_a_118_);
lean_inc(v_a_117_);
lean_dec(v___x_116_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_134_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
uint8_t v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_132_; 
v___x_122_ = 0;
v___x_123_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_123_, 0, v___x_122_);
lean_ctor_set_uint8(v___x_123_, 1, v___x_87_);
v___x_124_ = l_Lean_Fmt_Layouts_bracketed(v_a_106_, v_a_111_, v_a_114_, v___x_123_);
v___x_125_ = lean_mk_empty_array_with_capacity(v___x_108_);
v___x_126_ = lean_array_push(v___x_125_, v_a_101_);
v___x_127_ = lean_array_push(v___x_126_, v___x_124_);
v___x_128_ = lean_array_push(v___x_127_, v_a_117_);
v___x_129_ = l_Lean_Fmt_Layouts_atomic(v___x_128_);
lean_dec_ref(v___x_128_);
v___x_130_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_129_, v___x_122_);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 0, v___x_130_);
v___x_132_ = v___x_120_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v_a_118_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
return v___x_132_;
}
}
}
else
{
lean_dec(v_a_114_);
lean_dec(v_a_111_);
lean_dec(v_a_106_);
lean_dec(v_a_101_);
return v___x_116_;
}
}
else
{
lean_dec(v_a_111_);
lean_dec(v_a_106_);
lean_dec(v_a_101_);
lean_dec(v_a_96_);
return v___x_113_;
}
}
else
{
lean_dec(v_a_106_);
lean_dec(v_a_101_);
lean_dec(v_a_96_);
lean_dec(v_a_92_);
return v___x_110_;
}
}
else
{
lean_dec(v_a_101_);
lean_dec(v_a_96_);
lean_dec(v_a_92_);
lean_dec(v_stx_72_);
return v___x_105_;
}
}
else
{
lean_dec(v_a_96_);
lean_dec(v_a_92_);
lean_dec(v_stx_72_);
return v___x_100_;
}
}
else
{
lean_object* v_a_135_; lean_object* v_a_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_143_; 
lean_dec(v_a_92_);
lean_dec(v_stx_72_);
v_a_135_ = lean_ctor_get(v___x_95_, 0);
v_a_136_ = lean_ctor_get(v___x_95_, 1);
v_isSharedCheck_143_ = !lean_is_exclusive(v___x_95_);
if (v_isSharedCheck_143_ == 0)
{
v___x_138_ = v___x_95_;
v_isShared_139_ = v_isSharedCheck_143_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_a_136_);
lean_inc(v_a_135_);
lean_dec(v___x_95_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_143_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_141_; 
if (v_isShared_139_ == 0)
{
v___x_141_ = v___x_138_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_a_135_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v_a_136_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
}
}
else
{
lean_object* v_a_144_; lean_object* v_a_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_152_; 
lean_dec(v_stx_72_);
v_a_144_ = lean_ctor_get(v___x_91_, 0);
v_a_145_ = lean_ctor_get(v___x_91_, 1);
v_isSharedCheck_152_ = !lean_is_exclusive(v___x_91_);
if (v_isSharedCheck_152_ == 0)
{
v___x_147_ = v___x_91_;
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_a_145_);
lean_inc(v_a_144_);
lean_dec(v___x_91_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_152_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___x_150_; 
if (v_isShared_148_ == 0)
{
v___x_150_ = v___x_147_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v_a_144_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v_a_145_);
v___x_150_ = v_reuseFailAlloc_151_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
return v___x_150_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemQuestion___boxed(lean_object* v_stx_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = l_Lean_Fmt_fmtGetElemQuestion(v_stx_153_, v_a_154_, v_a_155_);
lean_dec_ref(v_a_154_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1(){
_start:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_163_ = l_Lean_Fmt_fmtAttribute;
v___x_164_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemQuestion___closed__1));
v___x_165_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___closed__1));
v___x_166_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGetElemQuestion___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_163_, v___x_164_, v___x_165_, v___x_166_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___boxed(lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1();
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemExclamation(lean_object* v_stx_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
lean_object* v___x_177_; uint8_t v___x_178_; 
v___x_177_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemExclamation___closed__1));
lean_inc(v_stx_174_);
v___x_178_ = l_Lean_Syntax_isOfKind(v_stx_174_, v___x_177_);
if (v___x_178_ == 0)
{
lean_object* v___x_179_; lean_object* v___x_180_; 
lean_dec(v_stx_174_);
v___x_179_ = l_Lean_Fmt_Error_partialFormatter;
v___x_180_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_180_, 0, v___x_179_);
lean_ctor_set(v___x_180_, 1, v_a_176_);
return v___x_180_;
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_181_ = lean_unsigned_to_nat(1u);
v___x_182_ = l_Lean_Syntax_getArg(v_stx_174_, v___x_181_);
v___x_183_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemQuestion___closed__3));
v___x_184_ = l_Lean_Syntax_isOfKind(v___x_182_, v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; lean_object* v___x_186_; 
lean_dec(v_stx_174_);
v___x_185_ = l_Lean_Fmt_Error_partialFormatter;
v___x_186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
lean_ctor_set(v___x_186_, 1, v_a_176_);
return v___x_186_;
}
else
{
lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_187_ = lean_unsigned_to_nat(5u);
v___x_188_ = l_Lean_Syntax_getArg(v_stx_174_, v___x_187_);
v___x_189_ = l_Lean_Syntax_isOfKind(v___x_188_, v___x_183_);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; lean_object* v___x_191_; 
lean_dec(v_stx_174_);
v___x_190_ = l_Lean_Fmt_Error_partialFormatter;
v___x_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
lean_ctor_set(v___x_191_, 1, v_a_176_);
return v___x_191_;
}
else
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = lean_unsigned_to_nat(4u);
v___x_193_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_174_, v___x_192_, v_a_176_);
if (lean_ptr_tag(v___x_193_) == 0)
{
lean_object* v_a_194_; lean_object* v_a_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v_a_194_ = lean_ctor_get(v___x_193_, 0);
lean_inc(v_a_194_);
v_a_195_ = lean_ctor_get(v___x_193_, 1);
lean_inc(v_a_195_);
lean_dec_ref_known(v___x_193_, 2);
v___x_196_ = lean_unsigned_to_nat(6u);
v___x_197_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_174_, v___x_196_, v_a_195_);
if (lean_ptr_tag(v___x_197_) == 0)
{
lean_object* v_a_198_; lean_object* v_a_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_a_198_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_a_198_);
v_a_199_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_a_199_);
lean_dec_ref_known(v___x_197_, 2);
v___x_200_ = lean_unsigned_to_nat(0u);
v___x_201_ = l_Lean_Syntax_getArg(v_stx_174_, v___x_200_);
v___x_202_ = l_Lean_Fmt_fmt(v___x_201_, v_a_175_, v_a_199_);
if (lean_ptr_tag(v___x_202_) == 0)
{
lean_object* v_a_203_; lean_object* v_a_204_; lean_object* v___x_205_; lean_object* v_lbTk_206_; lean_object* v___x_207_; 
v_a_203_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_a_203_);
v_a_204_ = lean_ctor_get(v___x_202_, 1);
lean_inc(v_a_204_);
lean_dec_ref_known(v___x_202_, 2);
v___x_205_ = lean_unsigned_to_nat(2u);
v_lbTk_206_ = l_Lean_Syntax_getArg(v_stx_174_, v___x_205_);
v___x_207_ = l_Lean_Fmt_fmt(v_lbTk_206_, v_a_175_, v_a_204_);
if (lean_ptr_tag(v___x_207_) == 0)
{
lean_object* v_a_208_; lean_object* v_a_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v_a_208_ = lean_ctor_get(v___x_207_, 0);
lean_inc(v_a_208_);
v_a_209_ = lean_ctor_get(v___x_207_, 1);
lean_inc(v_a_209_);
lean_dec_ref_known(v___x_207_, 2);
v___x_210_ = lean_unsigned_to_nat(3u);
v___x_211_ = l_Lean_Syntax_getArg(v_stx_174_, v___x_210_);
lean_dec(v_stx_174_);
v___x_212_ = l_Lean_Fmt_fmt(v___x_211_, v_a_175_, v_a_209_);
if (lean_ptr_tag(v___x_212_) == 0)
{
lean_object* v_a_213_; lean_object* v_a_214_; lean_object* v___x_215_; 
v_a_213_ = lean_ctor_get(v___x_212_, 0);
lean_inc(v_a_213_);
v_a_214_ = lean_ctor_get(v___x_212_, 1);
lean_inc(v_a_214_);
lean_dec_ref_known(v___x_212_, 2);
v___x_215_ = l_Lean_Fmt_fmt(v_a_194_, v_a_175_, v_a_214_);
if (lean_ptr_tag(v___x_215_) == 0)
{
lean_object* v_a_216_; lean_object* v_a_217_; lean_object* v___x_218_; 
v_a_216_ = lean_ctor_get(v___x_215_, 0);
lean_inc(v_a_216_);
v_a_217_ = lean_ctor_get(v___x_215_, 1);
lean_inc(v_a_217_);
lean_dec_ref_known(v___x_215_, 2);
v___x_218_ = l_Lean_Fmt_fmt(v_a_198_, v_a_175_, v_a_217_);
if (lean_ptr_tag(v___x_218_) == 0)
{
lean_object* v_a_219_; lean_object* v_a_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_236_; 
v_a_219_ = lean_ctor_get(v___x_218_, 0);
v_a_220_ = lean_ctor_get(v___x_218_, 1);
v_isSharedCheck_236_ = !lean_is_exclusive(v___x_218_);
if (v_isSharedCheck_236_ == 0)
{
v___x_222_ = v___x_218_;
v_isShared_223_ = v_isSharedCheck_236_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_a_220_);
lean_inc(v_a_219_);
lean_dec(v___x_218_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_236_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
uint8_t v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_234_; 
v___x_224_ = 0;
v___x_225_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_225_, 0, v___x_224_);
lean_ctor_set_uint8(v___x_225_, 1, v___x_189_);
v___x_226_ = l_Lean_Fmt_Layouts_bracketed(v_a_208_, v_a_213_, v_a_216_, v___x_225_);
v___x_227_ = lean_mk_empty_array_with_capacity(v___x_210_);
v___x_228_ = lean_array_push(v___x_227_, v_a_203_);
v___x_229_ = lean_array_push(v___x_228_, v___x_226_);
v___x_230_ = lean_array_push(v___x_229_, v_a_219_);
v___x_231_ = l_Lean_Fmt_Layouts_atomic(v___x_230_);
lean_dec_ref(v___x_230_);
v___x_232_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_231_, v___x_224_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 0, v___x_232_);
v___x_234_ = v___x_222_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_232_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_a_220_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
return v___x_234_;
}
}
}
else
{
lean_dec(v_a_216_);
lean_dec(v_a_213_);
lean_dec(v_a_208_);
lean_dec(v_a_203_);
return v___x_218_;
}
}
else
{
lean_dec(v_a_213_);
lean_dec(v_a_208_);
lean_dec(v_a_203_);
lean_dec(v_a_198_);
return v___x_215_;
}
}
else
{
lean_dec(v_a_208_);
lean_dec(v_a_203_);
lean_dec(v_a_198_);
lean_dec(v_a_194_);
return v___x_212_;
}
}
else
{
lean_dec(v_a_203_);
lean_dec(v_a_198_);
lean_dec(v_a_194_);
lean_dec(v_stx_174_);
return v___x_207_;
}
}
else
{
lean_dec(v_a_198_);
lean_dec(v_a_194_);
lean_dec(v_stx_174_);
return v___x_202_;
}
}
else
{
lean_object* v_a_237_; lean_object* v_a_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_245_; 
lean_dec(v_a_194_);
lean_dec(v_stx_174_);
v_a_237_ = lean_ctor_get(v___x_197_, 0);
v_a_238_ = lean_ctor_get(v___x_197_, 1);
v_isSharedCheck_245_ = !lean_is_exclusive(v___x_197_);
if (v_isSharedCheck_245_ == 0)
{
v___x_240_ = v___x_197_;
v_isShared_241_ = v_isSharedCheck_245_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_a_238_);
lean_inc(v_a_237_);
lean_dec(v___x_197_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_245_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_243_; 
if (v_isShared_241_ == 0)
{
v___x_243_ = v___x_240_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v_a_237_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v_a_238_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
}
}
else
{
lean_object* v_a_246_; lean_object* v_a_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_254_; 
lean_dec(v_stx_174_);
v_a_246_ = lean_ctor_get(v___x_193_, 0);
v_a_247_ = lean_ctor_get(v___x_193_, 1);
v_isSharedCheck_254_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_254_ == 0)
{
v___x_249_ = v___x_193_;
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_a_247_);
lean_inc(v_a_246_);
lean_dec(v___x_193_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_252_; 
if (v_isShared_250_ == 0)
{
v___x_252_ = v___x_249_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_a_246_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_a_247_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemExclamation___boxed(lean_object* v_stx_255_, lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l_Lean_Fmt_fmtGetElemExclamation(v_stx_255_, v_a_256_, v_a_257_);
lean_dec_ref(v_a_256_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1(){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; 
v___x_265_ = l_Lean_Fmt_fmtAttribute;
v___x_266_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemExclamation___closed__1));
v___x_267_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___closed__1));
v___x_268_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGetElemExclamation___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_265_, v___x_266_, v___x_267_, v___x_268_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___boxed(lean_object* v_a_271_){
_start:
{
lean_object* v_res_272_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1();
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemProof(lean_object* v_x_276_, lean_object* v_a_277_, lean_object* v_a_278_){
_start:
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemProof___closed__1));
lean_inc(v_x_276_);
v___x_280_ = l_Lean_Syntax_isOfKind(v_x_276_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_282_; 
lean_dec(v_x_276_);
v___x_281_ = l_Lean_Fmt_Error_partialFormatter;
v___x_282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
lean_ctor_set(v___x_282_, 1, v_a_278_);
return v___x_282_;
}
else
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_283_ = lean_unsigned_to_nat(0u);
v___x_284_ = l_Lean_Syntax_getArg(v_x_276_, v___x_283_);
v___x_285_ = l_Lean_Fmt_fmt(v___x_284_, v_a_277_, v_a_278_);
if (lean_ptr_tag(v___x_285_) == 0)
{
lean_object* v_a_286_; lean_object* v_a_287_; lean_object* v___x_288_; lean_object* v_lbTk_289_; lean_object* v___x_290_; 
v_a_286_ = lean_ctor_get(v___x_285_, 0);
lean_inc(v_a_286_);
v_a_287_ = lean_ctor_get(v___x_285_, 1);
lean_inc(v_a_287_);
lean_dec_ref_known(v___x_285_, 2);
v___x_288_ = lean_unsigned_to_nat(1u);
v_lbTk_289_ = l_Lean_Syntax_getArg(v_x_276_, v___x_288_);
v___x_290_ = l_Lean_Fmt_fmt(v_lbTk_289_, v_a_277_, v_a_287_);
if (lean_ptr_tag(v___x_290_) == 0)
{
lean_object* v_a_291_; lean_object* v_a_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v_a_291_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_a_291_);
v_a_292_ = lean_ctor_get(v___x_290_, 1);
lean_inc(v_a_292_);
lean_dec_ref_known(v___x_290_, 2);
v___x_293_ = lean_unsigned_to_nat(2u);
v___x_294_ = l_Lean_Syntax_getArg(v_x_276_, v___x_293_);
v___x_295_ = l_Lean_Fmt_fmt(v___x_294_, v_a_277_, v_a_292_);
if (lean_ptr_tag(v___x_295_) == 0)
{
lean_object* v_a_296_; lean_object* v_a_297_; lean_object* v___x_298_; lean_object* v_rbTk_299_; lean_object* v___x_300_; 
v_a_296_ = lean_ctor_get(v___x_295_, 0);
lean_inc(v_a_296_);
v_a_297_ = lean_ctor_get(v___x_295_, 1);
lean_inc(v_a_297_);
lean_dec_ref_known(v___x_295_, 2);
v___x_298_ = lean_unsigned_to_nat(3u);
v_rbTk_299_ = l_Lean_Syntax_getArg(v_x_276_, v___x_298_);
v___x_300_ = l_Lean_Fmt_fmt(v_rbTk_299_, v_a_277_, v_a_297_);
if (lean_ptr_tag(v___x_300_) == 0)
{
lean_object* v_a_301_; lean_object* v_a_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v_a_301_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_a_301_);
v_a_302_ = lean_ctor_get(v___x_300_, 1);
lean_inc(v_a_302_);
lean_dec_ref_known(v___x_300_, 2);
v___x_303_ = lean_unsigned_to_nat(4u);
v___x_304_ = l_Lean_Syntax_getArg(v_x_276_, v___x_303_);
lean_dec(v_x_276_);
v___x_305_ = l_Lean_Fmt_fmt(v___x_304_, v_a_277_, v_a_302_);
if (lean_ptr_tag(v___x_305_) == 0)
{
lean_object* v_a_306_; lean_object* v_a_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_325_; 
v_a_306_ = lean_ctor_get(v___x_305_, 0);
v_a_307_ = lean_ctor_get(v___x_305_, 1);
v_isSharedCheck_325_ = !lean_is_exclusive(v___x_305_);
if (v_isSharedCheck_325_ == 0)
{
v___x_309_ = v___x_305_;
v_isShared_310_ = v_isSharedCheck_325_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_a_307_);
lean_inc(v_a_306_);
lean_dec(v___x_305_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_325_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
uint8_t v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_323_; 
v___x_311_ = 0;
v___x_312_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_312_, 0, v___x_311_);
lean_ctor_set_uint8(v___x_312_, 1, v___x_280_);
v___x_313_ = l_Lean_Fmt_Layouts_bracketed(v_a_291_, v_a_296_, v_a_301_, v___x_312_);
v___x_314_ = lean_mk_empty_array_with_capacity(v___x_293_);
lean_inc_ref(v___x_314_);
v___x_315_ = lean_array_push(v___x_314_, v_a_286_);
v___x_316_ = lean_array_push(v___x_315_, v___x_313_);
v___x_317_ = l_Lean_Fmt_Layouts_atomic(v___x_316_);
lean_dec_ref(v___x_316_);
v___x_318_ = lean_array_push(v___x_314_, v___x_317_);
v___x_319_ = lean_array_push(v___x_318_, v_a_306_);
v___x_320_ = l_Lean_Fmt_Layouts_atomic(v___x_319_);
lean_dec_ref(v___x_319_);
v___x_321_ = l_Lean_Fmt_TaggedDoc_nested(v___x_320_);
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 0, v___x_321_);
v___x_323_ = v___x_309_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_a_307_);
v___x_323_ = v_reuseFailAlloc_324_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
return v___x_323_;
}
}
}
else
{
lean_dec(v_a_301_);
lean_dec(v_a_296_);
lean_dec(v_a_291_);
lean_dec(v_a_286_);
return v___x_305_;
}
}
else
{
lean_dec(v_a_296_);
lean_dec(v_a_291_);
lean_dec(v_a_286_);
lean_dec(v_x_276_);
return v___x_300_;
}
}
else
{
lean_dec(v_a_291_);
lean_dec(v_a_286_);
lean_dec(v_x_276_);
return v___x_295_;
}
}
else
{
lean_dec(v_a_286_);
lean_dec(v_x_276_);
return v___x_290_;
}
}
else
{
lean_dec(v_x_276_);
return v___x_285_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtGetElemProof___boxed(lean_object* v_x_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Lean_Fmt_fmtGetElemProof(v_x_326_, v_a_327_, v_a_328_);
lean_dec_ref(v_a_327_);
return v_res_329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1(){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_336_ = l_Lean_Fmt_fmtAttribute;
v___x_337_ = ((lean_object*)(l_Lean_Fmt_fmtGetElemProof___closed__1));
v___x_338_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___closed__1));
v___x_339_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtGetElemProof___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_336_, v___x_337_, v___x_338_, v___x_339_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___boxed(lean_object* v_a_342_){
_start:
{
lean_object* v_res_343_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1();
v_res_343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_343_, 0, _res.v0);
}
return v_res_343_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_GetElem(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElem___regBuiltin_Lean_Fmt_fmtGetElem__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemQuestion___regBuiltin_Lean_Fmt_fmtGetElemQuestion__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemExclamation___regBuiltin_Lean_Fmt_fmtGetElemExclamation__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_GetElem_0__Lean_Fmt_fmtGetElemProof___regBuiltin_Lean_Fmt_fmtGetElemProof__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_GetElem(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_GetElem(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_GetElem(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_GetElem(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_GetElem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_GetElem(builtin);
}
#ifdef __cplusplus
}
#endif
