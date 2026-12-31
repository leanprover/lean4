// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.Data.Range.Polymorphic.PRange
// Imports: public import Lean.Fmt.FmtM.Basic meta import Init.Data.Range.Polymorphic.PRange import Init.Data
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_postfixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_mkSelfDelimited(lean_object*, uint8_t);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
static const lean_ctor_object l_Lean_Fmt_fmtRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtRange___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRange___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRange(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRco___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Fmt_fmtRangeRco___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtRangeRco___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term_..._"};
static const lean_object* l_Lean_Fmt_fmtRangeRco___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRco___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRco___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__1_value),LEAN_SCALAR_PTR_LITERAL(16, 215, 136, 196, 225, 228, 219, 74)}};
static const lean_object* l_Lean_Fmt_fmtRangeRco___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRco(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRco___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRco"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(142, 70, 42, 108, 181, 164, 1, 168)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRcoExcl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term_...<_"};
static const lean_object* l_Lean_Fmt_fmtRangeRcoExcl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRcoExcl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRcoExcl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRcoExcl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRcoExcl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRcoExcl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(136, 56, 180, 150, 42, 67, 215, 61)}};
static const lean_object* l_Lean_Fmt_fmtRangeRcoExcl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRcoExcl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcoExcl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcoExcl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtRangeRcoExcl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 184, 74, 64, 1, 237, 56, 60)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRcc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term_...=_"};
static const lean_object* l_Lean_Fmt_fmtRangeRcc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRcc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRcc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRcc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRcc___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRcc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(20, 81, 4, 194, 158, 170, 93, 115)}};
static const lean_object* l_Lean_Fmt_fmtRangeRcc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRcc___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRcc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(66, 150, 34, 226, 58, 231, 33, 59)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRoo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term_<..._"};
static const lean_object* l_Lean_Fmt_fmtRangeRoo___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRoo___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRoo___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRoo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRoo___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRoo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 200, 25, 103, 90, 101, 53, 48)}};
static const lean_object* l_Lean_Fmt_fmtRangeRoo___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRoo___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRoo"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 75, 95, 184, 169, 91, 84, 68)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRooExcl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "term_<...<_"};
static const lean_object* l_Lean_Fmt_fmtRangeRooExcl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRooExcl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRooExcl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRooExcl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRooExcl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRooExcl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 24, 184, 113, 209, 224, 82, 248)}};
static const lean_object* l_Lean_Fmt_fmtRangeRooExcl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRooExcl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRooExcl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRooExcl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtRangeRooExcl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(210, 248, 235, 156, 144, 180, 20, 130)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRoc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "term_<...=_"};
static const lean_object* l_Lean_Fmt_fmtRangeRoc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRoc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRoc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRoc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRoc___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRoc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 72, 254, 139, 229, 96, 28, 211)}};
static const lean_object* l_Lean_Fmt_fmtRangeRoc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRoc___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRoc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 37, 165, 167, 62, 102, 217, 13)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRio___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term*..._"};
static const lean_object* l_Lean_Fmt_fmtRangeRio___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRio___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRio___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRio___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRio___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRio___closed__0_value),LEAN_SCALAR_PTR_LITERAL(172, 214, 10, 96, 112, 57, 139, 148)}};
static const lean_object* l_Lean_Fmt_fmtRangeRio___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRio___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRio(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRio___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRio"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 186, 49, 218, 208, 102, 118, 10)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRioExcl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term*...<_"};
static const lean_object* l_Lean_Fmt_fmtRangeRioExcl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRioExcl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRioExcl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRioExcl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRioExcl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRioExcl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 95, 249, 207, 5, 93, 41, 245)}};
static const lean_object* l_Lean_Fmt_fmtRangeRioExcl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRioExcl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRioExcl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRioExcl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtRangeRioExcl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 35, 249, 20, 255, 207, 69, 43)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term*...=_"};
static const lean_object* l_Lean_Fmt_fmtRangeRic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 142, 110, 52, 44, 186, 117, 12)}};
static const lean_object* l_Lean_Fmt_fmtRangeRic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(211, 11, 186, 234, 138, 55, 173, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRci___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term_...*"};
static const lean_object* l_Lean_Fmt_fmtRangeRci___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRci___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRci___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRci___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRci___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRci___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 184, 85, 23, 243, 11, 13, 179)}};
static const lean_object* l_Lean_Fmt_fmtRangeRci___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRci___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRci(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRci___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRci"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 20, 72, 65, 44, 204, 46, 73)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRangeRoi___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "term_<...*"};
static const lean_object* l_Lean_Fmt_fmtRangeRoi___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRangeRoi___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtRangeRoi___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtRangeRco___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtRangeRoi___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtRangeRoi___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtRangeRoi___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 27, 224, 193, 208, 224, 37, 254)}};
static const lean_object* l_Lean_Fmt_fmtRangeRoi___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRangeRoi___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoi(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoi___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtRangeRoi"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(11, 54, 77, 187, 170, 187, 119, 121)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRange(lean_object* v_lhs_4_, lean_object* v_op_5_, lean_object* v_rhs_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = l_Lean_Fmt_fmt(v_lhs_4_, v_a_7_, v_a_8_);
if (lean_ptr_tag(v___x_9_) == 0)
{
lean_object* v_a_10_; lean_object* v_a_11_; lean_object* v___x_12_; 
v_a_10_ = lean_ctor_get(v___x_9_, 0);
lean_inc(v_a_10_);
v_a_11_ = lean_ctor_get(v___x_9_, 1);
lean_inc(v_a_11_);
lean_dec_ref_known(v___x_9_, 2);
v___x_12_ = l_Lean_Fmt_fmt(v_op_5_, v_a_7_, v_a_11_);
if (lean_ptr_tag(v___x_12_) == 0)
{
lean_object* v_a_13_; lean_object* v_a_14_; lean_object* v___x_15_; 
v_a_13_ = lean_ctor_get(v___x_12_, 0);
lean_inc(v_a_13_);
v_a_14_ = lean_ctor_get(v___x_12_, 1);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_12_, 2);
v___x_15_ = l_Lean_Fmt_fmt(v_rhs_6_, v_a_7_, v_a_14_);
if (lean_ptr_tag(v___x_15_) == 0)
{
lean_object* v_a_16_; lean_object* v_a_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_33_; 
v_a_16_ = lean_ctor_get(v___x_15_, 0);
v_a_17_ = lean_ctor_get(v___x_15_, 1);
v_isSharedCheck_33_ = !lean_is_exclusive(v___x_15_);
if (v_isSharedCheck_33_ == 0)
{
v___x_19_ = v___x_15_;
v_isShared_20_ = v_isSharedCheck_33_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_a_17_);
lean_inc(v_a_16_);
lean_dec(v___x_15_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_33_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_31_; 
v___x_21_ = lean_unsigned_to_nat(3u);
v___x_22_ = lean_mk_empty_array_with_capacity(v___x_21_);
v___x_23_ = lean_array_push(v___x_22_, v_a_10_);
v___x_24_ = lean_array_push(v___x_23_, v_a_13_);
v___x_25_ = lean_array_push(v___x_24_, v_a_16_);
v___x_26_ = 0;
v___x_27_ = ((lean_object*)(l_Lean_Fmt_fmtRange___closed__0));
v___x_28_ = l_Lean_Fmt_Layouts_infixOperator(v___x_25_, v___x_27_);
v___x_29_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_28_, v___x_26_);
if (v_isShared_20_ == 0)
{
lean_ctor_set(v___x_19_, 0, v___x_29_);
v___x_31_ = v___x_19_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_32_, 1, v_a_17_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
else
{
lean_dec(v_a_13_);
lean_dec(v_a_10_);
return v___x_15_;
}
}
else
{
lean_dec(v_a_10_);
lean_dec(v_rhs_6_);
return v___x_12_;
}
}
else
{
lean_dec(v_rhs_6_);
lean_dec(v_op_5_);
return v___x_9_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRange___boxed(lean_object* v_lhs_34_, lean_object* v_op_35_, lean_object* v_rhs_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_Fmt_fmtRange(v_lhs_34_, v_op_35_, v_rhs_36_, v_a_37_, v_a_38_);
lean_dec_ref(v_a_37_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixRange(lean_object* v_op_40_, lean_object* v_rhs_41_, lean_object* v_a_42_, lean_object* v_a_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Fmt_fmt(v_op_40_, v_a_42_, v_a_43_);
if (lean_ptr_tag(v___x_44_) == 0)
{
lean_object* v_a_45_; lean_object* v_a_46_; lean_object* v___x_47_; 
v_a_45_ = lean_ctor_get(v___x_44_, 0);
lean_inc(v_a_45_);
v_a_46_ = lean_ctor_get(v___x_44_, 1);
lean_inc(v_a_46_);
lean_dec_ref_known(v___x_44_, 2);
v___x_47_ = l_Lean_Fmt_fmt(v_rhs_41_, v_a_42_, v_a_46_);
if (lean_ptr_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v_a_49_; lean_object* v___x_51_; uint8_t v_isShared_52_; uint8_t v_isSharedCheck_60_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
v_a_49_ = lean_ctor_get(v___x_47_, 1);
v_isSharedCheck_60_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_60_ == 0)
{
v___x_51_ = v___x_47_;
v_isShared_52_ = v_isSharedCheck_60_;
goto v_resetjp_50_;
}
else
{
lean_inc(v_a_49_);
lean_inc(v_a_48_);
lean_dec(v___x_47_);
v___x_51_ = lean_box(0);
v_isShared_52_ = v_isSharedCheck_60_;
goto v_resetjp_50_;
}
v_resetjp_50_:
{
uint8_t v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; lean_object* v___x_56_; lean_object* v___x_58_; 
v___x_53_ = 0;
v___x_54_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_45_, v_a_48_, v___x_53_);
v___x_55_ = 0;
v___x_56_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_54_, v___x_55_);
if (v_isShared_52_ == 0)
{
lean_ctor_set(v___x_51_, 0, v___x_56_);
v___x_58_ = v___x_51_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v___x_56_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v_a_49_);
v___x_58_ = v_reuseFailAlloc_59_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
return v___x_58_;
}
}
}
else
{
lean_dec(v_a_45_);
return v___x_47_;
}
}
else
{
lean_dec(v_rhs_41_);
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixRange___boxed(lean_object* v_op_61_, lean_object* v_rhs_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_Fmt_fmtPrefixRange(v_op_61_, v_rhs_62_, v_a_63_, v_a_64_);
lean_dec_ref(v_a_63_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixRange(lean_object* v_lhs_66_, lean_object* v_op_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = l_Lean_Fmt_fmt(v_lhs_66_, v_a_68_, v_a_69_);
if (lean_ptr_tag(v___x_70_) == 0)
{
lean_object* v_a_71_; lean_object* v_a_72_; lean_object* v___x_73_; 
v_a_71_ = lean_ctor_get(v___x_70_, 0);
lean_inc(v_a_71_);
v_a_72_ = lean_ctor_get(v___x_70_, 1);
lean_inc(v_a_72_);
lean_dec_ref_known(v___x_70_, 2);
v___x_73_ = l_Lean_Fmt_fmt(v_op_67_, v_a_68_, v_a_72_);
if (lean_ptr_tag(v___x_73_) == 0)
{
lean_object* v_a_74_; lean_object* v_a_75_; lean_object* v___x_77_; uint8_t v_isShared_78_; uint8_t v_isSharedCheck_86_; 
v_a_74_ = lean_ctor_get(v___x_73_, 0);
v_a_75_ = lean_ctor_get(v___x_73_, 1);
v_isSharedCheck_86_ = !lean_is_exclusive(v___x_73_);
if (v_isSharedCheck_86_ == 0)
{
v___x_77_ = v___x_73_;
v_isShared_78_ = v_isSharedCheck_86_;
goto v_resetjp_76_;
}
else
{
lean_inc(v_a_75_);
lean_inc(v_a_74_);
lean_dec(v___x_73_);
v___x_77_ = lean_box(0);
v_isShared_78_ = v_isSharedCheck_86_;
goto v_resetjp_76_;
}
v_resetjp_76_:
{
uint8_t v___x_79_; lean_object* v___x_80_; uint8_t v___x_81_; lean_object* v___x_82_; lean_object* v___x_84_; 
v___x_79_ = 0;
v___x_80_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_71_, v_a_74_, v___x_79_);
v___x_81_ = 0;
v___x_82_ = l_Lean_Fmt_TaggedDoc_mkSelfDelimited(v___x_80_, v___x_81_);
if (v_isShared_78_ == 0)
{
lean_ctor_set(v___x_77_, 0, v___x_82_);
v___x_84_ = v___x_77_;
goto v_reusejp_83_;
}
else
{
lean_object* v_reuseFailAlloc_85_; 
v_reuseFailAlloc_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_85_, 0, v___x_82_);
lean_ctor_set(v_reuseFailAlloc_85_, 1, v_a_75_);
v___x_84_ = v_reuseFailAlloc_85_;
goto v_reusejp_83_;
}
v_reusejp_83_:
{
return v___x_84_;
}
}
}
else
{
lean_dec(v_a_71_);
return v___x_73_;
}
}
else
{
lean_dec(v_op_67_);
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixRange___boxed(lean_object* v_lhs_87_, lean_object* v_op_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = l_Lean_Fmt_fmtPostfixRange(v_lhs_87_, v_op_88_, v_a_89_, v_a_90_);
lean_dec_ref(v_a_89_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRco(lean_object* v_x_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
lean_object* v___x_100_; uint8_t v___x_101_; 
v___x_100_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRco___closed__2));
lean_inc(v_x_97_);
v___x_101_ = l_Lean_Syntax_isOfKind(v_x_97_, v___x_100_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___x_103_; 
lean_dec(v_x_97_);
v___x_102_ = l_Lean_Fmt_Error_partialFormatter;
v___x_103_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
lean_ctor_set(v___x_103_, 1, v_a_99_);
return v___x_103_;
}
else
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v_opTk_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = l_Lean_Syntax_getArg(v_x_97_, v___x_104_);
v___x_106_ = lean_unsigned_to_nat(1u);
v_opTk_107_ = l_Lean_Syntax_getArg(v_x_97_, v___x_106_);
v___x_108_ = lean_unsigned_to_nat(2u);
v___x_109_ = l_Lean_Syntax_getArg(v_x_97_, v___x_108_);
lean_dec(v_x_97_);
v___x_110_ = l_Lean_Fmt_fmtRange(v___x_105_, v_opTk_107_, v___x_109_, v_a_98_, v_a_99_);
return v___x_110_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRco___boxed(lean_object* v_x_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_Lean_Fmt_fmtRangeRco(v_x_111_, v_a_112_, v_a_113_);
lean_dec_ref(v_a_112_);
return v_res_114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1(){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_123_ = l_Lean_Fmt_fmtAttribute;
v___x_124_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRco___closed__2));
v___x_125_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___closed__3));
v___x_126_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRco___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_123_, v___x_124_, v___x_125_, v___x_126_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___boxed(lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1();
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcoExcl(lean_object* v_x_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_138_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRcoExcl___closed__1));
lean_inc(v_x_135_);
v___x_139_ = l_Lean_Syntax_isOfKind(v_x_135_, v___x_138_);
if (v___x_139_ == 0)
{
lean_object* v___x_140_; lean_object* v___x_141_; 
lean_dec(v_x_135_);
v___x_140_ = l_Lean_Fmt_Error_partialFormatter;
v___x_141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
lean_ctor_set(v___x_141_, 1, v_a_137_);
return v___x_141_;
}
else
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v_opTk_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = l_Lean_Syntax_getArg(v_x_135_, v___x_142_);
v___x_144_ = lean_unsigned_to_nat(1u);
v_opTk_145_ = l_Lean_Syntax_getArg(v_x_135_, v___x_144_);
v___x_146_ = lean_unsigned_to_nat(2u);
v___x_147_ = l_Lean_Syntax_getArg(v_x_135_, v___x_146_);
lean_dec(v_x_135_);
v___x_148_ = l_Lean_Fmt_fmtRange(v___x_143_, v_opTk_145_, v___x_147_, v_a_136_, v_a_137_);
return v___x_148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcoExcl___boxed(lean_object* v_x_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l_Lean_Fmt_fmtRangeRcoExcl(v_x_149_, v_a_150_, v_a_151_);
lean_dec_ref(v_a_150_);
return v_res_152_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1(){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v___x_159_ = l_Lean_Fmt_fmtAttribute;
v___x_160_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRcoExcl___closed__1));
v___x_161_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___closed__1));
v___x_162_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRcoExcl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_159_, v___x_160_, v___x_161_, v___x_162_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___boxed(lean_object* v_a_165_){
_start:
{
lean_object* v_res_166_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1();
v_res_166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_166_, 0, _res.v0);
}
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcc(lean_object* v_x_171_, lean_object* v_a_172_, lean_object* v_a_173_){
_start:
{
lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_174_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRcc___closed__1));
lean_inc(v_x_171_);
v___x_175_ = l_Lean_Syntax_isOfKind(v_x_171_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; lean_object* v___x_177_; 
lean_dec(v_x_171_);
v___x_176_ = l_Lean_Fmt_Error_partialFormatter;
v___x_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
lean_ctor_set(v___x_177_, 1, v_a_173_);
return v___x_177_;
}
else
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v_opTk_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_178_ = lean_unsigned_to_nat(0u);
v___x_179_ = l_Lean_Syntax_getArg(v_x_171_, v___x_178_);
v___x_180_ = lean_unsigned_to_nat(1u);
v_opTk_181_ = l_Lean_Syntax_getArg(v_x_171_, v___x_180_);
v___x_182_ = lean_unsigned_to_nat(2u);
v___x_183_ = l_Lean_Syntax_getArg(v_x_171_, v___x_182_);
lean_dec(v_x_171_);
v___x_184_ = l_Lean_Fmt_fmtRange(v___x_179_, v_opTk_181_, v___x_183_, v_a_172_, v_a_173_);
return v___x_184_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRcc___boxed(lean_object* v_x_185_, lean_object* v_a_186_, lean_object* v_a_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Lean_Fmt_fmtRangeRcc(v_x_185_, v_a_186_, v_a_187_);
lean_dec_ref(v_a_186_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1(){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_195_ = l_Lean_Fmt_fmtAttribute;
v___x_196_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRcc___closed__1));
v___x_197_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___closed__1));
v___x_198_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRcc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_195_, v___x_196_, v___x_197_, v___x_198_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___boxed(lean_object* v_a_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1();
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoo(lean_object* v_x_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_210_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRoo___closed__1));
lean_inc(v_x_207_);
v___x_211_ = l_Lean_Syntax_isOfKind(v_x_207_, v___x_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; lean_object* v___x_213_; 
lean_dec(v_x_207_);
v___x_212_ = l_Lean_Fmt_Error_partialFormatter;
v___x_213_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set(v___x_213_, 1, v_a_209_);
return v___x_213_;
}
else
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v_opTk_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_214_ = lean_unsigned_to_nat(0u);
v___x_215_ = l_Lean_Syntax_getArg(v_x_207_, v___x_214_);
v___x_216_ = lean_unsigned_to_nat(1u);
v_opTk_217_ = l_Lean_Syntax_getArg(v_x_207_, v___x_216_);
v___x_218_ = lean_unsigned_to_nat(2u);
v___x_219_ = l_Lean_Syntax_getArg(v_x_207_, v___x_218_);
lean_dec(v_x_207_);
v___x_220_ = l_Lean_Fmt_fmtRange(v___x_215_, v_opTk_217_, v___x_219_, v_a_208_, v_a_209_);
return v___x_220_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoo___boxed(lean_object* v_x_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_Lean_Fmt_fmtRangeRoo(v_x_221_, v_a_222_, v_a_223_);
lean_dec_ref(v_a_222_);
return v_res_224_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1(){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_231_ = l_Lean_Fmt_fmtAttribute;
v___x_232_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRoo___closed__1));
v___x_233_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___closed__1));
v___x_234_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRoo___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_231_, v___x_232_, v___x_233_, v___x_234_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___boxed(lean_object* v_a_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1();
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRooExcl(lean_object* v_x_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_246_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRooExcl___closed__1));
lean_inc(v_x_243_);
v___x_247_ = l_Lean_Syntax_isOfKind(v_x_243_, v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; lean_object* v___x_249_; 
lean_dec(v_x_243_);
v___x_248_ = l_Lean_Fmt_Error_partialFormatter;
v___x_249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_249_, 0, v___x_248_);
lean_ctor_set(v___x_249_, 1, v_a_245_);
return v___x_249_;
}
else
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v_opTk_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_250_ = lean_unsigned_to_nat(0u);
v___x_251_ = l_Lean_Syntax_getArg(v_x_243_, v___x_250_);
v___x_252_ = lean_unsigned_to_nat(1u);
v_opTk_253_ = l_Lean_Syntax_getArg(v_x_243_, v___x_252_);
v___x_254_ = lean_unsigned_to_nat(2u);
v___x_255_ = l_Lean_Syntax_getArg(v_x_243_, v___x_254_);
lean_dec(v_x_243_);
v___x_256_ = l_Lean_Fmt_fmtRange(v___x_251_, v_opTk_253_, v___x_255_, v_a_244_, v_a_245_);
return v___x_256_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRooExcl___boxed(lean_object* v_x_257_, lean_object* v_a_258_, lean_object* v_a_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Lean_Fmt_fmtRangeRooExcl(v_x_257_, v_a_258_, v_a_259_);
lean_dec_ref(v_a_258_);
return v_res_260_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1(){
_start:
{
lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_267_ = l_Lean_Fmt_fmtAttribute;
v___x_268_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRooExcl___closed__1));
v___x_269_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___closed__1));
v___x_270_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRooExcl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_267_, v___x_268_, v___x_269_, v___x_270_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___boxed(lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1();
v_res_274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_274_, 0, _res.v0);
}
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoc(lean_object* v_x_279_, lean_object* v_a_280_, lean_object* v_a_281_){
_start:
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRoc___closed__1));
lean_inc(v_x_279_);
v___x_283_ = l_Lean_Syntax_isOfKind(v_x_279_, v___x_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___x_285_; 
lean_dec(v_x_279_);
v___x_284_ = l_Lean_Fmt_Error_partialFormatter;
v___x_285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_285_, 0, v___x_284_);
lean_ctor_set(v___x_285_, 1, v_a_281_);
return v___x_285_;
}
else
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v_opTk_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_286_ = lean_unsigned_to_nat(0u);
v___x_287_ = l_Lean_Syntax_getArg(v_x_279_, v___x_286_);
v___x_288_ = lean_unsigned_to_nat(1u);
v_opTk_289_ = l_Lean_Syntax_getArg(v_x_279_, v___x_288_);
v___x_290_ = lean_unsigned_to_nat(2u);
v___x_291_ = l_Lean_Syntax_getArg(v_x_279_, v___x_290_);
lean_dec(v_x_279_);
v___x_292_ = l_Lean_Fmt_fmtRange(v___x_287_, v_opTk_289_, v___x_291_, v_a_280_, v_a_281_);
return v___x_292_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoc___boxed(lean_object* v_x_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Lean_Fmt_fmtRangeRoc(v_x_293_, v_a_294_, v_a_295_);
lean_dec_ref(v_a_294_);
return v_res_296_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1(){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_303_ = l_Lean_Fmt_fmtAttribute;
v___x_304_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRoc___closed__1));
v___x_305_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___closed__1));
v___x_306_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRoc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_303_, v___x_304_, v___x_305_, v___x_306_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___boxed(lean_object* v_a_309_){
_start:
{
lean_object* v_res_310_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1();
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRio(lean_object* v_x_315_, lean_object* v_a_316_, lean_object* v_a_317_){
_start:
{
lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_318_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRio___closed__1));
lean_inc(v_x_315_);
v___x_319_ = l_Lean_Syntax_isOfKind(v_x_315_, v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; lean_object* v___x_321_; 
lean_dec(v_x_315_);
v___x_320_ = l_Lean_Fmt_Error_partialFormatter;
v___x_321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v_a_317_);
return v___x_321_;
}
else
{
lean_object* v___x_322_; lean_object* v_opTk_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_322_ = lean_unsigned_to_nat(0u);
v_opTk_323_ = l_Lean_Syntax_getArg(v_x_315_, v___x_322_);
v___x_324_ = lean_unsigned_to_nat(1u);
v___x_325_ = l_Lean_Syntax_getArg(v_x_315_, v___x_324_);
lean_dec(v_x_315_);
v___x_326_ = l_Lean_Fmt_fmtPrefixRange(v_opTk_323_, v___x_325_, v_a_316_, v_a_317_);
return v___x_326_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRio___boxed(lean_object* v_x_327_, lean_object* v_a_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Lean_Fmt_fmtRangeRio(v_x_327_, v_a_328_, v_a_329_);
lean_dec_ref(v_a_328_);
return v_res_330_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1(){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_337_ = l_Lean_Fmt_fmtAttribute;
v___x_338_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRio___closed__1));
v___x_339_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___closed__1));
v___x_340_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRio___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_337_, v___x_338_, v___x_339_, v___x_340_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___boxed(lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1();
v_res_344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_344_, 0, _res.v0);
}
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRioExcl(lean_object* v_x_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_352_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRioExcl___closed__1));
lean_inc(v_x_349_);
v___x_353_ = l_Lean_Syntax_isOfKind(v_x_349_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; 
lean_dec(v_x_349_);
v___x_354_ = l_Lean_Fmt_Error_partialFormatter;
v___x_355_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v_a_351_);
return v___x_355_;
}
else
{
lean_object* v___x_356_; lean_object* v_opTk_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_356_ = lean_unsigned_to_nat(0u);
v_opTk_357_ = l_Lean_Syntax_getArg(v_x_349_, v___x_356_);
v___x_358_ = lean_unsigned_to_nat(1u);
v___x_359_ = l_Lean_Syntax_getArg(v_x_349_, v___x_358_);
lean_dec(v_x_349_);
v___x_360_ = l_Lean_Fmt_fmtPrefixRange(v_opTk_357_, v___x_359_, v_a_350_, v_a_351_);
return v___x_360_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRioExcl___boxed(lean_object* v_x_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_Fmt_fmtRangeRioExcl(v_x_361_, v_a_362_, v_a_363_);
lean_dec_ref(v_a_362_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1(){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_371_ = l_Lean_Fmt_fmtAttribute;
v___x_372_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRioExcl___closed__1));
v___x_373_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___closed__1));
v___x_374_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRioExcl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_371_, v___x_372_, v___x_373_, v___x_374_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___boxed(lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1();
v_res_378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_378_, 0, _res.v0);
}
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRic(lean_object* v_x_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v___x_386_; uint8_t v___x_387_; 
v___x_386_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRic___closed__1));
lean_inc(v_x_383_);
v___x_387_ = l_Lean_Syntax_isOfKind(v_x_383_, v___x_386_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; lean_object* v___x_389_; 
lean_dec(v_x_383_);
v___x_388_ = l_Lean_Fmt_Error_partialFormatter;
v___x_389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_388_);
lean_ctor_set(v___x_389_, 1, v_a_385_);
return v___x_389_;
}
else
{
lean_object* v___x_390_; lean_object* v_opTk_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v___x_390_ = lean_unsigned_to_nat(0u);
v_opTk_391_ = l_Lean_Syntax_getArg(v_x_383_, v___x_390_);
v___x_392_ = lean_unsigned_to_nat(1u);
v___x_393_ = l_Lean_Syntax_getArg(v_x_383_, v___x_392_);
lean_dec(v_x_383_);
v___x_394_ = l_Lean_Fmt_fmtPrefixRange(v_opTk_391_, v___x_393_, v_a_384_, v_a_385_);
return v___x_394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRic___boxed(lean_object* v_x_395_, lean_object* v_a_396_, lean_object* v_a_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l_Lean_Fmt_fmtRangeRic(v_x_395_, v_a_396_, v_a_397_);
lean_dec_ref(v_a_396_);
return v_res_398_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1(){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_405_ = l_Lean_Fmt_fmtAttribute;
v___x_406_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRic___closed__1));
v___x_407_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___closed__1));
v___x_408_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_405_, v___x_406_, v___x_407_, v___x_408_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___boxed(lean_object* v_a_411_){
_start:
{
lean_object* v_res_412_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1();
v_res_412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_412_, 0, _res.v0);
}
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRci(lean_object* v_x_417_, lean_object* v_a_418_, lean_object* v_a_419_){
_start:
{
lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_420_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRci___closed__1));
lean_inc(v_x_417_);
v___x_421_ = l_Lean_Syntax_isOfKind(v_x_417_, v___x_420_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; lean_object* v___x_423_; 
lean_dec(v_x_417_);
v___x_422_ = l_Lean_Fmt_Error_partialFormatter;
v___x_423_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v_a_419_);
return v___x_423_;
}
else
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v_opTk_427_; lean_object* v___x_428_; 
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = l_Lean_Syntax_getArg(v_x_417_, v___x_424_);
v___x_426_ = lean_unsigned_to_nat(1u);
v_opTk_427_ = l_Lean_Syntax_getArg(v_x_417_, v___x_426_);
lean_dec(v_x_417_);
v___x_428_ = l_Lean_Fmt_fmtPostfixRange(v___x_425_, v_opTk_427_, v_a_418_, v_a_419_);
return v___x_428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRci___boxed(lean_object* v_x_429_, lean_object* v_a_430_, lean_object* v_a_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_Fmt_fmtRangeRci(v_x_429_, v_a_430_, v_a_431_);
lean_dec_ref(v_a_430_);
return v_res_432_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1(){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_439_ = l_Lean_Fmt_fmtAttribute;
v___x_440_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRci___closed__1));
v___x_441_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___closed__1));
v___x_442_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRci___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_439_, v___x_440_, v___x_441_, v___x_442_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___boxed(lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1();
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoi(lean_object* v_x_451_, lean_object* v_a_452_, lean_object* v_a_453_){
_start:
{
lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_454_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRoi___closed__1));
lean_inc(v_x_451_);
v___x_455_ = l_Lean_Syntax_isOfKind(v_x_451_, v___x_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_457_; 
lean_dec(v_x_451_);
v___x_456_ = l_Lean_Fmt_Error_partialFormatter;
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
lean_ctor_set(v___x_457_, 1, v_a_453_);
return v___x_457_;
}
else
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v_opTk_461_; lean_object* v___x_462_; 
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = l_Lean_Syntax_getArg(v_x_451_, v___x_458_);
v___x_460_ = lean_unsigned_to_nat(1u);
v_opTk_461_ = l_Lean_Syntax_getArg(v_x_451_, v___x_460_);
lean_dec(v_x_451_);
v___x_462_ = l_Lean_Fmt_fmtPostfixRange(v___x_459_, v_opTk_461_, v_a_452_, v_a_453_);
return v___x_462_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRangeRoi___boxed(lean_object* v_x_463_, lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Lean_Fmt_fmtRangeRoi(v_x_463_, v_a_464_, v_a_465_);
lean_dec_ref(v_a_464_);
return v_res_466_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1(){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_473_ = l_Lean_Fmt_fmtAttribute;
v___x_474_ = ((lean_object*)(l_Lean_Fmt_fmtRangeRoi___closed__1));
v___x_475_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___closed__1));
v___x_476_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtRangeRoi___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_473_, v___x_474_, v___x_475_, v___x_476_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___boxed(lean_object* v_a_479_){
_start:
{
lean_object* v_res_480_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1();
v_res_480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_480_, 0, _res.v0);
}
return v_res_480_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRco___regBuiltin_Lean_Fmt_fmtRangeRco__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcoExcl___regBuiltin_Lean_Fmt_fmtRangeRcoExcl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRcc___regBuiltin_Lean_Fmt_fmtRangeRcc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoo___regBuiltin_Lean_Fmt_fmtRangeRoo__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRooExcl___regBuiltin_Lean_Fmt_fmtRangeRooExcl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoc___regBuiltin_Lean_Fmt_fmtRangeRoc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRio___regBuiltin_Lean_Fmt_fmtRangeRio__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRioExcl___regBuiltin_Lean_Fmt_fmtRangeRioExcl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRic___regBuiltin_Lean_Fmt_fmtRangeRic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRci___regBuiltin_Lean_Fmt_fmtRangeRci__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange_0__Lean_Fmt_fmtRangeRoi___regBuiltin_Lean_Fmt_fmtRangeRoi__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_PRange(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_PRange(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_Data_Range_Polymorphic_PRange(builtin);
}
#ifdef __cplusplus
}
#endif
