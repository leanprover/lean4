// Lean compiler output
// Module: Lean.Fmt.Formatters.Std.Do.PostCond
// Imports: public import Lean.Fmt.FmtM.Basic meta import Std.Do.PostCond import Init.Data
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
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_fill(lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___redArg(lean_object*);
lean_object* l_Lean_Fmt_Layouts_metaApplication(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPostCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Lean_Fmt_fmtPostCond___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPostCond___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtPostCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l_Lean_Fmt_fmtPostCond___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPostCond___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtPostCond___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 13, .m_data = "termPost⟨_,,⟩"};
static const lean_object* l_Lean_Fmt_fmtPostCond___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtPostCond___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtPostCond___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtPostCond___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Fmt_fmtPostCond___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 45, 176, 130, 225, 239, 187, 245)}};
static const lean_object* l_Lean_Fmt_fmtPostCond___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtPostCond___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostCond(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostCond___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtPostCond"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(106, 183, 113, 237, 75, 193, 219, 64)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtNoThrowPostCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 10, .m_data = "term_⇓_=>_"};
static const lean_object* l_Lean_Fmt_fmtNoThrowPostCond___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtNoThrowPostCond___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtNoThrowPostCond___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Fmt_fmtNoThrowPostCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(1, 118, 219, 9, 44, 173, 117, 117)}};
static const lean_object* l_Lean_Fmt_fmtNoThrowPostCond___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtNoThrowPostCond___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Fmt_fmtNoThrowPostCond___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtNoThrowPostCond___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__2_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Fmt_fmtNoThrowPostCond___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtNoThrowPostCond___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNoThrowPostCond(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNoThrowPostCond___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtNoThrowPostCond"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 148, 167, 150, 86, 133, 141, 30)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtMayThrowPostCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 11, .m_data = "term_⇓\?_=>_"};
static const lean_object* l_Lean_Fmt_fmtMayThrowPostCond___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtMayThrowPostCond___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtMayThrowPostCond___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Lean_Fmt_fmtMayThrowPostCond___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMayThrowPostCond___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtPostCond___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 110, 135, 113, 195, 226, 80, 101)}};
static const lean_ctor_object l_Lean_Fmt_fmtMayThrowPostCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtMayThrowPostCond___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtMayThrowPostCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 52, 46, 60, 233, 87, 205, 70)}};
static const lean_object* l_Lean_Fmt_fmtMayThrowPostCond___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtMayThrowPostCond___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMayThrowPostCond(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMayThrowPostCond___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "fmtMayThrowPostCond"};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 78, 43, 145, 230, 67, 223, 19)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostCond(lean_object* v_x_8_, lean_object* v_a_9_, lean_object* v_a_10_){
_start:
{
lean_object* v___x_11_; uint8_t v___x_12_; 
v___x_11_ = ((lean_object*)(l_Lean_Fmt_fmtPostCond___closed__3));
lean_inc(v_x_8_);
v___x_12_ = l_Lean_Syntax_isOfKind(v_x_8_, v___x_11_);
if (v___x_12_ == 0)
{
lean_object* v___x_13_; lean_object* v___x_14_; 
lean_dec(v_x_8_);
v___x_13_ = l_Lean_Fmt_Error_partialFormatter;
v___x_14_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_13_);
lean_ctor_set(v___x_14_, 1, v_a_10_);
return v___x_14_;
}
else
{
lean_object* v___x_15_; lean_object* v_lbTk_16_; lean_object* v___x_17_; 
v___x_15_ = lean_unsigned_to_nat(0u);
v_lbTk_16_ = l_Lean_Syntax_getArg(v_x_8_, v___x_15_);
v___x_17_ = l_Lean_Fmt_fmt(v_lbTk_16_, v_a_9_, v_a_10_);
if (lean_ptr_tag(v___x_17_) == 0)
{
lean_object* v_a_18_; lean_object* v_a_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v_handlers_22_; lean_object* v___x_23_; 
v_a_18_ = lean_ctor_get(v___x_17_, 0);
lean_inc(v_a_18_);
v_a_19_ = lean_ctor_get(v___x_17_, 1);
lean_inc(v_a_19_);
lean_dec_ref_known(v___x_17_, 2);
v___x_20_ = lean_unsigned_to_nat(1u);
v___x_21_ = l_Lean_Syntax_getArg(v_x_8_, v___x_20_);
v_handlers_22_ = l_Lean_Syntax_getArgs(v___x_21_);
lean_dec(v___x_21_);
v___x_23_ = l_Lean_Fmt_fmtTSepArray___redArg(v_handlers_22_, v_a_9_, v_a_19_);
if (lean_ptr_tag(v___x_23_) == 0)
{
lean_object* v_a_24_; lean_object* v_a_25_; lean_object* v___x_26_; lean_object* v_rbTk_27_; lean_object* v___x_28_; 
v_a_24_ = lean_ctor_get(v___x_23_, 0);
lean_inc(v_a_24_);
v_a_25_ = lean_ctor_get(v___x_23_, 1);
lean_inc(v_a_25_);
lean_dec_ref_known(v___x_23_, 2);
v___x_26_ = lean_unsigned_to_nat(2u);
v_rbTk_27_ = l_Lean_Syntax_getArg(v_x_8_, v___x_26_);
lean_dec(v_x_8_);
v___x_28_ = l_Lean_Fmt_fmt(v_rbTk_27_, v_a_9_, v_a_25_);
if (lean_ptr_tag(v___x_28_) == 0)
{
lean_object* v_a_29_; lean_object* v_a_30_; lean_object* v___x_32_; uint8_t v_isShared_33_; uint8_t v_isSharedCheck_39_; 
v_a_29_ = lean_ctor_get(v___x_28_, 0);
v_a_30_ = lean_ctor_get(v___x_28_, 1);
v_isSharedCheck_39_ = !lean_is_exclusive(v___x_28_);
if (v_isSharedCheck_39_ == 0)
{
v___x_32_ = v___x_28_;
v_isShared_33_ = v_isSharedCheck_39_;
goto v_resetjp_31_;
}
else
{
lean_inc(v_a_30_);
lean_inc(v_a_29_);
lean_dec(v___x_28_);
v___x_32_ = lean_box(0);
v_isShared_33_ = v_isSharedCheck_39_;
goto v_resetjp_31_;
}
v_resetjp_31_:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_34_ = l_Lean_Fmt_Layouts_metaApplication_Term_ofSepArray___redArg(v_a_24_);
v___x_35_ = l_Lean_Fmt_Layouts_metaApplication(v_a_18_, v___x_34_, v_a_29_);
if (v_isShared_33_ == 0)
{
lean_ctor_set(v___x_32_, 0, v___x_35_);
v___x_37_ = v___x_32_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_38_; 
v_reuseFailAlloc_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_38_, 0, v___x_35_);
lean_ctor_set(v_reuseFailAlloc_38_, 1, v_a_30_);
v___x_37_ = v_reuseFailAlloc_38_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
return v___x_37_;
}
}
}
else
{
lean_dec(v_a_24_);
lean_dec(v_a_18_);
return v___x_28_;
}
}
else
{
lean_object* v_a_40_; lean_object* v_a_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_48_; 
lean_dec(v_a_18_);
lean_dec(v_x_8_);
v_a_40_ = lean_ctor_get(v___x_23_, 0);
v_a_41_ = lean_ctor_get(v___x_23_, 1);
v_isSharedCheck_48_ = !lean_is_exclusive(v___x_23_);
if (v_isSharedCheck_48_ == 0)
{
v___x_43_ = v___x_23_;
v_isShared_44_ = v_isSharedCheck_48_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_a_41_);
lean_inc(v_a_40_);
lean_dec(v___x_23_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_48_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v___x_46_; 
if (v_isShared_44_ == 0)
{
v___x_46_ = v___x_43_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v_a_40_);
lean_ctor_set(v_reuseFailAlloc_47_, 1, v_a_41_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
}
}
else
{
lean_dec(v_x_8_);
return v___x_17_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostCond___boxed(lean_object* v_x_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Lean_Fmt_fmtPostCond(v_x_49_, v_a_50_, v_a_51_);
lean_dec_ref(v_a_50_);
return v_res_52_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1(){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_61_ = l_Lean_Fmt_fmtAttribute;
v___x_62_ = ((lean_object*)(l_Lean_Fmt_fmtPostCond___closed__3));
v___x_63_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___closed__3));
v___x_64_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPostCond___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_61_, v___x_62_, v___x_63_, v___x_64_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___boxed(lean_object* v_a_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1();
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNoThrowPostCond(lean_object* v_x_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_80_ = ((lean_object*)(l_Lean_Fmt_fmtNoThrowPostCond___closed__1));
lean_inc(v_x_77_);
v___x_81_ = l_Lean_Syntax_isOfKind(v_x_77_, v___x_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; 
lean_dec(v_x_77_);
v___x_82_ = l_Lean_Fmt_Error_partialFormatter;
v___x_83_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
lean_ctor_set(v___x_83_, 1, v_a_79_);
return v___x_83_;
}
else
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_84_ = lean_unsigned_to_nat(0u);
v___x_85_ = l_Lean_Syntax_getArg(v_x_77_, v___x_84_);
v___x_86_ = ((lean_object*)(l_Lean_Fmt_fmtNoThrowPostCond___closed__3));
v___x_87_ = l_Lean_Syntax_isOfKind(v___x_85_, v___x_86_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; lean_object* v___x_89_; 
lean_dec(v_x_77_);
v___x_88_ = l_Lean_Fmt_Error_partialFormatter;
v___x_89_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
lean_ctor_set(v___x_89_, 1, v_a_79_);
return v___x_89_;
}
else
{
lean_object* v___x_90_; lean_object* v_noThrowTk_91_; lean_object* v___x_92_; 
v___x_90_ = lean_unsigned_to_nat(1u);
v_noThrowTk_91_ = l_Lean_Syntax_getArg(v_x_77_, v___x_90_);
v___x_92_ = l_Lean_Fmt_fmt(v_noThrowTk_91_, v_a_78_, v_a_79_);
if (lean_ptr_tag(v___x_92_) == 0)
{
lean_object* v_a_93_; lean_object* v_a_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v_xs_97_; lean_object* v___x_98_; 
v_a_93_ = lean_ctor_get(v___x_92_, 0);
lean_inc(v_a_93_);
v_a_94_ = lean_ctor_get(v___x_92_, 1);
lean_inc(v_a_94_);
lean_dec_ref_known(v___x_92_, 2);
v___x_95_ = lean_unsigned_to_nat(2u);
v___x_96_ = l_Lean_Syntax_getArg(v_x_77_, v___x_95_);
v_xs_97_ = l_Lean_Syntax_getArgs(v___x_96_);
lean_dec(v___x_96_);
v___x_98_ = l_Lean_Fmt_fmtArray___redArg(v_xs_97_, v_a_78_, v_a_94_);
if (lean_ptr_tag(v___x_98_) == 0)
{
lean_object* v_a_99_; lean_object* v_a_100_; lean_object* v___x_101_; lean_object* v_arrowTk_102_; lean_object* v___x_103_; 
v_a_99_ = lean_ctor_get(v___x_98_, 0);
lean_inc(v_a_99_);
v_a_100_ = lean_ctor_get(v___x_98_, 1);
lean_inc(v_a_100_);
lean_dec_ref_known(v___x_98_, 2);
v___x_101_ = lean_unsigned_to_nat(3u);
v_arrowTk_102_ = l_Lean_Syntax_getArg(v_x_77_, v___x_101_);
v___x_103_ = l_Lean_Fmt_fmt(v_arrowTk_102_, v_a_78_, v_a_100_);
if (lean_ptr_tag(v___x_103_) == 0)
{
lean_object* v_a_104_; lean_object* v_a_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v_a_104_ = lean_ctor_get(v___x_103_, 0);
lean_inc(v_a_104_);
v_a_105_ = lean_ctor_get(v___x_103_, 1);
lean_inc(v_a_105_);
lean_dec_ref_known(v___x_103_, 2);
v___x_106_ = lean_unsigned_to_nat(4u);
v___x_107_ = l_Lean_Syntax_getArg(v_x_77_, v___x_106_);
lean_dec(v_x_77_);
v___x_108_ = l_Lean_Fmt_fmt(v___x_107_, v_a_78_, v_a_105_);
if (lean_ptr_tag(v___x_108_) == 0)
{
lean_object* v_a_109_; lean_object* v_a_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_121_; 
v_a_109_ = lean_ctor_get(v___x_108_, 0);
v_a_110_ = lean_ctor_get(v___x_108_, 1);
v_isSharedCheck_121_ = !lean_is_exclusive(v___x_108_);
if (v_isSharedCheck_121_ == 0)
{
v___x_112_ = v___x_108_;
v_isShared_113_ = v_isSharedCheck_121_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_a_110_);
lean_inc(v_a_109_);
lean_dec(v___x_108_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_121_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_114_; uint8_t v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_119_; 
v___x_114_ = l_Lean_Fmt_Layouts_fill(v_a_99_);
lean_dec(v_a_99_);
v___x_115_ = 2;
v___x_116_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_93_, v___x_114_, v___x_115_);
v___x_117_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_116_, v_a_104_, v_a_109_, v___x_87_);
if (v_isShared_113_ == 0)
{
lean_ctor_set(v___x_112_, 0, v___x_117_);
v___x_119_ = v___x_112_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v___x_117_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v_a_110_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
return v___x_119_;
}
}
}
else
{
lean_dec(v_a_104_);
lean_dec(v_a_99_);
lean_dec(v_a_93_);
return v___x_108_;
}
}
else
{
lean_dec(v_a_99_);
lean_dec(v_a_93_);
lean_dec(v_x_77_);
return v___x_103_;
}
}
else
{
lean_object* v_a_122_; lean_object* v_a_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_130_; 
lean_dec(v_a_93_);
lean_dec(v_x_77_);
v_a_122_ = lean_ctor_get(v___x_98_, 0);
v_a_123_ = lean_ctor_get(v___x_98_, 1);
v_isSharedCheck_130_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_130_ == 0)
{
v___x_125_ = v___x_98_;
v_isShared_126_ = v_isSharedCheck_130_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_a_123_);
lean_inc(v_a_122_);
lean_dec(v___x_98_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_130_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_128_; 
if (v_isShared_126_ == 0)
{
v___x_128_ = v___x_125_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_a_122_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_a_123_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
}
else
{
lean_dec(v_x_77_);
return v___x_92_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNoThrowPostCond___boxed(lean_object* v_x_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = l_Lean_Fmt_fmtNoThrowPostCond(v_x_131_, v_a_132_, v_a_133_);
lean_dec_ref(v_a_132_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1(){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_141_ = l_Lean_Fmt_fmtAttribute;
v___x_142_ = ((lean_object*)(l_Lean_Fmt_fmtNoThrowPostCond___closed__1));
v___x_143_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___closed__1));
v___x_144_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtNoThrowPostCond___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_141_, v___x_142_, v___x_143_, v___x_144_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___boxed(lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1();
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
return v_res_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMayThrowPostCond(lean_object* v_x_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_157_ = ((lean_object*)(l_Lean_Fmt_fmtMayThrowPostCond___closed__1));
lean_inc(v_x_154_);
v___x_158_ = l_Lean_Syntax_isOfKind(v_x_154_, v___x_157_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; 
lean_dec(v_x_154_);
v___x_159_ = l_Lean_Fmt_Error_partialFormatter;
v___x_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
lean_ctor_set(v___x_160_, 1, v_a_156_);
return v___x_160_;
}
else
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = l_Lean_Syntax_getArg(v_x_154_, v___x_161_);
v___x_163_ = ((lean_object*)(l_Lean_Fmt_fmtNoThrowPostCond___closed__3));
v___x_164_ = l_Lean_Syntax_isOfKind(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; 
lean_dec(v_x_154_);
v___x_165_ = l_Lean_Fmt_Error_partialFormatter;
v___x_166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
lean_ctor_set(v___x_166_, 1, v_a_156_);
return v___x_166_;
}
else
{
lean_object* v___x_167_; lean_object* v_mayThrowTk_168_; lean_object* v___x_169_; 
v___x_167_ = lean_unsigned_to_nat(1u);
v_mayThrowTk_168_ = l_Lean_Syntax_getArg(v_x_154_, v___x_167_);
v___x_169_ = l_Lean_Fmt_fmt(v_mayThrowTk_168_, v_a_155_, v_a_156_);
if (lean_ptr_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; lean_object* v_a_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v_xs_174_; lean_object* v___x_175_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
lean_inc(v_a_170_);
v_a_171_ = lean_ctor_get(v___x_169_, 1);
lean_inc(v_a_171_);
lean_dec_ref_known(v___x_169_, 2);
v___x_172_ = lean_unsigned_to_nat(2u);
v___x_173_ = l_Lean_Syntax_getArg(v_x_154_, v___x_172_);
v_xs_174_ = l_Lean_Syntax_getArgs(v___x_173_);
lean_dec(v___x_173_);
v___x_175_ = l_Lean_Fmt_fmtArray___redArg(v_xs_174_, v_a_155_, v_a_171_);
if (lean_ptr_tag(v___x_175_) == 0)
{
lean_object* v_a_176_; lean_object* v_a_177_; lean_object* v___x_178_; lean_object* v_arrowTk_179_; lean_object* v___x_180_; 
v_a_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_a_176_);
v_a_177_ = lean_ctor_get(v___x_175_, 1);
lean_inc(v_a_177_);
lean_dec_ref_known(v___x_175_, 2);
v___x_178_ = lean_unsigned_to_nat(3u);
v_arrowTk_179_ = l_Lean_Syntax_getArg(v_x_154_, v___x_178_);
v___x_180_ = l_Lean_Fmt_fmt(v_arrowTk_179_, v_a_155_, v_a_177_);
if (lean_ptr_tag(v___x_180_) == 0)
{
lean_object* v_a_181_; lean_object* v_a_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v_a_181_ = lean_ctor_get(v___x_180_, 0);
lean_inc(v_a_181_);
v_a_182_ = lean_ctor_get(v___x_180_, 1);
lean_inc(v_a_182_);
lean_dec_ref_known(v___x_180_, 2);
v___x_183_ = lean_unsigned_to_nat(4u);
v___x_184_ = l_Lean_Syntax_getArg(v_x_154_, v___x_183_);
lean_dec(v_x_154_);
v___x_185_ = l_Lean_Fmt_fmt(v___x_184_, v_a_155_, v_a_182_);
if (lean_ptr_tag(v___x_185_) == 0)
{
lean_object* v_a_186_; lean_object* v_a_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_198_; 
v_a_186_ = lean_ctor_get(v___x_185_, 0);
v_a_187_ = lean_ctor_get(v___x_185_, 1);
v_isSharedCheck_198_ = !lean_is_exclusive(v___x_185_);
if (v_isSharedCheck_198_ == 0)
{
v___x_189_ = v___x_185_;
v_isShared_190_ = v_isSharedCheck_198_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_a_187_);
lean_inc(v_a_186_);
lean_dec(v___x_185_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_198_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_191_; uint8_t v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_191_ = l_Lean_Fmt_Layouts_fill(v_a_176_);
lean_dec(v_a_176_);
v___x_192_ = 2;
v___x_193_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_170_, v___x_191_, v___x_192_);
v___x_194_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_193_, v_a_181_, v_a_186_, v___x_164_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 0, v___x_194_);
v___x_196_ = v___x_189_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_a_187_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
}
else
{
lean_dec(v_a_181_);
lean_dec(v_a_176_);
lean_dec(v_a_170_);
return v___x_185_;
}
}
else
{
lean_dec(v_a_176_);
lean_dec(v_a_170_);
lean_dec(v_x_154_);
return v___x_180_;
}
}
else
{
lean_object* v_a_199_; lean_object* v_a_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_207_; 
lean_dec(v_a_170_);
lean_dec(v_x_154_);
v_a_199_ = lean_ctor_get(v___x_175_, 0);
v_a_200_ = lean_ctor_get(v___x_175_, 1);
v_isSharedCheck_207_ = !lean_is_exclusive(v___x_175_);
if (v_isSharedCheck_207_ == 0)
{
v___x_202_ = v___x_175_;
v_isShared_203_ = v_isSharedCheck_207_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_a_200_);
lean_inc(v_a_199_);
lean_dec(v___x_175_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_207_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_205_; 
if (v_isShared_203_ == 0)
{
v___x_205_ = v___x_202_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_a_199_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_a_200_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
else
{
lean_dec(v_x_154_);
return v___x_169_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtMayThrowPostCond___boxed(lean_object* v_x_208_, lean_object* v_a_209_, lean_object* v_a_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_Lean_Fmt_fmtMayThrowPostCond(v_x_208_, v_a_209_, v_a_210_);
lean_dec_ref(v_a_209_);
return v_res_211_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1(){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_218_ = l_Lean_Fmt_fmtAttribute;
v___x_219_ = ((lean_object*)(l_Lean_Fmt_fmtMayThrowPostCond___closed__1));
v___x_220_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___closed__1));
v___x_221_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtMayThrowPostCond___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_218_, v___x_219_, v___x_220_, v___x_221_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___boxed(lean_object* v_a_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1();
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
return v_res_225_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Std_Do_PostCond(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtPostCond___regBuiltin_Lean_Fmt_fmtPostCond__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtNoThrowPostCond___regBuiltin_Lean_Fmt_fmtNoThrowPostCond__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Std_Do_PostCond_0__Lean_Fmt_fmtMayThrowPostCond___regBuiltin_Lean_Fmt_fmtMayThrowPostCond__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Std_Do_PostCond(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Std_Do_PostCond(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Std_Do_PostCond(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Std_Do_PostCond(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Std_Do_PostCond(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Do_PostCond(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Std_Do_PostCond(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Std_Do_PostCond(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Std_Do_PostCond(builtin);
}
#ifdef __cplusplus
}
#endif
