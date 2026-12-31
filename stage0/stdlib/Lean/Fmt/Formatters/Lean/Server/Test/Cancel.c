// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Server.Test.Cancel
// Imports: public import Lean.Fmt.FmtM.Basic meta import Lean.Server.Test.Cancel import Init.Data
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
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Server"};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Test"};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Cancel"};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "commandWait_for_cancel_once_command_"};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(15, 90, 51, 119, 206, 46, 163, 7)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 99, 52, 168, 19, 159, 18, 198)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__4_value),LEAN_SCALAR_PTR_LITERAL(226, 229, 56, 152, 161, 65, 10, 140)}};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5_value;
static const lean_string_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__6_value;
static const lean_ctor_object l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__6_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "fmtWaitForCancelOnceCommand"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(71, 226, 68, 208, 100, 207, 88, 82)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWaitForTestTask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "tacticWait_for_test_task_"};
static const lean_object* l_Lean_Fmt_fmtWaitForTestTask___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(15, 90, 51, 119, 206, 46, 163, 7)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 99, 52, 168, 19, 159, 18, 198)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForTestTask___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 241, 171, 98, 172, 75, 180, 122)}};
static const lean_object* l_Lean_Fmt_fmtWaitForTestTask___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtWaitForTestTask___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Fmt_fmtWaitForTestTask___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtWaitForTestTask___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Fmt_fmtWaitForTestTask___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtWaitForTestTask___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForTestTask(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForTestTask___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtWaitForTestTask"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 47, 116, 169, 122, 137, 145, 135)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWaitForSync___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "tacticWait_for_sync_"};
static const lean_object* l_Lean_Fmt_fmtWaitForSync___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWaitForSync___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(15, 90, 51, 119, 206, 46, 163, 7)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 99, 52, 168, 19, 159, 18, 198)}};
static const lean_ctor_object l_Lean_Fmt_fmtWaitForSync___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWaitForSync___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtWaitForSync___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 215, 46, 16, 187, 62, 147, 151)}};
static const lean_object* l_Lean_Fmt_fmtWaitForSync___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWaitForSync___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForSync(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForSync___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtWaitForSync"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(32, 206, 52, 170, 62, 46, 88, 134)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBlockUntilCancelled___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "tacticBlock_until_cancelled_"};
static const lean_object* l_Lean_Fmt_fmtBlockUntilCancelled___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBlockUntilCancelled___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 1, 140, 35, 91, 244, 83, 213)}};
static const lean_ctor_object l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__2_value),LEAN_SCALAR_PTR_LITERAL(15, 90, 51, 119, 206, 46, 163, 7)}};
static const lean_ctor_object l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 99, 52, 168, 19, 159, 18, 198)}};
static const lean_ctor_object l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value_aux_3),((lean_object*)&l_Lean_Fmt_fmtBlockUntilCancelled___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 22, 208, 150, 242, 79, 233, 148)}};
static const lean_object* l_Lean_Fmt_fmtBlockUntilCancelled___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBlockUntilCancelled___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBlockUntilCancelled(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBlockUntilCancelled___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "fmtBlockUntilCancelled"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 36, 177, 253, 84, 78, 182, 113)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand(lean_object* v_x_15_, lean_object* v_a_16_, lean_object* v_a_17_){
_start:
{
lean_object* v___x_18_; uint8_t v___x_19_; 
v___x_18_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5));
lean_inc(v_x_15_);
v___x_19_ = l_Lean_Syntax_isOfKind(v_x_15_, v___x_18_);
if (v___x_19_ == 0)
{
lean_object* v___x_20_; lean_object* v___x_21_; 
lean_dec(v_x_15_);
v___x_20_ = l_Lean_Fmt_Error_partialFormatter;
v___x_21_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
lean_ctor_set(v___x_21_, 1, v_a_17_);
return v___x_21_;
}
else
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v___x_25_; 
v___x_22_ = lean_unsigned_to_nat(1u);
v___x_23_ = l_Lean_Syntax_getArg(v_x_15_, v___x_22_);
v___x_24_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__7));
lean_inc(v___x_23_);
v___x_25_ = l_Lean_Syntax_isOfKind(v___x_23_, v___x_24_);
if (v___x_25_ == 0)
{
lean_object* v___x_26_; lean_object* v___x_27_; 
lean_dec(v___x_23_);
lean_dec(v_x_15_);
v___x_26_ = l_Lean_Fmt_Error_partialFormatter;
v___x_27_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
lean_ctor_set(v___x_27_, 1, v_a_17_);
return v___x_27_;
}
else
{
lean_object* v___x_28_; lean_object* v_waitTk_29_; lean_object* v___x_30_; 
v___x_28_ = lean_unsigned_to_nat(0u);
v_waitTk_29_ = l_Lean_Syntax_getArg(v_x_15_, v___x_28_);
lean_dec(v_x_15_);
v___x_30_ = l_Lean_Fmt_fmt(v_waitTk_29_, v_a_16_, v_a_17_);
if (lean_ptr_tag(v___x_30_) == 0)
{
lean_object* v_a_31_; lean_object* v_a_32_; lean_object* v___x_33_; 
v_a_31_ = lean_ctor_get(v___x_30_, 0);
lean_inc(v_a_31_);
v_a_32_ = lean_ctor_get(v___x_30_, 1);
lean_inc(v_a_32_);
lean_dec_ref_known(v___x_30_, 2);
v___x_33_ = l_Lean_Fmt_fmt(v___x_23_, v_a_16_, v_a_32_);
if (lean_ptr_tag(v___x_33_) == 0)
{
lean_object* v_a_34_; lean_object* v_a_35_; lean_object* v___x_37_; uint8_t v_isShared_38_; uint8_t v_isSharedCheck_49_; 
v_a_34_ = lean_ctor_get(v___x_33_, 0);
v_a_35_ = lean_ctor_get(v___x_33_, 1);
v_isSharedCheck_49_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_49_ == 0)
{
v___x_37_ = v___x_33_;
v_isShared_38_ = v_isSharedCheck_49_;
goto v_resetjp_36_;
}
else
{
lean_inc(v_a_35_);
lean_inc(v_a_34_);
lean_dec(v___x_33_);
v___x_37_ = lean_box(0);
v_isShared_38_ = v_isSharedCheck_49_;
goto v_resetjp_36_;
}
v_resetjp_36_:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_47_; 
v___x_39_ = lean_unsigned_to_nat(2u);
v___x_40_ = lean_mk_empty_array_with_capacity(v___x_39_);
v___x_41_ = lean_array_push(v___x_40_, v_a_31_);
v___x_42_ = lean_array_push(v___x_41_, v_a_34_);
v___x_43_ = 0;
v___x_44_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_44_, 0, v___x_25_);
lean_ctor_set_uint8(v___x_44_, 1, v___x_43_);
lean_ctor_set_uint8(v___x_44_, 2, v___x_43_);
lean_ctor_set_uint8(v___x_44_, 3, v___x_43_);
v___x_45_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_42_, v___x_44_);
if (v_isShared_38_ == 0)
{
lean_ctor_set(v___x_37_, 0, v___x_45_);
v___x_47_ = v___x_37_;
goto v_reusejp_46_;
}
else
{
lean_object* v_reuseFailAlloc_48_; 
v_reuseFailAlloc_48_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_48_, 0, v___x_45_);
lean_ctor_set(v_reuseFailAlloc_48_, 1, v_a_35_);
v___x_47_ = v_reuseFailAlloc_48_;
goto v_reusejp_46_;
}
v_reusejp_46_:
{
return v___x_47_;
}
}
}
else
{
lean_dec(v_a_31_);
return v___x_33_;
}
}
else
{
lean_dec(v___x_23_);
return v___x_30_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForCancelOnceCommand___boxed(lean_object* v_x_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l_Lean_Fmt_fmtWaitForCancelOnceCommand(v_x_50_, v_a_51_, v_a_52_);
lean_dec_ref(v_a_51_);
return v_res_53_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1(){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_61_ = l_Lean_Fmt_fmtAttribute;
v___x_62_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForCancelOnceCommand___closed__5));
v___x_63_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___closed__2));
v___x_64_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtWaitForCancelOnceCommand___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_61_, v___x_62_, v___x_63_, v___x_64_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___boxed(lean_object* v_a_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1();
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForTestTask(lean_object* v_x_79_, lean_object* v_a_80_, lean_object* v_a_81_){
_start:
{
lean_object* v___x_82_; uint8_t v___x_83_; 
v___x_82_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForTestTask___closed__1));
lean_inc(v_x_79_);
v___x_83_ = l_Lean_Syntax_isOfKind(v_x_79_, v___x_82_);
if (v___x_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_85_; 
lean_dec(v_x_79_);
v___x_84_ = l_Lean_Fmt_Error_partialFormatter;
v___x_85_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v_a_81_);
return v___x_85_;
}
else
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; uint8_t v___x_89_; 
v___x_86_ = lean_unsigned_to_nat(1u);
v___x_87_ = l_Lean_Syntax_getArg(v_x_79_, v___x_86_);
v___x_88_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForTestTask___closed__3));
lean_inc(v___x_87_);
v___x_89_ = l_Lean_Syntax_isOfKind(v___x_87_, v___x_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; 
lean_dec(v___x_87_);
lean_dec(v_x_79_);
v___x_90_ = l_Lean_Fmt_Error_partialFormatter;
v___x_91_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
lean_ctor_set(v___x_91_, 1, v_a_81_);
return v___x_91_;
}
else
{
lean_object* v___x_92_; lean_object* v_waitTk_93_; lean_object* v___x_94_; 
v___x_92_ = lean_unsigned_to_nat(0u);
v_waitTk_93_ = l_Lean_Syntax_getArg(v_x_79_, v___x_92_);
lean_dec(v_x_79_);
v___x_94_ = l_Lean_Fmt_fmt(v_waitTk_93_, v_a_80_, v_a_81_);
if (lean_ptr_tag(v___x_94_) == 0)
{
lean_object* v_a_95_; lean_object* v_a_96_; lean_object* v___x_97_; 
v_a_95_ = lean_ctor_get(v___x_94_, 0);
lean_inc(v_a_95_);
v_a_96_ = lean_ctor_get(v___x_94_, 1);
lean_inc(v_a_96_);
lean_dec_ref_known(v___x_94_, 2);
v___x_97_ = l_Lean_Fmt_fmt(v___x_87_, v_a_80_, v_a_96_);
if (lean_ptr_tag(v___x_97_) == 0)
{
lean_object* v_a_98_; lean_object* v_a_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_113_; 
v_a_98_ = lean_ctor_get(v___x_97_, 0);
v_a_99_ = lean_ctor_get(v___x_97_, 1);
v_isSharedCheck_113_ = !lean_is_exclusive(v___x_97_);
if (v_isSharedCheck_113_ == 0)
{
v___x_101_ = v___x_97_;
v_isShared_102_ = v_isSharedCheck_113_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_a_99_);
lean_inc(v_a_98_);
lean_dec(v___x_97_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_113_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_111_; 
v___x_103_ = lean_unsigned_to_nat(2u);
v___x_104_ = lean_mk_empty_array_with_capacity(v___x_103_);
v___x_105_ = lean_array_push(v___x_104_, v_a_95_);
v___x_106_ = lean_array_push(v___x_105_, v_a_98_);
v___x_107_ = 0;
v___x_108_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_108_, 0, v___x_89_);
lean_ctor_set_uint8(v___x_108_, 1, v___x_107_);
lean_ctor_set_uint8(v___x_108_, 2, v___x_107_);
lean_ctor_set_uint8(v___x_108_, 3, v___x_107_);
v___x_109_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_106_, v___x_108_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 0, v___x_109_);
v___x_111_ = v___x_101_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v___x_109_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v_a_99_);
v___x_111_ = v_reuseFailAlloc_112_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
return v___x_111_;
}
}
}
else
{
lean_dec(v_a_95_);
return v___x_97_;
}
}
else
{
lean_dec(v___x_87_);
return v___x_94_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForTestTask___boxed(lean_object* v_x_114_, lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_Lean_Fmt_fmtWaitForTestTask(v_x_114_, v_a_115_, v_a_116_);
lean_dec_ref(v_a_115_);
return v_res_117_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1(){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_124_ = l_Lean_Fmt_fmtAttribute;
v___x_125_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForTestTask___closed__1));
v___x_126_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___closed__1));
v___x_127_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtWaitForTestTask___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_124_, v___x_125_, v___x_126_, v___x_127_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___boxed(lean_object* v_a_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1();
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForSync(lean_object* v_x_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_142_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForSync___closed__1));
lean_inc(v_x_139_);
v___x_143_ = l_Lean_Syntax_isOfKind(v_x_139_, v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; 
lean_dec(v_x_139_);
v___x_144_ = l_Lean_Fmt_Error_partialFormatter;
v___x_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
lean_ctor_set(v___x_145_, 1, v_a_141_);
return v___x_145_;
}
else
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; 
v___x_146_ = lean_unsigned_to_nat(1u);
v___x_147_ = l_Lean_Syntax_getArg(v_x_139_, v___x_146_);
v___x_148_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForTestTask___closed__3));
lean_inc(v___x_147_);
v___x_149_ = l_Lean_Syntax_isOfKind(v___x_147_, v___x_148_);
if (v___x_149_ == 0)
{
lean_object* v___x_150_; lean_object* v___x_151_; 
lean_dec(v___x_147_);
lean_dec(v_x_139_);
v___x_150_ = l_Lean_Fmt_Error_partialFormatter;
v___x_151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
lean_ctor_set(v___x_151_, 1, v_a_141_);
return v___x_151_;
}
else
{
lean_object* v___x_152_; lean_object* v_waitTk_153_; lean_object* v___x_154_; 
v___x_152_ = lean_unsigned_to_nat(0u);
v_waitTk_153_ = l_Lean_Syntax_getArg(v_x_139_, v___x_152_);
lean_dec(v_x_139_);
v___x_154_ = l_Lean_Fmt_fmt(v_waitTk_153_, v_a_140_, v_a_141_);
if (lean_ptr_tag(v___x_154_) == 0)
{
lean_object* v_a_155_; lean_object* v_a_156_; lean_object* v___x_157_; 
v_a_155_ = lean_ctor_get(v___x_154_, 0);
lean_inc(v_a_155_);
v_a_156_ = lean_ctor_get(v___x_154_, 1);
lean_inc(v_a_156_);
lean_dec_ref_known(v___x_154_, 2);
v___x_157_ = l_Lean_Fmt_fmt(v___x_147_, v_a_140_, v_a_156_);
if (lean_ptr_tag(v___x_157_) == 0)
{
lean_object* v_a_158_; lean_object* v_a_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_173_; 
v_a_158_ = lean_ctor_get(v___x_157_, 0);
v_a_159_ = lean_ctor_get(v___x_157_, 1);
v_isSharedCheck_173_ = !lean_is_exclusive(v___x_157_);
if (v_isSharedCheck_173_ == 0)
{
v___x_161_ = v___x_157_;
v_isShared_162_ = v_isSharedCheck_173_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_a_159_);
lean_inc(v_a_158_);
lean_dec(v___x_157_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_173_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_163_ = lean_unsigned_to_nat(2u);
v___x_164_ = lean_mk_empty_array_with_capacity(v___x_163_);
v___x_165_ = lean_array_push(v___x_164_, v_a_155_);
v___x_166_ = lean_array_push(v___x_165_, v_a_158_);
v___x_167_ = 0;
v___x_168_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_168_, 0, v___x_149_);
lean_ctor_set_uint8(v___x_168_, 1, v___x_167_);
lean_ctor_set_uint8(v___x_168_, 2, v___x_167_);
lean_ctor_set_uint8(v___x_168_, 3, v___x_167_);
v___x_169_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_166_, v___x_168_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 0, v___x_169_);
v___x_171_ = v___x_161_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_169_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_a_159_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
else
{
lean_dec(v_a_155_);
return v___x_157_;
}
}
else
{
lean_dec(v___x_147_);
return v___x_154_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWaitForSync___boxed(lean_object* v_x_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_Fmt_fmtWaitForSync(v_x_174_, v_a_175_, v_a_176_);
lean_dec_ref(v_a_175_);
return v_res_177_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1(){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_184_ = l_Lean_Fmt_fmtAttribute;
v___x_185_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForSync___closed__1));
v___x_186_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___closed__1));
v___x_187_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtWaitForSync___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_184_, v___x_185_, v___x_186_, v___x_187_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___boxed(lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1();
v_res_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_191_, 0, _res.v0);
}
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBlockUntilCancelled(lean_object* v_x_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v___x_202_; uint8_t v___x_203_; 
v___x_202_ = ((lean_object*)(l_Lean_Fmt_fmtBlockUntilCancelled___closed__1));
lean_inc(v_x_199_);
v___x_203_ = l_Lean_Syntax_isOfKind(v_x_199_, v___x_202_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; 
lean_dec(v_x_199_);
v___x_204_ = l_Lean_Fmt_Error_partialFormatter;
v___x_205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v_a_201_);
return v___x_205_;
}
else
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_206_ = lean_unsigned_to_nat(1u);
v___x_207_ = l_Lean_Syntax_getArg(v_x_199_, v___x_206_);
v___x_208_ = ((lean_object*)(l_Lean_Fmt_fmtWaitForTestTask___closed__3));
lean_inc(v___x_207_);
v___x_209_ = l_Lean_Syntax_isOfKind(v___x_207_, v___x_208_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; lean_object* v___x_211_; 
lean_dec(v___x_207_);
lean_dec(v_x_199_);
v___x_210_ = l_Lean_Fmt_Error_partialFormatter;
v___x_211_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
lean_ctor_set(v___x_211_, 1, v_a_201_);
return v___x_211_;
}
else
{
lean_object* v___x_212_; lean_object* v_blockTk_213_; lean_object* v___x_214_; 
v___x_212_ = lean_unsigned_to_nat(0u);
v_blockTk_213_ = l_Lean_Syntax_getArg(v_x_199_, v___x_212_);
lean_dec(v_x_199_);
v___x_214_ = l_Lean_Fmt_fmt(v_blockTk_213_, v_a_200_, v_a_201_);
if (lean_ptr_tag(v___x_214_) == 0)
{
lean_object* v_a_215_; lean_object* v_a_216_; lean_object* v___x_217_; 
v_a_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_a_215_);
v_a_216_ = lean_ctor_get(v___x_214_, 1);
lean_inc(v_a_216_);
lean_dec_ref_known(v___x_214_, 2);
v___x_217_ = l_Lean_Fmt_fmt(v___x_207_, v_a_200_, v_a_216_);
if (lean_ptr_tag(v___x_217_) == 0)
{
lean_object* v_a_218_; lean_object* v_a_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_233_; 
v_a_218_ = lean_ctor_get(v___x_217_, 0);
v_a_219_ = lean_ctor_get(v___x_217_, 1);
v_isSharedCheck_233_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_233_ == 0)
{
v___x_221_ = v___x_217_;
v_isShared_222_ = v_isSharedCheck_233_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_a_219_);
lean_inc(v_a_218_);
lean_dec(v___x_217_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_233_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_231_; 
v___x_223_ = lean_unsigned_to_nat(2u);
v___x_224_ = lean_mk_empty_array_with_capacity(v___x_223_);
v___x_225_ = lean_array_push(v___x_224_, v_a_215_);
v___x_226_ = lean_array_push(v___x_225_, v_a_218_);
v___x_227_ = 0;
v___x_228_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_228_, 0, v___x_209_);
lean_ctor_set_uint8(v___x_228_, 1, v___x_227_);
lean_ctor_set_uint8(v___x_228_, 2, v___x_227_);
lean_ctor_set_uint8(v___x_228_, 3, v___x_227_);
v___x_229_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_226_, v___x_228_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 0, v___x_229_);
v___x_231_ = v___x_221_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_a_219_);
v___x_231_ = v_reuseFailAlloc_232_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
return v___x_231_;
}
}
}
else
{
lean_dec(v_a_215_);
return v___x_217_;
}
}
else
{
lean_dec(v___x_207_);
return v___x_214_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBlockUntilCancelled___boxed(lean_object* v_x_234_, lean_object* v_a_235_, lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l_Lean_Fmt_fmtBlockUntilCancelled(v_x_234_, v_a_235_, v_a_236_);
lean_dec_ref(v_a_235_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1(){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_244_ = l_Lean_Fmt_fmtAttribute;
v___x_245_ = ((lean_object*)(l_Lean_Fmt_fmtBlockUntilCancelled___closed__1));
v___x_246_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___closed__1));
v___x_247_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBlockUntilCancelled___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_244_, v___x_245_, v___x_246_, v___x_247_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___boxed(lean_object* v_a_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1();
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
return v_res_251_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Server_Test_Cancel(uint8_t builtin) {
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
res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForCancelOnceCommand___regBuiltin_Lean_Fmt_fmtWaitForCancelOnceCommand__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForTestTask___regBuiltin_Lean_Fmt_fmtWaitForTestTask__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtWaitForSync___regBuiltin_Lean_Fmt_fmtWaitForSync__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Server_Test_Cancel_0__Lean_Fmt_fmtBlockUntilCancelled___regBuiltin_Lean_Fmt_fmtBlockUntilCancelled__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Server_Test_Cancel(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Server_Test_Cancel(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Server_Test_Cancel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Server_Test_Cancel(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Server_Test_Cancel(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Test_Cancel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Server_Test_Cancel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Server_Test_Cancel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Server_Test_Cancel(builtin);
}
#ifdef __cplusplus
}
#endif
