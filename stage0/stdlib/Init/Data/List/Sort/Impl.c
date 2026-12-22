// Lean compiler output
// Module: Init.Data.List.Sort.Impl
// Imports: import all Init.Data.List.Sort.Basic public import Init.Data.List.Sort.Basic import Init.Data.List.Sort.Lemmas import Init.Data.Nat.Internal.Linear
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_List_MergeSort_Internal_splitInTwo___redArg(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_List_reverseAux___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeTR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeTR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevAt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevAt(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__2 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__2_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__3 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__3_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value_aux_0),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value_aux_1),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value_aux_2),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4_value;
static const lean_array_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__6 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__6_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value_aux_0),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value_aux_1),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value_aux_2),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__8 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__8_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__10 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__10_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value_aux_0),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value_aux_1),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value_aux_2),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11_value;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__14 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__14_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__15 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__15_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value_aux_0),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value_aux_1),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value_aux_2),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(249, 155, 133, 242, 71, 132, 191, 97)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16_value;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basicFun"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__19 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__19_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value_aux_0),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value_aux_1),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value_aux_2),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__19_value),LEAN_SCALAR_PTR_LITERAL(209, 134, 40, 160, 122, 195, 31, 223)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__21 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__21_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__21_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__22 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__22_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__21_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__23 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__23_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__22_value),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__23_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__24 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__24_value;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "b"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__26 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__26_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__26_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__27 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__27_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__26_value),LEAN_SCALAR_PTR_LITERAL(47, 22, 244, 233, 226, 169, 241, 142)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__28 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__28_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__27_value),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__28_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__29 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__29_value;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9_value),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5_value)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__33 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__33_value;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__35 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__35_value;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_≤_"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__38 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__38_value;
static const lean_ctor_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__38_value),LEAN_SCALAR_PTR_LITERAL(111, 3, 61, 112, 38, 138, 106, 121)}};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__39 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__39_value;
static const lean_string_object l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "≤"};
static const lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__40 = (const lean_object*)&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__40_value;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55;
static lean_once_cell_t l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56;
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go___redArg(lean_object* v_le_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_){
_start:
{
if (lean_obj_tag(v_a_2_) == 0)
{
lean_object* v___x_5_; 
lean_dec_ref(v_le_1_);
v___x_5_ = l_List_reverseAux___redArg(v_a_4_, v_a_3_);
return v___x_5_;
}
else
{
if (lean_obj_tag(v_a_3_) == 0)
{
lean_object* v___x_6_; 
lean_dec_ref(v_le_1_);
v___x_6_ = l_List_reverseAux___redArg(v_a_4_, v_a_2_);
return v___x_6_;
}
else
{
lean_object* v_head_7_; lean_object* v_tail_8_; lean_object* v_head_9_; lean_object* v_tail_10_; lean_object* v___x_11_; uint8_t v___x_12_; 
v_head_7_ = lean_ctor_get(v_a_2_, 0);
v_tail_8_ = lean_ctor_get(v_a_2_, 1);
v_head_9_ = lean_ctor_get(v_a_3_, 0);
v_tail_10_ = lean_ctor_get(v_a_3_, 1);
lean_inc_ref(v_le_1_);
lean_inc(v_head_9_);
lean_inc(v_head_7_);
v___x_11_ = lean_apply_2(v_le_1_, v_head_7_, v_head_9_);
v___x_12_ = lean_unbox(v___x_11_);
if (v___x_12_ == 0)
{
lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_20_; 
lean_inc(v_tail_10_);
lean_inc(v_head_9_);
v_isSharedCheck_20_ = !lean_is_exclusive(v_a_3_);
if (v_isSharedCheck_20_ == 0)
{
lean_object* v_unused_21_; lean_object* v_unused_22_; 
v_unused_21_ = lean_ctor_get(v_a_3_, 1);
lean_dec(v_unused_21_);
v_unused_22_ = lean_ctor_get(v_a_3_, 0);
lean_dec(v_unused_22_);
v___x_14_ = v_a_3_;
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
else
{
lean_dec(v_a_3_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_20_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___x_17_; 
if (v_isShared_15_ == 0)
{
lean_ctor_set(v___x_14_, 1, v_a_4_);
v___x_17_ = v___x_14_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v_head_9_);
lean_ctor_set(v_reuseFailAlloc_19_, 1, v_a_4_);
v___x_17_ = v_reuseFailAlloc_19_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
v_a_3_ = v_tail_10_;
v_a_4_ = v___x_17_;
goto _start;
}
}
}
else
{
lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_30_; 
lean_inc(v_tail_8_);
lean_inc(v_head_7_);
v_isSharedCheck_30_ = !lean_is_exclusive(v_a_2_);
if (v_isSharedCheck_30_ == 0)
{
lean_object* v_unused_31_; lean_object* v_unused_32_; 
v_unused_31_ = lean_ctor_get(v_a_2_, 1);
lean_dec(v_unused_31_);
v_unused_32_ = lean_ctor_get(v_a_2_, 0);
lean_dec(v_unused_32_);
v___x_24_ = v_a_2_;
v_isShared_25_ = v_isSharedCheck_30_;
goto v_resetjp_23_;
}
else
{
lean_dec(v_a_2_);
v___x_24_ = lean_box(0);
v_isShared_25_ = v_isSharedCheck_30_;
goto v_resetjp_23_;
}
v_resetjp_23_:
{
lean_object* v___x_27_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 1, v_a_4_);
v___x_27_ = v___x_24_;
goto v_reusejp_26_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v_head_7_);
lean_ctor_set(v_reuseFailAlloc_29_, 1, v_a_4_);
v___x_27_ = v_reuseFailAlloc_29_;
goto v_reusejp_26_;
}
v_reusejp_26_:
{
v_a_2_ = v_tail_8_;
v_a_4_ = v___x_27_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go(lean_object* v_00_u03b1_33_, lean_object* v_le_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go___redArg(v_le_34_, v_a_35_, v_a_36_, v_a_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeTR___redArg(lean_object* v_l_u2081_39_, lean_object* v_l_u2082_40_, lean_object* v_le_41_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = lean_box(0);
v___x_43_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go___redArg(v_le_41_, v_l_u2081_39_, v_l_u2082_40_, v___x_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeTR(lean_object* v_00_u03b1_44_, lean_object* v_l_u2081_45_, lean_object* v_l_u2082_46_, lean_object* v_le_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_List_MergeSort_Internal_mergeTR___redArg(v_l_u2081_45_, v_l_u2082_46_, v_le_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg(lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
if (lean_obj_tag(v_a_49_) == 0)
{
lean_object* v___x_52_; 
lean_dec(v_a_50_);
v___x_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_52_, 0, v_a_51_);
lean_ctor_set(v___x_52_, 1, v_a_49_);
return v___x_52_;
}
else
{
lean_object* v_head_53_; lean_object* v_tail_54_; lean_object* v_zero_55_; uint8_t v_isZero_56_; 
v_head_53_ = lean_ctor_get(v_a_49_, 0);
v_tail_54_ = lean_ctor_get(v_a_49_, 1);
v_zero_55_ = lean_unsigned_to_nat(0u);
v_isZero_56_ = lean_nat_dec_eq(v_a_50_, v_zero_55_);
if (v_isZero_56_ == 1)
{
lean_object* v___x_57_; 
lean_dec(v_a_50_);
v___x_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_57_, 0, v_a_51_);
lean_ctor_set(v___x_57_, 1, v_a_49_);
return v___x_57_;
}
else
{
lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_67_; 
lean_inc(v_tail_54_);
lean_inc(v_head_53_);
v_isSharedCheck_67_ = !lean_is_exclusive(v_a_49_);
if (v_isSharedCheck_67_ == 0)
{
lean_object* v_unused_68_; lean_object* v_unused_69_; 
v_unused_68_ = lean_ctor_get(v_a_49_, 1);
lean_dec(v_unused_68_);
v_unused_69_ = lean_ctor_get(v_a_49_, 0);
lean_dec(v_unused_69_);
v___x_59_ = v_a_49_;
v_isShared_60_ = v_isSharedCheck_67_;
goto v_resetjp_58_;
}
else
{
lean_dec(v_a_49_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_67_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v_one_61_; lean_object* v_n_62_; lean_object* v___x_64_; 
v_one_61_ = lean_unsigned_to_nat(1u);
v_n_62_ = lean_nat_sub(v_a_50_, v_one_61_);
lean_dec(v_a_50_);
if (v_isShared_60_ == 0)
{
lean_ctor_set(v___x_59_, 1, v_a_51_);
v___x_64_ = v___x_59_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_66_; 
v_reuseFailAlloc_66_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_66_, 0, v_head_53_);
lean_ctor_set(v_reuseFailAlloc_66_, 1, v_a_51_);
v___x_64_ = v_reuseFailAlloc_66_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
v_a_49_ = v_tail_54_;
v_a_50_ = v_n_62_;
v_a_51_ = v___x_64_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go(lean_object* v_00_u03b1_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg(v_a_71_, v_a_72_, v_a_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevAt___redArg(lean_object* v_n_75_, lean_object* v_l_76_){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_77_ = lean_box(0);
v___x_78_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg(v_l_76_, v_n_75_, v___x_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevAt(lean_object* v_00_u03b1_79_, lean_object* v_n_80_, lean_object* v_l_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_List_MergeSort_Internal_splitRevAt___redArg(v_n_80_, v_l_81_);
return v___x_82_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__10));
v___x_110_ = l_Lean_mkAtom(v___x_109_);
return v___x_110_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_111_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12);
v___x_112_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_113_ = lean_array_push(v___x_112_, v___x_111_);
return v___x_113_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__15));
v___x_122_ = l_Lean_mkAtom(v___x_121_);
return v___x_122_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17);
v___x_124_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_125_ = lean_array_push(v___x_124_, v___x_123_);
return v___x_125_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25(void){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_144_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__24));
v___x_145_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_146_ = lean_array_push(v___x_145_, v___x_144_);
return v___x_146_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30(void){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_159_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__29));
v___x_160_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25);
v___x_161_ = lean_array_push(v___x_160_, v___x_159_);
return v___x_161_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31(void){
_start:
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_162_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30);
v___x_163_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9));
v___x_164_ = lean_box(2);
v___x_165_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
lean_ctor_set(v___x_165_, 1, v___x_163_);
lean_ctor_set(v___x_165_, 2, v___x_162_);
return v___x_165_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32(void){
_start:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_166_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31);
v___x_167_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_168_ = lean_array_push(v___x_167_, v___x_166_);
return v___x_168_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34(void){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_173_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__33));
v___x_174_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32);
v___x_175_ = lean_array_push(v___x_174_, v___x_173_);
return v___x_175_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36(void){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__35));
v___x_178_ = l_Lean_mkAtom(v___x_177_);
return v___x_178_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_179_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36);
v___x_180_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34);
v___x_181_ = lean_array_push(v___x_180_, v___x_179_);
return v___x_181_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__40));
v___x_187_ = l_Lean_mkAtom(v___x_186_);
return v___x_187_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42(void){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_188_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41);
v___x_189_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25);
v___x_190_ = lean_array_push(v___x_189_, v___x_188_);
return v___x_190_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_191_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__29));
v___x_192_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42);
v___x_193_ = lean_array_push(v___x_192_, v___x_191_);
return v___x_193_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44(void){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_194_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43);
v___x_195_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__39));
v___x_196_ = lean_box(2);
v___x_197_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_197_, 0, v___x_196_);
lean_ctor_set(v___x_197_, 1, v___x_195_);
lean_ctor_set(v___x_197_, 2, v___x_194_);
return v___x_197_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_198_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44);
v___x_199_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37);
v___x_200_ = lean_array_push(v___x_199_, v___x_198_);
return v___x_200_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_201_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45);
v___x_202_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20));
v___x_203_ = lean_box(2);
v___x_204_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_204_, 0, v___x_203_);
lean_ctor_set(v___x_204_, 1, v___x_202_);
lean_ctor_set(v___x_204_, 2, v___x_201_);
return v___x_204_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_205_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46);
v___x_206_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18);
v___x_207_ = lean_array_push(v___x_206_, v___x_205_);
return v___x_207_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48(void){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_208_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47);
v___x_209_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16));
v___x_210_ = lean_box(2);
v___x_211_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_211_, 0, v___x_210_);
lean_ctor_set(v___x_211_, 1, v___x_209_);
lean_ctor_set(v___x_211_, 2, v___x_208_);
return v___x_211_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49(void){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_212_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48);
v___x_213_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13);
v___x_214_ = lean_array_push(v___x_213_, v___x_212_);
return v___x_214_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50(void){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_215_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49);
v___x_216_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11));
v___x_217_ = lean_box(2);
v___x_218_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_218_, 0, v___x_217_);
lean_ctor_set(v___x_218_, 1, v___x_216_);
lean_ctor_set(v___x_218_, 2, v___x_215_);
return v___x_218_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_219_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50);
v___x_220_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_221_ = lean_array_push(v___x_220_, v___x_219_);
return v___x_221_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_222_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51);
v___x_223_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9));
v___x_224_ = lean_box(2);
v___x_225_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___x_223_);
lean_ctor_set(v___x_225_, 2, v___x_222_);
return v___x_225_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52);
v___x_227_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_228_ = lean_array_push(v___x_227_, v___x_226_);
return v___x_228_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_229_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53);
v___x_230_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7));
v___x_231_ = lean_box(2);
v___x_232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
lean_ctor_set(v___x_232_, 1, v___x_230_);
lean_ctor_set(v___x_232_, 2, v___x_229_);
return v___x_232_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_233_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54);
v___x_234_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_235_ = lean_array_push(v___x_234_, v___x_233_);
return v___x_235_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_236_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55);
v___x_237_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4));
v___x_238_ = lean_box(2);
v___x_239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v___x_237_);
lean_ctor_set(v___x_239_, 2, v___x_236_);
return v___x_239_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1(void){
_start:
{
lean_object* v___x_240_; 
v___x_240_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(lean_object* v_le_241_, lean_object* v_n_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_zero_244_; uint8_t v_isZero_245_; 
v_zero_244_ = lean_unsigned_to_nat(0u);
v_isZero_245_ = lean_nat_dec_eq(v_n_242_, v_zero_244_);
if (v_isZero_245_ == 1)
{
lean_dec_ref(v_le_241_);
return v_a_243_;
}
else
{
lean_object* v_one_246_; lean_object* v_n_247_; uint8_t v_isZero_248_; 
v_one_246_ = lean_unsigned_to_nat(1u);
v_n_247_ = lean_nat_sub(v_n_242_, v_one_246_);
v_isZero_248_ = lean_nat_dec_eq(v_n_247_, v_zero_244_);
if (v_isZero_248_ == 1)
{
lean_dec(v_n_247_);
lean_dec_ref(v_le_241_);
return v_a_243_;
}
else
{
lean_object* v_n_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v_fst_253_; lean_object* v_snd_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v_n_249_ = lean_nat_sub(v_n_247_, v_one_246_);
lean_dec(v_n_247_);
v___x_250_ = lean_unsigned_to_nat(2u);
v___x_251_ = lean_nat_add(v_n_249_, v___x_250_);
lean_dec(v_n_249_);
v___x_252_ = l_List_MergeSort_Internal_splitInTwo___redArg(v___x_251_, v_a_243_);
v_fst_253_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_fst_253_);
v_snd_254_ = lean_ctor_get(v___x_252_, 1);
lean_inc(v_snd_254_);
lean_dec_ref(v___x_252_);
v___x_255_ = lean_nat_add(v___x_251_, v_one_246_);
v___x_256_ = lean_nat_shiftr(v___x_255_, v_one_246_);
lean_dec(v___x_255_);
lean_inc_ref_n(v_le_241_, 2);
v___x_257_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_241_, v___x_256_, v_fst_253_);
lean_dec(v___x_256_);
v___x_258_ = lean_nat_shiftr(v___x_251_, v_one_246_);
lean_dec(v___x_251_);
v___x_259_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_241_, v___x_258_, v_snd_254_);
lean_dec(v___x_258_);
v___x_260_ = l_List_MergeSort_Internal_mergeTR___redArg(v___x_257_, v___x_259_, v_le_241_);
return v___x_260_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg___boxed(lean_object* v_le_261_, lean_object* v_n_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
v_res_264_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_261_, v_n_262_, v_a_263_);
lean_dec(v_n_262_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run(lean_object* v_00_u03b1_265_, lean_object* v_le_266_, lean_object* v_n_267_, lean_object* v_a_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_266_, v_n_267_, v_a_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___boxed(lean_object* v_00_u03b1_270_, lean_object* v_le_271_, lean_object* v_n_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run(v_00_u03b1_270_, v_le_271_, v_n_272_, v_a_273_);
lean_dec(v_n_272_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR___redArg(lean_object* v_l_275_, lean_object* v_le_276_){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = l_List_lengthTR___redArg(v_l_275_);
v___x_278_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_276_, v___x_277_, v_l_275_);
lean_dec(v___x_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR(lean_object* v_00_u03b1_279_, lean_object* v_l_280_, lean_object* v_le_281_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = l_List_MergeSort_Internal_mergeSortTR___redArg(v_l_280_, v_le_281_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___redArg(lean_object* v_n_283_, lean_object* v_l_284_){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v_r_288_; lean_object* v_fst_289_; lean_object* v_snd_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_297_; 
v___x_285_ = lean_unsigned_to_nat(1u);
v___x_286_ = lean_nat_add(v_n_283_, v___x_285_);
v___x_287_ = lean_nat_shiftr(v___x_286_, v___x_285_);
lean_dec(v___x_286_);
v_r_288_ = l_List_MergeSort_Internal_splitRevAt___redArg(v___x_287_, v_l_284_);
v_fst_289_ = lean_ctor_get(v_r_288_, 0);
v_snd_290_ = lean_ctor_get(v_r_288_, 1);
v_isSharedCheck_297_ = !lean_is_exclusive(v_r_288_);
if (v_isSharedCheck_297_ == 0)
{
v___x_292_ = v_r_288_;
v_isShared_293_ = v_isSharedCheck_297_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_snd_290_);
lean_inc(v_fst_289_);
lean_dec(v_r_288_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_297_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_295_; 
if (v_isShared_293_ == 0)
{
v___x_295_ = v___x_292_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v_fst_289_);
lean_ctor_set(v_reuseFailAlloc_296_, 1, v_snd_290_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___redArg___boxed(lean_object* v_n_298_, lean_object* v_l_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = l_List_MergeSort_Internal_splitRevInTwo___redArg(v_n_298_, v_l_299_);
lean_dec(v_n_298_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo(lean_object* v_00_u03b1_301_, lean_object* v_n_302_, lean_object* v_l_303_){
_start:
{
lean_object* v___x_304_; 
v___x_304_ = l_List_MergeSort_Internal_splitRevInTwo___redArg(v_n_302_, v_l_303_);
return v___x_304_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___boxed(lean_object* v_00_u03b1_305_, lean_object* v_n_306_, lean_object* v_l_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l_List_MergeSort_Internal_splitRevInTwo(v_00_u03b1_305_, v_n_306_, v_l_307_);
lean_dec(v_n_306_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(lean_object* v_n_309_, lean_object* v_l_310_){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v_r_313_; lean_object* v_fst_314_; lean_object* v_snd_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_322_; 
v___x_311_ = lean_unsigned_to_nat(1u);
v___x_312_ = lean_nat_shiftr(v_n_309_, v___x_311_);
v_r_313_ = l_List_MergeSort_Internal_splitRevAt___redArg(v___x_312_, v_l_310_);
v_fst_314_ = lean_ctor_get(v_r_313_, 0);
v_snd_315_ = lean_ctor_get(v_r_313_, 1);
v_isSharedCheck_322_ = !lean_is_exclusive(v_r_313_);
if (v_isSharedCheck_322_ == 0)
{
v___x_317_ = v_r_313_;
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_snd_315_);
lean_inc(v_fst_314_);
lean_dec(v_r_313_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_322_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v___x_320_; 
if (v_isShared_318_ == 0)
{
v___x_320_ = v___x_317_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_fst_314_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_snd_315_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___redArg___boxed(lean_object* v_n_323_, lean_object* v_l_324_){
_start:
{
lean_object* v_res_325_; 
v_res_325_ = l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(v_n_323_, v_l_324_);
lean_dec(v_n_323_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27(lean_object* v_00_u03b1_326_, lean_object* v_n_327_, lean_object* v_l_328_){
_start:
{
lean_object* v___x_329_; 
v___x_329_ = l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(v_n_327_, v_l_328_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___boxed(lean_object* v_00_u03b1_330_, lean_object* v_n_331_, lean_object* v_l_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l_List_MergeSort_Internal_splitRevInTwo_x27(v_00_u03b1_330_, v_n_331_, v_l_332_);
lean_dec(v_n_331_);
return v_res_333_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR_u2082___auto__1(void){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(lean_object* v_le_335_, lean_object* v_n_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_zero_338_; uint8_t v_isZero_339_; 
v_zero_338_ = lean_unsigned_to_nat(0u);
v_isZero_339_ = lean_nat_dec_eq(v_n_336_, v_zero_338_);
if (v_isZero_339_ == 1)
{
lean_dec_ref(v_le_335_);
return v_a_337_;
}
else
{
lean_object* v_one_340_; lean_object* v_n_341_; uint8_t v_isZero_342_; 
v_one_340_ = lean_unsigned_to_nat(1u);
v_n_341_ = lean_nat_sub(v_n_336_, v_one_340_);
v_isZero_342_ = lean_nat_dec_eq(v_n_341_, v_zero_338_);
if (v_isZero_342_ == 1)
{
lean_dec(v_n_341_);
lean_dec_ref(v_le_335_);
return v_a_337_;
}
else
{
lean_object* v_n_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v_fst_347_; lean_object* v_snd_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v_n_343_ = lean_nat_sub(v_n_341_, v_one_340_);
lean_dec(v_n_341_);
v___x_344_ = lean_unsigned_to_nat(2u);
v___x_345_ = lean_nat_add(v_n_343_, v___x_344_);
lean_dec(v_n_343_);
v___x_346_ = l_List_MergeSort_Internal_splitRevInTwo___redArg(v___x_345_, v_a_337_);
v_fst_347_ = lean_ctor_get(v___x_346_, 0);
lean_inc(v_fst_347_);
v_snd_348_ = lean_ctor_get(v___x_346_, 1);
lean_inc(v_snd_348_);
lean_dec_ref(v___x_346_);
v___x_349_ = lean_nat_add(v___x_345_, v_one_340_);
v___x_350_ = lean_nat_shiftr(v___x_349_, v_one_340_);
lean_dec(v___x_349_);
lean_inc_ref_n(v_le_335_, 2);
v___x_351_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_335_, v___x_350_, v_fst_347_);
lean_dec(v___x_350_);
v___x_352_ = lean_nat_shiftr(v___x_345_, v_one_340_);
lean_dec(v___x_345_);
v___x_353_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_335_, v___x_352_, v_snd_348_);
lean_dec(v___x_352_);
v___x_354_ = l_List_MergeSort_Internal_mergeTR___redArg(v___x_351_, v___x_353_, v_le_335_);
return v___x_354_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(lean_object* v_le_355_, lean_object* v_n_356_, lean_object* v_a_357_){
_start:
{
lean_object* v_zero_358_; uint8_t v_isZero_359_; 
v_zero_358_ = lean_unsigned_to_nat(0u);
v_isZero_359_ = lean_nat_dec_eq(v_n_356_, v_zero_358_);
if (v_isZero_359_ == 1)
{
lean_dec_ref(v_le_355_);
return v_a_357_;
}
else
{
lean_object* v_one_360_; lean_object* v_n_361_; uint8_t v_isZero_362_; 
v_one_360_ = lean_unsigned_to_nat(1u);
v_n_361_ = lean_nat_sub(v_n_356_, v_one_360_);
v_isZero_362_ = lean_nat_dec_eq(v_n_361_, v_zero_358_);
if (v_isZero_362_ == 1)
{
lean_dec(v_n_361_);
lean_dec_ref(v_le_355_);
return v_a_357_;
}
else
{
lean_object* v_n_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v_fst_367_; lean_object* v_snd_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v_n_363_ = lean_nat_sub(v_n_361_, v_one_360_);
lean_dec(v_n_361_);
v___x_364_ = lean_unsigned_to_nat(2u);
v___x_365_ = lean_nat_add(v_n_363_, v___x_364_);
lean_dec(v_n_363_);
v___x_366_ = l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(v___x_365_, v_a_357_);
v_fst_367_ = lean_ctor_get(v___x_366_, 0);
lean_inc(v_fst_367_);
v_snd_368_ = lean_ctor_get(v___x_366_, 1);
lean_inc(v_snd_368_);
lean_dec_ref(v___x_366_);
v___x_369_ = lean_nat_add(v___x_365_, v_one_360_);
v___x_370_ = lean_nat_shiftr(v___x_369_, v_one_360_);
lean_dec(v___x_369_);
lean_inc_ref_n(v_le_355_, 2);
v___x_371_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_355_, v___x_370_, v_snd_368_);
lean_dec(v___x_370_);
v___x_372_ = lean_nat_shiftr(v___x_365_, v_one_360_);
lean_dec(v___x_365_);
v___x_373_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_355_, v___x_372_, v_fst_367_);
lean_dec(v___x_372_);
v___x_374_ = l_List_MergeSort_Internal_mergeTR___redArg(v___x_371_, v___x_373_, v_le_355_);
return v___x_374_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg___boxed(lean_object* v_le_375_, lean_object* v_n_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
v_res_378_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_375_, v_n_376_, v_a_377_);
lean_dec(v_n_376_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg___boxed(lean_object* v_le_379_, lean_object* v_n_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_379_, v_n_380_, v_a_381_);
lean_dec(v_n_380_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run(lean_object* v_00_u03b1_383_, lean_object* v_le_384_, lean_object* v_n_385_, lean_object* v_a_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_384_, v_n_385_, v_a_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___boxed(lean_object* v_00_u03b1_388_, lean_object* v_le_389_, lean_object* v_n_390_, lean_object* v_a_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run(v_00_u03b1_388_, v_le_389_, v_n_390_, v_a_391_);
lean_dec(v_n_390_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27(lean_object* v_00_u03b1_393_, lean_object* v_le_394_, lean_object* v_n_395_, lean_object* v_a_396_){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_394_, v_n_395_, v_a_396_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___boxed(lean_object* v_00_u03b1_398_, lean_object* v_le_399_, lean_object* v_n_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27(v_00_u03b1_398_, v_le_399_, v_n_400_, v_a_401_);
lean_dec(v_n_400_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(lean_object* v_l_403_, lean_object* v_le_404_){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_405_ = l_List_lengthTR___redArg(v_l_403_);
v___x_406_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_404_, v___x_405_, v_l_403_);
lean_dec(v___x_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082(lean_object* v_00_u03b1_407_, lean_object* v_l_408_, lean_object* v_le_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(v_l_408_, v_le_409_);
return v___x_410_;
}
}
lean_object* runtime_initialize_Init_Data_List_Sort_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sort_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sort_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Sort_Impl(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_List_Sort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sort_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Sort_Impl(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_List_MergeSort_Internal_mergeSortTR___auto__1 = _init_l_List_MergeSort_Internal_mergeSortTR___auto__1();
lean_mark_persistent(l_List_MergeSort_Internal_mergeSortTR___auto__1);
l_List_MergeSort_Internal_mergeSortTR_u2082___auto__1 = _init_l_List_MergeSort_Internal_mergeSortTR_u2082___auto__1();
lean_mark_persistent(l_List_MergeSort_Internal_mergeSortTR_u2082___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_List_Sort_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sort_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sort_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Sort_Impl(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_List_Sort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sort_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sort_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Sort_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Sort_Impl(builtin);
}
#ifdef __cplusplus
}
#endif
