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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go_match__1_splitter___redArg(lean_object* v_x_39_, lean_object* v_x_40_, lean_object* v_x_41_, lean_object* v_h__1_42_, lean_object* v_h__2_43_, lean_object* v_h__3_44_){
_start:
{
if (lean_obj_tag(v_x_39_) == 0)
{
lean_object* v___x_45_; 
lean_dec(v_h__3_44_);
lean_dec(v_h__2_43_);
v___x_45_ = lean_apply_2(v_h__1_42_, v_x_40_, v_x_41_);
return v___x_45_;
}
else
{
lean_dec(v_h__1_42_);
if (lean_obj_tag(v_x_40_) == 0)
{
lean_object* v___x_46_; 
lean_dec(v_h__3_44_);
v___x_46_ = lean_apply_3(v_h__2_43_, v_x_39_, v_x_41_, lean_box(0));
return v___x_46_;
}
else
{
lean_object* v_head_47_; lean_object* v_tail_48_; lean_object* v_head_49_; lean_object* v_tail_50_; lean_object* v___x_51_; 
lean_dec(v_h__2_43_);
v_head_47_ = lean_ctor_get(v_x_39_, 0);
lean_inc(v_head_47_);
v_tail_48_ = lean_ctor_get(v_x_39_, 1);
lean_inc(v_tail_48_);
lean_dec_ref_known(v_x_39_, 2);
v_head_49_ = lean_ctor_get(v_x_40_, 0);
lean_inc(v_head_49_);
v_tail_50_ = lean_ctor_get(v_x_40_, 1);
lean_inc(v_tail_50_);
lean_dec_ref_known(v_x_40_, 2);
v___x_51_ = lean_apply_5(v_h__3_44_, v_head_47_, v_tail_48_, v_head_49_, v_tail_50_, v_x_41_);
return v___x_51_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go_match__1_splitter(lean_object* v_00_u03b1_52_, lean_object* v_motive_53_, lean_object* v_x_54_, lean_object* v_x_55_, lean_object* v_x_56_, lean_object* v_h__1_57_, lean_object* v_h__2_58_, lean_object* v_h__3_59_){
_start:
{
if (lean_obj_tag(v_x_54_) == 0)
{
lean_object* v___x_60_; 
lean_dec(v_h__3_59_);
lean_dec(v_h__2_58_);
v___x_60_ = lean_apply_2(v_h__1_57_, v_x_55_, v_x_56_);
return v___x_60_;
}
else
{
lean_dec(v_h__1_57_);
if (lean_obj_tag(v_x_55_) == 0)
{
lean_object* v___x_61_; 
lean_dec(v_h__3_59_);
v___x_61_ = lean_apply_3(v_h__2_58_, v_x_54_, v_x_56_, lean_box(0));
return v___x_61_;
}
else
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v_head_64_; lean_object* v_tail_65_; lean_object* v___x_66_; 
lean_dec(v_h__2_58_);
v_head_62_ = lean_ctor_get(v_x_54_, 0);
lean_inc(v_head_62_);
v_tail_63_ = lean_ctor_get(v_x_54_, 1);
lean_inc(v_tail_63_);
lean_dec_ref_known(v_x_54_, 2);
v_head_64_ = lean_ctor_get(v_x_55_, 0);
lean_inc(v_head_64_);
v_tail_65_ = lean_ctor_get(v_x_55_, 1);
lean_inc(v_tail_65_);
lean_dec_ref_known(v_x_55_, 2);
v___x_66_ = lean_apply_5(v_h__3_59_, v_head_62_, v_tail_63_, v_head_64_, v_tail_65_, v_x_56_);
return v___x_66_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeTR___redArg(lean_object* v_l_u2081_67_, lean_object* v_l_u2082_68_, lean_object* v_le_69_){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = lean_box(0);
v___x_71_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeTR_go___redArg(v_le_69_, v_l_u2081_67_, v_l_u2082_68_, v___x_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeTR(lean_object* v_00_u03b1_72_, lean_object* v_l_u2081_73_, lean_object* v_l_u2082_74_, lean_object* v_le_75_){
_start:
{
lean_object* v___x_76_; 
v___x_76_ = l_List_MergeSort_Internal_mergeTR___redArg(v_l_u2081_73_, v_l_u2082_74_, v_le_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg(lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
if (lean_obj_tag(v_a_77_) == 0)
{
lean_object* v___x_80_; 
lean_dec(v_a_78_);
v___x_80_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_80_, 0, v_a_79_);
lean_ctor_set(v___x_80_, 1, v_a_77_);
return v___x_80_;
}
else
{
lean_object* v_head_81_; lean_object* v_tail_82_; lean_object* v_zero_83_; uint8_t v_isZero_84_; 
v_head_81_ = lean_ctor_get(v_a_77_, 0);
v_tail_82_ = lean_ctor_get(v_a_77_, 1);
v_zero_83_ = lean_unsigned_to_nat(0u);
v_isZero_84_ = lean_nat_dec_eq(v_a_78_, v_zero_83_);
if (v_isZero_84_ == 1)
{
lean_object* v___x_85_; 
lean_dec(v_a_78_);
v___x_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_85_, 0, v_a_79_);
lean_ctor_set(v___x_85_, 1, v_a_77_);
return v___x_85_;
}
else
{
lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_95_; 
lean_inc(v_tail_82_);
lean_inc(v_head_81_);
v_isSharedCheck_95_ = !lean_is_exclusive(v_a_77_);
if (v_isSharedCheck_95_ == 0)
{
lean_object* v_unused_96_; lean_object* v_unused_97_; 
v_unused_96_ = lean_ctor_get(v_a_77_, 1);
lean_dec(v_unused_96_);
v_unused_97_ = lean_ctor_get(v_a_77_, 0);
lean_dec(v_unused_97_);
v___x_87_ = v_a_77_;
v_isShared_88_ = v_isSharedCheck_95_;
goto v_resetjp_86_;
}
else
{
lean_dec(v_a_77_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_95_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v_one_89_; lean_object* v_n_90_; lean_object* v___x_92_; 
v_one_89_ = lean_unsigned_to_nat(1u);
v_n_90_ = lean_nat_sub(v_a_78_, v_one_89_);
lean_dec(v_a_78_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 1, v_a_79_);
v___x_92_ = v___x_87_;
goto v_reusejp_91_;
}
else
{
lean_object* v_reuseFailAlloc_94_; 
v_reuseFailAlloc_94_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_94_, 0, v_head_81_);
lean_ctor_set(v_reuseFailAlloc_94_, 1, v_a_79_);
v___x_92_ = v_reuseFailAlloc_94_;
goto v_reusejp_91_;
}
v_reusejp_91_:
{
v_a_77_ = v_tail_82_;
v_a_78_ = v_n_90_;
v_a_79_ = v___x_92_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go(lean_object* v_00_u03b1_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg(v_a_99_, v_a_100_, v_a_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevAt___redArg(lean_object* v_n_103_, lean_object* v_l_104_){
_start:
{
lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_105_ = lean_box(0);
v___x_106_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_splitRevAt_go___redArg(v_l_104_, v_n_103_, v___x_105_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevAt(lean_object* v_00_u03b1_107_, lean_object* v_n_108_, lean_object* v_l_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = l_List_MergeSort_Internal_splitRevAt___redArg(v_n_108_, v_l_109_);
return v___x_110_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_137_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__10));
v___x_138_ = l_Lean_mkAtom(v___x_137_);
return v___x_138_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__12);
v___x_140_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_141_ = lean_array_push(v___x_140_, v___x_139_);
return v___x_141_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__15));
v___x_150_ = l_Lean_mkAtom(v___x_149_);
return v___x_150_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_151_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__17);
v___x_152_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_153_ = lean_array_push(v___x_152_, v___x_151_);
return v___x_153_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25(void){
_start:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_172_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__24));
v___x_173_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_174_ = lean_array_push(v___x_173_, v___x_172_);
return v___x_174_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30(void){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_187_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__29));
v___x_188_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25);
v___x_189_ = lean_array_push(v___x_188_, v___x_187_);
return v___x_189_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31(void){
_start:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_190_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__30);
v___x_191_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9));
v___x_192_ = lean_box(2);
v___x_193_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
lean_ctor_set(v___x_193_, 1, v___x_191_);
lean_ctor_set(v___x_193_, 2, v___x_190_);
return v___x_193_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32(void){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_194_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__31);
v___x_195_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_196_ = lean_array_push(v___x_195_, v___x_194_);
return v___x_196_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_201_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__33));
v___x_202_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__32);
v___x_203_ = lean_array_push(v___x_202_, v___x_201_);
return v___x_203_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_205_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__35));
v___x_206_ = l_Lean_mkAtom(v___x_205_);
return v___x_206_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37(void){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_207_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__36);
v___x_208_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__34);
v___x_209_ = lean_array_push(v___x_208_, v___x_207_);
return v___x_209_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41(void){
_start:
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__40));
v___x_215_ = l_Lean_mkAtom(v___x_214_);
return v___x_215_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42(void){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_216_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__41);
v___x_217_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__25);
v___x_218_ = lean_array_push(v___x_217_, v___x_216_);
return v___x_218_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43(void){
_start:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_219_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__29));
v___x_220_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__42);
v___x_221_ = lean_array_push(v___x_220_, v___x_219_);
return v___x_221_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_222_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__43);
v___x_223_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__39));
v___x_224_ = lean_box(2);
v___x_225_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
lean_ctor_set(v___x_225_, 1, v___x_223_);
lean_ctor_set(v___x_225_, 2, v___x_222_);
return v___x_225_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__44);
v___x_227_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__37);
v___x_228_ = lean_array_push(v___x_227_, v___x_226_);
return v___x_228_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_229_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__45);
v___x_230_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__20));
v___x_231_ = lean_box(2);
v___x_232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
lean_ctor_set(v___x_232_, 1, v___x_230_);
lean_ctor_set(v___x_232_, 2, v___x_229_);
return v___x_232_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_233_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__46);
v___x_234_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__18);
v___x_235_ = lean_array_push(v___x_234_, v___x_233_);
return v___x_235_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_236_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__47);
v___x_237_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__16));
v___x_238_ = lean_box(2);
v___x_239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v___x_237_);
lean_ctor_set(v___x_239_, 2, v___x_236_);
return v___x_239_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_240_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__48);
v___x_241_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__13);
v___x_242_ = lean_array_push(v___x_241_, v___x_240_);
return v___x_242_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_243_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__49);
v___x_244_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__11));
v___x_245_ = lean_box(2);
v___x_246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
lean_ctor_set(v___x_246_, 1, v___x_244_);
lean_ctor_set(v___x_246_, 2, v___x_243_);
return v___x_246_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_247_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__50);
v___x_248_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_249_ = lean_array_push(v___x_248_, v___x_247_);
return v___x_249_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52(void){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_250_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__51);
v___x_251_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__9));
v___x_252_ = lean_box(2);
v___x_253_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_251_);
lean_ctor_set(v___x_253_, 2, v___x_250_);
return v___x_253_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_254_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__52);
v___x_255_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_256_ = lean_array_push(v___x_255_, v___x_254_);
return v___x_256_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54(void){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_257_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__53);
v___x_258_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__7));
v___x_259_ = lean_box(2);
v___x_260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___x_258_);
lean_ctor_set(v___x_260_, 2, v___x_257_);
return v___x_260_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55(void){
_start:
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_261_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__54);
v___x_262_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__5));
v___x_263_ = lean_array_push(v___x_262_, v___x_261_);
return v___x_263_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56(void){
_start:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_264_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__55);
v___x_265_ = ((lean_object*)(l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__4));
v___x_266_ = lean_box(2);
v___x_267_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
lean_ctor_set(v___x_267_, 1, v___x_265_);
lean_ctor_set(v___x_267_, 2, v___x_264_);
return v___x_267_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR___auto__1(void){
_start:
{
lean_object* v___x_268_; 
v___x_268_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(lean_object* v_le_269_, lean_object* v_n_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_zero_272_; uint8_t v_isZero_273_; 
v_zero_272_ = lean_unsigned_to_nat(0u);
v_isZero_273_ = lean_nat_dec_eq(v_n_270_, v_zero_272_);
if (v_isZero_273_ == 1)
{
lean_dec_ref(v_le_269_);
return v_a_271_;
}
else
{
lean_object* v_one_274_; lean_object* v_n_275_; uint8_t v_isZero_276_; 
v_one_274_ = lean_unsigned_to_nat(1u);
v_n_275_ = lean_nat_sub(v_n_270_, v_one_274_);
v_isZero_276_ = lean_nat_dec_eq(v_n_275_, v_zero_272_);
if (v_isZero_276_ == 1)
{
lean_dec(v_n_275_);
lean_dec_ref(v_le_269_);
return v_a_271_;
}
else
{
lean_object* v_n_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v_fst_281_; lean_object* v_snd_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v_n_277_ = lean_nat_sub(v_n_275_, v_one_274_);
lean_dec(v_n_275_);
v___x_278_ = lean_unsigned_to_nat(2u);
v___x_279_ = lean_nat_add(v_n_277_, v___x_278_);
lean_dec(v_n_277_);
v___x_280_ = l_List_MergeSort_Internal_splitInTwo___redArg(v___x_279_, v_a_271_);
v_fst_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc(v_fst_281_);
v_snd_282_ = lean_ctor_get(v___x_280_, 1);
lean_inc(v_snd_282_);
lean_dec_ref(v___x_280_);
v___x_283_ = lean_nat_add(v___x_279_, v_one_274_);
v___x_284_ = lean_nat_shiftr(v___x_283_, v_one_274_);
lean_dec(v___x_283_);
lean_inc_ref_n(v_le_269_, 2);
v___x_285_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_269_, v___x_284_, v_fst_281_);
lean_dec(v___x_284_);
v___x_286_ = lean_nat_shiftr(v___x_279_, v_one_274_);
lean_dec(v___x_279_);
v___x_287_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_269_, v___x_286_, v_snd_282_);
lean_dec(v___x_286_);
v___x_288_ = l_List_MergeSort_Internal_mergeTR___redArg(v___x_285_, v___x_287_, v_le_269_);
return v___x_288_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg___boxed(lean_object* v_le_289_, lean_object* v_n_290_, lean_object* v_a_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_289_, v_n_290_, v_a_291_);
lean_dec(v_n_290_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run(lean_object* v_00_u03b1_293_, lean_object* v_le_294_, lean_object* v_n_295_, lean_object* v_a_296_){
_start:
{
lean_object* v___x_297_; 
v___x_297_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_294_, v_n_295_, v_a_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___boxed(lean_object* v_00_u03b1_298_, lean_object* v_le_299_, lean_object* v_n_300_, lean_object* v_a_301_){
_start:
{
lean_object* v_res_302_; 
v_res_302_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run(v_00_u03b1_298_, v_le_299_, v_n_300_, v_a_301_);
lean_dec(v_n_300_);
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter___redArg(lean_object* v_x_303_, lean_object* v_x_304_, lean_object* v_h__1_305_, lean_object* v_h__2_306_, lean_object* v_h__3_307_){
_start:
{
lean_object* v_zero_308_; uint8_t v_isZero_309_; 
v_zero_308_ = lean_unsigned_to_nat(0u);
v_isZero_309_ = lean_nat_dec_eq(v_x_303_, v_zero_308_);
if (v_isZero_309_ == 1)
{
lean_object* v___x_310_; 
lean_dec(v_h__3_307_);
lean_dec(v_h__2_306_);
lean_dec(v_x_304_);
v___x_310_ = lean_apply_1(v_h__1_305_, lean_box(0));
return v___x_310_;
}
else
{
lean_object* v_one_311_; lean_object* v_n_312_; uint8_t v_isZero_313_; 
lean_dec(v_h__1_305_);
v_one_311_ = lean_unsigned_to_nat(1u);
v_n_312_ = lean_nat_sub(v_x_303_, v_one_311_);
v_isZero_313_ = lean_nat_dec_eq(v_n_312_, v_zero_308_);
if (v_isZero_313_ == 1)
{
lean_object* v_head_314_; lean_object* v___x_315_; 
lean_dec(v_n_312_);
lean_dec(v_h__3_307_);
v_head_314_ = lean_ctor_get(v_x_304_, 0);
lean_inc(v_head_314_);
lean_dec(v_x_304_);
v___x_315_ = lean_apply_2(v_h__2_306_, v_head_314_, lean_box(0));
return v___x_315_;
}
else
{
lean_object* v_n_316_; lean_object* v___x_317_; 
lean_dec(v_h__2_306_);
v_n_316_ = lean_nat_sub(v_n_312_, v_one_311_);
lean_dec(v_n_312_);
v___x_317_ = lean_apply_2(v_h__3_307_, v_n_316_, v_x_304_);
return v___x_317_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter___redArg___boxed(lean_object* v_x_318_, lean_object* v_x_319_, lean_object* v_h__1_320_, lean_object* v_h__2_321_, lean_object* v_h__3_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter___redArg(v_x_318_, v_x_319_, v_h__1_320_, v_h__2_321_, v_h__3_322_);
lean_dec(v_x_318_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter(lean_object* v_00_u03b1_324_, lean_object* v_motive_325_, lean_object* v_x_326_, lean_object* v_x_327_, lean_object* v_h__1_328_, lean_object* v_h__2_329_, lean_object* v_h__3_330_){
_start:
{
lean_object* v_zero_331_; uint8_t v_isZero_332_; 
v_zero_331_ = lean_unsigned_to_nat(0u);
v_isZero_332_ = lean_nat_dec_eq(v_x_326_, v_zero_331_);
if (v_isZero_332_ == 1)
{
lean_object* v___x_333_; 
lean_dec(v_h__3_330_);
lean_dec(v_h__2_329_);
lean_dec(v_x_327_);
v___x_333_ = lean_apply_1(v_h__1_328_, lean_box(0));
return v___x_333_;
}
else
{
lean_object* v_one_334_; lean_object* v_n_335_; uint8_t v_isZero_336_; 
lean_dec(v_h__1_328_);
v_one_334_ = lean_unsigned_to_nat(1u);
v_n_335_ = lean_nat_sub(v_x_326_, v_one_334_);
v_isZero_336_ = lean_nat_dec_eq(v_n_335_, v_zero_331_);
if (v_isZero_336_ == 1)
{
lean_object* v_head_337_; lean_object* v___x_338_; 
lean_dec(v_n_335_);
lean_dec(v_h__3_330_);
v_head_337_ = lean_ctor_get(v_x_327_, 0);
lean_inc(v_head_337_);
lean_dec(v_x_327_);
v___x_338_ = lean_apply_2(v_h__2_329_, v_head_337_, lean_box(0));
return v___x_338_;
}
else
{
lean_object* v_n_339_; lean_object* v___x_340_; 
lean_dec(v_h__2_329_);
v_n_339_ = lean_nat_sub(v_n_335_, v_one_334_);
lean_dec(v_n_335_);
v___x_340_ = lean_apply_2(v_h__3_330_, v_n_339_, v_x_327_);
return v___x_340_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter___boxed(lean_object* v_00_u03b1_341_, lean_object* v_motive_342_, lean_object* v_x_343_, lean_object* v_x_344_, lean_object* v_h__1_345_, lean_object* v_h__2_346_, lean_object* v_h__3_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run_match__3_splitter(v_00_u03b1_341_, v_motive_342_, v_x_343_, v_x_344_, v_h__1_345_, v_h__2_346_, v_h__3_347_);
lean_dec(v_x_343_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR___redArg(lean_object* v_l_349_, lean_object* v_le_350_){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = l_List_lengthTR___redArg(v_l_349_);
v___x_352_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_run___redArg(v_le_350_, v___x_351_, v_l_349_);
lean_dec(v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR(lean_object* v_00_u03b1_353_, lean_object* v_l_354_, lean_object* v_le_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = l_List_MergeSort_Internal_mergeSortTR___redArg(v_l_354_, v_le_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___redArg(lean_object* v_n_357_, lean_object* v_l_358_){
_start:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v_r_362_; lean_object* v_fst_363_; lean_object* v_snd_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_371_; 
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = lean_nat_add(v_n_357_, v___x_359_);
v___x_361_ = lean_nat_shiftr(v___x_360_, v___x_359_);
lean_dec(v___x_360_);
v_r_362_ = l_List_MergeSort_Internal_splitRevAt___redArg(v___x_361_, v_l_358_);
v_fst_363_ = lean_ctor_get(v_r_362_, 0);
v_snd_364_ = lean_ctor_get(v_r_362_, 1);
v_isSharedCheck_371_ = !lean_is_exclusive(v_r_362_);
if (v_isSharedCheck_371_ == 0)
{
v___x_366_ = v_r_362_;
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_snd_364_);
lean_inc(v_fst_363_);
lean_dec(v_r_362_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_369_; 
if (v_isShared_367_ == 0)
{
v___x_369_ = v___x_366_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_fst_363_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v_snd_364_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
return v___x_369_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___redArg___boxed(lean_object* v_n_372_, lean_object* v_l_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_List_MergeSort_Internal_splitRevInTwo___redArg(v_n_372_, v_l_373_);
lean_dec(v_n_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo(lean_object* v_00_u03b1_375_, lean_object* v_n_376_, lean_object* v_l_377_){
_start:
{
lean_object* v___x_378_; 
v___x_378_ = l_List_MergeSort_Internal_splitRevInTwo___redArg(v_n_376_, v_l_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo___boxed(lean_object* v_00_u03b1_379_, lean_object* v_n_380_, lean_object* v_l_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_List_MergeSort_Internal_splitRevInTwo(v_00_u03b1_379_, v_n_380_, v_l_381_);
lean_dec(v_n_380_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(lean_object* v_n_383_, lean_object* v_l_384_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v_r_387_; lean_object* v_fst_388_; lean_object* v_snd_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_396_; 
v___x_385_ = lean_unsigned_to_nat(1u);
v___x_386_ = lean_nat_shiftr(v_n_383_, v___x_385_);
v_r_387_ = l_List_MergeSort_Internal_splitRevAt___redArg(v___x_386_, v_l_384_);
v_fst_388_ = lean_ctor_get(v_r_387_, 0);
v_snd_389_ = lean_ctor_get(v_r_387_, 1);
v_isSharedCheck_396_ = !lean_is_exclusive(v_r_387_);
if (v_isSharedCheck_396_ == 0)
{
v___x_391_ = v_r_387_;
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_snd_389_);
lean_inc(v_fst_388_);
lean_dec(v_r_387_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_392_ == 0)
{
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_fst_388_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_snd_389_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
return v___x_394_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___redArg___boxed(lean_object* v_n_397_, lean_object* v_l_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(v_n_397_, v_l_398_);
lean_dec(v_n_397_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27(lean_object* v_00_u03b1_400_, lean_object* v_n_401_, lean_object* v_l_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(v_n_401_, v_l_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_splitRevInTwo_x27___boxed(lean_object* v_00_u03b1_404_, lean_object* v_n_405_, lean_object* v_l_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l_List_MergeSort_Internal_splitRevInTwo_x27(v_00_u03b1_404_, v_n_405_, v_l_406_);
lean_dec(v_n_405_);
return v_res_407_;
}
}
static lean_object* _init_l_List_MergeSort_Internal_mergeSortTR_u2082___auto__1(void){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = lean_obj_once(&l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56, &l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56_once, _init_l_List_MergeSort_Internal_mergeSortTR___auto__1___closed__56);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(lean_object* v_le_409_, lean_object* v_n_410_, lean_object* v_a_411_){
_start:
{
lean_object* v_zero_412_; uint8_t v_isZero_413_; 
v_zero_412_ = lean_unsigned_to_nat(0u);
v_isZero_413_ = lean_nat_dec_eq(v_n_410_, v_zero_412_);
if (v_isZero_413_ == 1)
{
lean_dec_ref(v_le_409_);
return v_a_411_;
}
else
{
lean_object* v_one_414_; lean_object* v_n_415_; uint8_t v_isZero_416_; 
v_one_414_ = lean_unsigned_to_nat(1u);
v_n_415_ = lean_nat_sub(v_n_410_, v_one_414_);
v_isZero_416_ = lean_nat_dec_eq(v_n_415_, v_zero_412_);
if (v_isZero_416_ == 1)
{
lean_dec(v_n_415_);
lean_dec_ref(v_le_409_);
return v_a_411_;
}
else
{
lean_object* v_n_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v_fst_421_; lean_object* v_snd_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v_n_417_ = lean_nat_sub(v_n_415_, v_one_414_);
lean_dec(v_n_415_);
v___x_418_ = lean_unsigned_to_nat(2u);
v___x_419_ = lean_nat_add(v_n_417_, v___x_418_);
lean_dec(v_n_417_);
v___x_420_ = l_List_MergeSort_Internal_splitRevInTwo___redArg(v___x_419_, v_a_411_);
v_fst_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_fst_421_);
v_snd_422_ = lean_ctor_get(v___x_420_, 1);
lean_inc(v_snd_422_);
lean_dec_ref(v___x_420_);
v___x_423_ = lean_nat_add(v___x_419_, v_one_414_);
v___x_424_ = lean_nat_shiftr(v___x_423_, v_one_414_);
lean_dec(v___x_423_);
lean_inc_ref_n(v_le_409_, 2);
v___x_425_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_409_, v___x_424_, v_fst_421_);
lean_dec(v___x_424_);
v___x_426_ = lean_nat_shiftr(v___x_419_, v_one_414_);
lean_dec(v___x_419_);
v___x_427_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_409_, v___x_426_, v_snd_422_);
lean_dec(v___x_426_);
v___x_428_ = l_List_MergeSort_Internal_mergeTR___redArg(v___x_425_, v___x_427_, v_le_409_);
return v___x_428_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(lean_object* v_le_429_, lean_object* v_n_430_, lean_object* v_a_431_){
_start:
{
lean_object* v_zero_432_; uint8_t v_isZero_433_; 
v_zero_432_ = lean_unsigned_to_nat(0u);
v_isZero_433_ = lean_nat_dec_eq(v_n_430_, v_zero_432_);
if (v_isZero_433_ == 1)
{
lean_dec_ref(v_le_429_);
return v_a_431_;
}
else
{
lean_object* v_one_434_; lean_object* v_n_435_; uint8_t v_isZero_436_; 
v_one_434_ = lean_unsigned_to_nat(1u);
v_n_435_ = lean_nat_sub(v_n_430_, v_one_434_);
v_isZero_436_ = lean_nat_dec_eq(v_n_435_, v_zero_432_);
if (v_isZero_436_ == 1)
{
lean_dec(v_n_435_);
lean_dec_ref(v_le_429_);
return v_a_431_;
}
else
{
lean_object* v_n_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v_fst_441_; lean_object* v_snd_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v_n_437_ = lean_nat_sub(v_n_435_, v_one_434_);
lean_dec(v_n_435_);
v___x_438_ = lean_unsigned_to_nat(2u);
v___x_439_ = lean_nat_add(v_n_437_, v___x_438_);
lean_dec(v_n_437_);
v___x_440_ = l_List_MergeSort_Internal_splitRevInTwo_x27___redArg(v___x_439_, v_a_431_);
v_fst_441_ = lean_ctor_get(v___x_440_, 0);
lean_inc(v_fst_441_);
v_snd_442_ = lean_ctor_get(v___x_440_, 1);
lean_inc(v_snd_442_);
lean_dec_ref(v___x_440_);
v___x_443_ = lean_nat_add(v___x_439_, v_one_434_);
v___x_444_ = lean_nat_shiftr(v___x_443_, v_one_434_);
lean_dec(v___x_443_);
lean_inc_ref_n(v_le_429_, 2);
v___x_445_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_429_, v___x_444_, v_snd_442_);
lean_dec(v___x_444_);
v___x_446_ = lean_nat_shiftr(v___x_439_, v_one_434_);
lean_dec(v___x_439_);
v___x_447_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_429_, v___x_446_, v_fst_441_);
lean_dec(v___x_446_);
v___x_448_ = l_List_MergeSort_Internal_mergeTR___redArg(v___x_445_, v___x_447_, v_le_429_);
return v___x_448_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg___boxed(lean_object* v_le_449_, lean_object* v_n_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_449_, v_n_450_, v_a_451_);
lean_dec(v_n_450_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg___boxed(lean_object* v_le_453_, lean_object* v_n_454_, lean_object* v_a_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_453_, v_n_454_, v_a_455_);
lean_dec(v_n_454_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run(lean_object* v_00_u03b1_457_, lean_object* v_le_458_, lean_object* v_n_459_, lean_object* v_a_460_){
_start:
{
lean_object* v___x_461_; 
v___x_461_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_458_, v_n_459_, v_a_460_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___boxed(lean_object* v_00_u03b1_462_, lean_object* v_le_463_, lean_object* v_n_464_, lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run(v_00_u03b1_462_, v_le_463_, v_n_464_, v_a_465_);
lean_dec(v_n_464_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27(lean_object* v_00_u03b1_467_, lean_object* v_le_468_, lean_object* v_n_469_, lean_object* v_a_470_){
_start:
{
lean_object* v___x_471_; 
v___x_471_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___redArg(v_le_468_, v_n_469_, v_a_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27___boxed(lean_object* v_00_u03b1_472_, lean_object* v_le_473_, lean_object* v_n_474_, lean_object* v_a_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run_x27(v_00_u03b1_472_, v_le_473_, v_n_474_, v_a_475_);
lean_dec(v_n_474_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(lean_object* v_l_477_, lean_object* v_le_478_){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_479_ = l_List_lengthTR___redArg(v_l_477_);
v___x_480_ = l___private_Init_Data_List_Sort_Impl_0__List_MergeSort_Internal_mergeSortTR_u2082_run___redArg(v_le_478_, v___x_479_, v_l_477_);
lean_dec(v___x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082(lean_object* v_00_u03b1_481_, lean_object* v_l_482_, lean_object* v_le_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(v_l_482_, v_le_483_);
return v___x_484_;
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
