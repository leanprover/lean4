// Lean compiler output
// Module: Init.Data.Array.QSort.Basic
// Imports: public import Init.Data.Vector.Basic public import Init.Data.Ord.Basic public import Init.Data.UInt.Basic import Init.Data.UInt.Lemmas import Init.Data.Vector.Lemmas import Init.ByCases import Init.Omega import Init.WFTactics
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
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
static const lean_string_object l_Array_qpartition___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Array_qpartition___auto__1___closed__0 = (const lean_object*)&l_Array_qpartition___auto__1___closed__0_value;
static const lean_string_object l_Array_qpartition___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Array_qpartition___auto__1___closed__1 = (const lean_object*)&l_Array_qpartition___auto__1___closed__1_value;
static const lean_string_object l_Array_qpartition___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Array_qpartition___auto__1___closed__2 = (const lean_object*)&l_Array_qpartition___auto__1___closed__2_value;
static const lean_string_object l_Array_qpartition___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Array_qpartition___auto__1___closed__3 = (const lean_object*)&l_Array_qpartition___auto__1___closed__3_value;
static const lean_ctor_object l_Array_qpartition___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__4_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__4_value_aux_1),((lean_object*)&l_Array_qpartition___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__4_value_aux_2),((lean_object*)&l_Array_qpartition___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Array_qpartition___auto__1___closed__4 = (const lean_object*)&l_Array_qpartition___auto__1___closed__4_value;
static const lean_array_object l_Array_qpartition___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_qpartition___auto__1___closed__5 = (const lean_object*)&l_Array_qpartition___auto__1___closed__5_value;
static const lean_string_object l_Array_qpartition___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Array_qpartition___auto__1___closed__6 = (const lean_object*)&l_Array_qpartition___auto__1___closed__6_value;
static const lean_ctor_object l_Array_qpartition___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__7_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__7_value_aux_1),((lean_object*)&l_Array_qpartition___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__7_value_aux_2),((lean_object*)&l_Array_qpartition___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Array_qpartition___auto__1___closed__7 = (const lean_object*)&l_Array_qpartition___auto__1___closed__7_value;
static const lean_string_object l_Array_qpartition___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Array_qpartition___auto__1___closed__8 = (const lean_object*)&l_Array_qpartition___auto__1___closed__8_value;
static const lean_ctor_object l_Array_qpartition___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Array_qpartition___auto__1___closed__9 = (const lean_object*)&l_Array_qpartition___auto__1___closed__9_value;
static const lean_string_object l_Array_qpartition___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "omega"};
static const lean_object* l_Array_qpartition___auto__1___closed__10 = (const lean_object*)&l_Array_qpartition___auto__1___closed__10_value;
static const lean_ctor_object l_Array_qpartition___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__11_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__11_value_aux_1),((lean_object*)&l_Array_qpartition___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__11_value_aux_2),((lean_object*)&l_Array_qpartition___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(138, 49, 229, 237, 137, 52, 176, 206)}};
static const lean_object* l_Array_qpartition___auto__1___closed__11 = (const lean_object*)&l_Array_qpartition___auto__1___closed__11_value;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__12;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__13;
static const lean_string_object l_Array_qpartition___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Array_qpartition___auto__1___closed__14 = (const lean_object*)&l_Array_qpartition___auto__1___closed__14_value;
static const lean_ctor_object l_Array_qpartition___auto__1___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__15_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__15_value_aux_1),((lean_object*)&l_Array_qpartition___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Array_qpartition___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qpartition___auto__1___closed__15_value_aux_2),((lean_object*)&l_Array_qpartition___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Array_qpartition___auto__1___closed__15 = (const lean_object*)&l_Array_qpartition___auto__1___closed__15_value;
static const lean_ctor_object l_Array_qpartition___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__9_value),((lean_object*)&l_Array_qpartition___auto__1___closed__5_value)}};
static const lean_object* l_Array_qpartition___auto__1___closed__16 = (const lean_object*)&l_Array_qpartition___auto__1___closed__16_value;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__17;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__18;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__19;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__20;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__21;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__22;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__23;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__24;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__25;
static lean_once_cell_t l_Array_qpartition___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qpartition___auto__1___closed__26;
LEAN_EXPORT lean_object* l_Array_qpartition___auto__1;
LEAN_EXPORT lean_object* l_Array_qpartition___auto__3;
LEAN_EXPORT lean_object* l_Array_qpartition___auto__5;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__2;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__4;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__6;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qpartition___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qpartition___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qpartition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qpartition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__5;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_uswap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot___redArg(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__5;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__7;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Array_qsort___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Array_qsort___auto__1___closed__0 = (const lean_object*)&l_Array_qsort___auto__1___closed__0_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__1_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__1_value_aux_1),((lean_object*)&l_Array_qpartition___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__1_value_aux_2),((lean_object*)&l_Array_qsort___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Array_qsort___auto__1___closed__1 = (const lean_object*)&l_Array_qsort___auto__1___closed__1_value;
static lean_once_cell_t l_Array_qsort___auto__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__2;
static lean_once_cell_t l_Array_qsort___auto__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__3;
static const lean_string_object l_Array_qsort___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Array_qsort___auto__1___closed__4 = (const lean_object*)&l_Array_qsort___auto__1___closed__4_value;
static const lean_string_object l_Array_qsort___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Array_qsort___auto__1___closed__5 = (const lean_object*)&l_Array_qsort___auto__1___closed__5_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__6_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__6_value_aux_1),((lean_object*)&l_Array_qsort___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__6_value_aux_2),((lean_object*)&l_Array_qsort___auto__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l_Array_qsort___auto__1___closed__6 = (const lean_object*)&l_Array_qsort___auto__1___closed__6_value;
static const lean_string_object l_Array_qsort___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l_Array_qsort___auto__1___closed__7 = (const lean_object*)&l_Array_qsort___auto__1___closed__7_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__8_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__8_value_aux_1),((lean_object*)&l_Array_qsort___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__8_value_aux_2),((lean_object*)&l_Array_qsort___auto__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l_Array_qsort___auto__1___closed__8 = (const lean_object*)&l_Array_qsort___auto__1___closed__8_value;
static const lean_string_object l_Array_qsort___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Array_qsort___auto__1___closed__9 = (const lean_object*)&l_Array_qsort___auto__1___closed__9_value;
static lean_once_cell_t l_Array_qsort___auto__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__10;
static lean_once_cell_t l_Array_qsort___auto__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__11;
static const lean_string_object l_Array_qsort___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_Array_qsort___auto__1___closed__12 = (const lean_object*)&l_Array_qsort___auto__1___closed__12_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qsort___auto__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_Array_qsort___auto__1___closed__13 = (const lean_object*)&l_Array_qsort___auto__1___closed__13_value;
static const lean_string_object l_Array_qsort___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[anonymous]"};
static const lean_object* l_Array_qsort___auto__1___closed__14 = (const lean_object*)&l_Array_qsort___auto__1___closed__14_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(11) << 1) | 1))}};
static const lean_object* l_Array_qsort___auto__1___closed__15 = (const lean_object*)&l_Array_qsort___auto__1___closed__15_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Array_qsort___auto__1___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Array_qsort___auto__1___closed__16 = (const lean_object*)&l_Array_qsort___auto__1___closed__16_value;
static lean_once_cell_t l_Array_qsort___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__17;
static lean_once_cell_t l_Array_qsort___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__18;
static lean_once_cell_t l_Array_qsort___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__19;
static lean_once_cell_t l_Array_qsort___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__20;
static lean_once_cell_t l_Array_qsort___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__21;
static const lean_string_object l_Array_qsort___auto__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term_<_"};
static const lean_object* l_Array_qsort___auto__1___closed__22 = (const lean_object*)&l_Array_qsort___auto__1___closed__22_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qsort___auto__1___closed__22_value),LEAN_SCALAR_PTR_LITERAL(192, 242, 106, 74, 199, 131, 133, 95)}};
static const lean_object* l_Array_qsort___auto__1___closed__23 = (const lean_object*)&l_Array_qsort___auto__1___closed__23_value;
static const lean_string_object l_Array_qsort___auto__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cdot"};
static const lean_object* l_Array_qsort___auto__1___closed__24 = (const lean_object*)&l_Array_qsort___auto__1___closed__24_value;
static const lean_ctor_object l_Array_qsort___auto__1___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Array_qpartition___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__25_value_aux_0),((lean_object*)&l_Array_qpartition___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__25_value_aux_1),((lean_object*)&l_Array_qsort___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Array_qsort___auto__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Array_qsort___auto__1___closed__25_value_aux_2),((lean_object*)&l_Array_qsort___auto__1___closed__24_value),LEAN_SCALAR_PTR_LITERAL(215, 94, 65, 66, 49, 100, 151, 85)}};
static const lean_object* l_Array_qsort___auto__1___closed__25 = (const lean_object*)&l_Array_qsort___auto__1___closed__25_value;
static const lean_string_object l_Array_qsort___auto__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "·"};
static const lean_object* l_Array_qsort___auto__1___closed__26 = (const lean_object*)&l_Array_qsort___auto__1___closed__26_value;
static lean_once_cell_t l_Array_qsort___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__27;
static lean_once_cell_t l_Array_qsort___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__28;
static lean_once_cell_t l_Array_qsort___auto__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__29;
static lean_once_cell_t l_Array_qsort___auto__1___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__30;
static lean_once_cell_t l_Array_qsort___auto__1___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__31;
static const lean_string_object l_Array_qsort___auto__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "<"};
static const lean_object* l_Array_qsort___auto__1___closed__32 = (const lean_object*)&l_Array_qsort___auto__1___closed__32_value;
static lean_once_cell_t l_Array_qsort___auto__1___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__33;
static lean_once_cell_t l_Array_qsort___auto__1___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__34;
static lean_once_cell_t l_Array_qsort___auto__1___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__35;
static lean_once_cell_t l_Array_qsort___auto__1___closed__36_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__36;
static lean_once_cell_t l_Array_qsort___auto__1___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__37;
static const lean_string_object l_Array_qsort___auto__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Array_qsort___auto__1___closed__38 = (const lean_object*)&l_Array_qsort___auto__1___closed__38_value;
static lean_once_cell_t l_Array_qsort___auto__1___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__39;
static lean_once_cell_t l_Array_qsort___auto__1___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__40;
static lean_once_cell_t l_Array_qsort___auto__1___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__41;
static lean_once_cell_t l_Array_qsort___auto__1___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__42;
static lean_once_cell_t l_Array_qsort___auto__1___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__43;
static lean_once_cell_t l_Array_qsort___auto__1___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__44;
static lean_once_cell_t l_Array_qsort___auto__1___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__45;
static lean_once_cell_t l_Array_qsort___auto__1___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__46;
static lean_once_cell_t l_Array_qsort___auto__1___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__47;
static lean_once_cell_t l_Array_qsort___auto__1___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__48;
static lean_once_cell_t l_Array_qsort___auto__1___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_qsort___auto__1___closed__49;
LEAN_EXPORT lean_object* l_Array_qsort___auto__1;
LEAN_EXPORT lean_object* l_Array_qsort___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qsort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_qsortOrd___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qsortOrd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qsortOrd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_qsortOrd(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Array_qpartition___auto__1___closed__12(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__10));
v___x_28_ = l_Lean_mkAtom(v___x_27_);
return v___x_28_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__13(void){
_start:
{
lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_29_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__12, &l_Array_qpartition___auto__1___closed__12_once, _init_l_Array_qpartition___auto__1___closed__12);
v___x_30_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_31_ = lean_array_push(v___x_30_, v___x_29_);
return v___x_31_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__17(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__16));
v___x_43_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_44_ = lean_array_push(v___x_43_, v___x_42_);
return v___x_44_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__18(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_45_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__17, &l_Array_qpartition___auto__1___closed__17_once, _init_l_Array_qpartition___auto__1___closed__17);
v___x_46_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__15));
v___x_47_ = lean_box(2);
v___x_48_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_48_, 0, v___x_47_);
lean_ctor_set(v___x_48_, 1, v___x_46_);
lean_ctor_set(v___x_48_, 2, v___x_45_);
return v___x_48_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__19(void){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__18, &l_Array_qpartition___auto__1___closed__18_once, _init_l_Array_qpartition___auto__1___closed__18);
v___x_50_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__13, &l_Array_qpartition___auto__1___closed__13_once, _init_l_Array_qpartition___auto__1___closed__13);
v___x_51_ = lean_array_push(v___x_50_, v___x_49_);
return v___x_51_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__20(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_52_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__19, &l_Array_qpartition___auto__1___closed__19_once, _init_l_Array_qpartition___auto__1___closed__19);
v___x_53_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__11));
v___x_54_ = lean_box(2);
v___x_55_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_55_, 0, v___x_54_);
lean_ctor_set(v___x_55_, 1, v___x_53_);
lean_ctor_set(v___x_55_, 2, v___x_52_);
return v___x_55_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__21(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__20, &l_Array_qpartition___auto__1___closed__20_once, _init_l_Array_qpartition___auto__1___closed__20);
v___x_57_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_58_ = lean_array_push(v___x_57_, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__22(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_59_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__21, &l_Array_qpartition___auto__1___closed__21_once, _init_l_Array_qpartition___auto__1___closed__21);
v___x_60_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__9));
v___x_61_ = lean_box(2);
v___x_62_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_62_, 0, v___x_61_);
lean_ctor_set(v___x_62_, 1, v___x_60_);
lean_ctor_set(v___x_62_, 2, v___x_59_);
return v___x_62_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__23(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_63_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__22, &l_Array_qpartition___auto__1___closed__22_once, _init_l_Array_qpartition___auto__1___closed__22);
v___x_64_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_65_ = lean_array_push(v___x_64_, v___x_63_);
return v___x_65_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__24(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_66_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__23, &l_Array_qpartition___auto__1___closed__23_once, _init_l_Array_qpartition___auto__1___closed__23);
v___x_67_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__7));
v___x_68_ = lean_box(2);
v___x_69_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_69_, 0, v___x_68_);
lean_ctor_set(v___x_69_, 1, v___x_67_);
lean_ctor_set(v___x_69_, 2, v___x_66_);
return v___x_69_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__25(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_70_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__24, &l_Array_qpartition___auto__1___closed__24_once, _init_l_Array_qpartition___auto__1___closed__24);
v___x_71_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_72_ = lean_array_push(v___x_71_, v___x_70_);
return v___x_72_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1___closed__26(void){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_73_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__25, &l_Array_qpartition___auto__1___closed__25_once, _init_l_Array_qpartition___auto__1___closed__25);
v___x_74_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__4));
v___x_75_ = lean_box(2);
v___x_76_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___x_74_);
lean_ctor_set(v___x_76_, 2, v___x_73_);
return v___x_76_;
}
}
static lean_object* _init_l_Array_qpartition___auto__1(void){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_77_;
}
}
static lean_object* _init_l_Array_qpartition___auto__3(void){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_78_;
}
}
static lean_object* _init_l_Array_qpartition___auto__5(void){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_79_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__2(void){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_80_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__4(void){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_81_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__6(void){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg(lean_object* v_lt_83_, lean_object* v_hi_84_, lean_object* v_pivot_85_, lean_object* v_as_86_, lean_object* v_i_87_, lean_object* v_k_88_){
_start:
{
uint8_t v___x_89_; 
v___x_89_ = lean_nat_dec_lt(v_k_88_, v_hi_84_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; 
lean_dec(v_k_88_);
lean_dec(v_pivot_85_);
lean_dec_ref(v_lt_83_);
v___x_90_ = lean_array_fswap(v_as_86_, v_i_87_, v_hi_84_);
v___x_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_91_, 0, v_i_87_);
lean_ctor_set(v___x_91_, 1, v___x_90_);
return v___x_91_;
}
else
{
lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_92_ = lean_array_fget_borrowed(v_as_86_, v_k_88_);
lean_inc_ref(v_lt_83_);
lean_inc(v_pivot_85_);
lean_inc(v___x_92_);
v___x_93_ = lean_apply_2(v_lt_83_, v___x_92_, v_pivot_85_);
v___x_94_ = lean_unbox(v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(1u);
v___x_96_ = lean_nat_add(v_k_88_, v___x_95_);
lean_dec(v_k_88_);
v_k_88_ = v___x_96_;
goto _start;
}
else
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_98_ = lean_array_fswap(v_as_86_, v_i_87_, v_k_88_);
v___x_99_ = lean_unsigned_to_nat(1u);
v___x_100_ = lean_nat_add(v_i_87_, v___x_99_);
lean_dec(v_i_87_);
v___x_101_ = lean_nat_add(v_k_88_, v___x_99_);
lean_dec(v_k_88_);
v_as_86_ = v___x_98_;
v_i_87_ = v___x_100_;
v_k_88_ = v___x_101_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg___boxed(lean_object* v_lt_103_, lean_object* v_hi_104_, lean_object* v_pivot_105_, lean_object* v_as_106_, lean_object* v_i_107_, lean_object* v_k_108_){
_start:
{
lean_object* v_res_109_; 
v_res_109_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg(v_lt_103_, v_hi_104_, v_pivot_105_, v_as_106_, v_i_107_, v_k_108_);
lean_dec(v_hi_104_);
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop(lean_object* v_00_u03b1_110_, lean_object* v_n_111_, lean_object* v_lt_112_, lean_object* v_lo_113_, lean_object* v_hi_114_, lean_object* v_hhi_115_, lean_object* v_pivot_116_, lean_object* v_as_117_, lean_object* v_i_118_, lean_object* v_k_119_, lean_object* v_ilo_120_, lean_object* v_ik_121_, lean_object* v_w_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg(v_lt_112_, v_hi_114_, v_pivot_116_, v_as_117_, v_i_118_, v_k_119_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___boxed(lean_object* v_00_u03b1_124_, lean_object* v_n_125_, lean_object* v_lt_126_, lean_object* v_lo_127_, lean_object* v_hi_128_, lean_object* v_hhi_129_, lean_object* v_pivot_130_, lean_object* v_as_131_, lean_object* v_i_132_, lean_object* v_k_133_, lean_object* v_ilo_134_, lean_object* v_ik_135_, lean_object* v_w_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop(v_00_u03b1_124_, v_n_125_, v_lt_126_, v_lo_127_, v_hi_128_, v_hhi_129_, v_pivot_130_, v_as_131_, v_i_132_, v_k_133_, v_ilo_134_, v_ik_135_, v_w_136_);
lean_dec(v_hi_128_);
lean_dec(v_lo_127_);
lean_dec(v_n_125_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Array_qpartition___redArg(lean_object* v_as_138_, lean_object* v_lt_139_, lean_object* v_lo_140_, lean_object* v_hi_141_){
_start:
{
lean_object* v___y_143_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v_mid_148_; lean_object* v___y_150_; lean_object* v___y_157_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; 
v___x_146_ = lean_nat_add(v_lo_140_, v_hi_141_);
v___x_147_ = lean_unsigned_to_nat(1u);
v_mid_148_ = lean_nat_shiftr(v___x_146_, v___x_147_);
lean_dec(v___x_146_);
v___x_163_ = lean_array_fget_borrowed(v_as_138_, v_mid_148_);
v___x_164_ = lean_array_fget_borrowed(v_as_138_, v_lo_140_);
lean_inc_ref(v_lt_139_);
lean_inc(v___x_164_);
lean_inc(v___x_163_);
v___x_165_ = lean_apply_2(v_lt_139_, v___x_163_, v___x_164_);
v___x_166_ = lean_unbox(v___x_165_);
if (v___x_166_ == 0)
{
v___y_157_ = v_as_138_;
goto v___jp_156_;
}
else
{
lean_object* v___x_167_; 
v___x_167_ = lean_array_fswap(v_as_138_, v_lo_140_, v_mid_148_);
v___y_157_ = v___x_167_;
goto v___jp_156_;
}
v___jp_142_:
{
lean_object* v_pivot_144_; lean_object* v___x_145_; 
v_pivot_144_ = lean_array_fget(v___y_143_, v_hi_141_);
lean_inc(v_lo_140_);
v___x_145_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg(v_lt_139_, v_hi_141_, v_pivot_144_, v___y_143_, v_lo_140_, v_lo_140_);
return v___x_145_;
}
v___jp_149_:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_151_ = lean_array_fget_borrowed(v___y_150_, v_mid_148_);
v___x_152_ = lean_array_fget_borrowed(v___y_150_, v_hi_141_);
lean_inc_ref(v_lt_139_);
lean_inc(v___x_152_);
lean_inc(v___x_151_);
v___x_153_ = lean_apply_2(v_lt_139_, v___x_151_, v___x_152_);
v___x_154_ = lean_unbox(v___x_153_);
if (v___x_154_ == 0)
{
lean_dec(v_mid_148_);
v___y_143_ = v___y_150_;
goto v___jp_142_;
}
else
{
lean_object* v___x_155_; 
v___x_155_ = lean_array_fswap(v___y_150_, v_mid_148_, v_hi_141_);
lean_dec(v_mid_148_);
v___y_143_ = v___x_155_;
goto v___jp_142_;
}
}
v___jp_156_:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; 
v___x_158_ = lean_array_fget_borrowed(v___y_157_, v_hi_141_);
v___x_159_ = lean_array_fget_borrowed(v___y_157_, v_lo_140_);
lean_inc_ref(v_lt_139_);
lean_inc(v___x_159_);
lean_inc(v___x_158_);
v___x_160_ = lean_apply_2(v_lt_139_, v___x_158_, v___x_159_);
v___x_161_ = lean_unbox(v___x_160_);
if (v___x_161_ == 0)
{
v___y_150_ = v___y_157_;
goto v___jp_149_;
}
else
{
lean_object* v___x_162_; 
v___x_162_ = lean_array_fswap(v___y_157_, v_lo_140_, v_hi_141_);
v___y_150_ = v___x_162_;
goto v___jp_149_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_qpartition___redArg___boxed(lean_object* v_as_168_, lean_object* v_lt_169_, lean_object* v_lo_170_, lean_object* v_hi_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Array_qpartition___redArg(v_as_168_, v_lt_169_, v_lo_170_, v_hi_171_);
lean_dec(v_hi_171_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Array_qpartition(lean_object* v_00_u03b1_173_, lean_object* v_n_174_, lean_object* v_as_175_, lean_object* v_lt_176_, lean_object* v_lo_177_, lean_object* v_hi_178_, lean_object* v_w_179_, lean_object* v_hlo_180_, lean_object* v_hhi_181_){
_start:
{
lean_object* v___y_183_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v_mid_188_; lean_object* v___y_190_; lean_object* v___y_197_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_186_ = lean_nat_add(v_lo_177_, v_hi_178_);
v___x_187_ = lean_unsigned_to_nat(1u);
v_mid_188_ = lean_nat_shiftr(v___x_186_, v___x_187_);
lean_dec(v___x_186_);
v___x_203_ = lean_array_fget_borrowed(v_as_175_, v_mid_188_);
v___x_204_ = lean_array_fget_borrowed(v_as_175_, v_lo_177_);
lean_inc_ref(v_lt_176_);
lean_inc(v___x_204_);
lean_inc(v___x_203_);
v___x_205_ = lean_apply_2(v_lt_176_, v___x_203_, v___x_204_);
v___x_206_ = lean_unbox(v___x_205_);
if (v___x_206_ == 0)
{
v___y_197_ = v_as_175_;
goto v___jp_196_;
}
else
{
lean_object* v___x_207_; 
v___x_207_ = lean_array_fswap(v_as_175_, v_lo_177_, v_mid_188_);
v___y_197_ = v___x_207_;
goto v___jp_196_;
}
v___jp_182_:
{
lean_object* v_pivot_184_; lean_object* v___x_185_; 
v_pivot_184_ = lean_array_fget(v___y_183_, v_hi_178_);
lean_inc(v_lo_177_);
v___x_185_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___redArg(v_lt_176_, v_hi_178_, v_pivot_184_, v___y_183_, v_lo_177_, v_lo_177_);
return v___x_185_;
}
v___jp_189_:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_191_ = lean_array_fget_borrowed(v___y_190_, v_mid_188_);
v___x_192_ = lean_array_fget_borrowed(v___y_190_, v_hi_178_);
lean_inc_ref(v_lt_176_);
lean_inc(v___x_192_);
lean_inc(v___x_191_);
v___x_193_ = lean_apply_2(v_lt_176_, v___x_191_, v___x_192_);
v___x_194_ = lean_unbox(v___x_193_);
if (v___x_194_ == 0)
{
lean_dec(v_mid_188_);
v___y_183_ = v___y_190_;
goto v___jp_182_;
}
else
{
lean_object* v___x_195_; 
v___x_195_ = lean_array_fswap(v___y_190_, v_mid_188_, v_hi_178_);
lean_dec(v_mid_188_);
v___y_183_ = v___x_195_;
goto v___jp_182_;
}
}
v___jp_196_:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_198_ = lean_array_fget_borrowed(v___y_197_, v_hi_178_);
v___x_199_ = lean_array_fget_borrowed(v___y_197_, v_lo_177_);
lean_inc_ref(v_lt_176_);
lean_inc(v___x_199_);
lean_inc(v___x_198_);
v___x_200_ = lean_apply_2(v_lt_176_, v___x_198_, v___x_199_);
v___x_201_ = lean_unbox(v___x_200_);
if (v___x_201_ == 0)
{
v___y_190_ = v___y_197_;
goto v___jp_189_;
}
else
{
lean_object* v___x_202_; 
v___x_202_ = lean_array_fswap(v___y_197_, v_lo_177_, v_hi_178_);
v___y_190_ = v___x_202_;
goto v___jp_189_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_qpartition___boxed(lean_object* v_00_u03b1_208_, lean_object* v_n_209_, lean_object* v_as_210_, lean_object* v_lt_211_, lean_object* v_lo_212_, lean_object* v_hi_213_, lean_object* v_w_214_, lean_object* v_hlo_215_, lean_object* v_hhi_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_Array_qpartition(v_00_u03b1_208_, v_n_209_, v_as_210_, v_lt_211_, v_lo_212_, v_hi_213_, v_w_214_, v_hlo_215_, v_hhi_216_);
lean_dec(v_hi_213_);
lean_dec(v_n_209_);
return v_res_217_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__1(void){
_start:
{
lean_object* v___x_218_; 
v___x_218_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_218_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__3(void){
_start:
{
lean_object* v___x_219_; 
v___x_219_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_219_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__5(void){
_start:
{
lean_object* v___x_220_; 
v___x_220_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_220_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___redArg(lean_object* v_lt_221_, lean_object* v_hi_222_, lean_object* v_pivot_223_, lean_object* v_as_224_, lean_object* v_i_225_, lean_object* v_k_226_){
_start:
{
uint8_t v___x_227_; 
v___x_227_ = lean_nat_dec_lt(v_k_226_, v_hi_222_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; lean_object* v___x_229_; 
lean_dec(v_k_226_);
lean_dec(v_pivot_223_);
lean_dec_ref(v_lt_221_);
v___x_228_ = lean_array_fswap(v_as_224_, v_i_225_, v_hi_222_);
v___x_229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_229_, 0, v_i_225_);
lean_ctor_set(v___x_229_, 1, v___x_228_);
return v___x_229_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_230_ = lean_array_fget_borrowed(v_as_224_, v_k_226_);
lean_inc_ref(v_lt_221_);
lean_inc(v_pivot_223_);
lean_inc(v___x_230_);
v___x_231_ = lean_apply_2(v_lt_221_, v___x_230_, v_pivot_223_);
v___x_232_ = lean_unbox(v___x_231_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_233_ = lean_unsigned_to_nat(1u);
v___x_234_ = lean_nat_add(v_k_226_, v___x_233_);
lean_dec(v_k_226_);
v_k_226_ = v___x_234_;
goto _start;
}
else
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_236_ = lean_array_fswap(v_as_224_, v_i_225_, v_k_226_);
v___x_237_ = lean_unsigned_to_nat(1u);
v___x_238_ = lean_nat_add(v_i_225_, v___x_237_);
lean_dec(v_i_225_);
v___x_239_ = lean_nat_add(v_k_226_, v___x_237_);
lean_dec(v_k_226_);
v_as_224_ = v___x_236_;
v_i_225_ = v___x_238_;
v_k_226_ = v___x_239_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___redArg___boxed(lean_object* v_lt_241_, lean_object* v_hi_242_, lean_object* v_pivot_243_, lean_object* v_as_244_, lean_object* v_i_245_, lean_object* v_k_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___redArg(v_lt_241_, v_hi_242_, v_pivot_243_, v_as_244_, v_i_245_, v_k_246_);
lean_dec(v_hi_242_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(lean_object* v_lt_248_, lean_object* v_n_249_, lean_object* v_as_250_, lean_object* v_lo_251_, lean_object* v_hi_252_){
_start:
{
lean_object* v___y_254_; uint8_t v___x_264_; 
v___x_264_ = lean_nat_dec_lt(v_lo_251_, v_hi_252_);
if (v___x_264_ == 0)
{
lean_dec(v_lo_251_);
lean_dec_ref(v_lt_248_);
return v_as_250_;
}
else
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v_mid_267_; lean_object* v___y_269_; lean_object* v___y_276_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_265_ = lean_nat_add(v_lo_251_, v_hi_252_);
v___x_266_ = lean_unsigned_to_nat(1u);
v_mid_267_ = lean_nat_shiftr(v___x_265_, v___x_266_);
lean_dec(v___x_265_);
v___x_282_ = lean_array_fget_borrowed(v_as_250_, v_mid_267_);
v___x_283_ = lean_array_fget_borrowed(v_as_250_, v_lo_251_);
lean_inc_ref(v_lt_248_);
lean_inc(v___x_283_);
lean_inc(v___x_282_);
v___x_284_ = lean_apply_2(v_lt_248_, v___x_282_, v___x_283_);
v___x_285_ = lean_unbox(v___x_284_);
if (v___x_285_ == 0)
{
v___y_276_ = v_as_250_;
goto v___jp_275_;
}
else
{
lean_object* v___x_286_; 
v___x_286_ = lean_array_fswap(v_as_250_, v_lo_251_, v_mid_267_);
v___y_276_ = v___x_286_;
goto v___jp_275_;
}
v___jp_268_:
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_270_ = lean_array_fget_borrowed(v___y_269_, v_mid_267_);
v___x_271_ = lean_array_fget_borrowed(v___y_269_, v_hi_252_);
lean_inc_ref(v_lt_248_);
lean_inc(v___x_271_);
lean_inc(v___x_270_);
v___x_272_ = lean_apply_2(v_lt_248_, v___x_270_, v___x_271_);
v___x_273_ = lean_unbox(v___x_272_);
if (v___x_273_ == 0)
{
lean_dec(v_mid_267_);
v___y_254_ = v___y_269_;
goto v___jp_253_;
}
else
{
lean_object* v___x_274_; 
v___x_274_ = lean_array_fswap(v___y_269_, v_mid_267_, v_hi_252_);
lean_dec(v_mid_267_);
v___y_254_ = v___x_274_;
goto v___jp_253_;
}
}
v___jp_275_:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_277_ = lean_array_fget_borrowed(v___y_276_, v_hi_252_);
v___x_278_ = lean_array_fget_borrowed(v___y_276_, v_lo_251_);
lean_inc_ref(v_lt_248_);
lean_inc(v___x_278_);
lean_inc(v___x_277_);
v___x_279_ = lean_apply_2(v_lt_248_, v___x_277_, v___x_278_);
v___x_280_ = lean_unbox(v___x_279_);
if (v___x_280_ == 0)
{
v___y_269_ = v___y_276_;
goto v___jp_268_;
}
else
{
lean_object* v___x_281_; 
v___x_281_ = lean_array_fswap(v___y_276_, v_lo_251_, v_hi_252_);
v___y_269_ = v___x_281_;
goto v___jp_268_;
}
}
}
v___jp_253_:
{
lean_object* v_pivot_255_; lean_object* v___x_256_; lean_object* v_fst_257_; lean_object* v_snd_258_; uint8_t v___x_259_; 
v_pivot_255_ = lean_array_fget(v___y_254_, v_hi_252_);
lean_inc_n(v_lo_251_, 2);
lean_inc_ref(v_lt_248_);
v___x_256_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___redArg(v_lt_248_, v_hi_252_, v_pivot_255_, v___y_254_, v_lo_251_, v_lo_251_);
v_fst_257_ = lean_ctor_get(v___x_256_, 0);
lean_inc(v_fst_257_);
v_snd_258_ = lean_ctor_get(v___x_256_, 1);
lean_inc(v_snd_258_);
lean_dec_ref(v___x_256_);
v___x_259_ = lean_nat_dec_le(v_hi_252_, v_fst_257_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
lean_inc_ref(v_lt_248_);
v___x_260_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v_lt_248_, v_n_249_, v_snd_258_, v_lo_251_, v_fst_257_);
v___x_261_ = lean_unsigned_to_nat(1u);
v___x_262_ = lean_nat_add(v_fst_257_, v___x_261_);
lean_dec(v_fst_257_);
v_as_250_ = v___x_260_;
v_lo_251_ = v___x_262_;
goto _start;
}
else
{
lean_dec(v_fst_257_);
lean_dec(v_lo_251_);
lean_dec_ref(v_lt_248_);
return v_snd_258_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg___boxed(lean_object* v_lt_287_, lean_object* v_n_288_, lean_object* v_as_289_, lean_object* v_lo_290_, lean_object* v_hi_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v_lt_287_, v_n_288_, v_as_289_, v_lo_290_, v_hi_291_);
lean_dec(v_hi_291_);
lean_dec(v_n_288_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object* v_00_u03b1_293_, lean_object* v_lt_294_, lean_object* v_n_295_, lean_object* v_as_296_, lean_object* v_lo_297_, lean_object* v_hi_298_, lean_object* v_w_299_, lean_object* v_hlo_300_, lean_object* v_hhi_301_){
_start:
{
lean_object* v___x_302_; 
v___x_302_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v_lt_294_, v_n_295_, v_as_296_, v_lo_297_, v_hi_298_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___boxed(lean_object* v_00_u03b1_303_, lean_object* v_lt_304_, lean_object* v_n_305_, lean_object* v_as_306_, lean_object* v_lo_307_, lean_object* v_hi_308_, lean_object* v_w_309_, lean_object* v_hlo_310_, lean_object* v_hhi_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(v_00_u03b1_303_, v_lt_304_, v_n_305_, v_as_306_, v_lo_307_, v_hi_308_, v_w_309_, v_hlo_310_, v_hhi_311_);
lean_dec(v_hi_308_);
lean_dec(v_n_305_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0(lean_object* v_00_u03b1_313_, lean_object* v_lt_314_, lean_object* v_n_315_, lean_object* v_lo_316_, lean_object* v_hi_317_, lean_object* v_hhi_318_, lean_object* v_pivot_319_, lean_object* v_as_320_, lean_object* v_i_321_, lean_object* v_k_322_, lean_object* v_ilo_323_, lean_object* v_ik_324_, lean_object* v_w_325_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___redArg(v_lt_314_, v_hi_317_, v_pivot_319_, v_as_320_, v_i_321_, v_k_322_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0___boxed(lean_object* v_00_u03b1_327_, lean_object* v_lt_328_, lean_object* v_n_329_, lean_object* v_lo_330_, lean_object* v_hi_331_, lean_object* v_hhi_332_, lean_object* v_pivot_333_, lean_object* v_as_334_, lean_object* v_i_335_, lean_object* v_k_336_, lean_object* v_ilo_337_, lean_object* v_ik_338_, lean_object* v_w_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort_spec__0(v_00_u03b1_327_, v_lt_328_, v_n_329_, v_lo_330_, v_hi_331_, v_hhi_332_, v_pivot_333_, v_as_334_, v_i_335_, v_k_336_, v_ilo_337_, v_ik_338_, v_w_339_);
lean_dec(v_hi_331_);
lean_dec(v_lo_330_);
lean_dec(v_n_329_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_uswap___boxed(lean_object* v_00_u03b1_347_, lean_object* v_as_348_, lean_object* v_i_349_, lean_object* v_j_350_, lean_object* v_hi_351_, lean_object* v_hj_352_){
_start:
{
size_t v_i_boxed_353_; size_t v_j_boxed_354_; lean_object* v_res_355_; 
v_i_boxed_353_ = lean_unbox_usize(v_i_349_);
lean_dec(v_i_349_);
v_j_boxed_354_ = lean_unbox_usize(v_j_350_);
lean_dec(v_j_350_);
v_res_355_ = lean_array_uswap(v_as_348_, v_i_boxed_353_, v_j_boxed_354_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap___redArg(lean_object* v_as_356_, size_t v_i_357_, size_t v_j_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = lean_array_uswap(v_as_356_, v_i_357_, v_j_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap___redArg___boxed(lean_object* v_as_360_, lean_object* v_i_361_, lean_object* v_j_362_){
_start:
{
size_t v_i_boxed_363_; size_t v_j_boxed_364_; lean_object* v_res_365_; 
v_i_boxed_363_ = lean_unbox_usize(v_i_361_);
lean_dec(v_i_361_);
v_j_boxed_364_ = lean_unbox_usize(v_j_362_);
lean_dec(v_j_362_);
v_res_365_ = l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap___redArg(v_as_360_, v_i_boxed_363_, v_j_boxed_364_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap(lean_object* v_00_u03b1_366_, lean_object* v_n_367_, lean_object* v_as_368_, size_t v_i_369_, size_t v_j_370_, lean_object* v_hi_371_, lean_object* v_hj_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = lean_array_uswap(v_as_368_, v_i_369_, v_j_370_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap___boxed(lean_object* v_00_u03b1_374_, lean_object* v_n_375_, lean_object* v_as_376_, lean_object* v_i_377_, lean_object* v_j_378_, lean_object* v_hi_379_, lean_object* v_hj_380_){
_start:
{
size_t v_i_boxed_381_; size_t v_j_boxed_382_; lean_object* v_res_383_; 
v_i_boxed_381_ = lean_unbox_usize(v_i_377_);
lean_dec(v_i_377_);
v_j_boxed_382_ = lean_unbox_usize(v_j_378_);
lean_dec(v_j_378_);
v_res_383_ = l___private_Init_Data_Array_QSort_Basic_0__Vector_uswap(v_00_u03b1_374_, v_n_375_, v_as_376_, v_i_boxed_381_, v_j_boxed_382_, v_hi_379_, v_hj_380_);
lean_dec(v_n_375_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot___redArg(lean_object* v_lt_384_, lean_object* v_as_385_, size_t v_lo_386_, size_t v_hi_387_){
_start:
{
size_t v___x_388_; size_t v___x_389_; size_t v___x_390_; size_t v_mid_391_; lean_object* v___y_393_; lean_object* v___y_400_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_388_ = lean_usize_sub(v_hi_387_, v_lo_386_);
v___x_389_ = ((size_t)1ULL);
v___x_390_ = lean_usize_shift_right(v___x_388_, v___x_389_);
v_mid_391_ = lean_usize_add(v_lo_386_, v___x_390_);
v___x_406_ = lean_array_uget_borrowed(v_as_385_, v_mid_391_);
v___x_407_ = lean_array_uget_borrowed(v_as_385_, v_lo_386_);
lean_inc_ref(v_lt_384_);
lean_inc(v___x_407_);
lean_inc(v___x_406_);
v___x_408_ = lean_apply_2(v_lt_384_, v___x_406_, v___x_407_);
v___x_409_ = lean_unbox(v___x_408_);
if (v___x_409_ == 0)
{
v___y_400_ = v_as_385_;
goto v___jp_399_;
}
else
{
lean_object* v___x_410_; 
v___x_410_ = lean_array_uswap(v_as_385_, v_lo_386_, v_mid_391_);
v___y_400_ = v___x_410_;
goto v___jp_399_;
}
v___jp_392_:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v___x_397_; 
v___x_394_ = lean_array_uget_borrowed(v___y_393_, v_mid_391_);
v___x_395_ = lean_array_uget_borrowed(v___y_393_, v_hi_387_);
lean_inc(v___x_395_);
lean_inc(v___x_394_);
v___x_396_ = lean_apply_2(v_lt_384_, v___x_394_, v___x_395_);
v___x_397_ = lean_unbox(v___x_396_);
if (v___x_397_ == 0)
{
return v___y_393_;
}
else
{
lean_object* v___x_398_; 
v___x_398_ = lean_array_uswap(v___y_393_, v_mid_391_, v_hi_387_);
return v___x_398_;
}
}
v___jp_399_:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; uint8_t v___x_404_; 
v___x_401_ = lean_array_uget_borrowed(v___y_400_, v_hi_387_);
v___x_402_ = lean_array_uget_borrowed(v___y_400_, v_lo_386_);
lean_inc_ref(v_lt_384_);
lean_inc(v___x_402_);
lean_inc(v___x_401_);
v___x_403_ = lean_apply_2(v_lt_384_, v___x_401_, v___x_402_);
v___x_404_ = lean_unbox(v___x_403_);
if (v___x_404_ == 0)
{
v___y_393_ = v___y_400_;
goto v___jp_392_;
}
else
{
lean_object* v___x_405_; 
v___x_405_ = lean_array_uswap(v___y_400_, v_lo_386_, v_hi_387_);
v___y_393_ = v___x_405_;
goto v___jp_392_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot___redArg___boxed(lean_object* v_lt_411_, lean_object* v_as_412_, lean_object* v_lo_413_, lean_object* v_hi_414_){
_start:
{
size_t v_lo_boxed_415_; size_t v_hi_boxed_416_; lean_object* v_res_417_; 
v_lo_boxed_415_ = lean_unbox_usize(v_lo_413_);
lean_dec(v_lo_413_);
v_hi_boxed_416_ = lean_unbox_usize(v_hi_414_);
lean_dec(v_hi_414_);
v_res_417_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot___redArg(v_lt_411_, v_as_412_, v_lo_boxed_415_, v_hi_boxed_416_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot(lean_object* v_00_u03b1_418_, lean_object* v_lt_419_, lean_object* v_n_420_, lean_object* v_as_421_, size_t v_lo_422_, size_t v_hi_423_, lean_object* v_w_424_, lean_object* v_hhn_425_){
_start:
{
size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; size_t v_mid_429_; lean_object* v___y_431_; lean_object* v___y_438_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; 
v___x_426_ = lean_usize_sub(v_hi_423_, v_lo_422_);
v___x_427_ = ((size_t)1ULL);
v___x_428_ = lean_usize_shift_right(v___x_426_, v___x_427_);
v_mid_429_ = lean_usize_add(v_lo_422_, v___x_428_);
v___x_444_ = lean_array_uget_borrowed(v_as_421_, v_mid_429_);
v___x_445_ = lean_array_uget_borrowed(v_as_421_, v_lo_422_);
lean_inc_ref(v_lt_419_);
lean_inc(v___x_445_);
lean_inc(v___x_444_);
v___x_446_ = lean_apply_2(v_lt_419_, v___x_444_, v___x_445_);
v___x_447_ = lean_unbox(v___x_446_);
if (v___x_447_ == 0)
{
v___y_438_ = v_as_421_;
goto v___jp_437_;
}
else
{
lean_object* v___x_448_; 
v___x_448_ = lean_array_uswap(v_as_421_, v_lo_422_, v_mid_429_);
v___y_438_ = v___x_448_;
goto v___jp_437_;
}
v___jp_430_:
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; uint8_t v___x_435_; 
v___x_432_ = lean_array_uget_borrowed(v___y_431_, v_mid_429_);
v___x_433_ = lean_array_uget_borrowed(v___y_431_, v_hi_423_);
lean_inc(v___x_433_);
lean_inc(v___x_432_);
v___x_434_ = lean_apply_2(v_lt_419_, v___x_432_, v___x_433_);
v___x_435_ = lean_unbox(v___x_434_);
if (v___x_435_ == 0)
{
return v___y_431_;
}
else
{
lean_object* v___x_436_; 
v___x_436_ = lean_array_uswap(v___y_431_, v_mid_429_, v_hi_423_);
return v___x_436_;
}
}
v___jp_437_:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_439_ = lean_array_uget_borrowed(v___y_438_, v_hi_423_);
v___x_440_ = lean_array_uget_borrowed(v___y_438_, v_lo_422_);
lean_inc_ref(v_lt_419_);
lean_inc(v___x_440_);
lean_inc(v___x_439_);
v___x_441_ = lean_apply_2(v_lt_419_, v___x_439_, v___x_440_);
v___x_442_ = lean_unbox(v___x_441_);
if (v___x_442_ == 0)
{
v___y_431_ = v___y_438_;
goto v___jp_430_;
}
else
{
lean_object* v___x_443_; 
v___x_443_ = lean_array_uswap(v___y_438_, v_lo_422_, v_hi_423_);
v___y_431_ = v___x_443_;
goto v___jp_430_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot___boxed(lean_object* v_00_u03b1_449_, lean_object* v_lt_450_, lean_object* v_n_451_, lean_object* v_as_452_, lean_object* v_lo_453_, lean_object* v_hi_454_, lean_object* v_w_455_, lean_object* v_hhn_456_){
_start:
{
size_t v_lo_boxed_457_; size_t v_hi_boxed_458_; lean_object* v_res_459_; 
v_lo_boxed_457_ = lean_unbox_usize(v_lo_453_);
lean_dec(v_lo_453_);
v_hi_boxed_458_ = lean_unbox_usize(v_hi_454_);
lean_dec(v_hi_454_);
v_res_459_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortPivot(v_00_u03b1_449_, v_lt_450_, v_n_451_, v_as_452_, v_lo_boxed_457_, v_hi_boxed_458_, v_w_455_, v_hhn_456_);
lean_dec(v_n_451_);
return v_res_459_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__1(void){
_start:
{
lean_object* v___x_460_; 
v___x_460_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_460_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__3(void){
_start:
{
lean_object* v___x_461_; 
v___x_461_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_461_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__5(void){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_462_;
}
}
static lean_object* _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__7(void){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = lean_obj_once(&l_Array_qpartition___auto__1___closed__26, &l_Array_qpartition___auto__1___closed__26_once, _init_l_Array_qpartition___auto__1___closed__26);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(lean_object* v_lt_464_, lean_object* v_as_465_, size_t v_lo_466_, size_t v_hi_467_, size_t v_i_468_, size_t v_k_469_){
_start:
{
lean_object* v___y_471_; uint8_t v___x_484_; 
v___x_484_ = lean_usize_dec_lt(v_k_469_, v_hi_467_);
if (v___x_484_ == 0)
{
uint8_t v___x_485_; 
v___x_485_ = lean_usize_dec_eq(v_lo_466_, v_hi_467_);
if (v___x_485_ == 0)
{
lean_object* v_as_486_; uint8_t v___x_487_; 
v_as_486_ = lean_array_uswap(v_as_465_, v_i_468_, v_hi_467_);
v___x_487_ = lean_usize_dec_le(v_hi_467_, v_i_468_);
if (v___x_487_ == 0)
{
lean_object* v___x_488_; size_t v___x_489_; size_t v___x_490_; 
lean_inc_ref(v_lt_464_);
v___x_488_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v_lt_464_, v_as_486_, v_lo_466_, v_i_468_, v_lo_466_, v_lo_466_);
v___x_489_ = ((size_t)1ULL);
v___x_490_ = lean_usize_add(v_i_468_, v___x_489_);
v_as_465_ = v___x_488_;
v_lo_466_ = v___x_490_;
v_i_468_ = v___x_490_;
v_k_469_ = v___x_490_;
goto _start;
}
else
{
lean_dec_ref(v_lt_464_);
return v_as_486_;
}
}
else
{
lean_dec_ref(v_lt_464_);
return v_as_465_;
}
}
else
{
uint8_t v___x_492_; 
v___x_492_ = lean_usize_dec_eq(v_k_469_, v_lo_466_);
if (v___x_492_ == 0)
{
v___y_471_ = v_as_465_;
goto v___jp_470_;
}
else
{
size_t v___x_493_; size_t v___x_494_; size_t v___x_495_; size_t v_mid_496_; lean_object* v___y_498_; lean_object* v___y_505_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_493_ = lean_usize_sub(v_hi_467_, v_lo_466_);
v___x_494_ = ((size_t)1ULL);
v___x_495_ = lean_usize_shift_right(v___x_493_, v___x_494_);
v_mid_496_ = lean_usize_add(v_lo_466_, v___x_495_);
v___x_511_ = lean_array_uget_borrowed(v_as_465_, v_mid_496_);
v___x_512_ = lean_array_uget_borrowed(v_as_465_, v_lo_466_);
lean_inc_ref(v_lt_464_);
lean_inc(v___x_512_);
lean_inc(v___x_511_);
v___x_513_ = lean_apply_2(v_lt_464_, v___x_511_, v___x_512_);
v___x_514_ = lean_unbox(v___x_513_);
if (v___x_514_ == 0)
{
v___y_505_ = v_as_465_;
goto v___jp_504_;
}
else
{
lean_object* v___x_515_; 
v___x_515_ = lean_array_uswap(v_as_465_, v_lo_466_, v_mid_496_);
v___y_505_ = v___x_515_;
goto v___jp_504_;
}
v___jp_497_:
{
lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_499_ = lean_array_uget_borrowed(v___y_498_, v_mid_496_);
v___x_500_ = lean_array_uget_borrowed(v___y_498_, v_hi_467_);
lean_inc_ref(v_lt_464_);
lean_inc(v___x_500_);
lean_inc(v___x_499_);
v___x_501_ = lean_apply_2(v_lt_464_, v___x_499_, v___x_500_);
v___x_502_ = lean_unbox(v___x_501_);
if (v___x_502_ == 0)
{
v___y_471_ = v___y_498_;
goto v___jp_470_;
}
else
{
lean_object* v___x_503_; 
v___x_503_ = lean_array_uswap(v___y_498_, v_mid_496_, v_hi_467_);
v___y_471_ = v___x_503_;
goto v___jp_470_;
}
}
v___jp_504_:
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v___x_506_ = lean_array_uget_borrowed(v___y_505_, v_hi_467_);
v___x_507_ = lean_array_uget_borrowed(v___y_505_, v_lo_466_);
lean_inc_ref(v_lt_464_);
lean_inc(v___x_507_);
lean_inc(v___x_506_);
v___x_508_ = lean_apply_2(v_lt_464_, v___x_506_, v___x_507_);
v___x_509_ = lean_unbox(v___x_508_);
if (v___x_509_ == 0)
{
v___y_498_ = v___y_505_;
goto v___jp_497_;
}
else
{
lean_object* v___x_510_; 
v___x_510_ = lean_array_uswap(v___y_505_, v_lo_466_, v_hi_467_);
v___y_498_ = v___x_510_;
goto v___jp_497_;
}
}
}
}
v___jp_470_:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_472_ = lean_array_uget_borrowed(v___y_471_, v_k_469_);
v___x_473_ = lean_array_uget_borrowed(v___y_471_, v_hi_467_);
lean_inc_ref(v_lt_464_);
lean_inc(v___x_473_);
lean_inc(v___x_472_);
v___x_474_ = lean_apply_2(v_lt_464_, v___x_472_, v___x_473_);
v___x_475_ = lean_unbox(v___x_474_);
if (v___x_475_ == 0)
{
size_t v___x_476_; size_t v___x_477_; 
v___x_476_ = ((size_t)1ULL);
v___x_477_ = lean_usize_add(v_k_469_, v___x_476_);
v_as_465_ = v___y_471_;
v_k_469_ = v___x_477_;
goto _start;
}
else
{
lean_object* v___x_479_; size_t v___x_480_; size_t v___x_481_; size_t v___x_482_; 
v___x_479_ = lean_array_uswap(v___y_471_, v_i_468_, v_k_469_);
v___x_480_ = ((size_t)1ULL);
v___x_481_ = lean_usize_add(v_i_468_, v___x_480_);
v___x_482_ = lean_usize_add(v_k_469_, v___x_480_);
v_as_465_ = v___x_479_;
v_i_468_ = v___x_481_;
v_k_469_ = v___x_482_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg___boxed(lean_object* v_lt_516_, lean_object* v_as_517_, lean_object* v_lo_518_, lean_object* v_hi_519_, lean_object* v_i_520_, lean_object* v_k_521_){
_start:
{
size_t v_lo_boxed_522_; size_t v_hi_boxed_523_; size_t v_i_boxed_524_; size_t v_k_boxed_525_; lean_object* v_res_526_; 
v_lo_boxed_522_ = lean_unbox_usize(v_lo_518_);
lean_dec(v_lo_518_);
v_hi_boxed_523_ = lean_unbox_usize(v_hi_519_);
lean_dec(v_hi_519_);
v_i_boxed_524_ = lean_unbox_usize(v_i_520_);
lean_dec(v_i_520_);
v_k_boxed_525_ = lean_unbox_usize(v_k_521_);
lean_dec(v_k_521_);
v_res_526_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v_lt_516_, v_as_517_, v_lo_boxed_522_, v_hi_boxed_523_, v_i_boxed_524_, v_k_boxed_525_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object* v_00_u03b1_527_, lean_object* v_lt_528_, lean_object* v_n_529_, lean_object* v_as_530_, size_t v_lo_531_, size_t v_hi_532_, size_t v_i_533_, size_t v_k_534_, lean_object* v_hli_535_, lean_object* v_hik_536_, lean_object* v_hkh_537_, lean_object* v_hhn_538_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v_lt_528_, v_as_530_, v_lo_531_, v_hi_532_, v_i_533_, v_k_534_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___boxed(lean_object* v_00_u03b1_540_, lean_object* v_lt_541_, lean_object* v_n_542_, lean_object* v_as_543_, lean_object* v_lo_544_, lean_object* v_hi_545_, lean_object* v_i_546_, lean_object* v_k_547_, lean_object* v_hli_548_, lean_object* v_hik_549_, lean_object* v_hkh_550_, lean_object* v_hhn_551_){
_start:
{
size_t v_lo_boxed_552_; size_t v_hi_boxed_553_; size_t v_i_boxed_554_; size_t v_k_boxed_555_; lean_object* v_res_556_; 
v_lo_boxed_552_ = lean_unbox_usize(v_lo_544_);
lean_dec(v_lo_544_);
v_hi_boxed_553_ = lean_unbox_usize(v_hi_545_);
lean_dec(v_hi_545_);
v_i_boxed_554_ = lean_unbox_usize(v_i_546_);
lean_dec(v_i_546_);
v_k_boxed_555_ = lean_unbox_usize(v_k_547_);
lean_dec(v_k_547_);
v_res_556_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(v_00_u03b1_540_, v_lt_541_, v_n_542_, v_as_543_, v_lo_boxed_552_, v_hi_boxed_553_, v_i_boxed_554_, v_k_boxed_555_, v_hli_548_, v_hik_549_, v_hkh_550_, v_hhn_551_);
lean_dec(v_n_542_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl___redArg(lean_object* v_lt_557_, lean_object* v_n_558_, lean_object* v_as_559_, lean_object* v_lo_560_, lean_object* v_hi_561_){
_start:
{
size_t v___x_562_; lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_562_ = lean_usize_of_nat(v_n_558_);
v___x_563_ = lean_usize_to_nat(v___x_562_);
v___x_564_ = lean_nat_dec_eq(v___x_563_, v_n_558_);
lean_dec(v___x_563_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; 
v___x_565_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v_lt_557_, v_n_558_, v_as_559_, v_lo_560_, v_hi_561_);
return v___x_565_;
}
else
{
size_t v_lo_566_; size_t v_hi_567_; lean_object* v___x_568_; 
v_lo_566_ = lean_usize_of_nat(v_lo_560_);
lean_dec(v_lo_560_);
v_hi_567_ = lean_usize_of_nat(v_hi_561_);
v___x_568_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v_lt_557_, v_as_559_, v_lo_566_, v_hi_567_, v_lo_566_, v_lo_566_);
return v___x_568_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl___redArg___boxed(lean_object* v_lt_569_, lean_object* v_n_570_, lean_object* v_as_571_, lean_object* v_lo_572_, lean_object* v_hi_573_){
_start:
{
lean_object* v_res_574_; 
v_res_574_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl___redArg(v_lt_569_, v_n_570_, v_as_571_, v_lo_572_, v_hi_573_);
lean_dec(v_hi_573_);
lean_dec(v_n_570_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl(lean_object* v_00_u03b1_575_, lean_object* v_lt_576_, lean_object* v_n_577_, lean_object* v_as_578_, lean_object* v_lo_579_, lean_object* v_hi_580_, lean_object* v_w_581_, lean_object* v_hlo_582_, lean_object* v_hhi_583_){
_start:
{
size_t v___x_584_; lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_584_ = lean_usize_of_nat(v_n_577_);
v___x_585_ = lean_usize_to_nat(v___x_584_);
v___x_586_ = lean_nat_dec_eq(v___x_585_, v_n_577_);
lean_dec(v___x_585_);
if (v___x_586_ == 0)
{
lean_object* v___x_587_; 
v___x_587_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v_lt_576_, v_n_577_, v_as_578_, v_lo_579_, v_hi_580_);
return v___x_587_;
}
else
{
size_t v_lo_588_; size_t v_hi_589_; lean_object* v___x_590_; 
v_lo_588_ = lean_usize_of_nat(v_lo_579_);
lean_dec(v_lo_579_);
v_hi_589_ = lean_usize_of_nat(v_hi_580_);
v___x_590_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v_lt_576_, v_as_578_, v_lo_588_, v_hi_589_, v_lo_588_, v_lo_588_);
return v___x_590_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl___boxed(lean_object* v_00_u03b1_591_, lean_object* v_lt_592_, lean_object* v_n_593_, lean_object* v_as_594_, lean_object* v_lo_595_, lean_object* v_hi_596_, lean_object* v_w_597_, lean_object* v_hlo_598_, lean_object* v_hhi_599_){
_start:
{
lean_object* v_res_600_; 
v_res_600_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl(v_00_u03b1_591_, v_lt_592_, v_n_593_, v_as_594_, v_lo_595_, v_hi_596_, v_w_597_, v_hlo_598_, v_hhi_599_);
lean_dec(v_hi_596_);
lean_dec(v_n_593_);
return v_res_600_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__2(void){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = ((lean_object*)(l_Array_qsort___auto__1___closed__0));
v___x_608_ = l_Lean_mkAtom(v___x_607_);
return v___x_608_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__3(void){
_start:
{
lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_609_ = lean_obj_once(&l_Array_qsort___auto__1___closed__2, &l_Array_qsort___auto__1___closed__2_once, _init_l_Array_qsort___auto__1___closed__2);
v___x_610_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_611_ = lean_array_push(v___x_610_, v___x_609_);
return v___x_611_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__10(void){
_start:
{
lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_626_ = ((lean_object*)(l_Array_qsort___auto__1___closed__9));
v___x_627_ = l_Lean_mkAtom(v___x_626_);
return v___x_627_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__11(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v___x_628_ = lean_obj_once(&l_Array_qsort___auto__1___closed__10, &l_Array_qsort___auto__1___closed__10_once, _init_l_Array_qsort___auto__1___closed__10);
v___x_629_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_630_ = lean_array_push(v___x_629_, v___x_628_);
return v___x_630_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__17(void){
_start:
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_644_ = ((lean_object*)(l_Array_qsort___auto__1___closed__16));
v___x_645_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_646_ = lean_array_push(v___x_645_, v___x_644_);
return v___x_646_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__18(void){
_start:
{
lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_647_ = lean_obj_once(&l_Array_qsort___auto__1___closed__17, &l_Array_qsort___auto__1___closed__17_once, _init_l_Array_qsort___auto__1___closed__17);
v___x_648_ = ((lean_object*)(l_Array_qsort___auto__1___closed__13));
v___x_649_ = lean_box(2);
v___x_650_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
lean_ctor_set(v___x_650_, 1, v___x_648_);
lean_ctor_set(v___x_650_, 2, v___x_647_);
return v___x_650_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__19(void){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_651_ = lean_obj_once(&l_Array_qsort___auto__1___closed__18, &l_Array_qsort___auto__1___closed__18_once, _init_l_Array_qsort___auto__1___closed__18);
v___x_652_ = lean_obj_once(&l_Array_qsort___auto__1___closed__11, &l_Array_qsort___auto__1___closed__11_once, _init_l_Array_qsort___auto__1___closed__11);
v___x_653_ = lean_array_push(v___x_652_, v___x_651_);
return v___x_653_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__20(void){
_start:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_654_ = lean_obj_once(&l_Array_qsort___auto__1___closed__19, &l_Array_qsort___auto__1___closed__19_once, _init_l_Array_qsort___auto__1___closed__19);
v___x_655_ = ((lean_object*)(l_Array_qsort___auto__1___closed__8));
v___x_656_ = lean_box(2);
v___x_657_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_657_, 0, v___x_656_);
lean_ctor_set(v___x_657_, 1, v___x_655_);
lean_ctor_set(v___x_657_, 2, v___x_654_);
return v___x_657_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__21(void){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_658_ = lean_obj_once(&l_Array_qsort___auto__1___closed__20, &l_Array_qsort___auto__1___closed__20_once, _init_l_Array_qsort___auto__1___closed__20);
v___x_659_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_660_ = lean_array_push(v___x_659_, v___x_658_);
return v___x_660_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__27(void){
_start:
{
lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_671_ = ((lean_object*)(l_Array_qsort___auto__1___closed__26));
v___x_672_ = l_Lean_mkAtom(v___x_671_);
return v___x_672_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__28(void){
_start:
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_673_ = lean_obj_once(&l_Array_qsort___auto__1___closed__27, &l_Array_qsort___auto__1___closed__27_once, _init_l_Array_qsort___auto__1___closed__27);
v___x_674_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_675_ = lean_array_push(v___x_674_, v___x_673_);
return v___x_675_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__29(void){
_start:
{
lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_676_ = lean_obj_once(&l_Array_qsort___auto__1___closed__18, &l_Array_qsort___auto__1___closed__18_once, _init_l_Array_qsort___auto__1___closed__18);
v___x_677_ = lean_obj_once(&l_Array_qsort___auto__1___closed__28, &l_Array_qsort___auto__1___closed__28_once, _init_l_Array_qsort___auto__1___closed__28);
v___x_678_ = lean_array_push(v___x_677_, v___x_676_);
return v___x_678_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__30(void){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; 
v___x_679_ = lean_obj_once(&l_Array_qsort___auto__1___closed__29, &l_Array_qsort___auto__1___closed__29_once, _init_l_Array_qsort___auto__1___closed__29);
v___x_680_ = ((lean_object*)(l_Array_qsort___auto__1___closed__25));
v___x_681_ = lean_box(2);
v___x_682_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
lean_ctor_set(v___x_682_, 1, v___x_680_);
lean_ctor_set(v___x_682_, 2, v___x_679_);
return v___x_682_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__31(void){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_683_ = lean_obj_once(&l_Array_qsort___auto__1___closed__30, &l_Array_qsort___auto__1___closed__30_once, _init_l_Array_qsort___auto__1___closed__30);
v___x_684_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_685_ = lean_array_push(v___x_684_, v___x_683_);
return v___x_685_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__33(void){
_start:
{
lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_687_ = ((lean_object*)(l_Array_qsort___auto__1___closed__32));
v___x_688_ = l_Lean_mkAtom(v___x_687_);
return v___x_688_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__34(void){
_start:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_689_ = lean_obj_once(&l_Array_qsort___auto__1___closed__33, &l_Array_qsort___auto__1___closed__33_once, _init_l_Array_qsort___auto__1___closed__33);
v___x_690_ = lean_obj_once(&l_Array_qsort___auto__1___closed__31, &l_Array_qsort___auto__1___closed__31_once, _init_l_Array_qsort___auto__1___closed__31);
v___x_691_ = lean_array_push(v___x_690_, v___x_689_);
return v___x_691_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__35(void){
_start:
{
lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_692_ = lean_obj_once(&l_Array_qsort___auto__1___closed__30, &l_Array_qsort___auto__1___closed__30_once, _init_l_Array_qsort___auto__1___closed__30);
v___x_693_ = lean_obj_once(&l_Array_qsort___auto__1___closed__34, &l_Array_qsort___auto__1___closed__34_once, _init_l_Array_qsort___auto__1___closed__34);
v___x_694_ = lean_array_push(v___x_693_, v___x_692_);
return v___x_694_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__36(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_695_ = lean_obj_once(&l_Array_qsort___auto__1___closed__35, &l_Array_qsort___auto__1___closed__35_once, _init_l_Array_qsort___auto__1___closed__35);
v___x_696_ = ((lean_object*)(l_Array_qsort___auto__1___closed__23));
v___x_697_ = lean_box(2);
v___x_698_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
lean_ctor_set(v___x_698_, 1, v___x_696_);
lean_ctor_set(v___x_698_, 2, v___x_695_);
return v___x_698_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__37(void){
_start:
{
lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_699_ = lean_obj_once(&l_Array_qsort___auto__1___closed__36, &l_Array_qsort___auto__1___closed__36_once, _init_l_Array_qsort___auto__1___closed__36);
v___x_700_ = lean_obj_once(&l_Array_qsort___auto__1___closed__21, &l_Array_qsort___auto__1___closed__21_once, _init_l_Array_qsort___auto__1___closed__21);
v___x_701_ = lean_array_push(v___x_700_, v___x_699_);
return v___x_701_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__39(void){
_start:
{
lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_703_ = ((lean_object*)(l_Array_qsort___auto__1___closed__38));
v___x_704_ = l_Lean_mkAtom(v___x_703_);
return v___x_704_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__40(void){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_705_ = lean_obj_once(&l_Array_qsort___auto__1___closed__39, &l_Array_qsort___auto__1___closed__39_once, _init_l_Array_qsort___auto__1___closed__39);
v___x_706_ = lean_obj_once(&l_Array_qsort___auto__1___closed__37, &l_Array_qsort___auto__1___closed__37_once, _init_l_Array_qsort___auto__1___closed__37);
v___x_707_ = lean_array_push(v___x_706_, v___x_705_);
return v___x_707_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__41(void){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_708_ = lean_obj_once(&l_Array_qsort___auto__1___closed__40, &l_Array_qsort___auto__1___closed__40_once, _init_l_Array_qsort___auto__1___closed__40);
v___x_709_ = ((lean_object*)(l_Array_qsort___auto__1___closed__6));
v___x_710_ = lean_box(2);
v___x_711_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
lean_ctor_set(v___x_711_, 1, v___x_709_);
lean_ctor_set(v___x_711_, 2, v___x_708_);
return v___x_711_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__42(void){
_start:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_712_ = lean_obj_once(&l_Array_qsort___auto__1___closed__41, &l_Array_qsort___auto__1___closed__41_once, _init_l_Array_qsort___auto__1___closed__41);
v___x_713_ = lean_obj_once(&l_Array_qsort___auto__1___closed__3, &l_Array_qsort___auto__1___closed__3_once, _init_l_Array_qsort___auto__1___closed__3);
v___x_714_ = lean_array_push(v___x_713_, v___x_712_);
return v___x_714_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__43(void){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_715_ = lean_obj_once(&l_Array_qsort___auto__1___closed__42, &l_Array_qsort___auto__1___closed__42_once, _init_l_Array_qsort___auto__1___closed__42);
v___x_716_ = ((lean_object*)(l_Array_qsort___auto__1___closed__1));
v___x_717_ = lean_box(2);
v___x_718_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
lean_ctor_set(v___x_718_, 1, v___x_716_);
lean_ctor_set(v___x_718_, 2, v___x_715_);
return v___x_718_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__44(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_719_ = lean_obj_once(&l_Array_qsort___auto__1___closed__43, &l_Array_qsort___auto__1___closed__43_once, _init_l_Array_qsort___auto__1___closed__43);
v___x_720_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_721_ = lean_array_push(v___x_720_, v___x_719_);
return v___x_721_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__45(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_722_ = lean_obj_once(&l_Array_qsort___auto__1___closed__44, &l_Array_qsort___auto__1___closed__44_once, _init_l_Array_qsort___auto__1___closed__44);
v___x_723_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__9));
v___x_724_ = lean_box(2);
v___x_725_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_725_, 0, v___x_724_);
lean_ctor_set(v___x_725_, 1, v___x_723_);
lean_ctor_set(v___x_725_, 2, v___x_722_);
return v___x_725_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__46(void){
_start:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_726_ = lean_obj_once(&l_Array_qsort___auto__1___closed__45, &l_Array_qsort___auto__1___closed__45_once, _init_l_Array_qsort___auto__1___closed__45);
v___x_727_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_728_ = lean_array_push(v___x_727_, v___x_726_);
return v___x_728_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__47(void){
_start:
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_729_ = lean_obj_once(&l_Array_qsort___auto__1___closed__46, &l_Array_qsort___auto__1___closed__46_once, _init_l_Array_qsort___auto__1___closed__46);
v___x_730_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__7));
v___x_731_ = lean_box(2);
v___x_732_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
lean_ctor_set(v___x_732_, 1, v___x_730_);
lean_ctor_set(v___x_732_, 2, v___x_729_);
return v___x_732_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__48(void){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_733_ = lean_obj_once(&l_Array_qsort___auto__1___closed__47, &l_Array_qsort___auto__1___closed__47_once, _init_l_Array_qsort___auto__1___closed__47);
v___x_734_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__5));
v___x_735_ = lean_array_push(v___x_734_, v___x_733_);
return v___x_735_;
}
}
static lean_object* _init_l_Array_qsort___auto__1___closed__49(void){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_736_ = lean_obj_once(&l_Array_qsort___auto__1___closed__48, &l_Array_qsort___auto__1___closed__48_once, _init_l_Array_qsort___auto__1___closed__48);
v___x_737_ = ((lean_object*)(l_Array_qpartition___auto__1___closed__4));
v___x_738_ = lean_box(2);
v___x_739_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
lean_ctor_set(v___x_739_, 1, v___x_737_);
lean_ctor_set(v___x_739_, 2, v___x_736_);
return v___x_739_;
}
}
static lean_object* _init_l_Array_qsort___auto__1(void){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = lean_obj_once(&l_Array_qsort___auto__1___closed__49, &l_Array_qsort___auto__1___closed__49_once, _init_l_Array_qsort___auto__1___closed__49);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Array_qsort___redArg(lean_object* v_as_741_, lean_object* v_lt_742_, lean_object* v_lo_743_, lean_object* v_hi_744_){
_start:
{
lean_object* v___x_745_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_757_; lean_object* v___y_758_; lean_object* v___x_760_; uint8_t v___x_761_; 
v___x_745_ = lean_array_get_size(v_as_741_);
v___x_760_ = lean_unsigned_to_nat(0u);
v___x_761_ = lean_nat_dec_eq(v___x_745_, v___x_760_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___y_765_; uint8_t v___x_767_; 
v___x_762_ = lean_unsigned_to_nat(1u);
v___x_763_ = lean_nat_sub(v___x_745_, v___x_762_);
v___x_767_ = lean_nat_dec_le(v_lo_743_, v___x_763_);
if (v___x_767_ == 0)
{
lean_dec(v_lo_743_);
lean_inc(v___x_763_);
v___y_765_ = v___x_763_;
goto v___jp_764_;
}
else
{
v___y_765_ = v_lo_743_;
goto v___jp_764_;
}
v___jp_764_:
{
uint8_t v___x_766_; 
v___x_766_ = lean_nat_dec_le(v_hi_744_, v___x_763_);
if (v___x_766_ == 0)
{
lean_dec(v_hi_744_);
v___y_757_ = v___y_765_;
v___y_758_ = v___x_763_;
goto v___jp_756_;
}
else
{
lean_dec(v___x_763_);
v___y_757_ = v___y_765_;
v___y_758_ = v_hi_744_;
goto v___jp_756_;
}
}
}
else
{
lean_dec(v_hi_744_);
lean_dec(v_lo_743_);
lean_dec_ref(v_lt_742_);
return v_as_741_;
}
v___jp_746_:
{
size_t v___x_749_; lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_749_ = lean_usize_of_nat(v___x_745_);
v___x_750_ = lean_usize_to_nat(v___x_749_);
v___x_751_ = lean_nat_dec_eq(v___x_750_, v___x_745_);
lean_dec(v___x_750_);
if (v___x_751_ == 0)
{
lean_object* v___x_752_; 
v___x_752_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v_lt_742_, v___x_745_, v_as_741_, v___y_747_, v___y_748_);
lean_dec(v___y_748_);
return v___x_752_;
}
else
{
size_t v_lo_753_; size_t v_hi_754_; lean_object* v___x_755_; 
v_lo_753_ = lean_usize_of_nat(v___y_747_);
lean_dec(v___y_747_);
v_hi_754_ = lean_usize_of_nat(v___y_748_);
lean_dec(v___y_748_);
v___x_755_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v_lt_742_, v_as_741_, v_lo_753_, v_hi_754_, v_lo_753_, v_lo_753_);
return v___x_755_;
}
}
v___jp_756_:
{
uint8_t v___x_759_; 
v___x_759_ = lean_nat_dec_le(v___y_757_, v___y_758_);
if (v___x_759_ == 0)
{
lean_dec(v___y_758_);
lean_inc(v___y_757_);
v___y_747_ = v___y_757_;
v___y_748_ = v___y_757_;
goto v___jp_746_;
}
else
{
v___y_747_ = v___y_757_;
v___y_748_ = v___y_758_;
goto v___jp_746_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_qsort(lean_object* v_00_u03b1_768_, lean_object* v_as_769_, lean_object* v_lt_770_, lean_object* v_lo_771_, lean_object* v_hi_772_){
_start:
{
lean_object* v___x_773_; lean_object* v___y_775_; lean_object* v___y_776_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___x_788_; uint8_t v___x_789_; 
v___x_773_ = lean_array_get_size(v_as_769_);
v___x_788_ = lean_unsigned_to_nat(0u);
v___x_789_ = lean_nat_dec_eq(v___x_773_, v___x_788_);
if (v___x_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___y_793_; uint8_t v___x_795_; 
v___x_790_ = lean_unsigned_to_nat(1u);
v___x_791_ = lean_nat_sub(v___x_773_, v___x_790_);
v___x_795_ = lean_nat_dec_le(v_lo_771_, v___x_791_);
if (v___x_795_ == 0)
{
lean_dec(v_lo_771_);
lean_inc(v___x_791_);
v___y_793_ = v___x_791_;
goto v___jp_792_;
}
else
{
v___y_793_ = v_lo_771_;
goto v___jp_792_;
}
v___jp_792_:
{
uint8_t v___x_794_; 
v___x_794_ = lean_nat_dec_le(v_hi_772_, v___x_791_);
if (v___x_794_ == 0)
{
lean_dec(v_hi_772_);
v___y_785_ = v___y_793_;
v___y_786_ = v___x_791_;
goto v___jp_784_;
}
else
{
lean_dec(v___x_791_);
v___y_785_ = v___y_793_;
v___y_786_ = v_hi_772_;
goto v___jp_784_;
}
}
}
else
{
lean_dec(v_hi_772_);
lean_dec(v_lo_771_);
lean_dec_ref(v_lt_770_);
return v_as_769_;
}
v___jp_774_:
{
size_t v___x_777_; lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_777_ = lean_usize_of_nat(v___x_773_);
v___x_778_ = lean_usize_to_nat(v___x_777_);
v___x_779_ = lean_nat_dec_eq(v___x_778_, v___x_773_);
lean_dec(v___x_778_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; 
v___x_780_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v_lt_770_, v___x_773_, v_as_769_, v___y_775_, v___y_776_);
lean_dec(v___y_776_);
return v___x_780_;
}
else
{
size_t v_lo_781_; size_t v_hi_782_; lean_object* v___x_783_; 
v_lo_781_ = lean_usize_of_nat(v___y_775_);
lean_dec(v___y_775_);
v_hi_782_ = lean_usize_of_nat(v___y_776_);
lean_dec(v___y_776_);
v___x_783_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v_lt_770_, v_as_769_, v_lo_781_, v_hi_782_, v_lo_781_, v_lo_781_);
return v___x_783_;
}
}
v___jp_784_:
{
uint8_t v___x_787_; 
v___x_787_ = lean_nat_dec_le(v___y_785_, v___y_786_);
if (v___x_787_ == 0)
{
lean_dec(v___y_786_);
lean_inc(v___y_785_);
v___y_775_ = v___y_785_;
v___y_776_ = v___y_785_;
goto v___jp_774_;
}
else
{
v___y_775_ = v___y_785_;
v___y_776_ = v___y_786_;
goto v___jp_774_;
}
}
}
}
LEAN_EXPORT uint8_t l_Array_qsortOrd___redArg___lam__0(lean_object* v_ord_796_, uint8_t v___x_797_, lean_object* v_x_798_, lean_object* v_y_799_){
_start:
{
lean_object* v___x_800_; uint8_t v___x_801_; 
v___x_800_ = lean_apply_2(v_ord_796_, v_x_798_, v_y_799_);
v___x_801_ = lean_unbox(v___x_800_);
if (v___x_801_ == 0)
{
uint8_t v___x_802_; 
v___x_802_ = 1;
return v___x_802_;
}
else
{
return v___x_797_;
}
}
}
LEAN_EXPORT lean_object* l_Array_qsortOrd___redArg___lam__0___boxed(lean_object* v_ord_803_, lean_object* v___x_804_, lean_object* v_x_805_, lean_object* v_y_806_){
_start:
{
uint8_t v___x_76__boxed_807_; uint8_t v_res_808_; lean_object* v_r_809_; 
v___x_76__boxed_807_ = lean_unbox(v___x_804_);
v_res_808_ = l_Array_qsortOrd___redArg___lam__0(v_ord_803_, v___x_76__boxed_807_, v_x_805_, v_y_806_);
v_r_809_ = lean_box(v_res_808_);
return v_r_809_;
}
}
LEAN_EXPORT lean_object* l_Array_qsortOrd___redArg(lean_object* v_ord_810_, lean_object* v_xs_811_){
_start:
{
lean_object* v___x_812_; lean_object* v___x_813_; uint8_t v___x_814_; 
v___x_812_ = lean_array_get_size(v_xs_811_);
v___x_813_ = lean_unsigned_to_nat(0u);
v___x_814_ = lean_nat_dec_eq(v___x_812_, v___x_813_);
if (v___x_814_ == 0)
{
lean_object* v___x_815_; lean_object* v___f_816_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___y_830_; uint8_t v___x_832_; 
v___x_815_ = lean_box(v___x_814_);
v___f_816_ = lean_alloc_closure((void*)(l_Array_qsortOrd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_816_, 0, v_ord_810_);
lean_closure_set(v___f_816_, 1, v___x_815_);
v___x_827_ = lean_unsigned_to_nat(1u);
v___x_828_ = lean_nat_sub(v___x_812_, v___x_827_);
v___x_832_ = lean_nat_dec_le(v___x_813_, v___x_828_);
if (v___x_832_ == 0)
{
lean_inc(v___x_828_);
v___y_830_ = v___x_828_;
goto v___jp_829_;
}
else
{
v___y_830_ = v___x_813_;
goto v___jp_829_;
}
v___jp_817_:
{
size_t v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_820_ = lean_usize_of_nat(v___x_812_);
v___x_821_ = lean_usize_to_nat(v___x_820_);
v___x_822_ = lean_nat_dec_eq(v___x_821_, v___x_812_);
lean_dec(v___x_821_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; 
v___x_823_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___redArg(v___f_816_, v___x_812_, v_xs_811_, v___y_818_, v___y_819_);
lean_dec(v___y_819_);
return v___x_823_;
}
else
{
size_t v_lo_824_; size_t v_hi_825_; lean_object* v___x_826_; 
v_lo_824_ = lean_usize_of_nat(v___y_818_);
lean_dec(v___y_818_);
v_hi_825_ = lean_usize_of_nat(v___y_819_);
lean_dec(v___y_819_);
v___x_826_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___redArg(v___f_816_, v_xs_811_, v_lo_824_, v_hi_825_, v_lo_824_, v_lo_824_);
return v___x_826_;
}
}
v___jp_829_:
{
uint8_t v___x_831_; 
v___x_831_ = lean_nat_dec_le(v___y_830_, v___x_828_);
if (v___x_831_ == 0)
{
lean_dec(v___x_828_);
lean_inc(v___y_830_);
v___y_818_ = v___y_830_;
v___y_819_ = v___y_830_;
goto v___jp_817_;
}
else
{
v___y_818_ = v___y_830_;
v___y_819_ = v___x_828_;
goto v___jp_817_;
}
}
}
else
{
lean_dec_ref(v_ord_810_);
return v_xs_811_;
}
}
}
LEAN_EXPORT lean_object* l_Array_qsortOrd(lean_object* v_00_u03b1_833_, lean_object* v_ord_834_, lean_object* v_xs_835_){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = l_Array_qsortOrd___redArg(v_ord_834_, v_xs_835_);
return v___x_836_;
}
}
lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Array_QSort_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Array_QSort_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Array_qpartition___auto__1 = _init_l_Array_qpartition___auto__1();
lean_mark_persistent(l_Array_qpartition___auto__1);
l_Array_qpartition___auto__3 = _init_l_Array_qpartition___auto__3();
lean_mark_persistent(l_Array_qpartition___auto__3);
l_Array_qpartition___auto__5 = _init_l_Array_qpartition___auto__5();
lean_mark_persistent(l_Array_qpartition___auto__5);
l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__2 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__2();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__2);
l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__4 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__4();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__4);
l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__6 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__6();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__6);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__1 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__1();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__1);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__3 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__3();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__3);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__5 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__5();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___auto__5);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__1 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__1();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__1);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__3 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__3();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__3);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__5 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__5();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__5);
l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__7 = _init_l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__7();
lean_mark_persistent(l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___auto__7);
l_Array_qsort___auto__1 = _init_l_Array_qsort___auto__1();
lean_mark_persistent(l_Array_qsort___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_UInt_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Lemmas(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Array_QSort_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_UInt_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_QSort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Array_QSort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Array_QSort_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
