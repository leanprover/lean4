// Lean compiler output
// Module: Lake.Check.Axioms
// Imports: public import LeanExport.Parse import Lake.Check.Util import Init.Data.ToString.Macro import Init.Data.Array.QSort import Lean.Data.Name import Std.Data.HashSet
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
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getUsedConstants(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Illegal axiom detected: '"};
static const lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__0 = (const lean_object*)&l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__0_value;
static const lean_string_object l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1 = (const lean_object*)&l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1_value;
static const lean_string_object l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Constant not found in solution '"};
static const lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__2 = (const lean_object*)&l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___closed__0 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___closed__0_value;
static const lean_ctor_object l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0 = (const lean_object*)&l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Check_usedAxioms___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_usedAxioms___closed__0;
static lean_once_cell_t l_Lake_Check_usedAxioms___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_usedAxioms___closed__1;
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Solution constant is not a theorem: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Const not found in solution: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Solution constant is not a definition: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Check_checkAxioms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Check_checkAxioms___closed__0 = (const lean_object*)&l_Lake_Check_checkAxioms___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Check_checkAxioms(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_checkAxioms___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_value_5_; lean_object* v_tail_6_; uint8_t v___x_7_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_value_5_ = lean_ctor_get(v_x_2_, 1);
v_tail_6_ = lean_ctor_get(v_x_2_, 2);
v___x_7_ = lean_name_eq(v_key_4_, v_a_1_);
if (v___x_7_ == 0)
{
v_x_2_ = v_tail_6_;
goto _start;
}
else
{
lean_object* v___x_9_; 
lean_inc(v_value_5_);
v___x_9_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_9_, 0, v_value_5_);
return v___x_9_;
}
}
else
{
lean_object* v___x_3_; 
v___x_3_ = lean_box(0);
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg___boxed(lean_object* v_a_10_, lean_object* v_x_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg(v_a_10_, v_x_11_);
lean_dec(v_x_11_);
lean_dec(v_a_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(lean_object* v_m_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_buckets_15_; lean_object* v___x_16_; uint64_t v___y_18_; 
v_buckets_15_ = lean_ctor_get(v_m_13_, 1);
v___x_16_ = lean_array_get_size(v_buckets_15_);
if (lean_obj_tag(v_a_14_) == 0)
{
uint64_t v___x_32_; 
v___x_32_ = 1723ULL;
v___y_18_ = v___x_32_;
goto v___jp_17_;
}
else
{
uint64_t v_hash_33_; 
v_hash_33_ = lean_ctor_get_uint64(v_a_14_, sizeof(void*)*2);
v___y_18_ = v_hash_33_;
goto v___jp_17_;
}
v___jp_17_:
{
uint64_t v___x_19_; uint64_t v___x_20_; uint64_t v_fold_21_; uint64_t v___x_22_; uint64_t v___x_23_; uint64_t v___x_24_; size_t v___x_25_; size_t v___x_26_; size_t v___x_27_; size_t v___x_28_; size_t v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_19_ = 32ULL;
v___x_20_ = lean_uint64_shift_right(v___y_18_, v___x_19_);
v_fold_21_ = lean_uint64_xor(v___y_18_, v___x_20_);
v___x_22_ = 16ULL;
v___x_23_ = lean_uint64_shift_right(v_fold_21_, v___x_22_);
v___x_24_ = lean_uint64_xor(v_fold_21_, v___x_23_);
v___x_25_ = lean_uint64_to_usize(v___x_24_);
v___x_26_ = lean_usize_of_nat(v___x_16_);
v___x_27_ = ((size_t)1ULL);
v___x_28_ = lean_usize_sub(v___x_26_, v___x_27_);
v___x_29_ = lean_usize_land(v___x_25_, v___x_28_);
v___x_30_ = lean_array_uget_borrowed(v_buckets_15_, v___x_29_);
v___x_31_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg(v_a_14_, v___x_30_);
return v___x_31_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg___boxed(lean_object* v_m_34_, lean_object* v_a_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_m_34_, v_a_35_);
lean_dec(v_a_35_);
lean_dec_ref(v_m_34_);
return v_res_36_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(lean_object* v_a_37_, lean_object* v_x_38_){
_start:
{
if (!lean_is_scalar(v_x_38_))
{
lean_object* v_key_40_; lean_object* v_tail_41_; uint8_t v___x_42_; 
v_key_40_ = lean_ctor_get(v_x_38_, 0);
v_tail_41_ = lean_ctor_get(v_x_38_, 2);
v___x_42_ = lean_name_eq(v_key_40_, v_a_37_);
if (v___x_42_ == 0)
{
v_x_38_ = v_tail_41_;
goto _start;
}
else
{
return v___x_42_;
}
}
else
{
uint8_t v___x_39_; 
v___x_39_ = 0;
return v___x_39_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg___boxed(lean_object* v_a_44_, lean_object* v_x_45_){
_start:
{
uint8_t v_res_46_; lean_object* v_r_47_; 
v_res_46_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_44_, v_x_45_);
lean_dec(v_x_45_);
lean_dec(v_a_44_);
v_r_47_ = lean_box(v_res_46_);
return v_r_47_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(lean_object* v_m_48_, lean_object* v_a_49_){
_start:
{
lean_object* v_buckets_50_; lean_object* v___x_51_; uint64_t v___y_53_; 
v_buckets_50_ = lean_ctor_get(v_m_48_, 1);
v___x_51_ = lean_array_get_size(v_buckets_50_);
if (lean_obj_tag(v_a_49_) == 0)
{
uint64_t v___x_67_; 
v___x_67_ = 1723ULL;
v___y_53_ = v___x_67_;
goto v___jp_52_;
}
else
{
uint64_t v_hash_68_; 
v_hash_68_ = lean_ctor_get_uint64(v_a_49_, sizeof(void*)*2);
v___y_53_ = v_hash_68_;
goto v___jp_52_;
}
v___jp_52_:
{
uint64_t v___x_54_; uint64_t v___x_55_; uint64_t v_fold_56_; uint64_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; size_t v___x_60_; size_t v___x_61_; size_t v___x_62_; size_t v___x_63_; size_t v___x_64_; lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_54_ = 32ULL;
v___x_55_ = lean_uint64_shift_right(v___y_53_, v___x_54_);
v_fold_56_ = lean_uint64_xor(v___y_53_, v___x_55_);
v___x_57_ = 16ULL;
v___x_58_ = lean_uint64_shift_right(v_fold_56_, v___x_57_);
v___x_59_ = lean_uint64_xor(v_fold_56_, v___x_58_);
v___x_60_ = lean_uint64_to_usize(v___x_59_);
v___x_61_ = lean_usize_of_nat(v___x_51_);
v___x_62_ = ((size_t)1ULL);
v___x_63_ = lean_usize_sub(v___x_61_, v___x_62_);
v___x_64_ = lean_usize_land(v___x_60_, v___x_63_);
v___x_65_ = lean_array_uget_borrowed(v_buckets_50_, v___x_64_);
v___x_66_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_49_, v___x_65_);
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg___boxed(lean_object* v_m_69_, lean_object* v_a_70_){
_start:
{
uint8_t v_res_71_; lean_object* v_r_72_; 
v_res_71_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(v_m_69_, v_a_70_);
lean_dec(v_a_70_);
lean_dec_ref(v_m_69_);
v_r_72_ = lean_box(v_res_71_);
return v_r_72_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst(lean_object* v_n_76_, lean_object* v_a_77_, lean_object* v_a_78_){
_start:
{
lean_object* v___y_80_; lean_object* v_solution_100_; lean_object* v_legalAxioms_101_; lean_object* v_constMap_102_; lean_object* v___x_103_; 
v_solution_100_ = lean_ctor_get(v_a_77_, 0);
v_legalAxioms_101_ = lean_ctor_get(v_a_77_, 1);
v_constMap_102_ = lean_ctor_get(v_solution_100_, 0);
v___x_103_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_102_, v_n_76_);
if (lean_obj_tag(v___x_103_) == 1)
{
lean_object* v_val_104_; 
v_val_104_ = lean_ctor_get(v___x_103_, 0);
lean_inc(v_val_104_);
lean_dec_ref_known(v___x_103_, 1);
if (lean_obj_tag(v_val_104_) == 0)
{
lean_object* v_val_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_121_; 
v_val_105_ = lean_ctor_get(v_val_104_, 0);
v_isSharedCheck_121_ = !lean_is_exclusive(v_val_104_);
if (v_isSharedCheck_121_ == 0)
{
v___x_107_ = v_val_104_;
v_isShared_108_ = v_isSharedCheck_121_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_val_105_);
lean_dec(v_val_104_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_121_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v_toConstantVal_109_; lean_object* v_name_110_; uint8_t v___x_111_; 
v_toConstantVal_109_ = lean_ctor_get(v_val_105_, 0);
lean_inc_ref(v_toConstantVal_109_);
lean_dec_ref(v_val_105_);
v_name_110_ = lean_ctor_get(v_toConstantVal_109_, 0);
lean_inc(v_name_110_);
lean_dec_ref(v_toConstantVal_109_);
v___x_111_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(v_legalAxioms_101_, v_name_110_);
lean_dec(v_name_110_);
if (v___x_111_ == 0)
{
uint8_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_119_; 
lean_dec_ref(v_a_78_);
v___x_112_ = 1;
v___x_113_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__0));
v___x_114_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_76_, v___x_112_);
v___x_115_ = lean_string_append(v___x_113_, v___x_114_);
lean_dec_ref(v___x_114_);
v___x_116_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_117_ = lean_string_append(v___x_115_, v___x_116_);
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 0, v___x_117_);
v___x_119_ = v___x_107_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v___x_117_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
return v___x_119_;
}
}
else
{
lean_del_object(v___x_107_);
v___y_80_ = v_a_78_;
goto v___jp_79_;
}
}
}
else
{
lean_dec(v_val_104_);
v___y_80_ = v_a_78_;
goto v___jp_79_;
}
}
else
{
lean_object* v___x_122_; uint8_t v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
lean_dec(v___x_103_);
lean_dec_ref(v_a_78_);
v___x_122_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__2));
v___x_123_ = 1;
v___x_124_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_76_, v___x_123_);
v___x_125_ = lean_string_append(v___x_122_, v___x_124_);
lean_dec_ref(v___x_124_);
v___x_126_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_127_ = lean_string_append(v___x_125_, v___x_126_);
v___x_128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
return v___x_128_;
}
v___jp_79_:
{
lean_object* v_worklist_81_; lean_object* v_checked_82_; uint8_t v___x_83_; 
v_worklist_81_ = lean_ctor_get(v___y_80_, 0);
v_checked_82_ = lean_ctor_get(v___y_80_, 1);
v___x_83_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(v_checked_82_, v_n_76_);
if (v___x_83_ == 0)
{
lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_94_; 
lean_inc_ref(v_checked_82_);
lean_inc_ref(v_worklist_81_);
v_isSharedCheck_94_ = !lean_is_exclusive(v___y_80_);
if (v_isSharedCheck_94_ == 0)
{
lean_object* v_unused_95_; lean_object* v_unused_96_; 
v_unused_95_ = lean_ctor_get(v___y_80_, 1);
lean_dec(v_unused_95_);
v_unused_96_ = lean_ctor_get(v___y_80_, 0);
lean_dec(v_unused_96_);
v___x_85_ = v___y_80_;
v_isShared_86_ = v_isSharedCheck_94_;
goto v_resetjp_84_;
}
else
{
lean_dec(v___y_80_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_94_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_90_; 
v___x_87_ = lean_box(0);
v___x_88_ = lean_array_push(v_worklist_81_, v_n_76_);
if (v_isShared_86_ == 0)
{
lean_ctor_set(v___x_85_, 0, v___x_88_);
v___x_90_ = v___x_85_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v___x_88_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_checked_82_);
v___x_90_ = v_reuseFailAlloc_93_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_87_);
lean_ctor_set(v___x_91_, 1, v___x_90_);
v___x_92_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_92_, 0, v___x_91_);
return v___x_92_;
}
}
}
else
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
lean_dec(v_n_76_);
v___x_97_ = lean_box(0);
v___x_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___y_80_);
v___x_99_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___boxed(lean_object* v_n_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst(v_n_129_, v_a_130_, v_a_131_);
lean_dec_ref(v_a_130_);
return v_res_132_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0(lean_object* v_00_u03b2_133_, lean_object* v_m_134_, lean_object* v_a_135_){
_start:
{
uint8_t v___x_136_; 
v___x_136_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(v_m_134_, v_a_135_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___boxed(lean_object* v_00_u03b2_137_, lean_object* v_m_138_, lean_object* v_a_139_){
_start:
{
uint8_t v_res_140_; lean_object* v_r_141_; 
v_res_140_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0(v_00_u03b2_137_, v_m_138_, v_a_139_);
lean_dec(v_a_139_);
lean_dec_ref(v_m_138_);
v_r_141_ = lean_box(v_res_140_);
return v_r_141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1(lean_object* v_00_u03b2_142_, lean_object* v_m_143_, lean_object* v_a_144_){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_m_143_, v_a_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___boxed(lean_object* v_00_u03b2_146_, lean_object* v_m_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_res_149_; 
v_res_149_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1(v_00_u03b2_146_, v_m_147_, v_a_148_);
lean_dec(v_a_148_);
lean_dec_ref(v_m_147_);
return v_res_149_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0(lean_object* v_00_u03b2_150_, lean_object* v_a_151_, lean_object* v_x_152_){
_start:
{
uint8_t v___x_153_; 
v___x_153_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_151_, v_x_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___boxed(lean_object* v_00_u03b2_154_, lean_object* v_a_155_, lean_object* v_x_156_){
_start:
{
uint8_t v_res_157_; lean_object* v_r_158_; 
v_res_157_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0(v_00_u03b2_154_, v_a_155_, v_x_156_);
lean_dec(v_x_156_);
lean_dec(v_a_155_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2(lean_object* v_00_u03b2_159_, lean_object* v_a_160_, lean_object* v_x_161_){
_start:
{
lean_object* v___x_162_; 
v___x_162_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg(v_a_160_, v_x_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___boxed(lean_object* v_00_u03b2_163_, lean_object* v_a_164_, lean_object* v_x_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2(v_00_u03b2_163_, v_a_164_, v_x_165_);
lean_dec(v_x_165_);
lean_dec(v_a_164_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_167_, lean_object* v_x_168_){
_start:
{
if (!lean_is_scalar(v_x_168_))
{
lean_object* v_key_169_; lean_object* v_value_170_; lean_object* v_tail_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_197_; 
v_key_169_ = lean_ctor_get(v_x_168_, 0);
v_value_170_ = lean_ctor_get(v_x_168_, 1);
v_tail_171_ = lean_ctor_get(v_x_168_, 2);
v_isSharedCheck_197_ = !lean_is_exclusive(v_x_168_);
if (v_isSharedCheck_197_ == 0)
{
v___x_173_ = v_x_168_;
v_isShared_174_ = v_isSharedCheck_197_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_tail_171_);
lean_inc(v_value_170_);
lean_inc(v_key_169_);
lean_dec(v_x_168_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_197_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___x_175_; uint64_t v___y_177_; 
v___x_175_ = lean_array_get_size(v_x_167_);
if (lean_obj_tag(v_key_169_) == 0)
{
uint64_t v___x_195_; 
v___x_195_ = 1723ULL;
v___y_177_ = v___x_195_;
goto v___jp_176_;
}
else
{
uint64_t v_hash_196_; 
v_hash_196_ = lean_ctor_get_uint64(v_key_169_, sizeof(void*)*2);
v___y_177_ = v_hash_196_;
goto v___jp_176_;
}
v___jp_176_:
{
uint64_t v___x_178_; uint64_t v___x_179_; uint64_t v_fold_180_; uint64_t v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; size_t v___x_184_; size_t v___x_185_; size_t v___x_186_; size_t v___x_187_; size_t v___x_188_; lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_178_ = 32ULL;
v___x_179_ = lean_uint64_shift_right(v___y_177_, v___x_178_);
v_fold_180_ = lean_uint64_xor(v___y_177_, v___x_179_);
v___x_181_ = 16ULL;
v___x_182_ = lean_uint64_shift_right(v_fold_180_, v___x_181_);
v___x_183_ = lean_uint64_xor(v_fold_180_, v___x_182_);
v___x_184_ = lean_uint64_to_usize(v___x_183_);
v___x_185_ = lean_usize_of_nat(v___x_175_);
v___x_186_ = ((size_t)1ULL);
v___x_187_ = lean_usize_sub(v___x_185_, v___x_186_);
v___x_188_ = lean_usize_land(v___x_184_, v___x_187_);
v___x_189_ = lean_array_uget_borrowed(v_x_167_, v___x_188_);
lean_inc(v___x_189_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 2, v___x_189_);
v___x_191_ = v___x_173_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v_key_169_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_value_170_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v___x_189_);
v___x_191_ = v_reuseFailAlloc_194_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
lean_object* v___x_192_; 
v___x_192_ = lean_array_uset(v_x_167_, v___x_188_, v___x_191_);
v_x_167_ = v___x_192_;
v_x_168_ = v_tail_171_;
goto _start;
}
}
}
}
else
{
return v_x_167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5___redArg(lean_object* v_i_198_, lean_object* v_source_199_, lean_object* v_target_200_){
_start:
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = lean_array_get_size(v_source_199_);
v___x_202_ = lean_nat_dec_lt(v_i_198_, v___x_201_);
if (v___x_202_ == 0)
{
lean_dec_ref(v_source_199_);
lean_dec(v_i_198_);
return v_target_200_;
}
else
{
lean_object* v_xs_203_; lean_object* v_es_204_; lean_object* v___x_205_; lean_object* v_source_206_; lean_object* v_target_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v_xs_203_ = lean_ensure_exclusive_array(v_source_199_);
v_es_204_ = lean_array_fget_borrowed(v_xs_203_, v_i_198_);
v___x_205_ = lean_box(0);
v_source_206_ = lean_array_fset_exclusive_no_dec(v_xs_203_, v_i_198_, v___x_205_);
v_target_207_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6___redArg(v_target_200_, v_es_204_);
v___x_208_ = lean_unsigned_to_nat(1u);
v___x_209_ = lean_nat_add(v_i_198_, v___x_208_);
lean_dec(v_i_198_);
v_i_198_ = v___x_209_;
v_source_199_ = v_source_206_;
v_target_200_ = v_target_207_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(lean_object* v_data_211_){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v_nbuckets_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_212_ = lean_array_get_size(v_data_211_);
v___x_213_ = lean_unsigned_to_nat(2u);
v_nbuckets_214_ = lean_nat_mul(v___x_212_, v___x_213_);
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_box(0);
v___x_217_ = lean_mk_array(v_nbuckets_214_, v___x_216_);
v___x_218_ = lean_array_propagate_mark(v_data_211_, v___x_217_);
v___x_219_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5___redArg(v___x_215_, v_data_211_, v___x_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(lean_object* v_m_220_, lean_object* v_a_221_, lean_object* v_b_222_){
_start:
{
lean_object* v_size_223_; lean_object* v_buckets_224_; lean_object* v___x_225_; uint64_t v___y_227_; 
v_size_223_ = lean_ctor_get(v_m_220_, 0);
v_buckets_224_ = lean_ctor_get(v_m_220_, 1);
v___x_225_ = lean_array_get_size(v_buckets_224_);
if (lean_obj_tag(v_a_221_) == 0)
{
uint64_t v___x_264_; 
v___x_264_ = 1723ULL;
v___y_227_ = v___x_264_;
goto v___jp_226_;
}
else
{
uint64_t v_hash_265_; 
v_hash_265_ = lean_ctor_get_uint64(v_a_221_, sizeof(void*)*2);
v___y_227_ = v_hash_265_;
goto v___jp_226_;
}
v___jp_226_:
{
uint64_t v___x_228_; uint64_t v___x_229_; uint64_t v_fold_230_; uint64_t v___x_231_; uint64_t v___x_232_; uint64_t v___x_233_; size_t v___x_234_; size_t v___x_235_; size_t v___x_236_; size_t v___x_237_; size_t v___x_238_; lean_object* v_bkt_239_; uint8_t v___x_240_; 
v___x_228_ = 32ULL;
v___x_229_ = lean_uint64_shift_right(v___y_227_, v___x_228_);
v_fold_230_ = lean_uint64_xor(v___y_227_, v___x_229_);
v___x_231_ = 16ULL;
v___x_232_ = lean_uint64_shift_right(v_fold_230_, v___x_231_);
v___x_233_ = lean_uint64_xor(v_fold_230_, v___x_232_);
v___x_234_ = lean_uint64_to_usize(v___x_233_);
v___x_235_ = lean_usize_of_nat(v___x_225_);
v___x_236_ = ((size_t)1ULL);
v___x_237_ = lean_usize_sub(v___x_235_, v___x_236_);
v___x_238_ = lean_usize_land(v___x_234_, v___x_237_);
v_bkt_239_ = lean_array_uget_borrowed(v_buckets_224_, v___x_238_);
v___x_240_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_221_, v_bkt_239_);
if (v___x_240_ == 0)
{
lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_261_; 
lean_inc_ref(v_buckets_224_);
lean_inc(v_size_223_);
v_isSharedCheck_261_ = !lean_is_exclusive(v_m_220_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_262_ = lean_ctor_get(v_m_220_, 1);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_m_220_, 0);
lean_dec(v_unused_263_);
v___x_242_ = v_m_220_;
v_isShared_243_ = v_isSharedCheck_261_;
goto v_resetjp_241_;
}
else
{
lean_dec(v_m_220_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_261_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_244_; lean_object* v_size_x27_245_; lean_object* v___x_246_; lean_object* v_buckets_x27_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_244_ = lean_unsigned_to_nat(1u);
v_size_x27_245_ = lean_nat_add(v_size_223_, v___x_244_);
lean_dec(v_size_223_);
lean_inc(v_bkt_239_);
v___x_246_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_246_, 0, v_a_221_);
lean_ctor_set(v___x_246_, 1, v_b_222_);
lean_ctor_set(v___x_246_, 2, v_bkt_239_);
v_buckets_x27_247_ = lean_array_uset(v_buckets_224_, v___x_238_, v___x_246_);
v___x_248_ = lean_unsigned_to_nat(4u);
v___x_249_ = lean_nat_mul(v_size_x27_245_, v___x_248_);
v___x_250_ = lean_unsigned_to_nat(3u);
v___x_251_ = lean_nat_div(v___x_249_, v___x_250_);
lean_dec(v___x_249_);
v___x_252_ = lean_array_get_size(v_buckets_x27_247_);
v___x_253_ = lean_nat_dec_le(v___x_251_, v___x_252_);
lean_dec(v___x_251_);
if (v___x_253_ == 0)
{
lean_object* v_val_254_; lean_object* v___x_256_; 
v_val_254_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(v_buckets_x27_247_);
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 1, v_val_254_);
lean_ctor_set(v___x_242_, 0, v_size_x27_245_);
v___x_256_ = v___x_242_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_size_x27_245_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_val_254_);
v___x_256_ = v_reuseFailAlloc_257_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
return v___x_256_;
}
}
else
{
lean_object* v___x_259_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 1, v_buckets_x27_247_);
lean_ctor_set(v___x_242_, 0, v_size_x27_245_);
v___x_259_ = v___x_242_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_size_x27_245_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_buckets_x27_247_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
}
else
{
lean_dec(v_b_222_);
lean_dec(v_a_221_);
return v_m_220_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(lean_object* v_f_266_, lean_object* v_as_267_, size_t v_i_268_, size_t v_stop_269_, lean_object* v_b_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
uint8_t v___x_273_; 
v___x_273_ = lean_usize_dec_eq(v_i_268_, v_stop_269_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = lean_array_uget_borrowed(v_as_267_, v_i_268_);
lean_inc_ref(v_f_266_);
lean_inc_ref(v___y_271_);
lean_inc(v___x_274_);
v___x_275_ = lean_apply_3(v_f_266_, v___x_274_, v___y_271_, v___y_272_);
if (lean_ptr_tag(v___x_275_) == 0)
{
lean_dec_ref(v_f_266_);
return v___x_275_;
}
else
{
lean_object* v_a_276_; lean_object* v_fst_277_; lean_object* v_snd_278_; size_t v___x_279_; size_t v___x_280_; 
v_a_276_ = lean_ctor_get(v___x_275_, 0);
lean_inc(v_a_276_);
lean_dec_ref_known(v___x_275_, 1);
v_fst_277_ = lean_ctor_get(v_a_276_, 0);
lean_inc(v_fst_277_);
v_snd_278_ = lean_ctor_get(v_a_276_, 1);
lean_inc(v_snd_278_);
lean_dec(v_a_276_);
v___x_279_ = ((size_t)1ULL);
v___x_280_ = lean_usize_add(v_i_268_, v___x_279_);
v_i_268_ = v___x_280_;
v_b_270_ = v_fst_277_;
v___y_272_ = v_snd_278_;
goto _start;
}
}
else
{
lean_object* v___x_282_; lean_object* v___x_283_; 
lean_dec_ref(v_f_266_);
v___x_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_282_, 0, v_b_270_);
lean_ctor_set(v___x_282_, 1, v___y_272_);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
return v___x_283_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0___boxed(lean_object* v_f_284_, lean_object* v_as_285_, lean_object* v_i_286_, lean_object* v_stop_287_, lean_object* v_b_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
size_t v_i_boxed_291_; size_t v_stop_boxed_292_; lean_object* v_res_293_; 
v_i_boxed_291_ = lean_unbox_usize(v_i_286_);
lean_dec(v_i_286_);
v_stop_boxed_292_ = lean_unbox_usize(v_stop_287_);
lean_dec(v_stop_287_);
v_res_293_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(v_f_284_, v_as_285_, v_i_boxed_291_, v_stop_boxed_292_, v_b_288_, v___y_289_, v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec_ref(v_as_285_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(lean_object* v_f_294_, lean_object* v_as_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
if (!lean_is_scalar(v_as_295_))
{
lean_object* v_head_301_; lean_object* v_tail_302_; lean_object* v_ctor_303_; lean_object* v_rhs_304_; lean_object* v___x_305_; 
v_head_301_ = lean_ctor_get(v_as_295_, 0);
lean_inc(v_head_301_);
v_tail_302_ = lean_ctor_get(v_as_295_, 1);
lean_inc(v_tail_302_);
lean_dec_ref_known(v_as_295_, 2);
v_ctor_303_ = lean_ctor_get(v_head_301_, 0);
lean_inc(v_ctor_303_);
v_rhs_304_ = lean_ctor_get(v_head_301_, 2);
lean_inc_ref(v_rhs_304_);
lean_dec(v_head_301_);
lean_inc_ref(v_f_294_);
lean_inc_ref(v___y_296_);
v___x_305_ = lean_apply_3(v_f_294_, v_ctor_303_, v___y_296_, v___y_297_);
if (lean_ptr_tag(v___x_305_) == 0)
{
lean_dec_ref(v_rhs_304_);
lean_dec(v_tail_302_);
lean_dec_ref(v_f_294_);
return v___x_305_;
}
else
{
lean_object* v_a_306_; lean_object* v_snd_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v_a_306_ = lean_ctor_get(v___x_305_, 0);
lean_inc(v_a_306_);
lean_dec_ref_known(v___x_305_, 1);
v_snd_307_ = lean_ctor_get(v_a_306_, 1);
lean_inc(v_snd_307_);
lean_dec(v_a_306_);
v___x_308_ = lean_unsigned_to_nat(0u);
v___x_309_ = l_Lean_Expr_getUsedConstants(v_rhs_304_);
v___x_310_ = lean_array_get_size(v___x_309_);
v___x_311_ = lean_nat_dec_lt(v___x_308_, v___x_310_);
if (v___x_311_ == 0)
{
lean_dec_ref(v___x_309_);
v_as_295_ = v_tail_302_;
v___y_297_ = v_snd_307_;
goto _start;
}
else
{
lean_object* v___x_313_; size_t v___x_314_; size_t v___x_315_; lean_object* v___x_316_; 
v___x_313_ = lean_box(0);
v___x_314_ = ((size_t)0ULL);
v___x_315_ = lean_usize_of_nat(v___x_310_);
lean_inc_ref(v_f_294_);
v___x_316_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(v_f_294_, v___x_309_, v___x_314_, v___x_315_, v___x_313_, v___y_296_, v_snd_307_);
lean_dec_ref(v___x_309_);
if (lean_ptr_tag(v___x_316_) == 0)
{
lean_dec(v_tail_302_);
lean_dec_ref(v_f_294_);
return v___x_316_;
}
else
{
lean_object* v_a_317_; lean_object* v_snd_318_; 
v_a_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_317_);
lean_dec_ref_known(v___x_316_, 1);
v_snd_318_ = lean_ctor_get(v_a_317_, 1);
lean_inc(v_snd_318_);
lean_dec(v_a_317_);
v_as_295_ = v_tail_302_;
v___y_297_ = v_snd_318_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; 
lean_dec_ref(v_f_294_);
v___x_298_ = lean_box(0);
v___x_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
lean_ctor_set(v___x_299_, 1, v___y_297_);
v___x_300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_300_, 0, v___x_299_);
return v___x_300_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2___boxed(lean_object* v_f_320_, lean_object* v_as_321_, lean_object* v___y_322_, lean_object* v___y_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(v_f_320_, v_as_321_, v___y_322_, v___y_323_);
lean_dec_ref(v___y_322_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(lean_object* v_f_325_, lean_object* v_as_326_, lean_object* v___y_327_, lean_object* v___y_328_){
_start:
{
if (!lean_is_scalar(v_as_326_))
{
lean_object* v_head_332_; lean_object* v_tail_333_; lean_object* v___x_334_; 
v_head_332_ = lean_ctor_get(v_as_326_, 0);
lean_inc(v_head_332_);
v_tail_333_ = lean_ctor_get(v_as_326_, 1);
lean_inc(v_tail_333_);
lean_dec_ref_known(v_as_326_, 2);
lean_inc_ref(v_f_325_);
lean_inc_ref(v___y_327_);
v___x_334_ = lean_apply_3(v_f_325_, v_head_332_, v___y_327_, v___y_328_);
if (lean_ptr_tag(v___x_334_) == 0)
{
lean_dec(v_tail_333_);
lean_dec_ref(v_f_325_);
return v___x_334_;
}
else
{
lean_object* v_a_335_; lean_object* v_snd_336_; 
v_a_335_ = lean_ctor_get(v___x_334_, 0);
lean_inc(v_a_335_);
lean_dec_ref_known(v___x_334_, 1);
v_snd_336_ = lean_ctor_get(v_a_335_, 1);
lean_inc(v_snd_336_);
lean_dec(v_a_335_);
v_as_326_ = v_tail_333_;
v___y_328_ = v_snd_336_;
goto _start;
}
}
else
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
lean_dec_ref(v_f_325_);
v___x_329_ = lean_box(0);
v___x_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
lean_ctor_set(v___x_330_, 1, v___y_328_);
v___x_331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_331_, 0, v___x_330_);
return v___x_331_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1___boxed(lean_object* v_f_338_, lean_object* v_as_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(v_f_338_, v_as_339_, v___y_340_, v___y_341_);
lean_dec_ref(v___y_340_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0(lean_object* v___x_343_, lean_object* v___y_344_, lean_object* v___y_345_){
_start:
{
lean_object* v___x_346_; lean_object* v___x_347_; 
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_343_);
lean_ctor_set(v___x_346_, 1, v___y_345_);
v___x_347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_347_, 0, v___x_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0___boxed(lean_object* v___x_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_res_351_; 
v_res_351_ = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0(v___x_348_, v___y_349_, v___y_350_);
lean_dec_ref(v___y_349_);
return v_res_351_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(lean_object* v_info_356_, lean_object* v_f_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
lean_object* v___y_361_; lean_object* v___y_362_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___y_383_; lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_379_ = l_Lean_ConstantInfo_type(v_info_356_);
v___x_380_ = l_Lean_Expr_getUsedConstants(v___x_379_);
v___x_381_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_array_get_size(v___x_380_);
v___x_404_ = lean_box(0);
v___x_405_ = lean_nat_dec_lt(v___x_381_, v___x_403_);
if (v___x_405_ == 0)
{
lean_object* v___f_406_; 
lean_dec_ref(v___x_380_);
v___f_406_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___closed__0));
v___y_383_ = v___f_406_;
goto v___jp_382_;
}
else
{
size_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_407_ = lean_usize_of_nat(v___x_403_);
v___x_408_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1));
v___x_409_ = lean_box_usize(v___x_407_);
lean_inc_ref(v_f_357_);
v___x_410_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0___boxed), 7, 5);
lean_closure_set(v___x_410_, 0, v_f_357_);
lean_closure_set(v___x_410_, 1, v___x_380_);
lean_closure_set(v___x_410_, 2, v___x_408_);
lean_closure_set(v___x_410_, 3, v___x_409_);
lean_closure_set(v___x_410_, 4, v___x_404_);
v___y_383_ = v___x_410_;
goto v___jp_382_;
}
v___jp_360_:
{
switch(lean_ptr_tag(v_info_356_))
{
case 5:
{
lean_object* v_val_363_; lean_object* v_all_364_; lean_object* v_ctors_365_; lean_object* v___x_366_; 
v_val_363_ = lean_ctor_get(v_info_356_, 0);
lean_inc_ref(v_val_363_);
lean_dec_ref_known(v_info_356_, 1);
v_all_364_ = lean_ctor_get(v_val_363_, 3);
lean_inc(v_all_364_);
v_ctors_365_ = lean_ctor_get(v_val_363_, 4);
lean_inc(v_ctors_365_);
lean_dec_ref(v_val_363_);
lean_inc_ref(v_f_357_);
v___x_366_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(v_f_357_, v_ctors_365_, v___y_361_, v___y_362_);
if (lean_ptr_tag(v___x_366_) == 0)
{
lean_dec(v_all_364_);
lean_dec_ref(v_f_357_);
return v___x_366_;
}
else
{
lean_object* v_a_367_; lean_object* v_snd_368_; lean_object* v___x_369_; 
v_a_367_ = lean_ctor_get(v___x_366_, 0);
lean_inc(v_a_367_);
lean_dec_ref_known(v___x_366_, 1);
v_snd_368_ = lean_ctor_get(v_a_367_, 1);
lean_inc(v_snd_368_);
lean_dec(v_a_367_);
v___x_369_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(v_f_357_, v_all_364_, v___y_361_, v_snd_368_);
return v___x_369_;
}
}
case 6:
{
lean_object* v_val_370_; lean_object* v_induct_371_; lean_object* v___x_372_; 
v_val_370_ = lean_ctor_get(v_info_356_, 0);
lean_inc_ref(v_val_370_);
lean_dec_ref_known(v_info_356_, 1);
v_induct_371_ = lean_ctor_get(v_val_370_, 1);
lean_inc(v_induct_371_);
lean_dec_ref(v_val_370_);
lean_inc_ref(v___y_361_);
v___x_372_ = lean_apply_3(v_f_357_, v_induct_371_, v___y_361_, v___y_362_);
return v___x_372_;
}
case 7:
{
lean_object* v_val_373_; lean_object* v_rules_374_; lean_object* v___x_375_; 
v_val_373_ = lean_ctor_get(v_info_356_, 0);
lean_inc_ref(v_val_373_);
lean_dec_ref_known(v_info_356_, 1);
v_rules_374_ = lean_ctor_get(v_val_373_, 6);
lean_inc(v_rules_374_);
lean_dec_ref(v_val_373_);
v___x_375_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(v_f_357_, v_rules_374_, v___y_361_, v___y_362_);
return v___x_375_;
}
default: 
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
lean_dec_ref(v_f_357_);
lean_dec_ref(v_info_356_);
v___x_376_ = lean_box(0);
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
lean_ctor_set(v___x_377_, 1, v___y_362_);
v___x_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_378_, 0, v___x_377_);
return v___x_378_;
}
}
}
v___jp_382_:
{
lean_object* v___x_384_; 
lean_inc_ref(v___y_358_);
v___x_384_ = lean_apply_2(v___y_383_, v___y_358_, v___y_359_);
if (lean_ptr_tag(v___x_384_) == 0)
{
lean_dec_ref(v_f_357_);
lean_dec_ref(v_info_356_);
return v___x_384_;
}
else
{
lean_object* v_a_385_; lean_object* v_snd_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v_a_385_ = lean_ctor_get(v___x_384_, 0);
lean_inc(v_a_385_);
lean_dec_ref_known(v___x_384_, 1);
v_snd_386_ = lean_ctor_get(v_a_385_, 1);
lean_inc(v_snd_386_);
lean_dec(v_a_385_);
v___x_387_ = l_Lean_ConstantInfo_name(v_info_356_);
lean_inc_ref(v_f_357_);
lean_inc_ref(v___y_358_);
v___x_388_ = lean_apply_3(v_f_357_, v___x_387_, v___y_358_, v_snd_386_);
if (lean_ptr_tag(v___x_388_) == 0)
{
lean_dec_ref(v_f_357_);
lean_dec_ref(v_info_356_);
return v___x_388_;
}
else
{
lean_object* v_a_389_; lean_object* v_snd_390_; uint8_t v___x_391_; lean_object* v___x_392_; 
v_a_389_ = lean_ctor_get(v___x_388_, 0);
lean_inc(v_a_389_);
lean_dec_ref_known(v___x_388_, 1);
v_snd_390_ = lean_ctor_get(v_a_389_, 1);
lean_inc(v_snd_390_);
lean_dec(v_a_389_);
v___x_391_ = 1;
lean_inc_ref(v_info_356_);
v___x_392_ = l_Lean_ConstantInfo_value_x3f(v_info_356_, v___x_391_);
if (lean_obj_tag(v___x_392_) == 1)
{
lean_object* v_val_393_; lean_object* v___x_394_; lean_object* v___x_395_; uint8_t v___x_396_; 
v_val_393_ = lean_ctor_get(v___x_392_, 0);
lean_inc(v_val_393_);
lean_dec_ref_known(v___x_392_, 1);
v___x_394_ = l_Lean_Expr_getUsedConstants(v_val_393_);
v___x_395_ = lean_array_get_size(v___x_394_);
v___x_396_ = lean_nat_dec_lt(v___x_381_, v___x_395_);
if (v___x_396_ == 0)
{
lean_dec_ref(v___x_394_);
v___y_361_ = v___y_358_;
v___y_362_ = v_snd_390_;
goto v___jp_360_;
}
else
{
lean_object* v___x_397_; size_t v___x_398_; size_t v___x_399_; lean_object* v___x_400_; 
v___x_397_ = lean_box(0);
v___x_398_ = ((size_t)0ULL);
v___x_399_ = lean_usize_of_nat(v___x_395_);
lean_inc_ref(v_f_357_);
v___x_400_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(v_f_357_, v___x_394_, v___x_398_, v___x_399_, v___x_397_, v___y_358_, v_snd_390_);
lean_dec_ref(v___x_394_);
if (lean_ptr_tag(v___x_400_) == 0)
{
lean_dec_ref(v_f_357_);
lean_dec_ref(v_info_356_);
return v___x_400_;
}
else
{
lean_object* v_a_401_; lean_object* v_snd_402_; 
v_a_401_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_a_401_);
lean_dec_ref_known(v___x_400_, 1);
v_snd_402_ = lean_ctor_get(v_a_401_, 1);
lean_inc(v_snd_402_);
lean_dec(v_a_401_);
v___y_361_ = v___y_358_;
v___y_362_ = v_snd_402_;
goto v___jp_360_;
}
}
}
else
{
lean_dec(v___x_392_);
v___y_361_ = v___y_358_;
v___y_362_ = v_snd_390_;
goto v___jp_360_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed(lean_object* v_info_411_, lean_object* v_f_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(v_info_411_, v_f_412_, v___y_413_, v___y_414_);
lean_dec_ref(v___y_413_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_worklist_419_; lean_object* v_checked_420_; lean_object* v___x_421_; lean_object* v___x_422_; uint8_t v___x_423_; 
v_worklist_419_ = lean_ctor_get(v_a_418_, 0);
v_checked_420_ = lean_ctor_get(v_a_418_, 1);
v___x_421_ = lean_array_get_size(v_worklist_419_);
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_nat_dec_eq(v___x_421_, v___x_422_);
if (v___x_423_ == 0)
{
lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_464_; 
lean_inc_ref(v_checked_420_);
lean_inc_ref(v_worklist_419_);
v_isSharedCheck_464_ = !lean_is_exclusive(v_a_418_);
if (v_isSharedCheck_464_ == 0)
{
lean_object* v_unused_465_; lean_object* v_unused_466_; 
v_unused_465_ = lean_ctor_get(v_a_418_, 1);
lean_dec(v_unused_465_);
v_unused_466_ = lean_ctor_get(v_a_418_, 0);
lean_dec(v_unused_466_);
v___x_425_ = v_a_418_;
v_isShared_426_ = v_isSharedCheck_464_;
goto v_resetjp_424_;
}
else
{
lean_dec(v_a_418_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_464_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
v___x_427_ = lean_box(0);
v___x_428_ = lean_unsigned_to_nat(1u);
v___x_429_ = lean_nat_sub(v___x_421_, v___x_428_);
v___x_430_ = lean_array_get(v___x_427_, v_worklist_419_, v___x_429_);
lean_dec(v___x_429_);
v___x_431_ = lean_array_pop(v_worklist_419_);
lean_inc_ref(v_checked_420_);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 0, v___x_431_);
v___x_433_ = v___x_425_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_checked_420_);
v___x_433_ = v_reuseFailAlloc_463_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
uint8_t v___x_434_; 
v___x_434_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(v_checked_420_, v___x_430_);
lean_dec_ref(v_checked_420_);
if (v___x_434_ == 0)
{
lean_object* v_solution_435_; lean_object* v_constMap_436_; lean_object* v___x_437_; 
v_solution_435_ = lean_ctor_get(v_a_417_, 0);
v_constMap_436_ = lean_ctor_get(v_solution_435_, 0);
v___x_437_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_436_, v___x_430_);
if (lean_obj_tag(v___x_437_) == 1)
{
lean_object* v_val_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v_val_438_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_val_438_);
lean_dec_ref_known(v___x_437_, 1);
v___x_439_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0));
v___x_440_ = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(v_val_438_, v___x_439_, v_a_417_, v___x_433_);
if (lean_ptr_tag(v___x_440_) == 0)
{
lean_dec(v___x_430_);
return v___x_440_;
}
else
{
lean_object* v_a_441_; lean_object* v_snd_442_; lean_object* v_worklist_443_; lean_object* v_checked_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_454_; 
v_a_441_ = lean_ctor_get(v___x_440_, 0);
lean_inc(v_a_441_);
lean_dec_ref_known(v___x_440_, 1);
v_snd_442_ = lean_ctor_get(v_a_441_, 1);
lean_inc(v_snd_442_);
lean_dec(v_a_441_);
v_worklist_443_ = lean_ctor_get(v_snd_442_, 0);
v_checked_444_ = lean_ctor_get(v_snd_442_, 1);
v_isSharedCheck_454_ = !lean_is_exclusive(v_snd_442_);
if (v_isSharedCheck_454_ == 0)
{
v___x_446_ = v_snd_442_;
v_isShared_447_ = v_isSharedCheck_454_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_checked_444_);
lean_inc(v_worklist_443_);
lean_dec(v_snd_442_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_454_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_451_; 
v___x_448_ = lean_box(0);
v___x_449_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(v_checked_444_, v___x_430_, v___x_448_);
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 1, v___x_449_);
v___x_451_ = v___x_446_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_worklist_443_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v___x_449_);
v___x_451_ = v_reuseFailAlloc_453_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
v_a_418_ = v___x_451_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_455_; uint8_t v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
lean_dec(v___x_437_);
lean_dec_ref(v___x_433_);
v___x_455_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__2));
v___x_456_ = 1;
v___x_457_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_430_, v___x_456_);
v___x_458_ = lean_string_append(v___x_455_, v___x_457_);
lean_dec_ref(v___x_457_);
v___x_459_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_460_ = lean_string_append(v___x_458_, v___x_459_);
v___x_461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
return v___x_461_;
}
}
else
{
lean_dec(v___x_430_);
v_a_418_ = v___x_433_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_467_ = lean_box(0);
v___x_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_468_, 0, v___x_467_);
lean_ctor_set(v___x_468_, 1, v_a_418_);
v___x_469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
return v___x_469_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___boxed(lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(v_a_470_, v_a_471_);
lean_dec_ref(v_a_470_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1(lean_object* v_00_u03b2_473_, lean_object* v_m_474_, lean_object* v_a_475_, lean_object* v_b_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(v_m_474_, v_a_475_, v_b_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4(lean_object* v_00_u03b2_478_, lean_object* v_data_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(v_data_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_481_, lean_object* v_i_482_, lean_object* v_source_483_, lean_object* v_target_484_){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5___redArg(v_i_482_, v_source_483_, v_target_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_486_, lean_object* v_x_487_, lean_object* v_x_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6___redArg(v_x_487_, v_x_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(lean_object* v_f_490_, lean_object* v_as_491_, size_t v_i_492_, size_t v_stop_493_, lean_object* v_b_494_, lean_object* v___y_495_){
_start:
{
uint8_t v___x_496_; 
v___x_496_ = lean_usize_dec_eq(v_i_492_, v_stop_493_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v_fst_499_; lean_object* v_snd_500_; size_t v___x_501_; size_t v___x_502_; 
v___x_497_ = lean_array_uget_borrowed(v_as_491_, v_i_492_);
lean_inc_ref(v_f_490_);
lean_inc(v___x_497_);
v___x_498_ = lean_apply_2(v_f_490_, v___x_497_, v___y_495_);
v_fst_499_ = lean_ctor_get(v___x_498_, 0);
lean_inc(v_fst_499_);
v_snd_500_ = lean_ctor_get(v___x_498_, 1);
lean_inc(v_snd_500_);
lean_dec_ref(v___x_498_);
v___x_501_ = ((size_t)1ULL);
v___x_502_ = lean_usize_add(v_i_492_, v___x_501_);
v_i_492_ = v___x_502_;
v_b_494_ = v_fst_499_;
v___y_495_ = v_snd_500_;
goto _start;
}
else
{
lean_object* v___x_504_; 
lean_dec_ref(v_f_490_);
v___x_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_504_, 0, v_b_494_);
lean_ctor_set(v___x_504_, 1, v___y_495_);
return v___x_504_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4___boxed(lean_object* v_f_505_, lean_object* v_as_506_, lean_object* v_i_507_, lean_object* v_stop_508_, lean_object* v_b_509_, lean_object* v___y_510_){
_start:
{
size_t v_i_boxed_511_; size_t v_stop_boxed_512_; lean_object* v_res_513_; 
v_i_boxed_511_ = lean_unbox_usize(v_i_507_);
lean_dec(v_i_507_);
v_stop_boxed_512_ = lean_unbox_usize(v_stop_508_);
lean_dec(v_stop_508_);
v_res_513_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(v_f_505_, v_as_506_, v_i_boxed_511_, v_stop_boxed_512_, v_b_509_, v___y_510_);
lean_dec_ref(v_as_506_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(lean_object* v_f_514_, lean_object* v_as_515_, lean_object* v___y_516_){
_start:
{
if (!lean_is_scalar(v_as_515_))
{
lean_object* v_head_519_; lean_object* v_tail_520_; lean_object* v___x_521_; lean_object* v_snd_522_; 
v_head_519_ = lean_ctor_get(v_as_515_, 0);
lean_inc(v_head_519_);
v_tail_520_ = lean_ctor_get(v_as_515_, 1);
lean_inc(v_tail_520_);
lean_dec_ref_known(v_as_515_, 2);
lean_inc_ref(v_f_514_);
v___x_521_ = lean_apply_2(v_f_514_, v_head_519_, v___y_516_);
v_snd_522_ = lean_ctor_get(v___x_521_, 1);
lean_inc(v_snd_522_);
lean_dec_ref(v___x_521_);
v_as_515_ = v_tail_520_;
v___y_516_ = v_snd_522_;
goto _start;
}
else
{
lean_object* v___x_517_; lean_object* v___x_518_; 
lean_dec_ref(v_f_514_);
v___x_517_ = lean_box(0);
v___x_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_518_, 0, v___x_517_);
lean_ctor_set(v___x_518_, 1, v___y_516_);
return v___x_518_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__6(lean_object* v_f_524_, lean_object* v_as_525_, lean_object* v___y_526_){
_start:
{
if (!lean_is_scalar(v_as_525_))
{
lean_object* v_head_529_; lean_object* v_tail_530_; lean_object* v_ctor_531_; lean_object* v_rhs_532_; lean_object* v___x_533_; lean_object* v_snd_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; uint8_t v___x_538_; 
v_head_529_ = lean_ctor_get(v_as_525_, 0);
lean_inc(v_head_529_);
v_tail_530_ = lean_ctor_get(v_as_525_, 1);
lean_inc(v_tail_530_);
lean_dec_ref_known(v_as_525_, 2);
v_ctor_531_ = lean_ctor_get(v_head_529_, 0);
lean_inc(v_ctor_531_);
v_rhs_532_ = lean_ctor_get(v_head_529_, 2);
lean_inc_ref(v_rhs_532_);
lean_dec(v_head_529_);
lean_inc_ref(v_f_524_);
v___x_533_ = lean_apply_2(v_f_524_, v_ctor_531_, v___y_526_);
v_snd_534_ = lean_ctor_get(v___x_533_, 1);
lean_inc(v_snd_534_);
lean_dec_ref(v___x_533_);
v___x_535_ = lean_unsigned_to_nat(0u);
v___x_536_ = l_Lean_Expr_getUsedConstants(v_rhs_532_);
v___x_537_ = lean_array_get_size(v___x_536_);
v___x_538_ = lean_nat_dec_lt(v___x_535_, v___x_537_);
if (v___x_538_ == 0)
{
lean_dec_ref(v___x_536_);
v_as_525_ = v_tail_530_;
v___y_526_ = v_snd_534_;
goto _start;
}
else
{
lean_object* v___x_540_; size_t v___x_541_; size_t v___x_542_; lean_object* v___x_543_; lean_object* v_snd_544_; 
v___x_540_ = lean_box(0);
v___x_541_ = ((size_t)0ULL);
v___x_542_ = lean_usize_of_nat(v___x_537_);
lean_inc_ref(v_f_524_);
v___x_543_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(v_f_524_, v___x_536_, v___x_541_, v___x_542_, v___x_540_, v_snd_534_);
lean_dec_ref(v___x_536_);
v_snd_544_ = lean_ctor_get(v___x_543_, 1);
lean_inc(v_snd_544_);
lean_dec_ref(v___x_543_);
v_as_525_ = v_tail_530_;
v___y_526_ = v_snd_544_;
goto _start;
}
}
else
{
lean_object* v___x_527_; lean_object* v___x_528_; 
lean_dec_ref(v_f_524_);
v___x_527_ = lean_box(0);
v___x_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v___y_526_);
return v___x_528_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___lam__0(lean_object* v___x_546_, lean_object* v___y_547_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_548_, 0, v___x_546_);
lean_ctor_set(v___x_548_, 1, v___y_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(lean_object* v_info_551_, lean_object* v_f_552_, lean_object* v___y_553_){
_start:
{
lean_object* v___y_555_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___y_574_; lean_object* v___x_591_; lean_object* v___x_592_; uint8_t v___x_593_; 
v___x_570_ = l_Lean_ConstantInfo_type(v_info_551_);
v___x_571_ = l_Lean_Expr_getUsedConstants(v___x_570_);
v___x_572_ = lean_unsigned_to_nat(0u);
v___x_591_ = lean_array_get_size(v___x_571_);
v___x_592_ = lean_box(0);
v___x_593_ = lean_nat_dec_lt(v___x_572_, v___x_591_);
if (v___x_593_ == 0)
{
lean_object* v___f_594_; 
lean_dec_ref(v___x_571_);
v___f_594_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0));
v___y_574_ = v___f_594_;
goto v___jp_573_;
}
else
{
size_t v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_595_ = lean_usize_of_nat(v___x_591_);
v___x_596_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1));
v___x_597_ = lean_box_usize(v___x_595_);
lean_inc_ref(v_f_552_);
v___x_598_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4___boxed), 6, 5);
lean_closure_set(v___x_598_, 0, v_f_552_);
lean_closure_set(v___x_598_, 1, v___x_571_);
lean_closure_set(v___x_598_, 2, v___x_596_);
lean_closure_set(v___x_598_, 3, v___x_597_);
lean_closure_set(v___x_598_, 4, v___x_592_);
v___y_574_ = v___x_598_;
goto v___jp_573_;
}
v___jp_554_:
{
switch(lean_ptr_tag(v_info_551_))
{
case 5:
{
lean_object* v_val_556_; lean_object* v_all_557_; lean_object* v_ctors_558_; lean_object* v___x_559_; lean_object* v_snd_560_; lean_object* v___x_561_; 
v_val_556_ = lean_ctor_get(v_info_551_, 0);
lean_inc_ref(v_val_556_);
lean_dec_ref_known(v_info_551_, 1);
v_all_557_ = lean_ctor_get(v_val_556_, 3);
lean_inc(v_all_557_);
v_ctors_558_ = lean_ctor_get(v_val_556_, 4);
lean_inc(v_ctors_558_);
lean_dec_ref(v_val_556_);
lean_inc_ref(v_f_552_);
v___x_559_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(v_f_552_, v_ctors_558_, v___y_555_);
v_snd_560_ = lean_ctor_get(v___x_559_, 1);
lean_inc(v_snd_560_);
lean_dec_ref(v___x_559_);
v___x_561_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(v_f_552_, v_all_557_, v_snd_560_);
return v___x_561_;
}
case 6:
{
lean_object* v_val_562_; lean_object* v_induct_563_; lean_object* v___x_564_; 
v_val_562_ = lean_ctor_get(v_info_551_, 0);
lean_inc_ref(v_val_562_);
lean_dec_ref_known(v_info_551_, 1);
v_induct_563_ = lean_ctor_get(v_val_562_, 1);
lean_inc(v_induct_563_);
lean_dec_ref(v_val_562_);
v___x_564_ = lean_apply_2(v_f_552_, v_induct_563_, v___y_555_);
return v___x_564_;
}
case 7:
{
lean_object* v_val_565_; lean_object* v_rules_566_; lean_object* v___x_567_; 
v_val_565_ = lean_ctor_get(v_info_551_, 0);
lean_inc_ref(v_val_565_);
lean_dec_ref_known(v_info_551_, 1);
v_rules_566_ = lean_ctor_get(v_val_565_, 6);
lean_inc(v_rules_566_);
lean_dec_ref(v_val_565_);
v___x_567_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__6(v_f_552_, v_rules_566_, v___y_555_);
return v___x_567_;
}
default: 
{
lean_object* v___x_568_; lean_object* v___x_569_; 
lean_dec_ref(v_f_552_);
lean_dec_ref(v_info_551_);
v___x_568_ = lean_box(0);
v___x_569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
lean_ctor_set(v___x_569_, 1, v___y_555_);
return v___x_569_;
}
}
}
v___jp_573_:
{
lean_object* v___x_575_; lean_object* v_snd_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v_snd_579_; uint8_t v___x_580_; lean_object* v___x_581_; 
v___x_575_ = lean_apply_1(v___y_574_, v___y_553_);
v_snd_576_ = lean_ctor_get(v___x_575_, 1);
lean_inc(v_snd_576_);
lean_dec_ref(v___x_575_);
v___x_577_ = l_Lean_ConstantInfo_name(v_info_551_);
lean_inc_ref(v_f_552_);
v___x_578_ = lean_apply_2(v_f_552_, v___x_577_, v_snd_576_);
v_snd_579_ = lean_ctor_get(v___x_578_, 1);
lean_inc(v_snd_579_);
lean_dec_ref(v___x_578_);
v___x_580_ = 1;
lean_inc_ref(v_info_551_);
v___x_581_ = l_Lean_ConstantInfo_value_x3f(v_info_551_, v___x_580_);
if (lean_obj_tag(v___x_581_) == 1)
{
lean_object* v_val_582_; lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v_val_582_ = lean_ctor_get(v___x_581_, 0);
lean_inc(v_val_582_);
lean_dec_ref_known(v___x_581_, 1);
v___x_583_ = l_Lean_Expr_getUsedConstants(v_val_582_);
v___x_584_ = lean_array_get_size(v___x_583_);
v___x_585_ = lean_nat_dec_lt(v___x_572_, v___x_584_);
if (v___x_585_ == 0)
{
lean_dec_ref(v___x_583_);
v___y_555_ = v_snd_579_;
goto v___jp_554_;
}
else
{
lean_object* v___x_586_; size_t v___x_587_; size_t v___x_588_; lean_object* v___x_589_; lean_object* v_snd_590_; 
v___x_586_ = lean_box(0);
v___x_587_ = ((size_t)0ULL);
v___x_588_ = lean_usize_of_nat(v___x_584_);
lean_inc_ref(v_f_552_);
v___x_589_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(v_f_552_, v___x_583_, v___x_587_, v___x_588_, v___x_586_, v_snd_579_);
lean_dec_ref(v___x_583_);
v_snd_590_ = lean_ctor_get(v___x_589_, 1);
lean_inc(v_snd_590_);
lean_dec_ref(v___x_589_);
v___y_555_ = v_snd_590_;
goto v___jp_554_;
}
}
else
{
lean_dec(v___x_581_);
v___y_555_ = v_snd_579_;
goto v___jp_554_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2___lam__0(lean_object* v_a_599_, lean_object* v_x_600_){
_start:
{
if (!lean_is_scalar(v_x_600_))
{
lean_object* v_val_602_; uint8_t v___x_603_; 
v_val_602_ = lean_ctor_get(v_x_600_, 0);
v___x_603_ = l_Lean_Name_lt(v_a_599_, v_val_602_);
if (v___x_603_ == 0)
{
lean_dec(v_a_599_);
return v_x_600_;
}
else
{
lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_610_; 
v_isSharedCheck_610_ = !lean_is_exclusive(v_x_600_);
if (v_isSharedCheck_610_ == 0)
{
lean_object* v_unused_611_; 
v_unused_611_ = lean_ctor_get(v_x_600_, 0);
lean_dec(v_unused_611_);
v___x_605_ = v_x_600_;
v_isShared_606_ = v_isSharedCheck_610_;
goto v_resetjp_604_;
}
else
{
lean_dec(v_x_600_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_610_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
lean_object* v___x_608_; 
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 0, v_a_599_);
v___x_608_ = v___x_605_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_a_599_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
return v___x_608_;
}
}
}
}
else
{
lean_object* v___x_601_; 
v___x_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_601_, 0, v_a_599_);
return v___x_601_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2(lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_x_614_){
_start:
{
if (!lean_is_scalar(v_x_614_))
{
lean_object* v_key_619_; lean_object* v_value_620_; lean_object* v_tail_621_; lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_636_; 
v_key_619_ = lean_ctor_get(v_x_614_, 0);
v_value_620_ = lean_ctor_get(v_x_614_, 1);
v_tail_621_ = lean_ctor_get(v_x_614_, 2);
v_isSharedCheck_636_ = !lean_is_exclusive(v_x_614_);
if (v_isSharedCheck_636_ == 0)
{
v___x_623_ = v_x_614_;
v_isShared_624_ = v_isSharedCheck_636_;
goto v_resetjp_622_;
}
else
{
lean_inc(v_tail_621_);
lean_inc(v_value_620_);
lean_inc(v_key_619_);
lean_dec(v_x_614_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_636_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
uint8_t v___x_625_; 
v___x_625_ = lean_name_eq(v_key_619_, v_a_613_);
if (v___x_625_ == 0)
{
lean_object* v_tail_626_; lean_object* v___x_628_; 
v_tail_626_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2(v_a_612_, v_a_613_, v_tail_621_);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 2, v_tail_626_);
v___x_628_ = v___x_623_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_key_619_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_value_620_);
lean_ctor_set(v_reuseFailAlloc_629_, 2, v_tail_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; 
lean_dec(v_key_619_);
v___x_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_630_, 0, v_value_620_);
v___x_631_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2___lam__0(v_a_612_, v___x_630_);
if (!lean_is_scalar(v___x_631_))
{
lean_object* v_val_632_; lean_object* v___x_634_; 
v_val_632_ = lean_ctor_get(v___x_631_, 0);
lean_inc(v_val_632_);
lean_dec_ref_known(v___x_631_, 1);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 1, v_val_632_);
lean_ctor_set(v___x_623_, 0, v_a_613_);
v___x_634_ = v___x_623_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v_a_613_);
lean_ctor_set(v_reuseFailAlloc_635_, 1, v_val_632_);
lean_ctor_set(v_reuseFailAlloc_635_, 2, v_tail_621_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
else
{
lean_del_object(v___x_623_);
lean_dec(v_a_613_);
return v_tail_621_;
}
}
}
}
else
{
lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_615_ = lean_box(0);
v___x_616_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2___lam__0(v_a_612_, v___x_615_);
if (!lean_is_scalar(v___x_616_))
{
lean_object* v_val_617_; lean_object* v___x_618_; 
v_val_617_ = lean_ctor_get(v___x_616_, 0);
lean_inc(v_val_617_);
lean_dec_ref_known(v___x_616_, 1);
v___x_618_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_618_, 0, v_a_613_);
lean_ctor_set(v___x_618_, 1, v_val_617_);
lean_ctor_set(v___x_618_, 2, v_x_614_);
return v___x_618_;
}
else
{
lean_dec(v_a_613_);
return v_x_614_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(lean_object* v_a_637_, lean_object* v_m_638_, lean_object* v_a_639_){
_start:
{
size_t v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v_size_647_; lean_object* v_buckets_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_693_; 
v_size_647_ = lean_ctor_get(v_m_638_, 0);
v_buckets_648_ = lean_ctor_get(v_m_638_, 1);
v_isSharedCheck_693_ = !lean_is_exclusive(v_m_638_);
if (v_isSharedCheck_693_ == 0)
{
v___x_650_ = v_m_638_;
v_isShared_651_ = v_isSharedCheck_693_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_buckets_648_);
lean_inc(v_size_647_);
lean_dec(v_m_638_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_693_;
goto v_resetjp_649_;
}
v___jp_640_:
{
lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_645_ = lean_array_uset(v___y_642_, v___y_641_, v___y_643_);
v___x_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_646_, 0, v___y_644_);
lean_ctor_set(v___x_646_, 1, v___x_645_);
return v___x_646_;
}
v_resetjp_649_:
{
lean_object* v___x_652_; uint64_t v___y_654_; 
v___x_652_ = lean_array_get_size(v_buckets_648_);
if (lean_obj_tag(v_a_639_) == 0)
{
uint64_t v___x_691_; 
v___x_691_ = 1723ULL;
v___y_654_ = v___x_691_;
goto v___jp_653_;
}
else
{
uint64_t v_hash_692_; 
v_hash_692_ = lean_ctor_get_uint64(v_a_639_, sizeof(void*)*2);
v___y_654_ = v_hash_692_;
goto v___jp_653_;
}
v___jp_653_:
{
uint64_t v___x_655_; uint64_t v___x_656_; uint64_t v_fold_657_; uint64_t v___x_658_; uint64_t v___x_659_; uint64_t v___x_660_; size_t v___x_661_; size_t v___x_662_; size_t v___x_663_; size_t v___x_664_; size_t v___x_665_; lean_object* v_bkt_666_; uint8_t v___x_667_; 
v___x_655_ = 32ULL;
v___x_656_ = lean_uint64_shift_right(v___y_654_, v___x_655_);
v_fold_657_ = lean_uint64_xor(v___y_654_, v___x_656_);
v___x_658_ = 16ULL;
v___x_659_ = lean_uint64_shift_right(v_fold_657_, v___x_658_);
v___x_660_ = lean_uint64_xor(v_fold_657_, v___x_659_);
v___x_661_ = lean_uint64_to_usize(v___x_660_);
v___x_662_ = lean_usize_of_nat(v___x_652_);
v___x_663_ = ((size_t)1ULL);
v___x_664_ = lean_usize_sub(v___x_662_, v___x_663_);
v___x_665_ = lean_usize_land(v___x_661_, v___x_664_);
v_bkt_666_ = lean_array_uget_borrowed(v_buckets_648_, v___x_665_);
v___x_667_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_639_, v_bkt_666_);
if (v___x_667_ == 0)
{
lean_object* v___x_668_; lean_object* v_size_x27_669_; lean_object* v___x_670_; lean_object* v_buckets_x27_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_668_ = lean_unsigned_to_nat(1u);
v_size_x27_669_ = lean_nat_add(v_size_647_, v___x_668_);
lean_dec(v_size_647_);
lean_inc(v_bkt_666_);
v___x_670_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_670_, 0, v_a_639_);
lean_ctor_set(v___x_670_, 1, v_a_637_);
lean_ctor_set(v___x_670_, 2, v_bkt_666_);
v_buckets_x27_671_ = lean_array_uset(v_buckets_648_, v___x_665_, v___x_670_);
v___x_672_ = lean_unsigned_to_nat(4u);
v___x_673_ = lean_nat_mul(v_size_x27_669_, v___x_672_);
v___x_674_ = lean_unsigned_to_nat(3u);
v___x_675_ = lean_nat_div(v___x_673_, v___x_674_);
lean_dec(v___x_673_);
v___x_676_ = lean_array_get_size(v_buckets_x27_671_);
v___x_677_ = lean_nat_dec_le(v___x_675_, v___x_676_);
lean_dec(v___x_675_);
if (v___x_677_ == 0)
{
lean_object* v_val_678_; lean_object* v___x_680_; 
v_val_678_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(v_buckets_x27_671_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v_val_678_);
lean_ctor_set(v___x_650_, 0, v_size_x27_669_);
v___x_680_ = v___x_650_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_size_x27_669_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_val_678_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
else
{
lean_object* v___x_683_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v_buckets_x27_671_);
lean_ctor_set(v___x_650_, 0, v_size_x27_669_);
v___x_683_ = v___x_650_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_size_x27_669_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_buckets_x27_671_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
else
{
lean_object* v___x_685_; lean_object* v_buckets_x27_686_; lean_object* v_bkt_x27_687_; uint8_t v___x_688_; 
lean_inc(v_bkt_666_);
lean_del_object(v___x_650_);
v___x_685_ = lean_box(0);
v_buckets_x27_686_ = lean_array_uset(v_buckets_648_, v___x_665_, v___x_685_);
lean_inc(v_a_639_);
v_bkt_x27_687_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__2(v_a_637_, v_a_639_, v_bkt_666_);
v___x_688_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_639_, v_bkt_x27_687_);
lean_dec(v_a_639_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_689_ = lean_unsigned_to_nat(1u);
v___x_690_ = lean_nat_sub(v_size_647_, v___x_689_);
lean_dec(v_size_647_);
v___y_641_ = v___x_665_;
v___y_642_ = v_buckets_x27_686_;
v___y_643_ = v_bkt_x27_687_;
v___y_644_ = v___x_690_;
goto v___jp_640_;
}
else
{
v___y_641_ = v___x_665_;
v___y_642_ = v_buckets_x27_686_;
v___y_643_ = v_bkt_x27_687_;
v___y_644_ = v_size_647_;
goto v___jp_640_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(lean_object* v_a_694_, lean_object* v_constMap_695_, lean_object* v___x_696_, lean_object* v_ref_697_, lean_object* v___y_698_){
_start:
{
uint8_t v___x_699_; 
v___x_699_ = lean_name_eq(v_ref_697_, v_a_694_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; 
v___x_700_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_695_, v_ref_697_);
if (lean_obj_tag(v___x_700_) == 1)
{
lean_object* v_val_701_; 
v_val_701_ = lean_ctor_get(v___x_700_, 0);
lean_inc(v_val_701_);
lean_dec_ref_known(v___x_700_, 1);
if (lean_obj_tag(v_val_701_) == 0)
{
lean_object* v___x_702_; lean_object* v___x_703_; 
lean_dec_ref_known(v_val_701_, 1);
v___x_702_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(v_a_694_, v___y_698_, v_ref_697_);
v___x_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_703_, 0, v___x_696_);
lean_ctor_set(v___x_703_, 1, v___x_702_);
return v___x_703_;
}
else
{
lean_object* v___x_704_; 
lean_dec(v_val_701_);
lean_dec(v_ref_697_);
lean_dec(v_a_694_);
v___x_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_704_, 0, v___x_696_);
lean_ctor_set(v___x_704_, 1, v___y_698_);
return v___x_704_;
}
}
else
{
lean_object* v___x_705_; 
lean_dec(v___x_700_);
lean_dec(v_ref_697_);
lean_dec(v_a_694_);
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_696_);
lean_ctor_set(v___x_705_, 1, v___y_698_);
return v___x_705_;
}
}
else
{
lean_object* v___x_706_; 
lean_dec(v_ref_697_);
lean_dec(v_a_694_);
v___x_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_706_, 0, v___x_696_);
lean_ctor_set(v___x_706_, 1, v___y_698_);
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed(lean_object* v_a_707_, lean_object* v_constMap_708_, lean_object* v___x_709_, lean_object* v_ref_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(v_a_707_, v_constMap_708_, v___x_709_, v_ref_710_, v___y_711_);
lean_dec_ref(v_constMap_708_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(lean_object* v_env_713_, lean_object* v_as_714_, size_t v_sz_715_, size_t v_i_716_, lean_object* v_b_717_, lean_object* v___y_718_){
_start:
{
lean_object* v_a_720_; lean_object* v_snd_721_; uint8_t v___x_725_; 
v___x_725_ = lean_usize_dec_lt(v_i_716_, v_sz_715_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; 
lean_dec_ref(v_env_713_);
v___x_726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_726_, 0, v_b_717_);
lean_ctor_set(v___x_726_, 1, v___y_718_);
return v___x_726_;
}
else
{
lean_object* v_constMap_727_; lean_object* v___x_728_; lean_object* v_a_729_; lean_object* v___x_730_; 
v_constMap_727_ = lean_ctor_get(v_env_713_, 0);
v___x_728_ = lean_box(0);
v_a_729_ = lean_array_uget_borrowed(v_as_714_, v_i_716_);
v___x_730_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_727_, v_a_729_);
if (lean_obj_tag(v___x_730_) == 1)
{
lean_object* v_val_731_; lean_object* v___f_732_; lean_object* v___x_733_; lean_object* v_snd_734_; 
v_val_731_ = lean_ctor_get(v___x_730_, 0);
lean_inc(v_val_731_);
lean_dec_ref_known(v___x_730_, 1);
lean_inc_ref(v_constMap_727_);
lean_inc(v_a_729_);
v___f_732_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed), 5, 3);
lean_closure_set(v___f_732_, 0, v_a_729_);
lean_closure_set(v___f_732_, 1, v_constMap_727_);
lean_closure_set(v___f_732_, 2, v___x_728_);
v___x_733_ = l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(v_val_731_, v___f_732_, v___y_718_);
v_snd_734_ = lean_ctor_get(v___x_733_, 1);
lean_inc(v_snd_734_);
lean_dec_ref(v___x_733_);
v_a_720_ = v___x_728_;
v_snd_721_ = v_snd_734_;
goto v___jp_719_;
}
else
{
lean_dec(v___x_730_);
v_a_720_ = v___x_728_;
v_snd_721_ = v___y_718_;
goto v___jp_719_;
}
}
v___jp_719_:
{
size_t v___x_722_; size_t v___x_723_; 
v___x_722_ = ((size_t)1ULL);
v___x_723_ = lean_usize_add(v_i_716_, v___x_722_);
v_i_716_ = v___x_723_;
v_b_717_ = v_a_720_;
v___y_718_ = v_snd_721_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___boxed(lean_object* v_env_735_, lean_object* v_as_736_, lean_object* v_sz_737_, lean_object* v_i_738_, lean_object* v_b_739_, lean_object* v___y_740_){
_start:
{
size_t v_sz_boxed_741_; size_t v_i_boxed_742_; lean_object* v_res_743_; 
v_sz_boxed_741_ = lean_unbox_usize(v_sz_737_);
lean_dec(v_sz_737_);
v_i_boxed_742_ = lean_unbox_usize(v_i_738_);
lean_dec(v_i_738_);
v_res_743_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(v_env_735_, v_as_736_, v_sz_boxed_741_, v_i_boxed_742_, v_b_739_, v___y_740_);
lean_dec_ref(v_as_736_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(lean_object* v_x_744_, lean_object* v_x_745_){
_start:
{
if (!lean_is_scalar(v_x_745_))
{
lean_object* v_key_746_; lean_object* v_value_747_; lean_object* v_tail_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
v_key_746_ = lean_ctor_get(v_x_745_, 0);
v_value_747_ = lean_ctor_get(v_x_745_, 1);
v_tail_748_ = lean_ctor_get(v_x_745_, 2);
lean_inc(v_value_747_);
lean_inc(v_key_746_);
v___x_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_749_, 0, v_key_746_);
lean_ctor_set(v___x_749_, 1, v_value_747_);
v___x_750_ = lean_array_push(v_x_744_, v___x_749_);
v_x_744_ = v___x_750_;
v_x_745_ = v_tail_748_;
goto _start;
}
else
{
return v_x_744_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4___boxed(lean_object* v_x_752_, lean_object* v_x_753_){
_start:
{
lean_object* v_res_754_; 
v_res_754_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(v_x_752_, v_x_753_);
lean_dec(v_x_753_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(lean_object* v_as_755_, size_t v_i_756_, size_t v_stop_757_, lean_object* v_b_758_){
_start:
{
uint8_t v___x_759_; 
v___x_759_ = lean_usize_dec_eq(v_i_756_, v_stop_757_);
if (v___x_759_ == 0)
{
lean_object* v___x_760_; lean_object* v___x_761_; size_t v___x_762_; size_t v___x_763_; 
v___x_760_ = lean_array_uget_borrowed(v_as_755_, v_i_756_);
v___x_761_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(v_b_758_, v___x_760_);
v___x_762_ = ((size_t)1ULL);
v___x_763_ = lean_usize_add(v_i_756_, v___x_762_);
v_i_756_ = v___x_763_;
v_b_758_ = v___x_761_;
goto _start;
}
else
{
return v_b_758_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5___boxed(lean_object* v_as_765_, lean_object* v_i_766_, lean_object* v_stop_767_, lean_object* v_b_768_){
_start:
{
size_t v_i_boxed_769_; size_t v_stop_boxed_770_; lean_object* v_res_771_; 
v_i_boxed_769_ = lean_unbox_usize(v_i_766_);
lean_dec(v_i_766_);
v_stop_boxed_770_ = lean_unbox_usize(v_stop_767_);
lean_dec(v_stop_767_);
v_res_771_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(v_as_765_, v_i_boxed_769_, v_stop_boxed_770_, v_b_768_);
lean_dec_ref(v_as_765_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___redArg(lean_object* v_hi_772_, lean_object* v_pivot_773_, lean_object* v_as_774_, lean_object* v_i_775_, lean_object* v_k_776_){
_start:
{
uint8_t v___x_777_; 
v___x_777_ = lean_nat_dec_lt(v_k_776_, v_hi_772_);
if (v___x_777_ == 0)
{
lean_object* v___x_778_; lean_object* v___x_779_; 
lean_dec(v_k_776_);
v___x_778_ = lean_array_fswap(v_as_774_, v_i_775_, v_hi_772_);
v___x_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_779_, 0, v_i_775_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
return v___x_779_;
}
else
{
lean_object* v___x_780_; lean_object* v_fst_781_; lean_object* v_fst_782_; uint8_t v___x_783_; 
v___x_780_ = lean_array_fget_borrowed(v_as_774_, v_k_776_);
v_fst_781_ = lean_ctor_get(v___x_780_, 0);
v_fst_782_ = lean_ctor_get(v_pivot_773_, 0);
v___x_783_ = l_Lean_Name_lt(v_fst_781_, v_fst_782_);
if (v___x_783_ == 0)
{
lean_object* v___x_784_; lean_object* v___x_785_; 
v___x_784_ = lean_unsigned_to_nat(1u);
v___x_785_ = lean_nat_add(v_k_776_, v___x_784_);
lean_dec(v_k_776_);
v_k_776_ = v___x_785_;
goto _start;
}
else
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_787_ = lean_array_fswap(v_as_774_, v_i_775_, v_k_776_);
v___x_788_ = lean_unsigned_to_nat(1u);
v___x_789_ = lean_nat_add(v_i_775_, v___x_788_);
lean_dec(v_i_775_);
v___x_790_ = lean_nat_add(v_k_776_, v___x_788_);
lean_dec(v_k_776_);
v_as_774_ = v___x_787_;
v_i_775_ = v___x_789_;
v_k_776_ = v___x_790_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___redArg___boxed(lean_object* v_hi_792_, lean_object* v_pivot_793_, lean_object* v_as_794_, lean_object* v_i_795_, lean_object* v_k_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___redArg(v_hi_792_, v_pivot_793_, v_as_794_, v_i_795_, v_k_796_);
lean_dec_ref(v_pivot_793_);
lean_dec(v_hi_792_);
return v_res_797_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0(lean_object* v_x1_798_, lean_object* v_x2_799_){
_start:
{
lean_object* v_fst_800_; lean_object* v_fst_801_; uint8_t v___x_802_; 
v_fst_800_ = lean_ctor_get(v_x1_798_, 0);
v_fst_801_ = lean_ctor_get(v_x2_799_, 0);
v___x_802_ = l_Lean_Name_lt(v_fst_800_, v_fst_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0___boxed(lean_object* v_x1_803_, lean_object* v_x2_804_){
_start:
{
uint8_t v_res_805_; lean_object* v_r_806_; 
v_res_805_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0(v_x1_803_, v_x2_804_);
lean_dec_ref(v_x2_804_);
lean_dec_ref(v_x1_803_);
v_r_806_ = lean_box(v_res_805_);
return v_r_806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(lean_object* v_n_807_, lean_object* v_as_808_, lean_object* v_lo_809_, lean_object* v_hi_810_){
_start:
{
lean_object* v___y_812_; uint8_t v___x_822_; 
v___x_822_ = lean_nat_dec_lt(v_lo_809_, v_hi_810_);
if (v___x_822_ == 0)
{
lean_dec(v_lo_809_);
return v_as_808_;
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v_mid_825_; lean_object* v___y_827_; lean_object* v___y_833_; lean_object* v___x_838_; lean_object* v___x_839_; uint8_t v___x_840_; 
v___x_823_ = lean_nat_add(v_lo_809_, v_hi_810_);
v___x_824_ = lean_unsigned_to_nat(1u);
v_mid_825_ = lean_nat_shiftr(v___x_823_, v___x_824_);
lean_dec(v___x_823_);
v___x_838_ = lean_array_fget_borrowed(v_as_808_, v_mid_825_);
v___x_839_ = lean_array_fget_borrowed(v_as_808_, v_lo_809_);
v___x_840_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0(v___x_838_, v___x_839_);
if (v___x_840_ == 0)
{
v___y_833_ = v_as_808_;
goto v___jp_832_;
}
else
{
lean_object* v___x_841_; 
v___x_841_ = lean_array_fswap(v_as_808_, v_lo_809_, v_mid_825_);
v___y_833_ = v___x_841_;
goto v___jp_832_;
}
v___jp_826_:
{
lean_object* v___x_828_; lean_object* v___x_829_; uint8_t v___x_830_; 
v___x_828_ = lean_array_fget_borrowed(v___y_827_, v_mid_825_);
v___x_829_ = lean_array_fget_borrowed(v___y_827_, v_hi_810_);
v___x_830_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0(v___x_828_, v___x_829_);
if (v___x_830_ == 0)
{
lean_dec(v_mid_825_);
v___y_812_ = v___y_827_;
goto v___jp_811_;
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_array_fswap(v___y_827_, v_mid_825_, v_hi_810_);
lean_dec(v_mid_825_);
v___y_812_ = v___x_831_;
goto v___jp_811_;
}
}
v___jp_832_:
{
lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_834_ = lean_array_fget_borrowed(v___y_833_, v_hi_810_);
v___x_835_ = lean_array_fget_borrowed(v___y_833_, v_lo_809_);
v___x_836_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___lam__0(v___x_834_, v___x_835_);
if (v___x_836_ == 0)
{
v___y_827_ = v___y_833_;
goto v___jp_826_;
}
else
{
lean_object* v___x_837_; 
v___x_837_ = lean_array_fswap(v___y_833_, v_lo_809_, v_hi_810_);
v___y_827_ = v___x_837_;
goto v___jp_826_;
}
}
}
v___jp_811_:
{
lean_object* v_pivot_813_; lean_object* v___x_814_; lean_object* v_fst_815_; lean_object* v_snd_816_; uint8_t v___x_817_; 
v_pivot_813_ = lean_array_fget(v___y_812_, v_hi_810_);
lean_inc_n(v_lo_809_, 2);
v___x_814_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___redArg(v_hi_810_, v_pivot_813_, v___y_812_, v_lo_809_, v_lo_809_);
lean_dec(v_pivot_813_);
v_fst_815_ = lean_ctor_get(v___x_814_, 0);
lean_inc(v_fst_815_);
v_snd_816_ = lean_ctor_get(v___x_814_, 1);
lean_inc(v_snd_816_);
lean_dec_ref(v___x_814_);
v___x_817_ = lean_nat_dec_le(v_hi_810_, v_fst_815_);
if (v___x_817_ == 0)
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_818_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_n_807_, v_snd_816_, v_lo_809_, v_fst_815_);
v___x_819_ = lean_unsigned_to_nat(1u);
v___x_820_ = lean_nat_add(v_fst_815_, v___x_819_);
lean_dec(v_fst_815_);
v_as_808_ = v___x_818_;
v_lo_809_ = v___x_820_;
goto _start;
}
else
{
lean_dec(v_fst_815_);
lean_dec(v_lo_809_);
return v_snd_816_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___boxed(lean_object* v_n_842_, lean_object* v_as_843_, lean_object* v_lo_844_, lean_object* v_hi_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_n_842_, v_as_843_, v_lo_844_, v_hi_845_);
lean_dec(v_hi_845_);
lean_dec(v_n_842_);
return v_res_846_;
}
}
static lean_object* _init_l_Lake_Check_usedAxioms___closed__0(void){
_start:
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_847_ = lean_box(0);
v___x_848_ = lean_unsigned_to_nat(16u);
v___x_849_ = lean_mk_array(v___x_848_, v___x_847_);
return v___x_849_;
}
}
static lean_object* _init_l_Lake_Check_usedAxioms___closed__1(void){
_start:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_850_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__0, &l_Lake_Check_usedAxioms___closed__0_once, _init_l_Lake_Check_usedAxioms___closed__0);
v___x_851_ = lean_unsigned_to_nat(0u);
v___x_852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_852_, 0, v___x_851_);
lean_ctor_set(v___x_852_, 1, v___x_850_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms(lean_object* v_env_853_){
_start:
{
lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_863_; lean_object* v_constOrder_870_; lean_object* v___x_871_; size_t v_sz_872_; size_t v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v_snd_877_; lean_object* v_size_878_; lean_object* v_buckets_879_; lean_object* v___x_880_; lean_object* v___x_881_; uint8_t v___x_882_; 
v_constOrder_870_ = lean_ctor_get(v_env_853_, 1);
lean_inc_ref(v_constOrder_870_);
v___x_871_ = lean_box(0);
v_sz_872_ = lean_array_size(v_constOrder_870_);
v___x_873_ = ((size_t)0ULL);
v___x_874_ = lean_unsigned_to_nat(0u);
v___x_875_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__1, &l_Lake_Check_usedAxioms___closed__1_once, _init_l_Lake_Check_usedAxioms___closed__1);
v___x_876_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(v_env_853_, v_constOrder_870_, v_sz_872_, v___x_873_, v___x_871_, v___x_875_);
lean_dec_ref(v_constOrder_870_);
v_snd_877_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_snd_877_);
lean_dec_ref(v___x_876_);
v_size_878_ = lean_ctor_get(v_snd_877_, 0);
lean_inc(v_size_878_);
v_buckets_879_ = lean_ctor_get(v_snd_877_, 1);
lean_inc_ref(v_buckets_879_);
lean_dec(v_snd_877_);
v___x_880_ = lean_mk_empty_array_with_capacity(v_size_878_);
lean_dec(v_size_878_);
v___x_881_ = lean_array_get_size(v_buckets_879_);
v___x_882_ = lean_nat_dec_lt(v___x_874_, v___x_881_);
if (v___x_882_ == 0)
{
lean_dec_ref(v_buckets_879_);
v___y_863_ = v___x_880_;
goto v___jp_862_;
}
else
{
size_t v___x_883_; lean_object* v___x_884_; 
v___x_883_ = lean_usize_of_nat(v___x_881_);
v___x_884_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(v_buckets_879_, v___x_873_, v___x_883_, v___x_880_);
lean_dec_ref(v_buckets_879_);
v___y_863_ = v___x_884_;
goto v___jp_862_;
}
v___jp_854_:
{
uint8_t v___x_859_; 
v___x_859_ = lean_nat_dec_le(v___y_858_, v___y_857_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; 
lean_dec(v___y_857_);
lean_inc(v___y_858_);
v___x_860_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v___y_856_, v___y_855_, v___y_858_, v___y_858_);
lean_dec(v___y_858_);
lean_dec(v___y_856_);
return v___x_860_;
}
else
{
lean_object* v___x_861_; 
v___x_861_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v___y_856_, v___y_855_, v___y_858_, v___y_857_);
lean_dec(v___y_857_);
lean_dec(v___y_856_);
return v___x_861_;
}
}
v___jp_862_:
{
lean_object* v___x_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_864_ = lean_array_get_size(v___y_863_);
v___x_865_ = lean_unsigned_to_nat(0u);
v___x_866_ = lean_nat_dec_eq(v___x_864_, v___x_865_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; lean_object* v___x_868_; uint8_t v___x_869_; 
v___x_867_ = lean_unsigned_to_nat(1u);
v___x_868_ = lean_nat_sub(v___x_864_, v___x_867_);
v___x_869_ = lean_nat_dec_le(v___x_865_, v___x_868_);
if (v___x_869_ == 0)
{
lean_inc(v___x_868_);
v___y_855_ = v___y_863_;
v___y_856_ = v___x_864_;
v___y_857_ = v___x_868_;
v___y_858_ = v___x_868_;
goto v___jp_854_;
}
else
{
v___y_855_ = v___y_863_;
v___y_856_ = v___x_864_;
v___y_857_ = v___x_868_;
v___y_858_ = v___x_865_;
goto v___jp_854_;
}
}
else
{
return v___y_863_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0(lean_object* v_n_885_, lean_object* v_as_886_, lean_object* v_lo_887_, lean_object* v_hi_888_, lean_object* v_w_889_, lean_object* v_hlo_890_, lean_object* v_hhi_891_){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_n_885_, v_as_886_, v_lo_887_, v_hi_888_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0___boxed(lean_object* v_n_893_, lean_object* v_as_894_, lean_object* v_lo_895_, lean_object* v_hi_896_, lean_object* v_w_897_, lean_object* v_hlo_898_, lean_object* v_hhi_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0(v_n_893_, v_as_894_, v_lo_895_, v_hi_896_, v_w_897_, v_hlo_898_, v_hhi_899_);
lean_dec(v_hi_896_);
lean_dec(v_n_893_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0(lean_object* v_n_901_, lean_object* v_lo_902_, lean_object* v_hi_903_, lean_object* v_hhi_904_, lean_object* v_pivot_905_, lean_object* v_as_906_, lean_object* v_i_907_, lean_object* v_k_908_, lean_object* v_ilo_909_, lean_object* v_ik_910_, lean_object* v_w_911_){
_start:
{
lean_object* v___x_912_; 
v___x_912_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___redArg(v_hi_903_, v_pivot_905_, v_as_906_, v_i_907_, v_k_908_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0___boxed(lean_object* v_n_913_, lean_object* v_lo_914_, lean_object* v_hi_915_, lean_object* v_hhi_916_, lean_object* v_pivot_917_, lean_object* v_as_918_, lean_object* v_i_919_, lean_object* v_k_920_, lean_object* v_ilo_921_, lean_object* v_ik_922_, lean_object* v_w_923_){
_start:
{
lean_object* v_res_924_; 
v_res_924_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_Check_usedAxioms_spec__0_spec__0(v_n_913_, v_lo_914_, v_hi_915_, v_hhi_916_, v_pivot_917_, v_as_918_, v_i_919_, v_k_920_, v_ilo_921_, v_ik_922_, v_w_923_);
lean_dec_ref(v_pivot_917_);
lean_dec(v_hi_915_);
lean_dec(v_lo_914_);
lean_dec(v_n_913_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(lean_object* v_as_925_, size_t v_sz_926_, size_t v_i_927_, lean_object* v_b_928_){
_start:
{
uint8_t v___x_929_; 
v___x_929_ = lean_usize_dec_lt(v_i_927_, v_sz_926_);
if (v___x_929_ == 0)
{
return v_b_928_;
}
else
{
lean_object* v_a_930_; lean_object* v___x_931_; lean_object* v_r_932_; size_t v___x_933_; size_t v___x_934_; 
v_a_930_ = lean_array_uget_borrowed(v_as_925_, v_i_927_);
v___x_931_ = lean_box(0);
lean_inc(v_a_930_);
v_r_932_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(v_b_928_, v_a_930_, v___x_931_);
v___x_933_ = ((size_t)1ULL);
v___x_934_ = lean_usize_add(v_i_927_, v___x_933_);
v_i_927_ = v___x_934_;
v_b_928_ = v_r_932_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2___boxed(lean_object* v_as_936_, lean_object* v_sz_937_, lean_object* v_i_938_, lean_object* v_b_939_){
_start:
{
size_t v_sz_boxed_940_; size_t v_i_boxed_941_; lean_object* v_res_942_; 
v_sz_boxed_940_ = lean_unbox_usize(v_sz_937_);
lean_dec(v_sz_937_);
v_i_boxed_941_ = lean_unbox_usize(v_i_938_);
lean_dec(v_i_938_);
v_res_942_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(v_as_936_, v_sz_boxed_940_, v_i_boxed_941_, v_b_939_);
lean_dec_ref(v_as_936_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(lean_object* v_m_943_, lean_object* v_l_944_){
_start:
{
size_t v_sz_945_; size_t v___x_946_; lean_object* v___x_947_; 
v_sz_945_ = lean_array_size(v_l_944_);
v___x_946_ = ((size_t)0ULL);
v___x_947_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(v_l_944_, v_sz_945_, v___x_946_, v_m_943_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2___boxed(lean_object* v_m_948_, lean_object* v_l_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(v_m_948_, v_l_949_);
lean_dec_ref(v_l_949_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(lean_object* v_solution_953_, lean_object* v_as_954_, size_t v_sz_955_, size_t v_i_956_, lean_object* v_b_957_){
_start:
{
uint8_t v___x_958_; 
v___x_958_ = lean_usize_dec_lt(v_i_956_, v_sz_955_);
if (v___x_958_ == 0)
{
lean_object* v___x_959_; 
v___x_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_959_, 0, v_b_957_);
return v___x_959_;
}
else
{
lean_object* v_constMap_960_; lean_object* v_a_961_; lean_object* v___x_962_; 
v_constMap_960_ = lean_ctor_get(v_solution_953_, 0);
v_a_961_ = lean_array_uget_borrowed(v_as_954_, v_i_956_);
v___x_962_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_960_, v_a_961_);
if (lean_obj_tag(v___x_962_) == 1)
{
lean_object* v_val_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_982_; 
v_val_963_ = lean_ctor_get(v___x_962_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v___x_962_);
if (v_isSharedCheck_982_ == 0)
{
v___x_965_ = v___x_962_;
v_isShared_966_ = v_isSharedCheck_982_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_val_963_);
lean_dec(v___x_962_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_982_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
if (lean_obj_tag(v_val_963_) == 2)
{
lean_object* v_val_967_; lean_object* v_toConstantVal_968_; lean_object* v_name_969_; lean_object* v___x_970_; size_t v___x_971_; size_t v___x_972_; 
lean_del_object(v___x_965_);
v_val_967_ = lean_ctor_get(v_val_963_, 0);
lean_inc_ref(v_val_967_);
lean_dec_ref_known(v_val_963_, 1);
v_toConstantVal_968_ = lean_ctor_get(v_val_967_, 0);
lean_inc_ref(v_toConstantVal_968_);
lean_dec_ref(v_val_967_);
v_name_969_ = lean_ctor_get(v_toConstantVal_968_, 0);
lean_inc(v_name_969_);
lean_dec_ref(v_toConstantVal_968_);
v___x_970_ = lean_array_push(v_b_957_, v_name_969_);
v___x_971_ = ((size_t)1ULL);
v___x_972_ = lean_usize_add(v_i_956_, v___x_971_);
v_i_956_ = v___x_972_;
v_b_957_ = v___x_970_;
goto _start;
}
else
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_980_; 
lean_dec(v_val_963_);
lean_dec_ref(v_b_957_);
v___x_974_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0));
lean_inc(v_a_961_);
v___x_975_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_961_, v___x_958_);
v___x_976_ = lean_string_append(v___x_974_, v___x_975_);
lean_dec_ref(v___x_975_);
v___x_977_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_978_ = lean_string_append(v___x_976_, v___x_977_);
if (v_isShared_966_ == 0)
{
lean_ctor_set_tag(v___x_965_, 0);
lean_ctor_set(v___x_965_, 0, v___x_978_);
v___x_980_ = v___x_965_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___x_978_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
}
else
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
lean_dec(v___x_962_);
lean_dec_ref(v_b_957_);
v___x_983_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1));
lean_inc(v_a_961_);
v___x_984_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_961_, v___x_958_);
v___x_985_ = lean_string_append(v___x_983_, v___x_984_);
lean_dec_ref(v___x_984_);
v___x_986_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_987_ = lean_string_append(v___x_985_, v___x_986_);
v___x_988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
return v___x_988_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___boxed(lean_object* v_solution_989_, lean_object* v_as_990_, lean_object* v_sz_991_, lean_object* v_i_992_, lean_object* v_b_993_){
_start:
{
size_t v_sz_boxed_994_; size_t v_i_boxed_995_; lean_object* v_res_996_; 
v_sz_boxed_994_ = lean_unbox_usize(v_sz_991_);
lean_dec(v_sz_991_);
v_i_boxed_995_ = lean_unbox_usize(v_i_992_);
lean_dec(v_i_992_);
v_res_996_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(v_solution_989_, v_as_990_, v_sz_boxed_994_, v_i_boxed_995_, v_b_993_);
lean_dec_ref(v_as_990_);
lean_dec_ref(v_solution_989_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(lean_object* v_solution_998_, lean_object* v_as_999_, size_t v_sz_1000_, size_t v_i_1001_, lean_object* v_b_1002_){
_start:
{
uint8_t v___x_1003_; 
v___x_1003_ = lean_usize_dec_lt(v_i_1001_, v_sz_1000_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1004_, 0, v_b_1002_);
return v___x_1004_;
}
else
{
lean_object* v_constMap_1005_; lean_object* v_a_1006_; lean_object* v___x_1007_; 
v_constMap_1005_ = lean_ctor_get(v_solution_998_, 0);
v_a_1006_ = lean_array_uget_borrowed(v_as_999_, v_i_1001_);
v___x_1007_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_1005_, v_a_1006_);
if (lean_obj_tag(v___x_1007_) == 1)
{
lean_object* v_val_1008_; lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1027_; 
v_val_1008_ = lean_ctor_get(v___x_1007_, 0);
v_isSharedCheck_1027_ = !lean_is_exclusive(v___x_1007_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1010_ = v___x_1007_;
v_isShared_1011_ = v_isSharedCheck_1027_;
goto v_resetjp_1009_;
}
else
{
lean_inc(v_val_1008_);
lean_dec(v___x_1007_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1027_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
if (lean_obj_tag(v_val_1008_) == 1)
{
lean_object* v_val_1012_; lean_object* v_toConstantVal_1013_; lean_object* v_name_1014_; lean_object* v___x_1015_; size_t v___x_1016_; size_t v___x_1017_; 
lean_del_object(v___x_1010_);
v_val_1012_ = lean_ctor_get(v_val_1008_, 0);
lean_inc_ref(v_val_1012_);
lean_dec_ref_known(v_val_1008_, 1);
v_toConstantVal_1013_ = lean_ctor_get(v_val_1012_, 0);
lean_inc_ref(v_toConstantVal_1013_);
lean_dec_ref(v_val_1012_);
v_name_1014_ = lean_ctor_get(v_toConstantVal_1013_, 0);
lean_inc(v_name_1014_);
lean_dec_ref(v_toConstantVal_1013_);
v___x_1015_ = lean_array_push(v_b_1002_, v_name_1014_);
v___x_1016_ = ((size_t)1ULL);
v___x_1017_ = lean_usize_add(v_i_1001_, v___x_1016_);
v_i_1001_ = v___x_1017_;
v_b_1002_ = v___x_1015_;
goto _start;
}
else
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1025_; 
lean_dec(v_val_1008_);
lean_dec_ref(v_b_1002_);
v___x_1019_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0));
lean_inc(v_a_1006_);
v___x_1020_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_1006_, v___x_1003_);
v___x_1021_ = lean_string_append(v___x_1019_, v___x_1020_);
lean_dec_ref(v___x_1020_);
v___x_1022_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_1023_ = lean_string_append(v___x_1021_, v___x_1022_);
if (v_isShared_1011_ == 0)
{
lean_ctor_set_tag(v___x_1010_, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1023_);
v___x_1025_ = v___x_1010_;
goto v_reusejp_1024_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v___x_1023_);
v___x_1025_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1024_;
}
v_reusejp_1024_:
{
return v___x_1025_;
}
}
}
}
else
{
lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; 
lean_dec(v___x_1007_);
lean_dec_ref(v_b_1002_);
v___x_1028_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1));
lean_inc(v_a_1006_);
v___x_1029_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_1006_, v___x_1003_);
v___x_1030_ = lean_string_append(v___x_1028_, v___x_1029_);
lean_dec_ref(v___x_1029_);
v___x_1031_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_1032_ = lean_string_append(v___x_1030_, v___x_1031_);
v___x_1033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1033_, 0, v___x_1032_);
return v___x_1033_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___boxed(lean_object* v_solution_1034_, lean_object* v_as_1035_, lean_object* v_sz_1036_, lean_object* v_i_1037_, lean_object* v_b_1038_){
_start:
{
size_t v_sz_boxed_1039_; size_t v_i_boxed_1040_; lean_object* v_res_1041_; 
v_sz_boxed_1039_ = lean_unbox_usize(v_sz_1036_);
lean_dec(v_sz_1036_);
v_i_boxed_1040_ = lean_unbox_usize(v_i_1037_);
lean_dec(v_i_1037_);
v_res_1041_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(v_solution_1034_, v_as_1035_, v_sz_boxed_1039_, v_i_boxed_1040_, v_b_1038_);
lean_dec_ref(v_as_1035_);
lean_dec_ref(v_solution_1034_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_checkAxioms(lean_object* v_solution_1044_, lean_object* v_theoremTargets_1045_, lean_object* v_definitionTargets_1046_, lean_object* v_legalAxioms_1047_){
_start:
{
lean_object* v_worklist_1048_; size_t v_sz_1049_; size_t v___x_1050_; lean_object* v___x_1051_; 
v_worklist_1048_ = ((lean_object*)(l_Lake_Check_checkAxioms___closed__0));
v_sz_1049_ = lean_array_size(v_theoremTargets_1045_);
v___x_1050_ = ((size_t)0ULL);
v___x_1051_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(v_solution_1044_, v_theoremTargets_1045_, v_sz_1049_, v___x_1050_, v_worklist_1048_);
if (lean_ptr_tag(v___x_1051_) == 0)
{
lean_object* v_a_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1059_; 
lean_dec_ref(v_solution_1044_);
v_a_1052_ = lean_ctor_get(v___x_1051_, 0);
v_isSharedCheck_1059_ = !lean_is_exclusive(v___x_1051_);
if (v_isSharedCheck_1059_ == 0)
{
v___x_1054_ = v___x_1051_;
v_isShared_1055_ = v_isSharedCheck_1059_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_a_1052_);
lean_dec(v___x_1051_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1059_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1057_; 
if (v_isShared_1055_ == 0)
{
v___x_1057_ = v___x_1054_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_a_1052_);
v___x_1057_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
return v___x_1057_;
}
}
}
else
{
lean_object* v_a_1060_; size_t v_sz_1061_; lean_object* v___x_1062_; 
v_a_1060_ = lean_ctor_get(v___x_1051_, 0);
lean_inc(v_a_1060_);
lean_dec_ref_known(v___x_1051_, 1);
v_sz_1061_ = lean_array_size(v_definitionTargets_1046_);
v___x_1062_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(v_solution_1044_, v_definitionTargets_1046_, v_sz_1061_, v___x_1050_, v_a_1060_);
if (lean_ptr_tag(v___x_1062_) == 0)
{
lean_object* v_a_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1070_; 
lean_dec_ref(v_solution_1044_);
v_a_1063_ = lean_ctor_get(v___x_1062_, 0);
v_isSharedCheck_1070_ = !lean_is_exclusive(v___x_1062_);
if (v_isSharedCheck_1070_ == 0)
{
v___x_1065_ = v___x_1062_;
v_isShared_1066_ = v_isSharedCheck_1070_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_a_1063_);
lean_dec(v___x_1062_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1070_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v___x_1068_; 
if (v_isShared_1066_ == 0)
{
v___x_1068_ = v___x_1065_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_a_1063_);
v___x_1068_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
return v___x_1068_;
}
}
}
else
{
lean_object* v_a_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v_a_1071_ = lean_ctor_get(v___x_1062_, 0);
lean_inc(v_a_1071_);
lean_dec_ref_known(v___x_1062_, 1);
v___x_1072_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__1, &l_Lake_Check_usedAxioms___closed__1_once, _init_l_Lake_Check_usedAxioms___closed__1);
v___x_1073_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(v___x_1072_, v_legalAxioms_1047_);
v___x_1074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1074_, 0, v_solution_1044_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
v___x_1075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1075_, 0, v_a_1071_);
lean_ctor_set(v___x_1075_, 1, v___x_1072_);
v___x_1076_ = l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(v___x_1074_, v___x_1075_);
lean_dec_ref_known(v___x_1074_, 2);
if (lean_ptr_tag(v___x_1076_) == 0)
{
lean_object* v_a_1077_; lean_object* v___x_1079_; uint8_t v_isShared_1080_; uint8_t v_isSharedCheck_1084_; 
v_a_1077_ = lean_ctor_get(v___x_1076_, 0);
v_isSharedCheck_1084_ = !lean_is_exclusive(v___x_1076_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1079_ = v___x_1076_;
v_isShared_1080_ = v_isSharedCheck_1084_;
goto v_resetjp_1078_;
}
else
{
lean_inc(v_a_1077_);
lean_dec(v___x_1076_);
v___x_1079_ = lean_box(0);
v_isShared_1080_ = v_isSharedCheck_1084_;
goto v_resetjp_1078_;
}
v_resetjp_1078_:
{
lean_object* v___x_1082_; 
if (v_isShared_1080_ == 0)
{
v___x_1082_ = v___x_1079_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v_a_1077_);
v___x_1082_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
return v___x_1082_;
}
}
}
else
{
lean_object* v_a_1085_; lean_object* v___x_1087_; uint8_t v_isShared_1088_; uint8_t v_isSharedCheck_1093_; 
v_a_1085_ = lean_ctor_get(v___x_1076_, 0);
v_isSharedCheck_1093_ = !lean_is_exclusive(v___x_1076_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1087_ = v___x_1076_;
v_isShared_1088_ = v_isSharedCheck_1093_;
goto v_resetjp_1086_;
}
else
{
lean_inc(v_a_1085_);
lean_dec(v___x_1076_);
v___x_1087_ = lean_box(0);
v_isShared_1088_ = v_isSharedCheck_1093_;
goto v_resetjp_1086_;
}
v_resetjp_1086_:
{
lean_object* v_fst_1089_; lean_object* v___x_1091_; 
v_fst_1089_ = lean_ctor_get(v_a_1085_, 0);
lean_inc(v_fst_1089_);
lean_dec(v_a_1085_);
if (v_isShared_1088_ == 0)
{
lean_ctor_set(v___x_1087_, 0, v_fst_1089_);
v___x_1091_ = v___x_1087_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v_fst_1089_);
v___x_1091_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
return v___x_1091_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_checkAxioms___boxed(lean_object* v_solution_1094_, lean_object* v_theoremTargets_1095_, lean_object* v_definitionTargets_1096_, lean_object* v_legalAxioms_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lake_Check_checkAxioms(v_solution_1094_, v_theoremTargets_1095_, v_definitionTargets_1096_, v_legalAxioms_1097_);
lean_dec_ref(v_legalAxioms_1097_);
lean_dec_ref(v_definitionTargets_1096_);
lean_dec_ref(v_theoremTargets_1095_);
return v_res_1098_;
}
}
lean_object* runtime_initialize_LeanExport_Parse(uint8_t builtin);
lean_object* runtime_initialize_Lake_Check_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Name(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashSet(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Check_Axioms(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_LeanExport_Parse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Check_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Check_Axioms(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_LeanExport_Parse(uint8_t builtin);
lean_object* initialize_Lake_Check_Util(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* initialize_Lean_Data_Name(uint8_t builtin);
lean_object* initialize_Std_Data_HashSet(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Check_Axioms(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_LeanExport_Parse(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Check_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Check_Axioms(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Check_Axioms(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Check_Axioms(builtin);
}
#ifdef __cplusplus
}
#endif
