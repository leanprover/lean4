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
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l_Lean_Expr_getUsedConstants(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___closed__0 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___closed__0_value;
static const lean_ctor_object l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0 = (const lean_object*)&l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Check_usedAxioms___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Check_usedAxioms___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_usedAxioms___closed__0;
static lean_once_cell_t l_Lake_Check_usedAxioms___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_usedAxioms___closed__1;
static const lean_closure_object l_Lake_Check_usedAxioms___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Check_usedAxioms___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Check_usedAxioms___closed__2 = (const lean_object*)&l_Lake_Check_usedAxioms___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Solution constant is not a theorem: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Const not found in solution: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Solution constant is not a definition: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Check_checkAxioms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Check_checkAxioms___closed__0 = (const lean_object*)&l_Lake_Check_checkAxioms___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Check_checkAxioms(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst(lean_object* v_n_76_, lean_object* v_a_77_, lean_object* v_a_78_){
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
lean_object* v_val_105_; lean_object* v_toConstantVal_106_; lean_object* v_name_107_; uint8_t v___x_108_; 
v_val_105_ = lean_ctor_get(v_val_104_, 0);
lean_inc_ref(v_val_105_);
lean_dec_ref_known(v_val_104_, 1);
v_toConstantVal_106_ = lean_ctor_get(v_val_105_, 0);
lean_inc_ref(v_toConstantVal_106_);
lean_dec_ref(v_val_105_);
v_name_107_ = lean_ctor_get(v_toConstantVal_106_, 0);
lean_inc(v_name_107_);
lean_dec_ref(v_toConstantVal_106_);
v___x_108_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(v_legalAxioms_101_, v_name_107_);
lean_dec(v_name_107_);
if (v___x_108_ == 0)
{
uint8_t v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; uint8_t v_tag_115_; 
lean_dec_ref(v_a_78_);
v___x_109_ = 1;
v___x_110_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__0));
v___x_111_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_76_, v___x_109_);
v___x_112_ = lean_string_append(v___x_110_, v___x_111_);
lean_dec_ref(v___x_111_);
v___x_113_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_114_ = lean_string_append(v___x_112_, v___x_113_);
v_tag_115_ = 0;
struct lean_results_1 _res = {v___x_114_, v_tag_115_};
return _res;
}
else
{
v___y_80_ = v_a_78_;
goto v___jp_79_;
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
lean_object* v___x_116_; uint8_t v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v_tag_122_; 
lean_dec(v___x_103_);
lean_dec_ref(v_a_78_);
v___x_116_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__2));
v___x_117_ = 1;
v___x_118_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_76_, v___x_117_);
v___x_119_ = lean_string_append(v___x_116_, v___x_118_);
lean_dec_ref(v___x_118_);
v___x_120_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_121_ = lean_string_append(v___x_119_, v___x_120_);
v_tag_122_ = 0;
struct lean_results_1 _res = {v___x_121_, v_tag_122_};
return _res;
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
lean_object* v___x_91_; uint8_t v_tag_92_; 
v___x_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_87_);
lean_ctor_set(v___x_91_, 1, v___x_90_);
v_tag_92_ = 1;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
}
}
else
{
lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v_tag_99_; 
lean_dec(v_n_76_);
v___x_97_ = lean_box(0);
v___x_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set(v___x_98_, 1, v___y_80_);
v_tag_99_ = 1;
struct lean_results_1 _res = {v___x_98_, v_tag_99_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___boxed(lean_object* v_n_123_, lean_object* v_a_124_, lean_object* v_a_125_){
_start:
{
lean_object* v_res_126_; 
{
struct lean_results_1 _res = l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst(v_n_123_, v_a_124_, v_a_125_);
v_res_126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_126_, 0, _res.v0);
}
lean_dec_ref(v_a_124_);
return v_res_126_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0(lean_object* v_00_u03b2_127_, lean_object* v_m_128_, lean_object* v_a_129_){
_start:
{
uint8_t v___x_130_; 
v___x_130_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___redArg(v_m_128_, v_a_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0___boxed(lean_object* v_00_u03b2_131_, lean_object* v_m_132_, lean_object* v_a_133_){
_start:
{
uint8_t v_res_134_; lean_object* v_r_135_; 
v_res_134_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0(v_00_u03b2_131_, v_m_132_, v_a_133_);
lean_dec(v_a_133_);
lean_dec_ref(v_m_132_);
v_r_135_ = lean_box(v_res_134_);
return v_r_135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1(lean_object* v_00_u03b2_136_, lean_object* v_m_137_, lean_object* v_a_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_m_137_, v_a_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___boxed(lean_object* v_00_u03b2_140_, lean_object* v_m_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1(v_00_u03b2_140_, v_m_141_, v_a_142_);
lean_dec(v_a_142_);
lean_dec_ref(v_m_141_);
return v_res_143_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0(lean_object* v_00_u03b2_144_, lean_object* v_a_145_, lean_object* v_x_146_){
_start:
{
uint8_t v___x_147_; 
v___x_147_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_145_, v_x_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___boxed(lean_object* v_00_u03b2_148_, lean_object* v_a_149_, lean_object* v_x_150_){
_start:
{
uint8_t v_res_151_; lean_object* v_r_152_; 
v_res_151_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0(v_00_u03b2_148_, v_a_149_, v_x_150_);
lean_dec(v_x_150_);
lean_dec(v_a_149_);
v_r_152_ = lean_box(v_res_151_);
return v_r_152_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2(lean_object* v_00_u03b2_153_, lean_object* v_a_154_, lean_object* v_x_155_){
_start:
{
lean_object* v___x_156_; 
v___x_156_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___redArg(v_a_154_, v_x_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2___boxed(lean_object* v_00_u03b2_157_, lean_object* v_a_158_, lean_object* v_x_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1_spec__2(v_00_u03b2_157_, v_a_158_, v_x_159_);
lean_dec(v_x_159_);
lean_dec(v_a_158_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_x_161_, lean_object* v_x_162_){
_start:
{
if (!lean_is_scalar(v_x_162_))
{
lean_object* v_key_163_; lean_object* v_value_164_; lean_object* v_tail_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_191_; 
v_key_163_ = lean_ctor_get(v_x_162_, 0);
v_value_164_ = lean_ctor_get(v_x_162_, 1);
v_tail_165_ = lean_ctor_get(v_x_162_, 2);
v_isSharedCheck_191_ = !lean_is_exclusive(v_x_162_);
if (v_isSharedCheck_191_ == 0)
{
v___x_167_ = v_x_162_;
v_isShared_168_ = v_isSharedCheck_191_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_tail_165_);
lean_inc(v_value_164_);
lean_inc(v_key_163_);
lean_dec(v_x_162_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_191_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; uint64_t v___y_171_; 
v___x_169_ = lean_array_get_size(v_x_161_);
if (lean_obj_tag(v_key_163_) == 0)
{
uint64_t v___x_189_; 
v___x_189_ = 1723ULL;
v___y_171_ = v___x_189_;
goto v___jp_170_;
}
else
{
uint64_t v_hash_190_; 
v_hash_190_ = lean_ctor_get_uint64(v_key_163_, sizeof(void*)*2);
v___y_171_ = v_hash_190_;
goto v___jp_170_;
}
v___jp_170_:
{
uint64_t v___x_172_; uint64_t v___x_173_; uint64_t v_fold_174_; uint64_t v___x_175_; uint64_t v___x_176_; uint64_t v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; size_t v___x_181_; size_t v___x_182_; lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_172_ = 32ULL;
v___x_173_ = lean_uint64_shift_right(v___y_171_, v___x_172_);
v_fold_174_ = lean_uint64_xor(v___y_171_, v___x_173_);
v___x_175_ = 16ULL;
v___x_176_ = lean_uint64_shift_right(v_fold_174_, v___x_175_);
v___x_177_ = lean_uint64_xor(v_fold_174_, v___x_176_);
v___x_178_ = lean_uint64_to_usize(v___x_177_);
v___x_179_ = lean_usize_of_nat(v___x_169_);
v___x_180_ = ((size_t)1ULL);
v___x_181_ = lean_usize_sub(v___x_179_, v___x_180_);
v___x_182_ = lean_usize_land(v___x_178_, v___x_181_);
v___x_183_ = lean_array_uget_borrowed(v_x_161_, v___x_182_);
lean_inc(v___x_183_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 2, v___x_183_);
v___x_185_ = v___x_167_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_key_163_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_value_164_);
lean_ctor_set(v_reuseFailAlloc_188_, 2, v___x_183_);
v___x_185_ = v_reuseFailAlloc_188_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_186_; 
v___x_186_ = lean_array_uset(v_x_161_, v___x_182_, v___x_185_);
v_x_161_ = v___x_186_;
v_x_162_ = v_tail_165_;
goto _start;
}
}
}
}
else
{
return v_x_161_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5___redArg(lean_object* v_i_192_, lean_object* v_source_193_, lean_object* v_target_194_){
_start:
{
lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_195_ = lean_array_get_size(v_source_193_);
v___x_196_ = lean_nat_dec_lt(v_i_192_, v___x_195_);
if (v___x_196_ == 0)
{
lean_dec_ref(v_source_193_);
lean_dec(v_i_192_);
return v_target_194_;
}
else
{
lean_object* v_xs_197_; lean_object* v_es_198_; lean_object* v___x_199_; lean_object* v_source_200_; lean_object* v_target_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v_xs_197_ = lean_ensure_exclusive_array(v_source_193_);
v_es_198_ = lean_array_fget_borrowed(v_xs_197_, v_i_192_);
v___x_199_ = lean_box(0);
v_source_200_ = lean_array_fset_exclusive_no_dec(v_xs_197_, v_i_192_, v___x_199_);
v_target_201_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6___redArg(v_target_194_, v_es_198_);
v___x_202_ = lean_unsigned_to_nat(1u);
v___x_203_ = lean_nat_add(v_i_192_, v___x_202_);
lean_dec(v_i_192_);
v_i_192_ = v___x_203_;
v_source_193_ = v_source_200_;
v_target_194_ = v_target_201_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(lean_object* v_data_205_){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v_nbuckets_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_206_ = lean_array_get_size(v_data_205_);
v___x_207_ = lean_unsigned_to_nat(2u);
v_nbuckets_208_ = lean_nat_mul(v___x_206_, v___x_207_);
v___x_209_ = lean_unsigned_to_nat(0u);
v___x_210_ = lean_box(0);
v___x_211_ = lean_mk_array(v_nbuckets_208_, v___x_210_);
v___x_212_ = lean_array_propagate_mark(v_data_205_, v___x_211_);
v___x_213_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5___redArg(v___x_209_, v_data_205_, v___x_212_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(lean_object* v_m_214_, lean_object* v_a_215_, lean_object* v_b_216_){
_start:
{
lean_object* v_size_217_; lean_object* v_buckets_218_; lean_object* v___x_219_; uint64_t v___y_221_; 
v_size_217_ = lean_ctor_get(v_m_214_, 0);
v_buckets_218_ = lean_ctor_get(v_m_214_, 1);
v___x_219_ = lean_array_get_size(v_buckets_218_);
if (lean_obj_tag(v_a_215_) == 0)
{
uint64_t v___x_258_; 
v___x_258_ = 1723ULL;
v___y_221_ = v___x_258_;
goto v___jp_220_;
}
else
{
uint64_t v_hash_259_; 
v_hash_259_ = lean_ctor_get_uint64(v_a_215_, sizeof(void*)*2);
v___y_221_ = v_hash_259_;
goto v___jp_220_;
}
v___jp_220_:
{
uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v_fold_224_; uint64_t v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; size_t v___x_228_; size_t v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; lean_object* v_bkt_233_; uint8_t v___x_234_; 
v___x_222_ = 32ULL;
v___x_223_ = lean_uint64_shift_right(v___y_221_, v___x_222_);
v_fold_224_ = lean_uint64_xor(v___y_221_, v___x_223_);
v___x_225_ = 16ULL;
v___x_226_ = lean_uint64_shift_right(v_fold_224_, v___x_225_);
v___x_227_ = lean_uint64_xor(v_fold_224_, v___x_226_);
v___x_228_ = lean_uint64_to_usize(v___x_227_);
v___x_229_ = lean_usize_of_nat(v___x_219_);
v___x_230_ = ((size_t)1ULL);
v___x_231_ = lean_usize_sub(v___x_229_, v___x_230_);
v___x_232_ = lean_usize_land(v___x_228_, v___x_231_);
v_bkt_233_ = lean_array_uget_borrowed(v_buckets_218_, v___x_232_);
v___x_234_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_215_, v_bkt_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_255_; 
lean_inc_ref(v_buckets_218_);
lean_inc(v_size_217_);
v_isSharedCheck_255_ = !lean_is_exclusive(v_m_214_);
if (v_isSharedCheck_255_ == 0)
{
lean_object* v_unused_256_; lean_object* v_unused_257_; 
v_unused_256_ = lean_ctor_get(v_m_214_, 1);
lean_dec(v_unused_256_);
v_unused_257_ = lean_ctor_get(v_m_214_, 0);
lean_dec(v_unused_257_);
v___x_236_ = v_m_214_;
v_isShared_237_ = v_isSharedCheck_255_;
goto v_resetjp_235_;
}
else
{
lean_dec(v_m_214_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_255_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_238_; lean_object* v_size_x27_239_; lean_object* v___x_240_; lean_object* v_buckets_x27_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_238_ = lean_unsigned_to_nat(1u);
v_size_x27_239_ = lean_nat_add(v_size_217_, v___x_238_);
lean_dec(v_size_217_);
lean_inc(v_bkt_233_);
v___x_240_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_240_, 0, v_a_215_);
lean_ctor_set(v___x_240_, 1, v_b_216_);
lean_ctor_set(v___x_240_, 2, v_bkt_233_);
v_buckets_x27_241_ = lean_array_uset(v_buckets_218_, v___x_232_, v___x_240_);
v___x_242_ = lean_unsigned_to_nat(4u);
v___x_243_ = lean_nat_mul(v_size_x27_239_, v___x_242_);
v___x_244_ = lean_unsigned_to_nat(3u);
v___x_245_ = lean_nat_div(v___x_243_, v___x_244_);
lean_dec(v___x_243_);
v___x_246_ = lean_array_get_size(v_buckets_x27_241_);
v___x_247_ = lean_nat_dec_le(v___x_245_, v___x_246_);
lean_dec(v___x_245_);
if (v___x_247_ == 0)
{
lean_object* v_val_248_; lean_object* v___x_250_; 
v_val_248_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(v_buckets_x27_241_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 1, v_val_248_);
lean_ctor_set(v___x_236_, 0, v_size_x27_239_);
v___x_250_ = v___x_236_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_size_x27_239_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_val_248_);
v___x_250_ = v_reuseFailAlloc_251_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
return v___x_250_;
}
}
else
{
lean_object* v___x_253_; 
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 1, v_buckets_x27_241_);
lean_ctor_set(v___x_236_, 0, v_size_x27_239_);
v___x_253_ = v___x_236_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_size_x27_239_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_buckets_x27_241_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
}
else
{
lean_dec(v_b_216_);
lean_dec(v_a_215_);
return v_m_214_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(lean_object* v_f_260_, lean_object* v_as_261_, size_t v_i_262_, size_t v_stop_263_, lean_object* v_b_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
uint8_t v___x_267_; 
v___x_267_ = lean_usize_dec_eq(v_i_262_, v_stop_263_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_268_ = lean_array_uget_borrowed(v_as_261_, v_i_262_);
lean_inc_ref(v_f_260_);
lean_inc_ref(v___y_265_);
lean_inc(v___x_268_);
v___x_269_ = lean_apply_3(v_f_260_, v___x_268_, v___y_265_, v___y_266_);
if (lean_ptr_tag(v___x_269_) == 0)
{
lean_dec_ref(v_f_260_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_269_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_269_);
lean_dec_ref(v___x_269_);
return _res;
}
else
{
lean_object* v_a_270_; lean_object* v_fst_271_; lean_object* v_snd_272_; size_t v___x_273_; size_t v___x_274_; 
v_a_270_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_a_270_);
lean_dec_ref_known(v___x_269_, 1);
v_fst_271_ = lean_ctor_get(v_a_270_, 0);
lean_inc(v_fst_271_);
v_snd_272_ = lean_ctor_get(v_a_270_, 1);
lean_inc(v_snd_272_);
lean_dec(v_a_270_);
v___x_273_ = ((size_t)1ULL);
v___x_274_ = lean_usize_add(v_i_262_, v___x_273_);
v_i_262_ = v___x_274_;
v_b_264_ = v_fst_271_;
v___y_266_ = v_snd_272_;
goto _start;
}
}
else
{
lean_object* v___x_277_; uint8_t v_tag_278_; 
lean_dec_ref(v_f_260_);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v_b_264_);
lean_ctor_set(v___x_277_, 1, v___y_266_);
v_tag_278_ = 1;
struct lean_results_1 _res = {v___x_277_, v_tag_278_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0___boxed(lean_object* v_f_279_, lean_object* v_as_280_, lean_object* v_i_281_, lean_object* v_stop_282_, lean_object* v_b_283_, lean_object* v___y_284_, lean_object* v___y_285_){
_start:
{
size_t v_i_boxed_286_; size_t v_stop_boxed_287_; lean_object* v_res_288_; 
v_i_boxed_286_ = lean_unbox_usize(v_i_281_);
lean_dec(v_i_281_);
v_stop_boxed_287_ = lean_unbox_usize(v_stop_282_);
lean_dec(v_stop_282_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(v_f_279_, v_as_280_, v_i_boxed_286_, v_stop_boxed_287_, v_b_283_, v___y_284_, v___y_285_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec_ref(v___y_284_);
lean_dec_ref(v_as_280_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(lean_object* v_f_289_, lean_object* v_as_290_, lean_object* v___y_291_, lean_object* v___y_292_){
_start:
{
if (!lean_is_scalar(v_as_290_))
{
lean_object* v_head_296_; lean_object* v_tail_297_; lean_object* v_ctor_298_; lean_object* v_rhs_299_; lean_object* v___x_300_; 
v_head_296_ = lean_ctor_get(v_as_290_, 0);
lean_inc(v_head_296_);
v_tail_297_ = lean_ctor_get(v_as_290_, 1);
lean_inc(v_tail_297_);
lean_dec_ref_known(v_as_290_, 2);
v_ctor_298_ = lean_ctor_get(v_head_296_, 0);
lean_inc(v_ctor_298_);
v_rhs_299_ = lean_ctor_get(v_head_296_, 2);
lean_inc_ref(v_rhs_299_);
lean_dec(v_head_296_);
lean_inc_ref(v_f_289_);
lean_inc_ref(v___y_291_);
v___x_300_ = lean_apply_3(v_f_289_, v_ctor_298_, v___y_291_, v___y_292_);
if (lean_ptr_tag(v___x_300_) == 0)
{
lean_dec_ref(v_rhs_299_);
lean_dec(v_tail_297_);
lean_dec_ref(v_f_289_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_300_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_300_);
lean_dec_ref(v___x_300_);
return _res;
}
else
{
lean_object* v_a_301_; lean_object* v_snd_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v_a_301_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_a_301_);
lean_dec_ref_known(v___x_300_, 1);
v_snd_302_ = lean_ctor_get(v_a_301_, 1);
lean_inc(v_snd_302_);
lean_dec(v_a_301_);
v___x_303_ = lean_unsigned_to_nat(0u);
v___x_304_ = l_Lean_Expr_getUsedConstants(v_rhs_299_);
v___x_305_ = lean_array_get_size(v___x_304_);
v___x_306_ = lean_nat_dec_lt(v___x_303_, v___x_305_);
if (v___x_306_ == 0)
{
lean_dec_ref(v___x_304_);
v_as_290_ = v_tail_297_;
v___y_292_ = v_snd_302_;
goto _start;
}
else
{
lean_object* v___x_309_; size_t v___x_310_; size_t v___x_311_; lean_object* v___y_312_; uint8_t v___y_313_; 
v___x_309_ = lean_box(0);
v___x_310_ = ((size_t)0ULL);
v___x_311_ = lean_usize_of_nat(v___x_305_);
lean_inc_ref(v_f_289_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(v_f_289_, v___x_304_, v___x_310_, v___x_311_, v___x_309_, v___y_291_, v_snd_302_);
v___y_312_ = _res.v0;
v___y_313_ = _res.v1;
}
lean_dec_ref(v___x_304_);
if (v___y_313_ == 0)
{
lean_dec(v_tail_297_);
lean_dec_ref(v_f_289_);
struct lean_results_1 _res = {v___y_312_, v___y_313_};
return _res;
}
else
{
lean_object* v_snd_314_; 
v_snd_314_ = lean_ctor_get(v___y_312_, 1);
lean_inc(v_snd_314_);
lean_dec(v___y_312_);
v_as_290_ = v_tail_297_;
v___y_292_ = v_snd_314_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v_tag_295_; 
lean_dec_ref(v_f_289_);
v___x_293_ = lean_box(0);
v___x_294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_294_, 0, v___x_293_);
lean_ctor_set(v___x_294_, 1, v___y_292_);
v_tag_295_ = 1;
struct lean_results_1 _res = {v___x_294_, v_tag_295_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2___boxed(lean_object* v_f_317_, lean_object* v_as_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(v_f_317_, v_as_318_, v___y_319_, v___y_320_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec_ref(v___y_319_);
return v_res_321_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(lean_object* v_f_322_, lean_object* v_as_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
if (!lean_is_scalar(v_as_323_))
{
lean_object* v_head_329_; lean_object* v_tail_330_; lean_object* v___x_331_; 
v_head_329_ = lean_ctor_get(v_as_323_, 0);
lean_inc(v_head_329_);
v_tail_330_ = lean_ctor_get(v_as_323_, 1);
lean_inc(v_tail_330_);
lean_dec_ref_known(v_as_323_, 2);
lean_inc_ref(v_f_322_);
lean_inc_ref(v___y_324_);
v___x_331_ = lean_apply_3(v_f_322_, v_head_329_, v___y_324_, v___y_325_);
if (lean_ptr_tag(v___x_331_) == 0)
{
lean_dec(v_tail_330_);
lean_dec_ref(v_f_322_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_331_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_331_);
lean_dec_ref(v___x_331_);
return _res;
}
else
{
lean_object* v_a_332_; lean_object* v_snd_333_; 
v_a_332_ = lean_ctor_get(v___x_331_, 0);
lean_inc(v_a_332_);
lean_dec_ref_known(v___x_331_, 1);
v_snd_333_ = lean_ctor_get(v_a_332_, 1);
lean_inc(v_snd_333_);
lean_dec(v_a_332_);
v_as_323_ = v_tail_330_;
v___y_325_ = v_snd_333_;
goto _start;
}
}
else
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v_tag_328_; 
lean_dec_ref(v_f_322_);
v___x_326_ = lean_box(0);
v___x_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
lean_ctor_set(v___x_327_, 1, v___y_325_);
v_tag_328_ = 1;
struct lean_results_1 _res = {v___x_327_, v_tag_328_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1___boxed(lean_object* v_f_336_, lean_object* v_as_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(v_f_336_, v_as_337_, v___y_338_, v___y_339_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec_ref(v___y_338_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0(lean_object* v___x_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
lean_object* v___x_344_; uint8_t v_tag_345_; 
v___x_344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_341_);
lean_ctor_set(v___x_344_, 1, v___y_343_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___x_344_, v_tag_345_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0___boxed(lean_object* v___x_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___lam__0(v___x_346_, v___y_347_, v___y_348_);
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
lean_dec_ref(v___y_347_);
return v_res_349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(lean_object* v_info_354_, lean_object* v_f_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
lean_object* v___y_359_; lean_object* v___y_360_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___y_383_; lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_379_ = l_Lean_ConstantInfo_type(v_info_354_);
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
lean_inc_ref(v_f_355_);
v___x_410_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0___boxed), 7, 5);
lean_closure_set(v___x_410_, 0, v_f_355_);
lean_closure_set(v___x_410_, 1, v___x_380_);
lean_closure_set(v___x_410_, 2, v___x_408_);
lean_closure_set(v___x_410_, 3, v___x_409_);
lean_closure_set(v___x_410_, 4, v___x_404_);
v___y_383_ = v___x_410_;
goto v___jp_382_;
}
v___jp_358_:
{
switch(lean_ptr_tag(v_info_354_))
{
case 5:
{
lean_object* v_val_361_; lean_object* v_all_362_; lean_object* v_ctors_363_; lean_object* v___y_364_; uint8_t v___y_365_; 
v_val_361_ = lean_ctor_get(v_info_354_, 0);
lean_inc_ref(v_val_361_);
lean_dec_ref_known(v_info_354_, 1);
v_all_362_ = lean_ctor_get(v_val_361_, 3);
lean_inc(v_all_362_);
v_ctors_363_ = lean_ctor_get(v_val_361_, 4);
lean_inc(v_ctors_363_);
lean_dec_ref(v_val_361_);
lean_inc_ref(v_f_355_);
{
struct lean_results_1 _res = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(v_f_355_, v_ctors_363_, v___y_359_, v___y_360_);
v___y_364_ = _res.v0;
v___y_365_ = _res.v1;
}
if (v___y_365_ == 0)
{
lean_dec(v_all_362_);
lean_dec_ref(v_f_355_);
struct lean_results_1 _res = {v___y_364_, v___y_365_};
return _res;
}
else
{
lean_object* v_snd_366_; 
v_snd_366_ = lean_ctor_get(v___y_364_, 1);
lean_inc(v_snd_366_);
lean_dec(v___y_364_);
return l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__1(v_f_355_, v_all_362_, v___y_359_, v_snd_366_);
}
}
case 6:
{
lean_object* v_val_369_; lean_object* v_induct_370_; lean_object* v___x_371_; 
v_val_369_ = lean_ctor_get(v_info_354_, 0);
lean_inc_ref(v_val_369_);
lean_dec_ref_known(v_info_354_, 1);
v_induct_370_ = lean_ctor_get(v_val_369_, 1);
lean_inc(v_induct_370_);
lean_dec_ref(v_val_369_);
lean_inc_ref(v___y_359_);
v___x_371_ = lean_apply_3(v_f_355_, v_induct_370_, v___y_359_, v___y_360_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_371_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_371_);
lean_dec_ref(v___x_371_);
return _res;
}
case 7:
{
lean_object* v_val_372_; lean_object* v_rules_373_; 
v_val_372_ = lean_ctor_get(v_info_354_, 0);
lean_inc_ref(v_val_372_);
lean_dec_ref_known(v_info_354_, 1);
v_rules_373_ = lean_ctor_get(v_val_372_, 6);
lean_inc(v_rules_373_);
lean_dec_ref(v_val_372_);
return l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__2(v_f_355_, v_rules_373_, v___y_359_, v___y_360_);
}
default: 
{
lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v_tag_378_; 
lean_dec_ref(v_f_355_);
lean_dec_ref(v_info_354_);
v___x_376_ = lean_box(0);
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_376_);
lean_ctor_set(v___x_377_, 1, v___y_360_);
v_tag_378_ = 1;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
}
v___jp_382_:
{
lean_object* v___x_384_; 
lean_inc_ref(v___y_356_);
v___x_384_ = lean_apply_2(v___y_383_, v___y_356_, v___y_357_);
if (lean_ptr_tag(v___x_384_) == 0)
{
lean_dec_ref(v_f_355_);
lean_dec_ref(v_info_354_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_384_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_384_);
lean_dec_ref(v___x_384_);
return _res;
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
v___x_387_ = l_Lean_ConstantInfo_name(v_info_354_);
lean_inc_ref(v_f_355_);
lean_inc_ref(v___y_356_);
v___x_388_ = lean_apply_3(v_f_355_, v___x_387_, v___y_356_, v_snd_386_);
if (lean_ptr_tag(v___x_388_) == 0)
{
lean_dec_ref(v_f_355_);
lean_dec_ref(v_info_354_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_388_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_388_);
lean_dec_ref(v___x_388_);
return _res;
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
lean_inc_ref(v_info_354_);
v___x_392_ = l_Lean_ConstantInfo_value_x3f(v_info_354_, v___x_391_);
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
v___y_359_ = v___y_356_;
v___y_360_ = v_snd_390_;
goto v___jp_358_;
}
else
{
lean_object* v___x_397_; size_t v___x_398_; size_t v___x_399_; lean_object* v___y_400_; uint8_t v___y_401_; 
v___x_397_ = lean_box(0);
v___x_398_ = ((size_t)0ULL);
v___x_399_ = lean_usize_of_nat(v___x_395_);
lean_inc_ref(v_f_355_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0_spec__0(v_f_355_, v___x_394_, v___x_398_, v___x_399_, v___x_397_, v___y_356_, v_snd_390_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
lean_dec_ref(v___x_394_);
if (v___y_401_ == 0)
{
lean_dec_ref(v_f_355_);
lean_dec_ref(v_info_354_);
struct lean_results_1 _res = {v___y_400_, v___y_401_};
return _res;
}
else
{
lean_object* v_snd_402_; 
v_snd_402_ = lean_ctor_get(v___y_400_, 1);
lean_inc(v_snd_402_);
lean_dec(v___y_400_);
v___y_359_ = v___y_356_;
v___y_360_ = v_snd_402_;
goto v___jp_358_;
}
}
}
else
{
lean_dec(v___x_392_);
v___y_359_ = v___y_356_;
v___y_360_ = v_snd_390_;
goto v___jp_358_;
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
{
struct lean_results_1 _res = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(v_info_411_, v_f_412_, v___y_413_, v___y_414_);
v_res_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_415_, 0, _res.v0);
}
lean_dec_ref(v___y_413_);
return v_res_415_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(lean_object* v_a_417_, lean_object* v_a_418_){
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
lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_466_; 
lean_inc_ref(v_checked_420_);
lean_inc_ref(v_worklist_419_);
v_isSharedCheck_466_ = !lean_is_exclusive(v_a_418_);
if (v_isSharedCheck_466_ == 0)
{
lean_object* v_unused_467_; lean_object* v_unused_468_; 
v_unused_467_ = lean_ctor_get(v_a_418_, 1);
lean_dec(v_unused_467_);
v_unused_468_ = lean_ctor_get(v_a_418_, 0);
lean_dec(v_unused_468_);
v___x_425_ = v_a_418_;
v_isShared_426_ = v_isSharedCheck_466_;
goto v_resetjp_424_;
}
else
{
lean_dec(v_a_418_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_466_;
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
lean_object* v_reuseFailAlloc_465_; 
v_reuseFailAlloc_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_465_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_465_, 1, v_checked_420_);
v___x_433_ = v_reuseFailAlloc_465_;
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
lean_object* v_val_438_; lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v_val_438_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_val_438_);
lean_dec_ref_known(v___x_437_, 1);
v___x_439_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___closed__0));
{
struct lean_results_1 _res = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0(v_val_438_, v___x_439_, v_a_417_, v___x_433_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_dec(v___x_430_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
else
{
lean_object* v_snd_442_; lean_object* v_worklist_443_; lean_object* v_checked_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_455_; 
v_snd_442_ = lean_ctor_get(v___y_440_, 1);
lean_inc(v_snd_442_);
lean_dec(v___y_440_);
v_worklist_443_ = lean_ctor_get(v_snd_442_, 0);
v_checked_444_ = lean_ctor_get(v_snd_442_, 1);
v_isSharedCheck_455_ = !lean_is_exclusive(v_snd_442_);
if (v_isSharedCheck_455_ == 0)
{
v___x_446_ = v_snd_442_;
v_isShared_447_ = v_isSharedCheck_455_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_checked_444_);
lean_inc(v_worklist_443_);
lean_dec(v_snd_442_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_455_;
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
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_worklist_443_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v___x_449_);
v___x_451_ = v_reuseFailAlloc_454_;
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
lean_object* v___x_456_; uint8_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; uint8_t v_tag_462_; 
lean_dec(v___x_437_);
lean_dec_ref(v___x_433_);
v___x_456_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__2));
v___x_457_ = 1;
v___x_458_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_430_, v___x_457_);
v___x_459_ = lean_string_append(v___x_456_, v___x_458_);
lean_dec_ref(v___x_458_);
v___x_460_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_461_ = lean_string_append(v___x_459_, v___x_460_);
v_tag_462_ = 0;
struct lean_results_1 _res = {v___x_461_, v_tag_462_};
return _res;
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
lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v_tag_471_; 
v___x_469_ = lean_box(0);
v___x_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_470_, 0, v___x_469_);
lean_ctor_set(v___x_470_, 1, v_a_418_);
v_tag_471_ = 1;
struct lean_results_1 _res = {v___x_470_, v_tag_471_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop___boxed(lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
lean_object* v_res_474_; 
{
struct lean_results_1 _res = l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(v_a_472_, v_a_473_);
v_res_474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_474_, 0, _res.v0);
}
lean_dec_ref(v_a_472_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1(lean_object* v_00_u03b2_475_, lean_object* v_m_476_, lean_object* v_a_477_, lean_object* v_b_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(v_m_476_, v_a_477_, v_b_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4(lean_object* v_00_u03b2_480_, lean_object* v_data_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(v_data_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5(lean_object* v_00_u03b2_483_, lean_object* v_i_484_, lean_object* v_source_485_, lean_object* v_target_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5___redArg(v_i_484_, v_source_485_, v_target_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_488_, lean_object* v_x_489_, lean_object* v_x_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4_spec__5_spec__6___redArg(v_x_489_, v_x_490_);
return v___x_491_;
}
}
LEAN_EXPORT uint8_t l_Lake_Check_usedAxioms___lam__0(lean_object* v_x1_492_, lean_object* v_x2_493_){
_start:
{
lean_object* v_fst_494_; lean_object* v_fst_495_; uint8_t v___x_496_; 
v_fst_494_ = lean_ctor_get(v_x1_492_, 0);
v_fst_495_ = lean_ctor_get(v_x2_493_, 0);
v___x_496_ = l_Lean_Name_lt(v_fst_494_, v_fst_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms___lam__0___boxed(lean_object* v_x1_497_, lean_object* v_x2_498_){
_start:
{
uint8_t v_res_499_; lean_object* v_r_500_; 
v_res_499_ = l_Lake_Check_usedAxioms___lam__0(v_x1_497_, v_x2_498_);
lean_dec_ref(v_x2_498_);
lean_dec_ref(v_x1_497_);
v_r_500_ = lean_box(v_res_499_);
return v_r_500_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(lean_object* v_f_501_, lean_object* v_as_502_, size_t v_i_503_, size_t v_stop_504_, lean_object* v_b_505_, lean_object* v___y_506_){
_start:
{
uint8_t v___x_507_; 
v___x_507_ = lean_usize_dec_eq(v_i_503_, v_stop_504_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v_fst_510_; lean_object* v_snd_511_; size_t v___x_512_; size_t v___x_513_; 
v___x_508_ = lean_array_uget_borrowed(v_as_502_, v_i_503_);
lean_inc_ref(v_f_501_);
lean_inc(v___x_508_);
v___x_509_ = lean_apply_2(v_f_501_, v___x_508_, v___y_506_);
v_fst_510_ = lean_ctor_get(v___x_509_, 0);
lean_inc(v_fst_510_);
v_snd_511_ = lean_ctor_get(v___x_509_, 1);
lean_inc(v_snd_511_);
lean_dec_ref(v___x_509_);
v___x_512_ = ((size_t)1ULL);
v___x_513_ = lean_usize_add(v_i_503_, v___x_512_);
v_i_503_ = v___x_513_;
v_b_505_ = v_fst_510_;
v___y_506_ = v_snd_511_;
goto _start;
}
else
{
lean_object* v___x_515_; 
lean_dec_ref(v_f_501_);
v___x_515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_515_, 0, v_b_505_);
lean_ctor_set(v___x_515_, 1, v___y_506_);
return v___x_515_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3___boxed(lean_object* v_f_516_, lean_object* v_as_517_, lean_object* v_i_518_, lean_object* v_stop_519_, lean_object* v_b_520_, lean_object* v___y_521_){
_start:
{
size_t v_i_boxed_522_; size_t v_stop_boxed_523_; lean_object* v_res_524_; 
v_i_boxed_522_ = lean_unbox_usize(v_i_518_);
lean_dec(v_i_518_);
v_stop_boxed_523_ = lean_unbox_usize(v_stop_519_);
lean_dec(v_stop_519_);
v_res_524_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(v_f_516_, v_as_517_, v_i_boxed_522_, v_stop_boxed_523_, v_b_520_, v___y_521_);
lean_dec_ref(v_as_517_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(lean_object* v_f_525_, lean_object* v_as_526_, lean_object* v___y_527_){
_start:
{
if (!lean_is_scalar(v_as_526_))
{
lean_object* v_head_530_; lean_object* v_tail_531_; lean_object* v_ctor_532_; lean_object* v_rhs_533_; lean_object* v___x_534_; lean_object* v_snd_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v_head_530_ = lean_ctor_get(v_as_526_, 0);
lean_inc(v_head_530_);
v_tail_531_ = lean_ctor_get(v_as_526_, 1);
lean_inc(v_tail_531_);
lean_dec_ref_known(v_as_526_, 2);
v_ctor_532_ = lean_ctor_get(v_head_530_, 0);
lean_inc(v_ctor_532_);
v_rhs_533_ = lean_ctor_get(v_head_530_, 2);
lean_inc_ref(v_rhs_533_);
lean_dec(v_head_530_);
lean_inc_ref(v_f_525_);
v___x_534_ = lean_apply_2(v_f_525_, v_ctor_532_, v___y_527_);
v_snd_535_ = lean_ctor_get(v___x_534_, 1);
lean_inc(v_snd_535_);
lean_dec_ref(v___x_534_);
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = l_Lean_Expr_getUsedConstants(v_rhs_533_);
v___x_538_ = lean_array_get_size(v___x_537_);
v___x_539_ = lean_nat_dec_lt(v___x_536_, v___x_538_);
if (v___x_539_ == 0)
{
lean_dec_ref(v___x_537_);
v_as_526_ = v_tail_531_;
v___y_527_ = v_snd_535_;
goto _start;
}
else
{
lean_object* v___x_541_; size_t v___x_542_; size_t v___x_543_; lean_object* v___x_544_; lean_object* v_snd_545_; 
v___x_541_ = lean_box(0);
v___x_542_ = ((size_t)0ULL);
v___x_543_ = lean_usize_of_nat(v___x_538_);
lean_inc_ref(v_f_525_);
v___x_544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(v_f_525_, v___x_537_, v___x_542_, v___x_543_, v___x_541_, v_snd_535_);
lean_dec_ref(v___x_537_);
v_snd_545_ = lean_ctor_get(v___x_544_, 1);
lean_inc(v_snd_545_);
lean_dec_ref(v___x_544_);
v_as_526_ = v_tail_531_;
v___y_527_ = v_snd_545_;
goto _start;
}
}
else
{
lean_object* v___x_528_; lean_object* v___x_529_; 
lean_dec_ref(v_f_525_);
v___x_528_ = lean_box(0);
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_528_);
lean_ctor_set(v___x_529_, 1, v___y_527_);
return v___x_529_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(lean_object* v_f_547_, lean_object* v_as_548_, lean_object* v___y_549_){
_start:
{
if (!lean_is_scalar(v_as_548_))
{
lean_object* v_head_552_; lean_object* v_tail_553_; lean_object* v___x_554_; lean_object* v_snd_555_; 
v_head_552_ = lean_ctor_get(v_as_548_, 0);
lean_inc(v_head_552_);
v_tail_553_ = lean_ctor_get(v_as_548_, 1);
lean_inc(v_tail_553_);
lean_dec_ref_known(v_as_548_, 2);
lean_inc_ref(v_f_547_);
v___x_554_ = lean_apply_2(v_f_547_, v_head_552_, v___y_549_);
v_snd_555_ = lean_ctor_get(v___x_554_, 1);
lean_inc(v_snd_555_);
lean_dec_ref(v___x_554_);
v_as_548_ = v_tail_553_;
v___y_549_ = v_snd_555_;
goto _start;
}
else
{
lean_object* v___x_550_; lean_object* v___x_551_; 
lean_dec_ref(v_f_547_);
v___x_550_ = lean_box(0);
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
lean_ctor_set(v___x_551_, 1, v___y_549_);
return v___x_551_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___lam__0(lean_object* v___x_557_, lean_object* v___y_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_559_, 0, v___x_557_);
lean_ctor_set(v___x_559_, 1, v___y_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(lean_object* v_info_562_, lean_object* v_f_563_, lean_object* v___y_564_){
_start:
{
lean_object* v___y_566_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___y_585_; lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_581_ = l_Lean_ConstantInfo_type(v_info_562_);
v___x_582_ = l_Lean_Expr_getUsedConstants(v___x_581_);
v___x_583_ = lean_unsigned_to_nat(0u);
v___x_602_ = lean_array_get_size(v___x_582_);
v___x_603_ = lean_box(0);
v___x_604_ = lean_nat_dec_lt(v___x_583_, v___x_602_);
if (v___x_604_ == 0)
{
lean_object* v___f_605_; 
lean_dec_ref(v___x_582_);
v___f_605_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0));
v___y_585_ = v___f_605_;
goto v___jp_584_;
}
else
{
size_t v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_606_ = lean_usize_of_nat(v___x_602_);
v___x_607_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1));
v___x_608_ = lean_box_usize(v___x_606_);
lean_inc_ref(v_f_563_);
v___x_609_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3___boxed), 6, 5);
lean_closure_set(v___x_609_, 0, v_f_563_);
lean_closure_set(v___x_609_, 1, v___x_582_);
lean_closure_set(v___x_609_, 2, v___x_607_);
lean_closure_set(v___x_609_, 3, v___x_608_);
lean_closure_set(v___x_609_, 4, v___x_603_);
v___y_585_ = v___x_609_;
goto v___jp_584_;
}
v___jp_565_:
{
switch(lean_ptr_tag(v_info_562_))
{
case 5:
{
lean_object* v_val_567_; lean_object* v_all_568_; lean_object* v_ctors_569_; lean_object* v___x_570_; lean_object* v_snd_571_; lean_object* v___x_572_; 
v_val_567_ = lean_ctor_get(v_info_562_, 0);
lean_inc_ref(v_val_567_);
lean_dec_ref_known(v_info_562_, 1);
v_all_568_ = lean_ctor_get(v_val_567_, 3);
lean_inc(v_all_568_);
v_ctors_569_ = lean_ctor_get(v_val_567_, 4);
lean_inc(v_ctors_569_);
lean_dec_ref(v_val_567_);
lean_inc_ref(v_f_563_);
v___x_570_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(v_f_563_, v_ctors_569_, v___y_566_);
v_snd_571_ = lean_ctor_get(v___x_570_, 1);
lean_inc(v_snd_571_);
lean_dec_ref(v___x_570_);
v___x_572_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(v_f_563_, v_all_568_, v_snd_571_);
return v___x_572_;
}
case 6:
{
lean_object* v_val_573_; lean_object* v_induct_574_; lean_object* v___x_575_; 
v_val_573_ = lean_ctor_get(v_info_562_, 0);
lean_inc_ref(v_val_573_);
lean_dec_ref_known(v_info_562_, 1);
v_induct_574_ = lean_ctor_get(v_val_573_, 1);
lean_inc(v_induct_574_);
lean_dec_ref(v_val_573_);
v___x_575_ = lean_apply_2(v_f_563_, v_induct_574_, v___y_566_);
return v___x_575_;
}
case 7:
{
lean_object* v_val_576_; lean_object* v_rules_577_; lean_object* v___x_578_; 
v_val_576_ = lean_ctor_get(v_info_562_, 0);
lean_inc_ref(v_val_576_);
lean_dec_ref_known(v_info_562_, 1);
v_rules_577_ = lean_ctor_get(v_val_576_, 6);
lean_inc(v_rules_577_);
lean_dec_ref(v_val_576_);
v___x_578_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(v_f_563_, v_rules_577_, v___y_566_);
return v___x_578_;
}
default: 
{
lean_object* v___x_579_; lean_object* v___x_580_; 
lean_dec_ref(v_f_563_);
lean_dec_ref(v_info_562_);
v___x_579_ = lean_box(0);
v___x_580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
lean_ctor_set(v___x_580_, 1, v___y_566_);
return v___x_580_;
}
}
}
v___jp_584_:
{
lean_object* v___x_586_; lean_object* v_snd_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v_snd_590_; uint8_t v___x_591_; lean_object* v___x_592_; 
v___x_586_ = lean_apply_1(v___y_585_, v___y_564_);
v_snd_587_ = lean_ctor_get(v___x_586_, 1);
lean_inc(v_snd_587_);
lean_dec_ref(v___x_586_);
v___x_588_ = l_Lean_ConstantInfo_name(v_info_562_);
lean_inc_ref(v_f_563_);
v___x_589_ = lean_apply_2(v_f_563_, v___x_588_, v_snd_587_);
v_snd_590_ = lean_ctor_get(v___x_589_, 1);
lean_inc(v_snd_590_);
lean_dec_ref(v___x_589_);
v___x_591_ = 1;
lean_inc_ref(v_info_562_);
v___x_592_ = l_Lean_ConstantInfo_value_x3f(v_info_562_, v___x_591_);
if (lean_obj_tag(v___x_592_) == 1)
{
lean_object* v_val_593_; lean_object* v___x_594_; lean_object* v___x_595_; uint8_t v___x_596_; 
v_val_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_val_593_);
lean_dec_ref_known(v___x_592_, 1);
v___x_594_ = l_Lean_Expr_getUsedConstants(v_val_593_);
v___x_595_ = lean_array_get_size(v___x_594_);
v___x_596_ = lean_nat_dec_lt(v___x_583_, v___x_595_);
if (v___x_596_ == 0)
{
lean_dec_ref(v___x_594_);
v___y_566_ = v_snd_590_;
goto v___jp_565_;
}
else
{
lean_object* v___x_597_; size_t v___x_598_; size_t v___x_599_; lean_object* v___x_600_; lean_object* v_snd_601_; 
v___x_597_ = lean_box(0);
v___x_598_ = ((size_t)0ULL);
v___x_599_ = lean_usize_of_nat(v___x_595_);
lean_inc_ref(v_f_563_);
v___x_600_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(v_f_563_, v___x_594_, v___x_598_, v___x_599_, v___x_597_, v_snd_590_);
lean_dec_ref(v___x_594_);
v_snd_601_ = lean_ctor_get(v___x_600_, 1);
lean_inc(v_snd_601_);
lean_dec_ref(v___x_600_);
v___y_566_ = v_snd_601_;
goto v___jp_565_;
}
}
else
{
lean_dec(v___x_592_);
v___y_566_ = v_snd_590_;
goto v___jp_565_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1___lam__0(lean_object* v_a_610_, lean_object* v_x_611_){
_start:
{
if (!lean_is_scalar(v_x_611_))
{
lean_object* v_val_613_; uint8_t v___x_614_; 
v_val_613_ = lean_ctor_get(v_x_611_, 0);
v___x_614_ = l_Lean_Name_lt(v_a_610_, v_val_613_);
if (v___x_614_ == 0)
{
lean_dec(v_a_610_);
return v_x_611_;
}
else
{
lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_621_; 
v_isSharedCheck_621_ = !lean_is_exclusive(v_x_611_);
if (v_isSharedCheck_621_ == 0)
{
lean_object* v_unused_622_; 
v_unused_622_ = lean_ctor_get(v_x_611_, 0);
lean_dec(v_unused_622_);
v___x_616_ = v_x_611_;
v_isShared_617_ = v_isSharedCheck_621_;
goto v_resetjp_615_;
}
else
{
lean_dec(v_x_611_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_621_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_619_; 
if (v_isShared_617_ == 0)
{
lean_ctor_set(v___x_616_, 0, v_a_610_);
v___x_619_ = v___x_616_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v_a_610_);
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
lean_object* v___x_612_; 
v___x_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_612_, 0, v_a_610_);
return v___x_612_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1(lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_x_625_){
_start:
{
if (!lean_is_scalar(v_x_625_))
{
lean_object* v_key_630_; lean_object* v_value_631_; lean_object* v_tail_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_647_; 
v_key_630_ = lean_ctor_get(v_x_625_, 0);
v_value_631_ = lean_ctor_get(v_x_625_, 1);
v_tail_632_ = lean_ctor_get(v_x_625_, 2);
v_isSharedCheck_647_ = !lean_is_exclusive(v_x_625_);
if (v_isSharedCheck_647_ == 0)
{
v___x_634_ = v_x_625_;
v_isShared_635_ = v_isSharedCheck_647_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_tail_632_);
lean_inc(v_value_631_);
lean_inc(v_key_630_);
lean_dec(v_x_625_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_647_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
uint8_t v___x_636_; 
v___x_636_ = lean_name_eq(v_key_630_, v_a_624_);
if (v___x_636_ == 0)
{
lean_object* v_tail_637_; lean_object* v___x_639_; 
v_tail_637_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1(v_a_623_, v_a_624_, v_tail_632_);
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 2, v_tail_637_);
v___x_639_ = v___x_634_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_key_630_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_value_631_);
lean_ctor_set(v_reuseFailAlloc_640_, 2, v_tail_637_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
else
{
lean_object* v___x_641_; lean_object* v___x_642_; 
lean_dec(v_key_630_);
v___x_641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_641_, 0, v_value_631_);
v___x_642_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1___lam__0(v_a_623_, v___x_641_);
if (!lean_is_scalar(v___x_642_))
{
lean_object* v_val_643_; lean_object* v___x_645_; 
v_val_643_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_val_643_);
lean_dec_ref_known(v___x_642_, 1);
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 1, v_val_643_);
lean_ctor_set(v___x_634_, 0, v_a_624_);
v___x_645_ = v___x_634_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_a_624_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v_val_643_);
lean_ctor_set(v_reuseFailAlloc_646_, 2, v_tail_632_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
else
{
lean_del_object(v___x_634_);
lean_dec(v_a_624_);
return v_tail_632_;
}
}
}
}
else
{
lean_object* v___x_626_; lean_object* v___x_627_; 
v___x_626_ = lean_box(0);
v___x_627_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1___lam__0(v_a_623_, v___x_626_);
if (!lean_is_scalar(v___x_627_))
{
lean_object* v_val_628_; lean_object* v___x_629_; 
v_val_628_ = lean_ctor_get(v___x_627_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v___x_627_, 1);
v___x_629_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_629_, 0, v_a_624_);
lean_ctor_set(v___x_629_, 1, v_val_628_);
lean_ctor_set(v___x_629_, 2, v_x_625_);
return v___x_629_;
}
else
{
lean_dec(v_a_624_);
return v_x_625_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(lean_object* v_a_648_, lean_object* v_m_649_, lean_object* v_a_650_){
_start:
{
lean_object* v___y_652_; size_t v___y_653_; lean_object* v___y_654_; lean_object* v___y_655_; lean_object* v_size_658_; lean_object* v_buckets_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_704_; 
v_size_658_ = lean_ctor_get(v_m_649_, 0);
v_buckets_659_ = lean_ctor_get(v_m_649_, 1);
v_isSharedCheck_704_ = !lean_is_exclusive(v_m_649_);
if (v_isSharedCheck_704_ == 0)
{
v___x_661_ = v_m_649_;
v_isShared_662_ = v_isSharedCheck_704_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_buckets_659_);
lean_inc(v_size_658_);
lean_dec(v_m_649_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_704_;
goto v_resetjp_660_;
}
v___jp_651_:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = lean_array_uset(v___y_654_, v___y_653_, v___y_652_);
v___x_657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_657_, 0, v___y_655_);
lean_ctor_set(v___x_657_, 1, v___x_656_);
return v___x_657_;
}
v_resetjp_660_:
{
lean_object* v___x_663_; uint64_t v___y_665_; 
v___x_663_ = lean_array_get_size(v_buckets_659_);
if (lean_obj_tag(v_a_650_) == 0)
{
uint64_t v___x_702_; 
v___x_702_ = 1723ULL;
v___y_665_ = v___x_702_;
goto v___jp_664_;
}
else
{
uint64_t v_hash_703_; 
v_hash_703_ = lean_ctor_get_uint64(v_a_650_, sizeof(void*)*2);
v___y_665_ = v_hash_703_;
goto v___jp_664_;
}
v___jp_664_:
{
uint64_t v___x_666_; uint64_t v___x_667_; uint64_t v_fold_668_; uint64_t v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; size_t v___x_672_; size_t v___x_673_; size_t v___x_674_; size_t v___x_675_; size_t v___x_676_; lean_object* v_bkt_677_; uint8_t v___x_678_; 
v___x_666_ = 32ULL;
v___x_667_ = lean_uint64_shift_right(v___y_665_, v___x_666_);
v_fold_668_ = lean_uint64_xor(v___y_665_, v___x_667_);
v___x_669_ = 16ULL;
v___x_670_ = lean_uint64_shift_right(v_fold_668_, v___x_669_);
v___x_671_ = lean_uint64_xor(v_fold_668_, v___x_670_);
v___x_672_ = lean_uint64_to_usize(v___x_671_);
v___x_673_ = lean_usize_of_nat(v___x_663_);
v___x_674_ = ((size_t)1ULL);
v___x_675_ = lean_usize_sub(v___x_673_, v___x_674_);
v___x_676_ = lean_usize_land(v___x_672_, v___x_675_);
v_bkt_677_ = lean_array_uget_borrowed(v_buckets_659_, v___x_676_);
v___x_678_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_650_, v_bkt_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v_size_x27_680_; lean_object* v___x_681_; lean_object* v_buckets_x27_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_679_ = lean_unsigned_to_nat(1u);
v_size_x27_680_ = lean_nat_add(v_size_658_, v___x_679_);
lean_dec(v_size_658_);
lean_inc(v_bkt_677_);
v___x_681_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_681_, 0, v_a_650_);
lean_ctor_set(v___x_681_, 1, v_a_648_);
lean_ctor_set(v___x_681_, 2, v_bkt_677_);
v_buckets_x27_682_ = lean_array_uset(v_buckets_659_, v___x_676_, v___x_681_);
v___x_683_ = lean_unsigned_to_nat(4u);
v___x_684_ = lean_nat_mul(v_size_x27_680_, v___x_683_);
v___x_685_ = lean_unsigned_to_nat(3u);
v___x_686_ = lean_nat_div(v___x_684_, v___x_685_);
lean_dec(v___x_684_);
v___x_687_ = lean_array_get_size(v_buckets_x27_682_);
v___x_688_ = lean_nat_dec_le(v___x_686_, v___x_687_);
lean_dec(v___x_686_);
if (v___x_688_ == 0)
{
lean_object* v_val_689_; lean_object* v___x_691_; 
v_val_689_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(v_buckets_x27_682_);
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 1, v_val_689_);
lean_ctor_set(v___x_661_, 0, v_size_x27_680_);
v___x_691_ = v___x_661_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_size_x27_680_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_val_689_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
else
{
lean_object* v___x_694_; 
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 1, v_buckets_x27_682_);
lean_ctor_set(v___x_661_, 0, v_size_x27_680_);
v___x_694_ = v___x_661_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v_size_x27_680_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v_buckets_x27_682_);
v___x_694_ = v_reuseFailAlloc_695_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
return v___x_694_;
}
}
}
else
{
lean_object* v___x_696_; lean_object* v_buckets_x27_697_; lean_object* v_bkt_x27_698_; uint8_t v___x_699_; 
lean_inc(v_bkt_677_);
lean_del_object(v___x_661_);
v___x_696_ = lean_box(0);
v_buckets_x27_697_ = lean_array_uset(v_buckets_659_, v___x_676_, v___x_696_);
lean_inc(v_a_650_);
v_bkt_x27_698_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1(v_a_648_, v_a_650_, v_bkt_677_);
v___x_699_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_650_, v_bkt_x27_698_);
lean_dec(v_a_650_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_700_ = lean_unsigned_to_nat(1u);
v___x_701_ = lean_nat_sub(v_size_658_, v___x_700_);
lean_dec(v_size_658_);
v___y_652_ = v_bkt_x27_698_;
v___y_653_ = v___x_676_;
v___y_654_ = v_buckets_x27_697_;
v___y_655_ = v___x_701_;
goto v___jp_651_;
}
else
{
v___y_652_ = v_bkt_x27_698_;
v___y_653_ = v___x_676_;
v___y_654_ = v_buckets_x27_697_;
v___y_655_ = v_size_658_;
goto v___jp_651_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(lean_object* v_a_705_, lean_object* v_constMap_706_, lean_object* v___x_707_, lean_object* v_ref_708_, lean_object* v___y_709_){
_start:
{
uint8_t v___x_710_; 
v___x_710_ = lean_name_eq(v_ref_708_, v_a_705_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; 
v___x_711_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_706_, v_ref_708_);
if (lean_obj_tag(v___x_711_) == 1)
{
lean_object* v_val_712_; 
v_val_712_ = lean_ctor_get(v___x_711_, 0);
lean_inc(v_val_712_);
lean_dec_ref_known(v___x_711_, 1);
if (lean_obj_tag(v_val_712_) == 0)
{
lean_object* v___x_713_; lean_object* v___x_714_; 
lean_dec_ref_known(v_val_712_, 1);
v___x_713_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(v_a_705_, v___y_709_, v_ref_708_);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_707_);
lean_ctor_set(v___x_714_, 1, v___x_713_);
return v___x_714_;
}
else
{
lean_object* v___x_715_; 
lean_dec(v_val_712_);
lean_dec(v_ref_708_);
lean_dec(v_a_705_);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_707_);
lean_ctor_set(v___x_715_, 1, v___y_709_);
return v___x_715_;
}
}
else
{
lean_object* v___x_716_; 
lean_dec(v___x_711_);
lean_dec(v_ref_708_);
lean_dec(v_a_705_);
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v___x_707_);
lean_ctor_set(v___x_716_, 1, v___y_709_);
return v___x_716_;
}
}
else
{
lean_object* v___x_717_; 
lean_dec(v_ref_708_);
lean_dec(v_a_705_);
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_707_);
lean_ctor_set(v___x_717_, 1, v___y_709_);
return v___x_717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed(lean_object* v_a_718_, lean_object* v_constMap_719_, lean_object* v___x_720_, lean_object* v_ref_721_, lean_object* v___y_722_){
_start:
{
lean_object* v_res_723_; 
v_res_723_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(v_a_718_, v_constMap_719_, v___x_720_, v_ref_721_, v___y_722_);
lean_dec_ref(v_constMap_719_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(lean_object* v_env_724_, lean_object* v_as_725_, size_t v_sz_726_, size_t v_i_727_, lean_object* v_b_728_, lean_object* v___y_729_){
_start:
{
lean_object* v_a_731_; lean_object* v_snd_732_; uint8_t v___x_736_; 
v___x_736_ = lean_usize_dec_lt(v_i_727_, v_sz_726_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; 
lean_dec_ref(v_env_724_);
v___x_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_737_, 0, v_b_728_);
lean_ctor_set(v___x_737_, 1, v___y_729_);
return v___x_737_;
}
else
{
lean_object* v_constMap_738_; lean_object* v___x_739_; lean_object* v_a_740_; lean_object* v___x_741_; 
v_constMap_738_ = lean_ctor_get(v_env_724_, 0);
v___x_739_ = lean_box(0);
v_a_740_ = lean_array_uget_borrowed(v_as_725_, v_i_727_);
v___x_741_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_738_, v_a_740_);
if (lean_obj_tag(v___x_741_) == 1)
{
lean_object* v_val_742_; lean_object* v___f_743_; lean_object* v___x_744_; lean_object* v_snd_745_; 
v_val_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc(v_val_742_);
lean_dec_ref_known(v___x_741_, 1);
lean_inc_ref(v_constMap_738_);
lean_inc(v_a_740_);
v___f_743_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed), 5, 3);
lean_closure_set(v___f_743_, 0, v_a_740_);
lean_closure_set(v___f_743_, 1, v_constMap_738_);
lean_closure_set(v___f_743_, 2, v___x_739_);
v___x_744_ = l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(v_val_742_, v___f_743_, v___y_729_);
v_snd_745_ = lean_ctor_get(v___x_744_, 1);
lean_inc(v_snd_745_);
lean_dec_ref(v___x_744_);
v_a_731_ = v___x_739_;
v_snd_732_ = v_snd_745_;
goto v___jp_730_;
}
else
{
lean_dec(v___x_741_);
v_a_731_ = v___x_739_;
v_snd_732_ = v___y_729_;
goto v___jp_730_;
}
}
v___jp_730_:
{
size_t v___x_733_; size_t v___x_734_; 
v___x_733_ = ((size_t)1ULL);
v___x_734_ = lean_usize_add(v_i_727_, v___x_733_);
v_i_727_ = v___x_734_;
v_b_728_ = v_a_731_;
v___y_729_ = v_snd_732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___boxed(lean_object* v_env_746_, lean_object* v_as_747_, lean_object* v_sz_748_, lean_object* v_i_749_, lean_object* v_b_750_, lean_object* v___y_751_){
_start:
{
size_t v_sz_boxed_752_; size_t v_i_boxed_753_; lean_object* v_res_754_; 
v_sz_boxed_752_ = lean_unbox_usize(v_sz_748_);
lean_dec(v_sz_748_);
v_i_boxed_753_ = lean_unbox_usize(v_i_749_);
lean_dec(v_i_749_);
v_res_754_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(v_env_746_, v_as_747_, v_sz_boxed_752_, v_i_boxed_753_, v_b_750_, v___y_751_);
lean_dec_ref(v_as_747_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(lean_object* v_x_755_, lean_object* v_x_756_){
_start:
{
if (!lean_is_scalar(v_x_756_))
{
lean_object* v_key_757_; lean_object* v_value_758_; lean_object* v_tail_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v_key_757_ = lean_ctor_get(v_x_756_, 0);
v_value_758_ = lean_ctor_get(v_x_756_, 1);
v_tail_759_ = lean_ctor_get(v_x_756_, 2);
lean_inc(v_value_758_);
lean_inc(v_key_757_);
v___x_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_760_, 0, v_key_757_);
lean_ctor_set(v___x_760_, 1, v_value_758_);
v___x_761_ = lean_array_push(v_x_755_, v___x_760_);
v_x_755_ = v___x_761_;
v_x_756_ = v_tail_759_;
goto _start;
}
else
{
return v_x_755_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4___boxed(lean_object* v_x_763_, lean_object* v_x_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(v_x_763_, v_x_764_);
lean_dec(v_x_764_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(lean_object* v_as_766_, size_t v_i_767_, size_t v_stop_768_, lean_object* v_b_769_){
_start:
{
uint8_t v___x_770_; 
v___x_770_ = lean_usize_dec_eq(v_i_767_, v_stop_768_);
if (v___x_770_ == 0)
{
lean_object* v___x_771_; lean_object* v___x_772_; size_t v___x_773_; size_t v___x_774_; 
v___x_771_ = lean_array_uget_borrowed(v_as_766_, v_i_767_);
v___x_772_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(v_b_769_, v___x_771_);
v___x_773_ = ((size_t)1ULL);
v___x_774_ = lean_usize_add(v_i_767_, v___x_773_);
v_i_767_ = v___x_774_;
v_b_769_ = v___x_772_;
goto _start;
}
else
{
return v_b_769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5___boxed(lean_object* v_as_776_, lean_object* v_i_777_, lean_object* v_stop_778_, lean_object* v_b_779_){
_start:
{
size_t v_i_boxed_780_; size_t v_stop_boxed_781_; lean_object* v_res_782_; 
v_i_boxed_780_ = lean_unbox_usize(v_i_777_);
lean_dec(v_i_777_);
v_stop_boxed_781_ = lean_unbox_usize(v_stop_778_);
lean_dec(v_stop_778_);
v_res_782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(v_as_776_, v_i_boxed_780_, v_stop_boxed_781_, v_b_779_);
lean_dec_ref(v_as_776_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(lean_object* v_as_783_, size_t v_lo_784_, size_t v_hi_785_, size_t v_i_786_, size_t v_k_787_){
_start:
{
uint8_t v___x_788_; 
v___x_788_ = lean_usize_dec_lt(v_k_787_, v_hi_785_);
if (v___x_788_ == 0)
{
uint8_t v___x_789_; 
v___x_789_ = lean_usize_dec_eq(v_lo_784_, v_hi_785_);
if (v___x_789_ == 0)
{
lean_object* v_as_790_; uint8_t v___x_791_; 
v_as_790_ = lean_array_uswap(v_as_783_, v_i_786_, v_hi_785_);
v___x_791_ = lean_usize_dec_le(v_hi_785_, v_i_786_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; size_t v___x_793_; size_t v___x_794_; 
v___x_792_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_as_790_, v_lo_784_, v_i_786_, v_lo_784_, v_lo_784_);
v___x_793_ = ((size_t)1ULL);
v___x_794_ = lean_usize_add(v_i_786_, v___x_793_);
v_as_783_ = v___x_792_;
v_lo_784_ = v___x_794_;
v_i_786_ = v___x_794_;
v_k_787_ = v___x_794_;
goto _start;
}
else
{
return v_as_790_;
}
}
else
{
return v_as_783_;
}
}
else
{
lean_object* v___y_797_; uint8_t v___x_809_; 
v___x_809_ = lean_usize_dec_eq(v_k_787_, v_lo_784_);
if (v___x_809_ == 0)
{
v___y_797_ = v_as_783_;
goto v___jp_796_;
}
else
{
size_t v___x_810_; size_t v___x_811_; size_t v___x_812_; size_t v_mid_813_; lean_object* v___y_815_; lean_object* v___y_821_; lean_object* v___x_826_; lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_810_ = lean_usize_sub(v_hi_785_, v_lo_784_);
v___x_811_ = ((size_t)1ULL);
v___x_812_ = lean_usize_shift_right(v___x_810_, v___x_811_);
v_mid_813_ = lean_usize_add(v_lo_784_, v___x_812_);
v___x_826_ = lean_array_uget_borrowed(v_as_783_, v_mid_813_);
v___x_827_ = lean_array_uget_borrowed(v_as_783_, v_lo_784_);
v___x_828_ = l_Lake_Check_usedAxioms___lam__0(v___x_826_, v___x_827_);
if (v___x_828_ == 0)
{
v___y_821_ = v_as_783_;
goto v___jp_820_;
}
else
{
lean_object* v___x_829_; 
v___x_829_ = lean_array_uswap(v_as_783_, v_lo_784_, v_mid_813_);
v___y_821_ = v___x_829_;
goto v___jp_820_;
}
v___jp_814_:
{
lean_object* v___x_816_; lean_object* v___x_817_; uint8_t v___x_818_; 
v___x_816_ = lean_array_uget_borrowed(v___y_815_, v_mid_813_);
v___x_817_ = lean_array_uget_borrowed(v___y_815_, v_hi_785_);
v___x_818_ = l_Lake_Check_usedAxioms___lam__0(v___x_816_, v___x_817_);
if (v___x_818_ == 0)
{
v___y_797_ = v___y_815_;
goto v___jp_796_;
}
else
{
lean_object* v___x_819_; 
v___x_819_ = lean_array_uswap(v___y_815_, v_mid_813_, v_hi_785_);
v___y_797_ = v___x_819_;
goto v___jp_796_;
}
}
v___jp_820_:
{
lean_object* v___x_822_; lean_object* v___x_823_; uint8_t v___x_824_; 
v___x_822_ = lean_array_uget_borrowed(v___y_821_, v_hi_785_);
v___x_823_ = lean_array_uget_borrowed(v___y_821_, v_lo_784_);
v___x_824_ = l_Lake_Check_usedAxioms___lam__0(v___x_822_, v___x_823_);
if (v___x_824_ == 0)
{
v___y_815_ = v___y_821_;
goto v___jp_814_;
}
else
{
lean_object* v___x_825_; 
v___x_825_ = lean_array_uswap(v___y_821_, v_lo_784_, v_hi_785_);
v___y_815_ = v___x_825_;
goto v___jp_814_;
}
}
}
v___jp_796_:
{
lean_object* v___x_798_; lean_object* v___x_799_; uint8_t v___x_800_; 
v___x_798_ = lean_array_uget_borrowed(v___y_797_, v_k_787_);
v___x_799_ = lean_array_uget_borrowed(v___y_797_, v_hi_785_);
v___x_800_ = l_Lake_Check_usedAxioms___lam__0(v___x_798_, v___x_799_);
if (v___x_800_ == 0)
{
size_t v___x_801_; size_t v___x_802_; 
v___x_801_ = ((size_t)1ULL);
v___x_802_ = lean_usize_add(v_k_787_, v___x_801_);
v_as_783_ = v___y_797_;
v_k_787_ = v___x_802_;
goto _start;
}
else
{
lean_object* v___x_804_; size_t v___x_805_; size_t v___x_806_; size_t v___x_807_; 
v___x_804_ = lean_array_uswap(v___y_797_, v_i_786_, v_k_787_);
v___x_805_ = ((size_t)1ULL);
v___x_806_ = lean_usize_add(v_i_786_, v___x_805_);
v___x_807_ = lean_usize_add(v_k_787_, v___x_805_);
v_as_783_ = v___x_804_;
v_i_786_ = v___x_806_;
v_k_787_ = v___x_807_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___boxed(lean_object* v_as_830_, lean_object* v_lo_831_, lean_object* v_hi_832_, lean_object* v_i_833_, lean_object* v_k_834_){
_start:
{
size_t v_lo_boxed_835_; size_t v_hi_boxed_836_; size_t v_i_boxed_837_; size_t v_k_boxed_838_; lean_object* v_res_839_; 
v_lo_boxed_835_ = lean_unbox_usize(v_lo_831_);
lean_dec(v_lo_831_);
v_hi_boxed_836_ = lean_unbox_usize(v_hi_832_);
lean_dec(v_hi_832_);
v_i_boxed_837_ = lean_unbox_usize(v_i_833_);
lean_dec(v_i_833_);
v_k_boxed_838_ = lean_unbox_usize(v_k_834_);
lean_dec(v_k_834_);
v_res_839_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_as_830_, v_lo_boxed_835_, v_hi_boxed_836_, v_i_boxed_837_, v_k_boxed_838_);
return v_res_839_;
}
}
static lean_object* _init_l_Lake_Check_usedAxioms___closed__0(void){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_840_ = lean_box(0);
v___x_841_ = lean_unsigned_to_nat(16u);
v___x_842_ = lean_mk_array(v___x_841_, v___x_840_);
return v___x_842_;
}
}
static lean_object* _init_l_Lake_Check_usedAxioms___closed__1(void){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_843_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__0, &l_Lake_Check_usedAxioms___closed__0_once, _init_l_Lake_Check_usedAxioms___closed__0);
v___x_844_ = lean_unsigned_to_nat(0u);
v___x_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_845_, 0, v___x_844_);
lean_ctor_set(v___x_845_, 1, v___x_843_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms(lean_object* v_env_847_){
_start:
{
lean_object* v_constOrder_848_; lean_object* v___x_849_; size_t v_sz_850_; size_t v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v_snd_855_; lean_object* v_size_856_; lean_object* v_buckets_857_; lean_object* v___f_858_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_878_; lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; 
v_constOrder_848_ = lean_ctor_get(v_env_847_, 1);
lean_inc_ref(v_constOrder_848_);
v___x_849_ = lean_box(0);
v_sz_850_ = lean_array_size(v_constOrder_848_);
v___x_851_ = ((size_t)0ULL);
v___x_852_ = lean_unsigned_to_nat(0u);
v___x_853_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__1, &l_Lake_Check_usedAxioms___closed__1_once, _init_l_Lake_Check_usedAxioms___closed__1);
v___x_854_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(v_env_847_, v_constOrder_848_, v_sz_850_, v___x_851_, v___x_849_, v___x_853_);
lean_dec_ref(v_constOrder_848_);
v_snd_855_ = lean_ctor_get(v___x_854_, 1);
lean_inc(v_snd_855_);
lean_dec_ref(v___x_854_);
v_size_856_ = lean_ctor_get(v_snd_855_, 0);
lean_inc(v_size_856_);
v_buckets_857_ = lean_ctor_get(v_snd_855_, 1);
lean_inc_ref(v_buckets_857_);
lean_dec(v_snd_855_);
v___f_858_ = ((lean_object*)(l_Lake_Check_usedAxioms___closed__2));
v___x_884_ = lean_mk_empty_array_with_capacity(v_size_856_);
lean_dec(v_size_856_);
v___x_885_ = lean_array_get_size(v_buckets_857_);
v___x_886_ = lean_nat_dec_lt(v___x_852_, v___x_885_);
if (v___x_886_ == 0)
{
lean_dec_ref(v_buckets_857_);
v___y_878_ = v___x_884_;
goto v___jp_877_;
}
else
{
size_t v___x_887_; lean_object* v___x_888_; 
v___x_887_ = lean_usize_of_nat(v___x_885_);
v___x_888_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(v_buckets_857_, v___x_851_, v___x_887_, v___x_884_);
lean_dec_ref(v_buckets_857_);
v___y_878_ = v___x_888_;
goto v___jp_877_;
}
v___jp_859_:
{
size_t v___x_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_864_ = lean_usize_of_nat(v___y_862_);
v___x_865_ = lean_usize_to_nat(v___x_864_);
v___x_866_ = lean_nat_dec_eq(v___x_865_, v___y_862_);
lean_dec(v___x_865_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; 
v___x_867_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_858_, v___y_862_, v___y_861_, v___y_860_, v___y_863_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_863_);
lean_dec(v___y_862_);
return v___x_867_;
}
else
{
size_t v_lo_868_; size_t v_hi_869_; lean_object* v___x_870_; 
lean_dec(v___y_862_);
v_lo_868_ = lean_usize_of_nat(v___y_860_);
lean_dec(v___y_860_);
v_hi_869_ = lean_usize_of_nat(v___y_863_);
lean_dec(v___y_863_);
v___x_870_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v___y_861_, v_lo_868_, v_hi_869_, v_lo_868_, v_lo_868_);
return v___x_870_;
}
}
v___jp_871_:
{
uint8_t v___x_876_; 
v___x_876_ = lean_nat_dec_le(v___y_875_, v___y_874_);
if (v___x_876_ == 0)
{
lean_dec(v___y_874_);
lean_inc(v___y_875_);
v___y_860_ = v___y_875_;
v___y_861_ = v___y_872_;
v___y_862_ = v___y_873_;
v___y_863_ = v___y_875_;
goto v___jp_859_;
}
else
{
v___y_860_ = v___y_875_;
v___y_861_ = v___y_872_;
v___y_862_ = v___y_873_;
v___y_863_ = v___y_874_;
goto v___jp_859_;
}
}
v___jp_877_:
{
lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_879_ = lean_array_get_size(v___y_878_);
v___x_880_ = lean_nat_dec_eq(v___x_879_, v___x_852_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; lean_object* v___x_882_; uint8_t v___x_883_; 
v___x_881_ = lean_unsigned_to_nat(1u);
v___x_882_ = lean_nat_sub(v___x_879_, v___x_881_);
v___x_883_ = lean_nat_dec_le(v___x_852_, v___x_882_);
if (v___x_883_ == 0)
{
lean_inc(v___x_882_);
v___y_872_ = v___y_878_;
v___y_873_ = v___x_879_;
v___y_874_ = v___x_882_;
v___y_875_ = v___x_882_;
goto v___jp_871_;
}
else
{
v___y_872_ = v___y_878_;
v___y_873_ = v___x_879_;
v___y_874_ = v___x_882_;
v___y_875_ = v___x_852_;
goto v___jp_871_;
}
}
else
{
return v___y_878_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0(lean_object* v_n_889_, lean_object* v_as_890_, size_t v_lo_891_, size_t v_hi_892_, size_t v_i_893_, size_t v_k_894_, lean_object* v_hli_895_, lean_object* v_hik_896_, lean_object* v_hkh_897_, lean_object* v_hhn_898_){
_start:
{
lean_object* v___x_899_; 
v___x_899_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_as_890_, v_lo_891_, v_hi_892_, v_i_893_, v_k_894_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___boxed(lean_object* v_n_900_, lean_object* v_as_901_, lean_object* v_lo_902_, lean_object* v_hi_903_, lean_object* v_i_904_, lean_object* v_k_905_, lean_object* v_hli_906_, lean_object* v_hik_907_, lean_object* v_hkh_908_, lean_object* v_hhn_909_){
_start:
{
size_t v_lo_boxed_910_; size_t v_hi_boxed_911_; size_t v_i_boxed_912_; size_t v_k_boxed_913_; lean_object* v_res_914_; 
v_lo_boxed_910_ = lean_unbox_usize(v_lo_902_);
lean_dec(v_lo_902_);
v_hi_boxed_911_ = lean_unbox_usize(v_hi_903_);
lean_dec(v_hi_903_);
v_i_boxed_912_ = lean_unbox_usize(v_i_904_);
lean_dec(v_i_904_);
v_k_boxed_913_ = lean_unbox_usize(v_k_905_);
lean_dec(v_k_905_);
v_res_914_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0(v_n_900_, v_as_901_, v_lo_boxed_910_, v_hi_boxed_911_, v_i_boxed_912_, v_k_boxed_913_, v_hli_906_, v_hik_907_, v_hkh_908_, v_hhn_909_);
lean_dec(v_n_900_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(lean_object* v_as_915_, size_t v_sz_916_, size_t v_i_917_, lean_object* v_b_918_){
_start:
{
uint8_t v___x_919_; 
v___x_919_ = lean_usize_dec_lt(v_i_917_, v_sz_916_);
if (v___x_919_ == 0)
{
return v_b_918_;
}
else
{
lean_object* v_a_920_; lean_object* v___x_921_; lean_object* v_r_922_; size_t v___x_923_; size_t v___x_924_; 
v_a_920_ = lean_array_uget_borrowed(v_as_915_, v_i_917_);
v___x_921_ = lean_box(0);
lean_inc(v_a_920_);
v_r_922_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(v_b_918_, v_a_920_, v___x_921_);
v___x_923_ = ((size_t)1ULL);
v___x_924_ = lean_usize_add(v_i_917_, v___x_923_);
v_i_917_ = v___x_924_;
v_b_918_ = v_r_922_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2___boxed(lean_object* v_as_926_, lean_object* v_sz_927_, lean_object* v_i_928_, lean_object* v_b_929_){
_start:
{
size_t v_sz_boxed_930_; size_t v_i_boxed_931_; lean_object* v_res_932_; 
v_sz_boxed_930_ = lean_unbox_usize(v_sz_927_);
lean_dec(v_sz_927_);
v_i_boxed_931_ = lean_unbox_usize(v_i_928_);
lean_dec(v_i_928_);
v_res_932_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(v_as_926_, v_sz_boxed_930_, v_i_boxed_931_, v_b_929_);
lean_dec_ref(v_as_926_);
return v_res_932_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(lean_object* v_m_933_, lean_object* v_l_934_){
_start:
{
size_t v_sz_935_; size_t v___x_936_; lean_object* v___x_937_; 
v_sz_935_ = lean_array_size(v_l_934_);
v___x_936_ = ((size_t)0ULL);
v___x_937_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(v_l_934_, v_sz_935_, v___x_936_, v_m_933_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2___boxed(lean_object* v_m_938_, lean_object* v_l_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(v_m_938_, v_l_939_);
lean_dec_ref(v_l_939_);
return v_res_940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(lean_object* v_solution_943_, lean_object* v_as_944_, size_t v_sz_945_, size_t v_i_946_, lean_object* v_b_947_){
_start:
{
uint8_t v___x_948_; 
v___x_948_ = lean_usize_dec_lt(v_i_946_, v_sz_945_);
if (v___x_948_ == 0)
{
uint8_t v_tag_949_; 
v_tag_949_ = 1;
struct lean_results_1 _res = {v_b_947_, v_tag_949_};
return _res;
}
else
{
lean_object* v_constMap_950_; lean_object* v_a_951_; lean_object* v___x_952_; 
v_constMap_950_ = lean_ctor_get(v_solution_943_, 0);
v_a_951_ = lean_array_uget_borrowed(v_as_944_, v_i_946_);
v___x_952_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_950_, v_a_951_);
if (lean_obj_tag(v___x_952_) == 1)
{
lean_object* v_val_953_; 
v_val_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_val_953_);
lean_dec_ref_known(v___x_952_, 1);
if (lean_obj_tag(v_val_953_) == 2)
{
lean_object* v_val_954_; lean_object* v_toConstantVal_955_; lean_object* v_name_956_; lean_object* v___x_957_; size_t v___x_958_; size_t v___x_959_; 
v_val_954_ = lean_ctor_get(v_val_953_, 0);
lean_inc_ref(v_val_954_);
lean_dec_ref_known(v_val_953_, 1);
v_toConstantVal_955_ = lean_ctor_get(v_val_954_, 0);
lean_inc_ref(v_toConstantVal_955_);
lean_dec_ref(v_val_954_);
v_name_956_ = lean_ctor_get(v_toConstantVal_955_, 0);
lean_inc(v_name_956_);
lean_dec_ref(v_toConstantVal_955_);
v___x_957_ = lean_array_push(v_b_947_, v_name_956_);
v___x_958_ = ((size_t)1ULL);
v___x_959_ = lean_usize_add(v_i_946_, v___x_958_);
v_i_946_ = v___x_959_;
v_b_947_ = v___x_957_;
goto _start;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; uint8_t v_tag_967_; 
lean_dec(v_val_953_);
lean_dec_ref(v_b_947_);
v___x_962_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0));
lean_inc(v_a_951_);
v___x_963_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_951_, v___x_948_);
v___x_964_ = lean_string_append(v___x_962_, v___x_963_);
lean_dec_ref(v___x_963_);
v___x_965_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_966_ = lean_string_append(v___x_964_, v___x_965_);
v_tag_967_ = 0;
struct lean_results_1 _res = {v___x_966_, v_tag_967_};
return _res;
}
}
else
{
lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; uint8_t v_tag_973_; 
lean_dec(v___x_952_);
lean_dec_ref(v_b_947_);
v___x_968_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1));
lean_inc(v_a_951_);
v___x_969_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_951_, v___x_948_);
v___x_970_ = lean_string_append(v___x_968_, v___x_969_);
lean_dec_ref(v___x_969_);
v___x_971_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_972_ = lean_string_append(v___x_970_, v___x_971_);
v_tag_973_ = 0;
struct lean_results_1 _res = {v___x_972_, v_tag_973_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___boxed(lean_object* v_solution_974_, lean_object* v_as_975_, lean_object* v_sz_976_, lean_object* v_i_977_, lean_object* v_b_978_){
_start:
{
size_t v_sz_boxed_979_; size_t v_i_boxed_980_; lean_object* v_res_981_; 
v_sz_boxed_979_ = lean_unbox_usize(v_sz_976_);
lean_dec(v_sz_976_);
v_i_boxed_980_ = lean_unbox_usize(v_i_977_);
lean_dec(v_i_977_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(v_solution_974_, v_as_975_, v_sz_boxed_979_, v_i_boxed_980_, v_b_978_);
v_res_981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_981_, 0, _res.v0);
}
lean_dec_ref(v_as_975_);
lean_dec_ref(v_solution_974_);
return v_res_981_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(lean_object* v_solution_983_, lean_object* v_as_984_, size_t v_sz_985_, size_t v_i_986_, lean_object* v_b_987_){
_start:
{
uint8_t v___x_988_; 
v___x_988_ = lean_usize_dec_lt(v_i_986_, v_sz_985_);
if (v___x_988_ == 0)
{
uint8_t v_tag_989_; 
v_tag_989_ = 1;
struct lean_results_1 _res = {v_b_987_, v_tag_989_};
return _res;
}
else
{
lean_object* v_constMap_990_; lean_object* v_a_991_; lean_object* v___x_992_; 
v_constMap_990_ = lean_ctor_get(v_solution_983_, 0);
v_a_991_ = lean_array_uget_borrowed(v_as_984_, v_i_986_);
v___x_992_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_990_, v_a_991_);
if (lean_obj_tag(v___x_992_) == 1)
{
lean_object* v_val_993_; 
v_val_993_ = lean_ctor_get(v___x_992_, 0);
lean_inc(v_val_993_);
lean_dec_ref_known(v___x_992_, 1);
if (lean_obj_tag(v_val_993_) == 1)
{
lean_object* v_val_994_; lean_object* v_toConstantVal_995_; lean_object* v_name_996_; lean_object* v___x_997_; size_t v___x_998_; size_t v___x_999_; 
v_val_994_ = lean_ctor_get(v_val_993_, 0);
lean_inc_ref(v_val_994_);
lean_dec_ref_known(v_val_993_, 1);
v_toConstantVal_995_ = lean_ctor_get(v_val_994_, 0);
lean_inc_ref(v_toConstantVal_995_);
lean_dec_ref(v_val_994_);
v_name_996_ = lean_ctor_get(v_toConstantVal_995_, 0);
lean_inc(v_name_996_);
lean_dec_ref(v_toConstantVal_995_);
v___x_997_ = lean_array_push(v_b_987_, v_name_996_);
v___x_998_ = ((size_t)1ULL);
v___x_999_ = lean_usize_add(v_i_986_, v___x_998_);
v_i_986_ = v___x_999_;
v_b_987_ = v___x_997_;
goto _start;
}
else
{
lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v_tag_1007_; 
lean_dec(v_val_993_);
lean_dec_ref(v_b_987_);
v___x_1002_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0));
lean_inc(v_a_991_);
v___x_1003_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_991_, v___x_988_);
v___x_1004_ = lean_string_append(v___x_1002_, v___x_1003_);
lean_dec_ref(v___x_1003_);
v___x_1005_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_1006_ = lean_string_append(v___x_1004_, v___x_1005_);
v_tag_1007_ = 0;
struct lean_results_1 _res = {v___x_1006_, v_tag_1007_};
return _res;
}
}
else
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; uint8_t v_tag_1013_; 
lean_dec(v___x_992_);
lean_dec_ref(v_b_987_);
v___x_1008_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1));
lean_inc(v_a_991_);
v___x_1009_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_991_, v___x_988_);
v___x_1010_ = lean_string_append(v___x_1008_, v___x_1009_);
lean_dec_ref(v___x_1009_);
v___x_1011_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_1012_ = lean_string_append(v___x_1010_, v___x_1011_);
v_tag_1013_ = 0;
struct lean_results_1 _res = {v___x_1012_, v_tag_1013_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___boxed(lean_object* v_solution_1014_, lean_object* v_as_1015_, lean_object* v_sz_1016_, lean_object* v_i_1017_, lean_object* v_b_1018_){
_start:
{
size_t v_sz_boxed_1019_; size_t v_i_boxed_1020_; lean_object* v_res_1021_; 
v_sz_boxed_1019_ = lean_unbox_usize(v_sz_1016_);
lean_dec(v_sz_1016_);
v_i_boxed_1020_ = lean_unbox_usize(v_i_1017_);
lean_dec(v_i_1017_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(v_solution_1014_, v_as_1015_, v_sz_boxed_1019_, v_i_boxed_1020_, v_b_1018_);
v_res_1021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1021_, 0, _res.v0);
}
lean_dec_ref(v_as_1015_);
lean_dec_ref(v_solution_1014_);
return v_res_1021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_checkAxioms(lean_object* v_solution_1024_, lean_object* v_theoremTargets_1025_, lean_object* v_definitionTargets_1026_, lean_object* v_legalAxioms_1027_){
_start:
{
lean_object* v_worklist_1028_; size_t v_sz_1029_; size_t v___x_1030_; lean_object* v___y_1031_; uint8_t v___y_1032_; 
v_worklist_1028_ = ((lean_object*)(l_Lake_Check_checkAxioms___closed__0));
v_sz_1029_ = lean_array_size(v_theoremTargets_1025_);
v___x_1030_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(v_solution_1024_, v_theoremTargets_1025_, v_sz_1029_, v___x_1030_, v_worklist_1028_);
v___y_1031_ = _res.v0;
v___y_1032_ = _res.v1;
}
if (v___y_1032_ == 0)
{
uint8_t v_tag_1033_; 
lean_dec_ref(v_solution_1024_);
v_tag_1033_ = 0;
struct lean_results_1 _res = {v___y_1031_, v_tag_1033_};
return _res;
}
else
{
size_t v_sz_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v_sz_1034_ = lean_array_size(v_definitionTargets_1026_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(v_solution_1024_, v_definitionTargets_1026_, v_sz_1034_, v___x_1030_, v___y_1031_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
uint8_t v_tag_1037_; 
lean_dec_ref(v_solution_1024_);
v_tag_1037_ = 0;
struct lean_results_1 _res = {v___y_1035_, v_tag_1037_};
return _res;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___y_1042_; uint8_t v___y_1043_; 
v___x_1038_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__1, &l_Lake_Check_usedAxioms___closed__1_once, _init_l_Lake_Check_usedAxioms___closed__1);
v___x_1039_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(v___x_1038_, v_legalAxioms_1027_);
v___x_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1040_, 0, v_solution_1024_);
lean_ctor_set(v___x_1040_, 1, v___x_1039_);
v___x_1041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___y_1035_);
lean_ctor_set(v___x_1041_, 1, v___x_1038_);
{
struct lean_results_1 _res = l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(v___x_1040_, v___x_1041_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
lean_dec_ref_known(v___x_1040_, 2);
if (v___y_1043_ == 0)
{
uint8_t v_tag_1044_; 
v_tag_1044_ = 0;
struct lean_results_1 _res = {v___y_1042_, v_tag_1044_};
return _res;
}
else
{
lean_object* v_fst_1045_; uint8_t v_tag_1046_; 
v_fst_1045_ = lean_ctor_get(v___y_1042_, 0);
lean_inc(v_fst_1045_);
lean_dec(v___y_1042_);
v_tag_1046_ = 1;
struct lean_results_1 _res = {v_fst_1045_, v_tag_1046_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_checkAxioms___boxed(lean_object* v_solution_1047_, lean_object* v_theoremTargets_1048_, lean_object* v_definitionTargets_1049_, lean_object* v_legalAxioms_1050_){
_start:
{
lean_object* v_res_1051_; 
{
struct lean_results_1 _res = l_Lake_Check_checkAxioms(v_solution_1047_, v_theoremTargets_1048_, v_definitionTargets_1049_, v_legalAxioms_1050_);
v_res_1051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1051_, 0, _res.v0);
}
lean_dec_ref(v_legalAxioms_1050_);
lean_dec_ref(v_definitionTargets_1049_);
lean_dec_ref(v_theoremTargets_1048_);
return v_res_1051_;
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
