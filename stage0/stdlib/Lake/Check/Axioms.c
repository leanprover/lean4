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
LEAN_EXPORT uint8_t l_Lake_Check_usedAxioms___lam__0(lean_object* v_x1_490_, lean_object* v_x2_491_){
_start:
{
lean_object* v_fst_492_; lean_object* v_fst_493_; uint8_t v___x_494_; 
v_fst_492_ = lean_ctor_get(v_x1_490_, 0);
v_fst_493_ = lean_ctor_get(v_x2_491_, 0);
v___x_494_ = l_Lean_Name_lt(v_fst_492_, v_fst_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms___lam__0___boxed(lean_object* v_x1_495_, lean_object* v_x2_496_){
_start:
{
uint8_t v_res_497_; lean_object* v_r_498_; 
v_res_497_ = l_Lake_Check_usedAxioms___lam__0(v_x1_495_, v_x2_496_);
lean_dec_ref(v_x2_496_);
lean_dec_ref(v_x1_495_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(lean_object* v_f_499_, lean_object* v_as_500_, size_t v_i_501_, size_t v_stop_502_, lean_object* v_b_503_, lean_object* v___y_504_){
_start:
{
uint8_t v___x_505_; 
v___x_505_ = lean_usize_dec_eq(v_i_501_, v_stop_502_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v_fst_508_; lean_object* v_snd_509_; size_t v___x_510_; size_t v___x_511_; 
v___x_506_ = lean_array_uget_borrowed(v_as_500_, v_i_501_);
lean_inc_ref(v_f_499_);
lean_inc(v___x_506_);
v___x_507_ = lean_apply_2(v_f_499_, v___x_506_, v___y_504_);
v_fst_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_fst_508_);
v_snd_509_ = lean_ctor_get(v___x_507_, 1);
lean_inc(v_snd_509_);
lean_dec_ref(v___x_507_);
v___x_510_ = ((size_t)1ULL);
v___x_511_ = lean_usize_add(v_i_501_, v___x_510_);
v_i_501_ = v___x_511_;
v_b_503_ = v_fst_508_;
v___y_504_ = v_snd_509_;
goto _start;
}
else
{
lean_object* v___x_513_; 
lean_dec_ref(v_f_499_);
v___x_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_513_, 0, v_b_503_);
lean_ctor_set(v___x_513_, 1, v___y_504_);
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3___boxed(lean_object* v_f_514_, lean_object* v_as_515_, lean_object* v_i_516_, lean_object* v_stop_517_, lean_object* v_b_518_, lean_object* v___y_519_){
_start:
{
size_t v_i_boxed_520_; size_t v_stop_boxed_521_; lean_object* v_res_522_; 
v_i_boxed_520_ = lean_unbox_usize(v_i_516_);
lean_dec(v_i_516_);
v_stop_boxed_521_ = lean_unbox_usize(v_stop_517_);
lean_dec(v_stop_517_);
v_res_522_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(v_f_514_, v_as_515_, v_i_boxed_520_, v_stop_boxed_521_, v_b_518_, v___y_519_);
lean_dec_ref(v_as_515_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(lean_object* v_f_523_, lean_object* v_as_524_, lean_object* v___y_525_){
_start:
{
if (!lean_is_scalar(v_as_524_))
{
lean_object* v_head_528_; lean_object* v_tail_529_; lean_object* v_ctor_530_; lean_object* v_rhs_531_; lean_object* v___x_532_; lean_object* v_snd_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v_head_528_ = lean_ctor_get(v_as_524_, 0);
lean_inc(v_head_528_);
v_tail_529_ = lean_ctor_get(v_as_524_, 1);
lean_inc(v_tail_529_);
lean_dec_ref_known(v_as_524_, 2);
v_ctor_530_ = lean_ctor_get(v_head_528_, 0);
lean_inc(v_ctor_530_);
v_rhs_531_ = lean_ctor_get(v_head_528_, 2);
lean_inc_ref(v_rhs_531_);
lean_dec(v_head_528_);
lean_inc_ref(v_f_523_);
v___x_532_ = lean_apply_2(v_f_523_, v_ctor_530_, v___y_525_);
v_snd_533_ = lean_ctor_get(v___x_532_, 1);
lean_inc(v_snd_533_);
lean_dec_ref(v___x_532_);
v___x_534_ = lean_unsigned_to_nat(0u);
v___x_535_ = l_Lean_Expr_getUsedConstants(v_rhs_531_);
v___x_536_ = lean_array_get_size(v___x_535_);
v___x_537_ = lean_nat_dec_lt(v___x_534_, v___x_536_);
if (v___x_537_ == 0)
{
lean_dec_ref(v___x_535_);
v_as_524_ = v_tail_529_;
v___y_525_ = v_snd_533_;
goto _start;
}
else
{
lean_object* v___x_539_; size_t v___x_540_; size_t v___x_541_; lean_object* v___x_542_; lean_object* v_snd_543_; 
v___x_539_ = lean_box(0);
v___x_540_ = ((size_t)0ULL);
v___x_541_ = lean_usize_of_nat(v___x_536_);
lean_inc_ref(v_f_523_);
v___x_542_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(v_f_523_, v___x_535_, v___x_540_, v___x_541_, v___x_539_, v_snd_533_);
lean_dec_ref(v___x_535_);
v_snd_543_ = lean_ctor_get(v___x_542_, 1);
lean_inc(v_snd_543_);
lean_dec_ref(v___x_542_);
v_as_524_ = v_tail_529_;
v___y_525_ = v_snd_543_;
goto _start;
}
}
else
{
lean_object* v___x_526_; lean_object* v___x_527_; 
lean_dec_ref(v_f_523_);
v___x_526_ = lean_box(0);
v___x_527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v___y_525_);
return v___x_527_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(lean_object* v_f_545_, lean_object* v_as_546_, lean_object* v___y_547_){
_start:
{
if (!lean_is_scalar(v_as_546_))
{
lean_object* v_head_550_; lean_object* v_tail_551_; lean_object* v___x_552_; lean_object* v_snd_553_; 
v_head_550_ = lean_ctor_get(v_as_546_, 0);
lean_inc(v_head_550_);
v_tail_551_ = lean_ctor_get(v_as_546_, 1);
lean_inc(v_tail_551_);
lean_dec_ref_known(v_as_546_, 2);
lean_inc_ref(v_f_545_);
v___x_552_ = lean_apply_2(v_f_545_, v_head_550_, v___y_547_);
v_snd_553_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_snd_553_);
lean_dec_ref(v___x_552_);
v_as_546_ = v_tail_551_;
v___y_547_ = v_snd_553_;
goto _start;
}
else
{
lean_object* v___x_548_; lean_object* v___x_549_; 
lean_dec_ref(v_f_545_);
v___x_548_ = lean_box(0);
v___x_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
lean_ctor_set(v___x_549_, 1, v___y_547_);
return v___x_549_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___lam__0(lean_object* v___x_555_, lean_object* v___y_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_555_);
lean_ctor_set(v___x_557_, 1, v___y_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(lean_object* v_info_560_, lean_object* v_f_561_, lean_object* v___y_562_){
_start:
{
lean_object* v___y_564_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___y_583_; lean_object* v___x_600_; lean_object* v___x_601_; uint8_t v___x_602_; 
v___x_579_ = l_Lean_ConstantInfo_type(v_info_560_);
v___x_580_ = l_Lean_Expr_getUsedConstants(v___x_579_);
v___x_581_ = lean_unsigned_to_nat(0u);
v___x_600_ = lean_array_get_size(v___x_580_);
v___x_601_ = lean_box(0);
v___x_602_ = lean_nat_dec_lt(v___x_581_, v___x_600_);
if (v___x_602_ == 0)
{
lean_object* v___f_603_; 
lean_dec_ref(v___x_580_);
v___f_603_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2___closed__0));
v___y_583_ = v___f_603_;
goto v___jp_582_;
}
else
{
size_t v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_604_ = lean_usize_of_nat(v___x_600_);
v___x_605_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__0___boxed__const__1));
v___x_606_ = lean_box_usize(v___x_604_);
lean_inc_ref(v_f_561_);
v___x_607_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3___boxed), 6, 5);
lean_closure_set(v___x_607_, 0, v_f_561_);
lean_closure_set(v___x_607_, 1, v___x_580_);
lean_closure_set(v___x_607_, 2, v___x_605_);
lean_closure_set(v___x_607_, 3, v___x_606_);
lean_closure_set(v___x_607_, 4, v___x_601_);
v___y_583_ = v___x_607_;
goto v___jp_582_;
}
v___jp_563_:
{
switch(lean_ptr_tag(v_info_560_))
{
case 5:
{
lean_object* v_val_565_; lean_object* v_all_566_; lean_object* v_ctors_567_; lean_object* v___x_568_; lean_object* v_snd_569_; lean_object* v___x_570_; 
v_val_565_ = lean_ctor_get(v_info_560_, 0);
lean_inc_ref(v_val_565_);
lean_dec_ref_known(v_info_560_, 1);
v_all_566_ = lean_ctor_get(v_val_565_, 3);
lean_inc(v_all_566_);
v_ctors_567_ = lean_ctor_get(v_val_565_, 4);
lean_inc(v_ctors_567_);
lean_dec_ref(v_val_565_);
lean_inc_ref(v_f_561_);
v___x_568_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(v_f_561_, v_ctors_567_, v___y_564_);
v_snd_569_ = lean_ctor_get(v___x_568_, 1);
lean_inc(v_snd_569_);
lean_dec_ref(v___x_568_);
v___x_570_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__4(v_f_561_, v_all_566_, v_snd_569_);
return v___x_570_;
}
case 6:
{
lean_object* v_val_571_; lean_object* v_induct_572_; lean_object* v___x_573_; 
v_val_571_ = lean_ctor_get(v_info_560_, 0);
lean_inc_ref(v_val_571_);
lean_dec_ref_known(v_info_560_, 1);
v_induct_572_ = lean_ctor_get(v_val_571_, 1);
lean_inc(v_induct_572_);
lean_dec_ref(v_val_571_);
v___x_573_ = lean_apply_2(v_f_561_, v_induct_572_, v___y_564_);
return v___x_573_;
}
case 7:
{
lean_object* v_val_574_; lean_object* v_rules_575_; lean_object* v___x_576_; 
v_val_574_ = lean_ctor_get(v_info_560_, 0);
lean_inc_ref(v_val_574_);
lean_dec_ref_known(v_info_560_, 1);
v_rules_575_ = lean_ctor_get(v_val_574_, 6);
lean_inc(v_rules_575_);
lean_dec_ref(v_val_574_);
v___x_576_ = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__5(v_f_561_, v_rules_575_, v___y_564_);
return v___x_576_;
}
default: 
{
lean_object* v___x_577_; lean_object* v___x_578_; 
lean_dec_ref(v_f_561_);
lean_dec_ref(v_info_560_);
v___x_577_ = lean_box(0);
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
lean_ctor_set(v___x_578_, 1, v___y_564_);
return v___x_578_;
}
}
}
v___jp_582_:
{
lean_object* v___x_584_; lean_object* v_snd_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v_snd_588_; uint8_t v___x_589_; lean_object* v___x_590_; 
v___x_584_ = lean_apply_1(v___y_583_, v___y_562_);
v_snd_585_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_snd_585_);
lean_dec_ref(v___x_584_);
v___x_586_ = l_Lean_ConstantInfo_name(v_info_560_);
lean_inc_ref(v_f_561_);
v___x_587_ = lean_apply_2(v_f_561_, v___x_586_, v_snd_585_);
v_snd_588_ = lean_ctor_get(v___x_587_, 1);
lean_inc(v_snd_588_);
lean_dec_ref(v___x_587_);
v___x_589_ = 1;
lean_inc_ref(v_info_560_);
v___x_590_ = l_Lean_ConstantInfo_value_x3f(v_info_560_, v___x_589_);
if (lean_obj_tag(v___x_590_) == 1)
{
lean_object* v_val_591_; lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v___x_594_; 
v_val_591_ = lean_ctor_get(v___x_590_, 0);
lean_inc(v_val_591_);
lean_dec_ref_known(v___x_590_, 1);
v___x_592_ = l_Lean_Expr_getUsedConstants(v_val_591_);
v___x_593_ = lean_array_get_size(v___x_592_);
v___x_594_ = lean_nat_dec_lt(v___x_581_, v___x_593_);
if (v___x_594_ == 0)
{
lean_dec_ref(v___x_592_);
v___y_564_ = v_snd_588_;
goto v___jp_563_;
}
else
{
lean_object* v___x_595_; size_t v___x_596_; size_t v___x_597_; lean_object* v___x_598_; lean_object* v_snd_599_; 
v___x_595_ = lean_box(0);
v___x_596_ = ((size_t)0ULL);
v___x_597_ = lean_usize_of_nat(v___x_593_);
lean_inc_ref(v_f_561_);
v___x_598_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2_spec__3(v_f_561_, v___x_592_, v___x_596_, v___x_597_, v___x_595_, v_snd_588_);
lean_dec_ref(v___x_592_);
v_snd_599_ = lean_ctor_get(v___x_598_, 1);
lean_inc(v_snd_599_);
lean_dec_ref(v___x_598_);
v___y_564_ = v_snd_599_;
goto v___jp_563_;
}
}
else
{
lean_dec(v___x_590_);
v___y_564_ = v_snd_588_;
goto v___jp_563_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1___lam__0(lean_object* v_a_608_, lean_object* v_x_609_){
_start:
{
if (!lean_is_scalar(v_x_609_))
{
lean_object* v_val_611_; uint8_t v___x_612_; 
v_val_611_ = lean_ctor_get(v_x_609_, 0);
v___x_612_ = l_Lean_Name_lt(v_a_608_, v_val_611_);
if (v___x_612_ == 0)
{
lean_dec(v_a_608_);
return v_x_609_;
}
else
{
lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_619_; 
v_isSharedCheck_619_ = !lean_is_exclusive(v_x_609_);
if (v_isSharedCheck_619_ == 0)
{
lean_object* v_unused_620_; 
v_unused_620_ = lean_ctor_get(v_x_609_, 0);
lean_dec(v_unused_620_);
v___x_614_ = v_x_609_;
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
else
{
lean_dec(v_x_609_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_619_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_617_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v_a_608_);
v___x_617_ = v___x_614_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_a_608_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
}
else
{
lean_object* v___x_610_; 
v___x_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_610_, 0, v_a_608_);
return v___x_610_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1(lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_x_623_){
_start:
{
if (!lean_is_scalar(v_x_623_))
{
lean_object* v_key_628_; lean_object* v_value_629_; lean_object* v_tail_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_645_; 
v_key_628_ = lean_ctor_get(v_x_623_, 0);
v_value_629_ = lean_ctor_get(v_x_623_, 1);
v_tail_630_ = lean_ctor_get(v_x_623_, 2);
v_isSharedCheck_645_ = !lean_is_exclusive(v_x_623_);
if (v_isSharedCheck_645_ == 0)
{
v___x_632_ = v_x_623_;
v_isShared_633_ = v_isSharedCheck_645_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_tail_630_);
lean_inc(v_value_629_);
lean_inc(v_key_628_);
lean_dec(v_x_623_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_645_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
uint8_t v___x_634_; 
v___x_634_ = lean_name_eq(v_key_628_, v_a_622_);
if (v___x_634_ == 0)
{
lean_object* v_tail_635_; lean_object* v___x_637_; 
v_tail_635_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1(v_a_621_, v_a_622_, v_tail_630_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 2, v_tail_635_);
v___x_637_ = v___x_632_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_key_628_);
lean_ctor_set(v_reuseFailAlloc_638_, 1, v_value_629_);
lean_ctor_set(v_reuseFailAlloc_638_, 2, v_tail_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
else
{
lean_object* v___x_639_; lean_object* v___x_640_; 
lean_dec(v_key_628_);
v___x_639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_639_, 0, v_value_629_);
v___x_640_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1___lam__0(v_a_621_, v___x_639_);
if (!lean_is_scalar(v___x_640_))
{
lean_object* v_val_641_; lean_object* v___x_643_; 
v_val_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_val_641_);
lean_dec_ref_known(v___x_640_, 1);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 1, v_val_641_);
lean_ctor_set(v___x_632_, 0, v_a_622_);
v___x_643_ = v___x_632_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_a_622_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v_val_641_);
lean_ctor_set(v_reuseFailAlloc_644_, 2, v_tail_630_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
return v___x_643_;
}
}
else
{
lean_del_object(v___x_632_);
lean_dec(v_a_622_);
return v_tail_630_;
}
}
}
}
else
{
lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_624_ = lean_box(0);
v___x_625_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1___lam__0(v_a_621_, v___x_624_);
if (!lean_is_scalar(v___x_625_))
{
lean_object* v_val_626_; lean_object* v___x_627_; 
v_val_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_val_626_);
lean_dec_ref_known(v___x_625_, 1);
v___x_627_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_627_, 0, v_a_622_);
lean_ctor_set(v___x_627_, 1, v_val_626_);
lean_ctor_set(v___x_627_, 2, v_x_623_);
return v___x_627_;
}
else
{
lean_dec(v_a_622_);
return v_x_623_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(lean_object* v_a_646_, lean_object* v_m_647_, lean_object* v_a_648_){
_start:
{
lean_object* v___y_650_; size_t v___y_651_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v_size_656_; lean_object* v_buckets_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_702_; 
v_size_656_ = lean_ctor_get(v_m_647_, 0);
v_buckets_657_ = lean_ctor_get(v_m_647_, 1);
v_isSharedCheck_702_ = !lean_is_exclusive(v_m_647_);
if (v_isSharedCheck_702_ == 0)
{
v___x_659_ = v_m_647_;
v_isShared_660_ = v_isSharedCheck_702_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_buckets_657_);
lean_inc(v_size_656_);
lean_dec(v_m_647_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_702_;
goto v_resetjp_658_;
}
v___jp_649_:
{
lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_654_ = lean_array_uset(v___y_652_, v___y_651_, v___y_650_);
v___x_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_655_, 0, v___y_653_);
lean_ctor_set(v___x_655_, 1, v___x_654_);
return v___x_655_;
}
v_resetjp_658_:
{
lean_object* v___x_661_; uint64_t v___y_663_; 
v___x_661_ = lean_array_get_size(v_buckets_657_);
if (lean_obj_tag(v_a_648_) == 0)
{
uint64_t v___x_700_; 
v___x_700_ = 1723ULL;
v___y_663_ = v___x_700_;
goto v___jp_662_;
}
else
{
uint64_t v_hash_701_; 
v_hash_701_ = lean_ctor_get_uint64(v_a_648_, sizeof(void*)*2);
v___y_663_ = v_hash_701_;
goto v___jp_662_;
}
v___jp_662_:
{
uint64_t v___x_664_; uint64_t v___x_665_; uint64_t v_fold_666_; uint64_t v___x_667_; uint64_t v___x_668_; uint64_t v___x_669_; size_t v___x_670_; size_t v___x_671_; size_t v___x_672_; size_t v___x_673_; size_t v___x_674_; lean_object* v_bkt_675_; uint8_t v___x_676_; 
v___x_664_ = 32ULL;
v___x_665_ = lean_uint64_shift_right(v___y_663_, v___x_664_);
v_fold_666_ = lean_uint64_xor(v___y_663_, v___x_665_);
v___x_667_ = 16ULL;
v___x_668_ = lean_uint64_shift_right(v_fold_666_, v___x_667_);
v___x_669_ = lean_uint64_xor(v_fold_666_, v___x_668_);
v___x_670_ = lean_uint64_to_usize(v___x_669_);
v___x_671_ = lean_usize_of_nat(v___x_661_);
v___x_672_ = ((size_t)1ULL);
v___x_673_ = lean_usize_sub(v___x_671_, v___x_672_);
v___x_674_ = lean_usize_land(v___x_670_, v___x_673_);
v_bkt_675_ = lean_array_uget_borrowed(v_buckets_657_, v___x_674_);
v___x_676_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_648_, v_bkt_675_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; lean_object* v_size_x27_678_; lean_object* v___x_679_; lean_object* v_buckets_x27_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_677_ = lean_unsigned_to_nat(1u);
v_size_x27_678_ = lean_nat_add(v_size_656_, v___x_677_);
lean_dec(v_size_656_);
lean_inc(v_bkt_675_);
v___x_679_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_679_, 0, v_a_648_);
lean_ctor_set(v___x_679_, 1, v_a_646_);
lean_ctor_set(v___x_679_, 2, v_bkt_675_);
v_buckets_x27_680_ = lean_array_uset(v_buckets_657_, v___x_674_, v___x_679_);
v___x_681_ = lean_unsigned_to_nat(4u);
v___x_682_ = lean_nat_mul(v_size_x27_678_, v___x_681_);
v___x_683_ = lean_unsigned_to_nat(3u);
v___x_684_ = lean_nat_div(v___x_682_, v___x_683_);
lean_dec(v___x_682_);
v___x_685_ = lean_array_get_size(v_buckets_x27_680_);
v___x_686_ = lean_nat_dec_le(v___x_684_, v___x_685_);
lean_dec(v___x_684_);
if (v___x_686_ == 0)
{
lean_object* v_val_687_; lean_object* v___x_689_; 
v_val_687_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1_spec__4___redArg(v_buckets_x27_680_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v_val_687_);
lean_ctor_set(v___x_659_, 0, v_size_x27_678_);
v___x_689_ = v___x_659_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_size_x27_678_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_val_687_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
else
{
lean_object* v___x_692_; 
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 1, v_buckets_x27_680_);
lean_ctor_set(v___x_659_, 0, v_size_x27_678_);
v___x_692_ = v___x_659_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_size_x27_678_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_buckets_x27_680_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
else
{
lean_object* v___x_694_; lean_object* v_buckets_x27_695_; lean_object* v_bkt_x27_696_; uint8_t v___x_697_; 
lean_inc(v_bkt_675_);
lean_del_object(v___x_659_);
v___x_694_ = lean_box(0);
v_buckets_x27_695_ = lean_array_uset(v_buckets_657_, v___x_674_, v___x_694_);
lean_inc(v_a_648_);
v_bkt_x27_696_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1_spec__1(v_a_646_, v_a_648_, v_bkt_675_);
v___x_697_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__0_spec__0___redArg(v_a_648_, v_bkt_x27_696_);
lean_dec(v_a_648_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = lean_unsigned_to_nat(1u);
v___x_699_ = lean_nat_sub(v_size_656_, v___x_698_);
lean_dec(v_size_656_);
v___y_650_ = v_bkt_x27_696_;
v___y_651_ = v___x_674_;
v___y_652_ = v_buckets_x27_695_;
v___y_653_ = v___x_699_;
goto v___jp_649_;
}
else
{
v___y_650_ = v_bkt_x27_696_;
v___y_651_ = v___x_674_;
v___y_652_ = v_buckets_x27_695_;
v___y_653_ = v_size_656_;
goto v___jp_649_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(lean_object* v_a_703_, lean_object* v_constMap_704_, lean_object* v___x_705_, lean_object* v_ref_706_, lean_object* v___y_707_){
_start:
{
uint8_t v___x_708_; 
v___x_708_ = lean_name_eq(v_ref_706_, v_a_703_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; 
v___x_709_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_704_, v_ref_706_);
if (lean_obj_tag(v___x_709_) == 1)
{
lean_object* v_val_710_; 
v_val_710_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_val_710_);
lean_dec_ref_known(v___x_709_, 1);
if (lean_obj_tag(v_val_710_) == 0)
{
lean_object* v___x_711_; lean_object* v___x_712_; 
lean_dec_ref_known(v_val_710_, 1);
v___x_711_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Lake_Check_usedAxioms_spec__1(v_a_703_, v___y_707_, v_ref_706_);
v___x_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_712_, 0, v___x_705_);
lean_ctor_set(v___x_712_, 1, v___x_711_);
return v___x_712_;
}
else
{
lean_object* v___x_713_; 
lean_dec(v_val_710_);
lean_dec(v_ref_706_);
lean_dec(v_a_703_);
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_705_);
lean_ctor_set(v___x_713_, 1, v___y_707_);
return v___x_713_;
}
}
else
{
lean_object* v___x_714_; 
lean_dec(v___x_709_);
lean_dec(v_ref_706_);
lean_dec(v_a_703_);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_705_);
lean_ctor_set(v___x_714_, 1, v___y_707_);
return v___x_714_;
}
}
else
{
lean_object* v___x_715_; 
lean_dec(v_ref_706_);
lean_dec(v_a_703_);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_705_);
lean_ctor_set(v___x_715_, 1, v___y_707_);
return v___x_715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed(lean_object* v_a_716_, lean_object* v_constMap_717_, lean_object* v___x_718_, lean_object* v_ref_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_res_721_; 
v_res_721_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0(v_a_716_, v_constMap_717_, v___x_718_, v_ref_719_, v___y_720_);
lean_dec_ref(v_constMap_717_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(lean_object* v_env_722_, lean_object* v_as_723_, size_t v_sz_724_, size_t v_i_725_, lean_object* v_b_726_, lean_object* v___y_727_){
_start:
{
lean_object* v_a_729_; lean_object* v_snd_730_; uint8_t v___x_734_; 
v___x_734_ = lean_usize_dec_lt(v_i_725_, v_sz_724_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; 
lean_dec_ref(v_env_722_);
v___x_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_735_, 0, v_b_726_);
lean_ctor_set(v___x_735_, 1, v___y_727_);
return v___x_735_;
}
else
{
lean_object* v_constMap_736_; lean_object* v___x_737_; lean_object* v_a_738_; lean_object* v___x_739_; 
v_constMap_736_ = lean_ctor_get(v_env_722_, 0);
v___x_737_ = lean_box(0);
v_a_738_ = lean_array_uget_borrowed(v_as_723_, v_i_725_);
v___x_739_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_736_, v_a_738_);
if (lean_obj_tag(v___x_739_) == 1)
{
lean_object* v_val_740_; lean_object* v___f_741_; lean_object* v___x_742_; lean_object* v_snd_743_; 
v_val_740_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_val_740_);
lean_dec_ref_known(v___x_739_, 1);
lean_inc_ref(v_constMap_736_);
lean_inc(v_a_738_);
v___f_741_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___lam__0___boxed), 5, 3);
lean_closure_set(v___f_741_, 0, v_a_738_);
lean_closure_set(v___f_741_, 1, v_constMap_736_);
lean_closure_set(v___f_741_, 2, v___x_737_);
v___x_742_ = l_Lake_Check_runForUsedConsts___at___00Lake_Check_usedAxioms_spec__2(v_val_740_, v___f_741_, v___y_727_);
v_snd_743_ = lean_ctor_get(v___x_742_, 1);
lean_inc(v_snd_743_);
lean_dec_ref(v___x_742_);
v_a_729_ = v___x_737_;
v_snd_730_ = v_snd_743_;
goto v___jp_728_;
}
else
{
lean_dec(v___x_739_);
v_a_729_ = v___x_737_;
v_snd_730_ = v___y_727_;
goto v___jp_728_;
}
}
v___jp_728_:
{
size_t v___x_731_; size_t v___x_732_; 
v___x_731_ = ((size_t)1ULL);
v___x_732_ = lean_usize_add(v_i_725_, v___x_731_);
v_i_725_ = v___x_732_;
v_b_726_ = v_a_729_;
v___y_727_ = v_snd_730_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3___boxed(lean_object* v_env_744_, lean_object* v_as_745_, lean_object* v_sz_746_, lean_object* v_i_747_, lean_object* v_b_748_, lean_object* v___y_749_){
_start:
{
size_t v_sz_boxed_750_; size_t v_i_boxed_751_; lean_object* v_res_752_; 
v_sz_boxed_750_ = lean_unbox_usize(v_sz_746_);
lean_dec(v_sz_746_);
v_i_boxed_751_ = lean_unbox_usize(v_i_747_);
lean_dec(v_i_747_);
v_res_752_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(v_env_744_, v_as_745_, v_sz_boxed_750_, v_i_boxed_751_, v_b_748_, v___y_749_);
lean_dec_ref(v_as_745_);
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(lean_object* v_x_753_, lean_object* v_x_754_){
_start:
{
if (!lean_is_scalar(v_x_754_))
{
lean_object* v_key_755_; lean_object* v_value_756_; lean_object* v_tail_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v_key_755_ = lean_ctor_get(v_x_754_, 0);
v_value_756_ = lean_ctor_get(v_x_754_, 1);
v_tail_757_ = lean_ctor_get(v_x_754_, 2);
lean_inc(v_value_756_);
lean_inc(v_key_755_);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v_key_755_);
lean_ctor_set(v___x_758_, 1, v_value_756_);
v___x_759_ = lean_array_push(v_x_753_, v___x_758_);
v_x_753_ = v___x_759_;
v_x_754_ = v_tail_757_;
goto _start;
}
else
{
return v_x_753_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4___boxed(lean_object* v_x_761_, lean_object* v_x_762_){
_start:
{
lean_object* v_res_763_; 
v_res_763_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(v_x_761_, v_x_762_);
lean_dec(v_x_762_);
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(lean_object* v_as_764_, size_t v_i_765_, size_t v_stop_766_, lean_object* v_b_767_){
_start:
{
uint8_t v___x_768_; 
v___x_768_ = lean_usize_dec_eq(v_i_765_, v_stop_766_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___x_770_; size_t v___x_771_; size_t v___x_772_; 
v___x_769_ = lean_array_uget_borrowed(v_as_764_, v_i_765_);
v___x_770_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lake_Check_usedAxioms_spec__4(v_b_767_, v___x_769_);
v___x_771_ = ((size_t)1ULL);
v___x_772_ = lean_usize_add(v_i_765_, v___x_771_);
v_i_765_ = v___x_772_;
v_b_767_ = v___x_770_;
goto _start;
}
else
{
return v_b_767_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5___boxed(lean_object* v_as_774_, lean_object* v_i_775_, lean_object* v_stop_776_, lean_object* v_b_777_){
_start:
{
size_t v_i_boxed_778_; size_t v_stop_boxed_779_; lean_object* v_res_780_; 
v_i_boxed_778_ = lean_unbox_usize(v_i_775_);
lean_dec(v_i_775_);
v_stop_boxed_779_ = lean_unbox_usize(v_stop_776_);
lean_dec(v_stop_776_);
v_res_780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(v_as_774_, v_i_boxed_778_, v_stop_boxed_779_, v_b_777_);
lean_dec_ref(v_as_774_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(lean_object* v_as_781_, size_t v_lo_782_, size_t v_hi_783_, size_t v_i_784_, size_t v_k_785_){
_start:
{
uint8_t v___x_786_; 
v___x_786_ = lean_usize_dec_lt(v_k_785_, v_hi_783_);
if (v___x_786_ == 0)
{
uint8_t v___x_787_; 
v___x_787_ = lean_usize_dec_eq(v_lo_782_, v_hi_783_);
if (v___x_787_ == 0)
{
lean_object* v_as_788_; uint8_t v___x_789_; 
v_as_788_ = lean_array_uswap(v_as_781_, v_i_784_, v_hi_783_);
v___x_789_ = lean_usize_dec_le(v_hi_783_, v_i_784_);
if (v___x_789_ == 0)
{
lean_object* v___x_790_; size_t v___x_791_; size_t v___x_792_; 
v___x_790_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_as_788_, v_lo_782_, v_i_784_, v_lo_782_, v_lo_782_);
v___x_791_ = ((size_t)1ULL);
v___x_792_ = lean_usize_add(v_i_784_, v___x_791_);
v_as_781_ = v___x_790_;
v_lo_782_ = v___x_792_;
v_i_784_ = v___x_792_;
v_k_785_ = v___x_792_;
goto _start;
}
else
{
return v_as_788_;
}
}
else
{
return v_as_781_;
}
}
else
{
lean_object* v___y_795_; uint8_t v___x_807_; 
v___x_807_ = lean_usize_dec_eq(v_k_785_, v_lo_782_);
if (v___x_807_ == 0)
{
v___y_795_ = v_as_781_;
goto v___jp_794_;
}
else
{
size_t v___x_808_; size_t v___x_809_; size_t v___x_810_; size_t v_mid_811_; lean_object* v___y_813_; lean_object* v___y_819_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_808_ = lean_usize_sub(v_hi_783_, v_lo_782_);
v___x_809_ = ((size_t)1ULL);
v___x_810_ = lean_usize_shift_right(v___x_808_, v___x_809_);
v_mid_811_ = lean_usize_add(v_lo_782_, v___x_810_);
v___x_824_ = lean_array_uget_borrowed(v_as_781_, v_mid_811_);
v___x_825_ = lean_array_uget_borrowed(v_as_781_, v_lo_782_);
v___x_826_ = l_Lake_Check_usedAxioms___lam__0(v___x_824_, v___x_825_);
if (v___x_826_ == 0)
{
v___y_819_ = v_as_781_;
goto v___jp_818_;
}
else
{
lean_object* v___x_827_; 
v___x_827_ = lean_array_uswap(v_as_781_, v_lo_782_, v_mid_811_);
v___y_819_ = v___x_827_;
goto v___jp_818_;
}
v___jp_812_:
{
lean_object* v___x_814_; lean_object* v___x_815_; uint8_t v___x_816_; 
v___x_814_ = lean_array_uget_borrowed(v___y_813_, v_mid_811_);
v___x_815_ = lean_array_uget_borrowed(v___y_813_, v_hi_783_);
v___x_816_ = l_Lake_Check_usedAxioms___lam__0(v___x_814_, v___x_815_);
if (v___x_816_ == 0)
{
v___y_795_ = v___y_813_;
goto v___jp_794_;
}
else
{
lean_object* v___x_817_; 
v___x_817_ = lean_array_uswap(v___y_813_, v_mid_811_, v_hi_783_);
v___y_795_ = v___x_817_;
goto v___jp_794_;
}
}
v___jp_818_:
{
lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_820_ = lean_array_uget_borrowed(v___y_819_, v_hi_783_);
v___x_821_ = lean_array_uget_borrowed(v___y_819_, v_lo_782_);
v___x_822_ = l_Lake_Check_usedAxioms___lam__0(v___x_820_, v___x_821_);
if (v___x_822_ == 0)
{
v___y_813_ = v___y_819_;
goto v___jp_812_;
}
else
{
lean_object* v___x_823_; 
v___x_823_ = lean_array_uswap(v___y_819_, v_lo_782_, v_hi_783_);
v___y_813_ = v___x_823_;
goto v___jp_812_;
}
}
}
v___jp_794_:
{
lean_object* v___x_796_; lean_object* v___x_797_; uint8_t v___x_798_; 
v___x_796_ = lean_array_uget_borrowed(v___y_795_, v_k_785_);
v___x_797_ = lean_array_uget_borrowed(v___y_795_, v_hi_783_);
v___x_798_ = l_Lake_Check_usedAxioms___lam__0(v___x_796_, v___x_797_);
if (v___x_798_ == 0)
{
size_t v___x_799_; size_t v___x_800_; 
v___x_799_ = ((size_t)1ULL);
v___x_800_ = lean_usize_add(v_k_785_, v___x_799_);
v_as_781_ = v___y_795_;
v_k_785_ = v___x_800_;
goto _start;
}
else
{
lean_object* v___x_802_; size_t v___x_803_; size_t v___x_804_; size_t v___x_805_; 
v___x_802_ = lean_array_uswap(v___y_795_, v_i_784_, v_k_785_);
v___x_803_ = ((size_t)1ULL);
v___x_804_ = lean_usize_add(v_i_784_, v___x_803_);
v___x_805_ = lean_usize_add(v_k_785_, v___x_803_);
v_as_781_ = v___x_802_;
v_i_784_ = v___x_804_;
v_k_785_ = v___x_805_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg___boxed(lean_object* v_as_828_, lean_object* v_lo_829_, lean_object* v_hi_830_, lean_object* v_i_831_, lean_object* v_k_832_){
_start:
{
size_t v_lo_boxed_833_; size_t v_hi_boxed_834_; size_t v_i_boxed_835_; size_t v_k_boxed_836_; lean_object* v_res_837_; 
v_lo_boxed_833_ = lean_unbox_usize(v_lo_829_);
lean_dec(v_lo_829_);
v_hi_boxed_834_ = lean_unbox_usize(v_hi_830_);
lean_dec(v_hi_830_);
v_i_boxed_835_ = lean_unbox_usize(v_i_831_);
lean_dec(v_i_831_);
v_k_boxed_836_ = lean_unbox_usize(v_k_832_);
lean_dec(v_k_832_);
v_res_837_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_as_828_, v_lo_boxed_833_, v_hi_boxed_834_, v_i_boxed_835_, v_k_boxed_836_);
return v_res_837_;
}
}
static lean_object* _init_l_Lake_Check_usedAxioms___closed__0(void){
_start:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_838_ = lean_box(0);
v___x_839_ = lean_unsigned_to_nat(16u);
v___x_840_ = lean_mk_array(v___x_839_, v___x_838_);
return v___x_840_;
}
}
static lean_object* _init_l_Lake_Check_usedAxioms___closed__1(void){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_841_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__0, &l_Lake_Check_usedAxioms___closed__0_once, _init_l_Lake_Check_usedAxioms___closed__0);
v___x_842_ = lean_unsigned_to_nat(0u);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
lean_ctor_set(v___x_843_, 1, v___x_841_);
return v___x_843_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_usedAxioms(lean_object* v_env_845_){
_start:
{
lean_object* v_constOrder_846_; lean_object* v___x_847_; size_t v_sz_848_; size_t v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v_snd_853_; lean_object* v_size_854_; lean_object* v_buckets_855_; lean_object* v___f_856_; lean_object* v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_870_; lean_object* v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_876_; lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v___x_884_; 
v_constOrder_846_ = lean_ctor_get(v_env_845_, 1);
lean_inc_ref(v_constOrder_846_);
v___x_847_ = lean_box(0);
v_sz_848_ = lean_array_size(v_constOrder_846_);
v___x_849_ = ((size_t)0ULL);
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__1, &l_Lake_Check_usedAxioms___closed__1_once, _init_l_Lake_Check_usedAxioms___closed__1);
v___x_852_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_usedAxioms_spec__3(v_env_845_, v_constOrder_846_, v_sz_848_, v___x_849_, v___x_847_, v___x_851_);
lean_dec_ref(v_constOrder_846_);
v_snd_853_ = lean_ctor_get(v___x_852_, 1);
lean_inc(v_snd_853_);
lean_dec_ref(v___x_852_);
v_size_854_ = lean_ctor_get(v_snd_853_, 0);
lean_inc(v_size_854_);
v_buckets_855_ = lean_ctor_get(v_snd_853_, 1);
lean_inc_ref(v_buckets_855_);
lean_dec(v_snd_853_);
v___f_856_ = ((lean_object*)(l_Lake_Check_usedAxioms___closed__2));
v___x_882_ = lean_mk_empty_array_with_capacity(v_size_854_);
lean_dec(v_size_854_);
v___x_883_ = lean_array_get_size(v_buckets_855_);
v___x_884_ = lean_nat_dec_lt(v___x_850_, v___x_883_);
if (v___x_884_ == 0)
{
lean_dec_ref(v_buckets_855_);
v___y_876_ = v___x_882_;
goto v___jp_875_;
}
else
{
size_t v___x_885_; lean_object* v___x_886_; 
v___x_885_ = lean_usize_of_nat(v___x_883_);
v___x_886_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_usedAxioms_spec__5(v_buckets_855_, v___x_849_, v___x_885_, v___x_882_);
lean_dec_ref(v_buckets_855_);
v___y_876_ = v___x_886_;
goto v___jp_875_;
}
v___jp_857_:
{
size_t v___x_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v___x_862_ = lean_usize_of_nat(v___y_860_);
v___x_863_ = lean_usize_to_nat(v___x_862_);
v___x_864_ = lean_nat_dec_eq(v___x_863_, v___y_860_);
lean_dec(v___x_863_);
if (v___x_864_ == 0)
{
lean_object* v___x_865_; 
v___x_865_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_856_, v___y_860_, v___y_859_, v___y_858_, v___y_861_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_861_);
lean_dec(v___y_860_);
return v___x_865_;
}
else
{
size_t v_lo_866_; size_t v_hi_867_; lean_object* v___x_868_; 
lean_dec(v___y_860_);
v_lo_866_ = lean_usize_of_nat(v___y_858_);
lean_dec(v___y_858_);
v_hi_867_ = lean_usize_of_nat(v___y_861_);
lean_dec(v___y_861_);
v___x_868_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v___y_859_, v_lo_866_, v_hi_867_, v_lo_866_, v_lo_866_);
return v___x_868_;
}
}
v___jp_869_:
{
uint8_t v___x_874_; 
v___x_874_ = lean_nat_dec_le(v___y_873_, v___y_872_);
if (v___x_874_ == 0)
{
lean_dec(v___y_872_);
lean_inc(v___y_873_);
v___y_858_ = v___y_873_;
v___y_859_ = v___y_870_;
v___y_860_ = v___y_871_;
v___y_861_ = v___y_873_;
goto v___jp_857_;
}
else
{
v___y_858_ = v___y_873_;
v___y_859_ = v___y_870_;
v___y_860_ = v___y_871_;
v___y_861_ = v___y_872_;
goto v___jp_857_;
}
}
v___jp_875_:
{
lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_877_ = lean_array_get_size(v___y_876_);
v___x_878_ = lean_nat_dec_eq(v___x_877_, v___x_850_);
if (v___x_878_ == 0)
{
lean_object* v___x_879_; lean_object* v___x_880_; uint8_t v___x_881_; 
v___x_879_ = lean_unsigned_to_nat(1u);
v___x_880_ = lean_nat_sub(v___x_877_, v___x_879_);
v___x_881_ = lean_nat_dec_le(v___x_850_, v___x_880_);
if (v___x_881_ == 0)
{
lean_inc(v___x_880_);
v___y_870_ = v___y_876_;
v___y_871_ = v___x_877_;
v___y_872_ = v___x_880_;
v___y_873_ = v___x_880_;
goto v___jp_869_;
}
else
{
v___y_870_ = v___y_876_;
v___y_871_ = v___x_877_;
v___y_872_ = v___x_880_;
v___y_873_ = v___x_850_;
goto v___jp_869_;
}
}
else
{
return v___y_876_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0(lean_object* v_n_887_, lean_object* v_as_888_, size_t v_lo_889_, size_t v_hi_890_, size_t v_i_891_, size_t v_k_892_, lean_object* v_hli_893_, lean_object* v_hik_894_, lean_object* v_hkh_895_, lean_object* v_hhn_896_){
_start:
{
lean_object* v___x_897_; 
v___x_897_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___redArg(v_as_888_, v_lo_889_, v_hi_890_, v_i_891_, v_k_892_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0___boxed(lean_object* v_n_898_, lean_object* v_as_899_, lean_object* v_lo_900_, lean_object* v_hi_901_, lean_object* v_i_902_, lean_object* v_k_903_, lean_object* v_hli_904_, lean_object* v_hik_905_, lean_object* v_hkh_906_, lean_object* v_hhn_907_){
_start:
{
size_t v_lo_boxed_908_; size_t v_hi_boxed_909_; size_t v_i_boxed_910_; size_t v_k_boxed_911_; lean_object* v_res_912_; 
v_lo_boxed_908_ = lean_unbox_usize(v_lo_900_);
lean_dec(v_lo_900_);
v_hi_boxed_909_ = lean_unbox_usize(v_hi_901_);
lean_dec(v_hi_901_);
v_i_boxed_910_ = lean_unbox_usize(v_i_902_);
lean_dec(v_i_902_);
v_k_boxed_911_ = lean_unbox_usize(v_k_903_);
lean_dec(v_k_903_);
v_res_912_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_Check_usedAxioms_spec__0(v_n_898_, v_as_899_, v_lo_boxed_908_, v_hi_boxed_909_, v_i_boxed_910_, v_k_boxed_911_, v_hli_904_, v_hik_905_, v_hkh_906_, v_hhn_907_);
lean_dec(v_n_898_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(lean_object* v_as_913_, size_t v_sz_914_, size_t v_i_915_, lean_object* v_b_916_){
_start:
{
uint8_t v___x_917_; 
v___x_917_ = lean_usize_dec_lt(v_i_915_, v_sz_914_);
if (v___x_917_ == 0)
{
return v_b_916_;
}
else
{
lean_object* v_a_918_; lean_object* v___x_919_; lean_object* v_r_920_; size_t v___x_921_; size_t v___x_922_; 
v_a_918_ = lean_array_uget_borrowed(v_as_913_, v_i_915_);
v___x_919_ = lean_box(0);
lean_inc(v_a_918_);
v_r_920_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_spec__1___redArg(v_b_916_, v_a_918_, v___x_919_);
v___x_921_ = ((size_t)1ULL);
v___x_922_ = lean_usize_add(v_i_915_, v___x_921_);
v_i_915_ = v___x_922_;
v_b_916_ = v_r_920_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2___boxed(lean_object* v_as_924_, lean_object* v_sz_925_, lean_object* v_i_926_, lean_object* v_b_927_){
_start:
{
size_t v_sz_boxed_928_; size_t v_i_boxed_929_; lean_object* v_res_930_; 
v_sz_boxed_928_ = lean_unbox_usize(v_sz_925_);
lean_dec(v_sz_925_);
v_i_boxed_929_ = lean_unbox_usize(v_i_926_);
lean_dec(v_i_926_);
v_res_930_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(v_as_924_, v_sz_boxed_928_, v_i_boxed_929_, v_b_927_);
lean_dec_ref(v_as_924_);
return v_res_930_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(lean_object* v_m_931_, lean_object* v_l_932_){
_start:
{
size_t v_sz_933_; size_t v___x_934_; lean_object* v___x_935_; 
v_sz_933_ = lean_array_size(v_l_932_);
v___x_934_ = ((size_t)0ULL);
v___x_935_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2_spec__2(v_l_932_, v_sz_933_, v___x_934_, v_m_931_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2___boxed(lean_object* v_m_936_, lean_object* v_l_937_){
_start:
{
lean_object* v_res_938_; 
v_res_938_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(v_m_936_, v_l_937_);
lean_dec_ref(v_l_937_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(lean_object* v_solution_941_, lean_object* v_as_942_, size_t v_sz_943_, size_t v_i_944_, lean_object* v_b_945_){
_start:
{
uint8_t v___x_946_; 
v___x_946_ = lean_usize_dec_lt(v_i_944_, v_sz_943_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; 
v___x_947_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_947_, 0, v_b_945_);
return v___x_947_;
}
else
{
lean_object* v_constMap_948_; lean_object* v_a_949_; lean_object* v___x_950_; 
v_constMap_948_ = lean_ctor_get(v_solution_941_, 0);
v_a_949_ = lean_array_uget_borrowed(v_as_942_, v_i_944_);
v___x_950_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_948_, v_a_949_);
if (lean_obj_tag(v___x_950_) == 1)
{
lean_object* v_val_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_970_; 
v_val_951_ = lean_ctor_get(v___x_950_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_950_);
if (v_isSharedCheck_970_ == 0)
{
v___x_953_ = v___x_950_;
v_isShared_954_ = v_isSharedCheck_970_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_val_951_);
lean_dec(v___x_950_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_970_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
if (lean_obj_tag(v_val_951_) == 2)
{
lean_object* v_val_955_; lean_object* v_toConstantVal_956_; lean_object* v_name_957_; lean_object* v___x_958_; size_t v___x_959_; size_t v___x_960_; 
lean_del_object(v___x_953_);
v_val_955_ = lean_ctor_get(v_val_951_, 0);
lean_inc_ref(v_val_955_);
lean_dec_ref_known(v_val_951_, 1);
v_toConstantVal_956_ = lean_ctor_get(v_val_955_, 0);
lean_inc_ref(v_toConstantVal_956_);
lean_dec_ref(v_val_955_);
v_name_957_ = lean_ctor_get(v_toConstantVal_956_, 0);
lean_inc(v_name_957_);
lean_dec_ref(v_toConstantVal_956_);
v___x_958_ = lean_array_push(v_b_945_, v_name_957_);
v___x_959_ = ((size_t)1ULL);
v___x_960_ = lean_usize_add(v_i_944_, v___x_959_);
v_i_944_ = v___x_960_;
v_b_945_ = v___x_958_;
goto _start;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_968_; 
lean_dec(v_val_951_);
lean_dec_ref(v_b_945_);
v___x_962_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__0));
lean_inc(v_a_949_);
v___x_963_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_949_, v___x_946_);
v___x_964_ = lean_string_append(v___x_962_, v___x_963_);
lean_dec_ref(v___x_963_);
v___x_965_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_966_ = lean_string_append(v___x_964_, v___x_965_);
if (v_isShared_954_ == 0)
{
lean_ctor_set_tag(v___x_953_, 0);
lean_ctor_set(v___x_953_, 0, v___x_966_);
v___x_968_ = v___x_953_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_966_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
}
else
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
lean_dec(v___x_950_);
lean_dec_ref(v_b_945_);
v___x_971_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1));
lean_inc(v_a_949_);
v___x_972_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_949_, v___x_946_);
v___x_973_ = lean_string_append(v___x_971_, v___x_972_);
lean_dec_ref(v___x_972_);
v___x_974_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_975_ = lean_string_append(v___x_973_, v___x_974_);
v___x_976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
return v___x_976_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___boxed(lean_object* v_solution_977_, lean_object* v_as_978_, lean_object* v_sz_979_, lean_object* v_i_980_, lean_object* v_b_981_){
_start:
{
size_t v_sz_boxed_982_; size_t v_i_boxed_983_; lean_object* v_res_984_; 
v_sz_boxed_982_ = lean_unbox_usize(v_sz_979_);
lean_dec(v_sz_979_);
v_i_boxed_983_ = lean_unbox_usize(v_i_980_);
lean_dec(v_i_980_);
v_res_984_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(v_solution_977_, v_as_978_, v_sz_boxed_982_, v_i_boxed_983_, v_b_981_);
lean_dec_ref(v_as_978_);
lean_dec_ref(v_solution_977_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(lean_object* v_solution_986_, lean_object* v_as_987_, size_t v_sz_988_, size_t v_i_989_, lean_object* v_b_990_){
_start:
{
uint8_t v___x_991_; 
v___x_991_ = lean_usize_dec_lt(v_i_989_, v_sz_988_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; 
v___x_992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_992_, 0, v_b_990_);
return v___x_992_;
}
else
{
lean_object* v_constMap_993_; lean_object* v_a_994_; lean_object* v___x_995_; 
v_constMap_993_ = lean_ctor_get(v_solution_986_, 0);
v_a_994_ = lean_array_uget_borrowed(v_as_987_, v_i_989_);
v___x_995_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst_spec__1___redArg(v_constMap_993_, v_a_994_);
if (lean_obj_tag(v___x_995_) == 1)
{
lean_object* v_val_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1015_; 
v_val_996_ = lean_ctor_get(v___x_995_, 0);
v_isSharedCheck_1015_ = !lean_is_exclusive(v___x_995_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_998_ = v___x_995_;
v_isShared_999_ = v_isSharedCheck_1015_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_val_996_);
lean_dec(v___x_995_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1015_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
if (lean_obj_tag(v_val_996_) == 1)
{
lean_object* v_val_1000_; lean_object* v_toConstantVal_1001_; lean_object* v_name_1002_; lean_object* v___x_1003_; size_t v___x_1004_; size_t v___x_1005_; 
lean_del_object(v___x_998_);
v_val_1000_ = lean_ctor_get(v_val_996_, 0);
lean_inc_ref(v_val_1000_);
lean_dec_ref_known(v_val_996_, 1);
v_toConstantVal_1001_ = lean_ctor_get(v_val_1000_, 0);
lean_inc_ref(v_toConstantVal_1001_);
lean_dec_ref(v_val_1000_);
v_name_1002_ = lean_ctor_get(v_toConstantVal_1001_, 0);
lean_inc(v_name_1002_);
lean_dec_ref(v_toConstantVal_1001_);
v___x_1003_ = lean_array_push(v_b_990_, v_name_1002_);
v___x_1004_ = ((size_t)1ULL);
v___x_1005_ = lean_usize_add(v_i_989_, v___x_1004_);
v_i_989_ = v___x_1005_;
v_b_990_ = v___x_1003_;
goto _start;
}
else
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1013_; 
lean_dec(v_val_996_);
lean_dec_ref(v_b_990_);
v___x_1007_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___closed__0));
lean_inc(v_a_994_);
v___x_1008_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_994_, v___x_991_);
v___x_1009_ = lean_string_append(v___x_1007_, v___x_1008_);
lean_dec_ref(v___x_1008_);
v___x_1010_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_1011_ = lean_string_append(v___x_1009_, v___x_1010_);
if (v_isShared_999_ == 0)
{
lean_ctor_set_tag(v___x_998_, 0);
lean_ctor_set(v___x_998_, 0, v___x_1011_);
v___x_1013_ = v___x_998_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
}
}
}
else
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
lean_dec(v___x_995_);
lean_dec_ref(v_b_990_);
v___x_1016_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0___closed__1));
lean_inc(v_a_994_);
v___x_1017_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_994_, v___x_991_);
v___x_1018_ = lean_string_append(v___x_1016_, v___x_1017_);
lean_dec_ref(v___x_1017_);
v___x_1019_ = ((lean_object*)(l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop_validateConst___closed__1));
v___x_1020_ = lean_string_append(v___x_1018_, v___x_1019_);
v___x_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
return v___x_1021_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1___boxed(lean_object* v_solution_1022_, lean_object* v_as_1023_, lean_object* v_sz_1024_, lean_object* v_i_1025_, lean_object* v_b_1026_){
_start:
{
size_t v_sz_boxed_1027_; size_t v_i_boxed_1028_; lean_object* v_res_1029_; 
v_sz_boxed_1027_ = lean_unbox_usize(v_sz_1024_);
lean_dec(v_sz_1024_);
v_i_boxed_1028_ = lean_unbox_usize(v_i_1025_);
lean_dec(v_i_1025_);
v_res_1029_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(v_solution_1022_, v_as_1023_, v_sz_boxed_1027_, v_i_boxed_1028_, v_b_1026_);
lean_dec_ref(v_as_1023_);
lean_dec_ref(v_solution_1022_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_checkAxioms(lean_object* v_solution_1032_, lean_object* v_theoremTargets_1033_, lean_object* v_definitionTargets_1034_, lean_object* v_legalAxioms_1035_){
_start:
{
lean_object* v_worklist_1036_; size_t v_sz_1037_; size_t v___x_1038_; lean_object* v___x_1039_; 
v_worklist_1036_ = ((lean_object*)(l_Lake_Check_checkAxioms___closed__0));
v_sz_1037_ = lean_array_size(v_theoremTargets_1033_);
v___x_1038_ = ((size_t)0ULL);
v___x_1039_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__0(v_solution_1032_, v_theoremTargets_1033_, v_sz_1037_, v___x_1038_, v_worklist_1036_);
if (lean_ptr_tag(v___x_1039_) == 0)
{
lean_object* v_a_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1047_; 
lean_dec_ref(v_solution_1032_);
v_a_1040_ = lean_ctor_get(v___x_1039_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v___x_1039_);
if (v_isSharedCheck_1047_ == 0)
{
v___x_1042_ = v___x_1039_;
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_a_1040_);
lean_dec(v___x_1039_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1045_; 
if (v_isShared_1043_ == 0)
{
v___x_1045_ = v___x_1042_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_a_1040_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
}
else
{
lean_object* v_a_1048_; size_t v_sz_1049_; lean_object* v___x_1050_; 
v_a_1048_ = lean_ctor_get(v___x_1039_, 0);
lean_inc(v_a_1048_);
lean_dec_ref_known(v___x_1039_, 1);
v_sz_1049_ = lean_array_size(v_definitionTargets_1034_);
v___x_1050_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_checkAxioms_spec__1(v_solution_1032_, v_definitionTargets_1034_, v_sz_1049_, v___x_1038_, v_a_1048_);
if (lean_ptr_tag(v___x_1050_) == 0)
{
lean_object* v_a_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1058_; 
lean_dec_ref(v_solution_1032_);
v_a_1051_ = lean_ctor_get(v___x_1050_, 0);
v_isSharedCheck_1058_ = !lean_is_exclusive(v___x_1050_);
if (v_isSharedCheck_1058_ == 0)
{
v___x_1053_ = v___x_1050_;
v_isShared_1054_ = v_isSharedCheck_1058_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_a_1051_);
lean_dec(v___x_1050_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1058_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1056_; 
if (v_isShared_1054_ == 0)
{
v___x_1056_ = v___x_1053_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_a_1051_);
v___x_1056_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
return v___x_1056_;
}
}
}
else
{
lean_object* v_a_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v_a_1059_ = lean_ctor_get(v___x_1050_, 0);
lean_inc(v_a_1059_);
lean_dec_ref_known(v___x_1050_, 1);
v___x_1060_ = lean_obj_once(&l_Lake_Check_usedAxioms___closed__1, &l_Lake_Check_usedAxioms___closed__1_once, _init_l_Lake_Check_usedAxioms___closed__1);
v___x_1061_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_checkAxioms_spec__2(v___x_1060_, v_legalAxioms_1035_);
v___x_1062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1062_, 0, v_solution_1032_);
lean_ctor_set(v___x_1062_, 1, v___x_1061_);
v___x_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1063_, 0, v_a_1059_);
lean_ctor_set(v___x_1063_, 1, v___x_1060_);
v___x_1064_ = l___private_Lake_Check_Axioms_0__Lake_Check_Axioms_loop(v___x_1062_, v___x_1063_);
lean_dec_ref_known(v___x_1062_, 2);
if (lean_ptr_tag(v___x_1064_) == 0)
{
lean_object* v_a_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1072_; 
v_a_1065_ = lean_ctor_get(v___x_1064_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1064_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1067_ = v___x_1064_;
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_a_1065_);
lean_dec(v___x_1064_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1072_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1070_; 
if (v_isShared_1068_ == 0)
{
v___x_1070_ = v___x_1067_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_a_1065_);
v___x_1070_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
return v___x_1070_;
}
}
}
else
{
lean_object* v_a_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1081_; 
v_a_1073_ = lean_ctor_get(v___x_1064_, 0);
v_isSharedCheck_1081_ = !lean_is_exclusive(v___x_1064_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1075_ = v___x_1064_;
v_isShared_1076_ = v_isSharedCheck_1081_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_a_1073_);
lean_dec(v___x_1064_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1081_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v_fst_1077_; lean_object* v___x_1079_; 
v_fst_1077_ = lean_ctor_get(v_a_1073_, 0);
lean_inc(v_fst_1077_);
lean_dec(v_a_1073_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 0, v_fst_1077_);
v___x_1079_ = v___x_1075_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_fst_1077_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_checkAxioms___boxed(lean_object* v_solution_1082_, lean_object* v_theoremTargets_1083_, lean_object* v_definitionTargets_1084_, lean_object* v_legalAxioms_1085_){
_start:
{
lean_object* v_res_1086_; 
v_res_1086_ = l_Lake_Check_checkAxioms(v_solution_1082_, v_theoremTargets_1083_, v_definitionTargets_1084_, v_legalAxioms_1085_);
lean_dec_ref(v_legalAxioms_1085_);
lean_dec_ref(v_definitionTargets_1084_);
lean_dec_ref(v_theoremTargets_1083_);
return v_res_1086_;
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
