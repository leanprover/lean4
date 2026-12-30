// Lean compiler output
// Module: Lake.Check.Compare
// Imports: public import LeanExport.Parse import Lake.Check.Util import Init.Data.ToString.Macro import Std.Data.HashSet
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
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_Expr_getUsedConstants(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
uint8_t l_Lean_instBEqConstantInfo_beq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t l_Lean_instBEqConstantVal_beq(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getLambdaBody(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t l_Lean_instBEqDefinitionSafety_beq(uint8_t, uint8_t);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg___boxed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___closed__0 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___closed__0_value;
static const lean_ctor_object l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___boxed__const__1 = (const lean_object*)&l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts___closed__0 = (const lean_object*)&l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "Const does not match between challenge and target '"};
static const lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__0 = (const lean_object*)&l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__0_value;
static const lean_string_object l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1 = (const lean_object*)&l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1_value;
static const lean_string_object l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Const not found in solution '"};
static const lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__2 = (const lean_object*)&l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__2_value;
static const lean_string_object l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Const not found in challenge '"};
static const lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__3 = (const lean_object*)&l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Check_definitionHoleMatches(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_definitionHoleMatches___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "sorryAx"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 190, 164, 146, 38, 179, 69, 72)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Challenge definition is not sorried: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Solution constant is not a definition: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Challenge constant is not a definition: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Const not found in solution: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Const not found in challenge: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "Challenge and solution constant kind don't match: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "Challenge and solution theorem statement do not match: '"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Check_compareAt___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_compareAt___closed__0;
static lean_once_cell_t l_Lake_Check_compareAt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Check_compareAt___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lake_Check_compareAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Check_compareAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; uint8_t v___x_6_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v___x_6_ = lean_name_eq(v_key_4_, v_a_1_);
if (v___x_6_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_6_;
}
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg___boxed(lean_object* v_a_8_, lean_object* v_x_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg(v_a_8_, v_x_9_);
lean_dec(v_x_9_);
lean_dec(v_a_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(lean_object* v_m_12_, lean_object* v_a_13_){
_start:
{
lean_object* v_buckets_14_; lean_object* v___x_15_; uint64_t v___y_17_; 
v_buckets_14_ = lean_ctor_get(v_m_12_, 1);
v___x_15_ = lean_array_get_size(v_buckets_14_);
if (lean_obj_tag(v_a_13_) == 0)
{
uint64_t v___x_31_; 
v___x_31_ = 1723ULL;
v___y_17_ = v___x_31_;
goto v___jp_16_;
}
else
{
uint64_t v_hash_32_; 
v_hash_32_ = lean_ctor_get_uint64(v_a_13_, sizeof(void*)*2);
v___y_17_ = v_hash_32_;
goto v___jp_16_;
}
v___jp_16_:
{
uint64_t v___x_18_; uint64_t v___x_19_; uint64_t v_fold_20_; uint64_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; size_t v___x_24_; size_t v___x_25_; size_t v___x_26_; size_t v___x_27_; size_t v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_18_ = 32ULL;
v___x_19_ = lean_uint64_shift_right(v___y_17_, v___x_18_);
v_fold_20_ = lean_uint64_xor(v___y_17_, v___x_19_);
v___x_21_ = 16ULL;
v___x_22_ = lean_uint64_shift_right(v_fold_20_, v___x_21_);
v___x_23_ = lean_uint64_xor(v_fold_20_, v___x_22_);
v___x_24_ = lean_uint64_to_usize(v___x_23_);
v___x_25_ = lean_usize_of_nat(v___x_15_);
v___x_26_ = ((size_t)1ULL);
v___x_27_ = lean_usize_sub(v___x_25_, v___x_26_);
v___x_28_ = lean_usize_land(v___x_24_, v___x_27_);
v___x_29_ = lean_array_uget_borrowed(v_buckets_14_, v___x_28_);
v___x_30_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg(v_a_13_, v___x_29_);
return v___x_30_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg___boxed(lean_object* v_m_33_, lean_object* v_a_34_){
_start:
{
uint8_t v_res_35_; lean_object* v_r_36_; 
v_res_35_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(v_m_33_, v_a_34_);
lean_dec(v_a_34_);
lean_dec_ref(v_m_33_);
v_r_36_ = lean_box(v_res_35_);
return v_r_36_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___redArg(lean_object* v_n_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_worklist_39_; lean_object* v_checked_40_; uint8_t v___x_41_; 
v_worklist_39_ = lean_ctor_get(v_a_38_, 0);
v_checked_40_ = lean_ctor_get(v_a_38_, 1);
v___x_41_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(v_checked_40_, v_n_37_);
if (v___x_41_ == 0)
{
lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_52_; 
lean_inc_ref(v_checked_40_);
lean_inc_ref(v_worklist_39_);
v_isSharedCheck_52_ = !lean_is_exclusive(v_a_38_);
if (v_isSharedCheck_52_ == 0)
{
lean_object* v_unused_53_; lean_object* v_unused_54_; 
v_unused_53_ = lean_ctor_get(v_a_38_, 1);
lean_dec(v_unused_53_);
v_unused_54_ = lean_ctor_get(v_a_38_, 0);
lean_dec(v_unused_54_);
v___x_43_ = v_a_38_;
v_isShared_44_ = v_isSharedCheck_52_;
goto v_resetjp_42_;
}
else
{
lean_dec(v_a_38_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_52_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_48_; 
v___x_45_ = lean_box(0);
v___x_46_ = lean_array_push(v_worklist_39_, v_n_37_);
if (v_isShared_44_ == 0)
{
lean_ctor_set(v___x_43_, 0, v___x_46_);
v___x_48_ = v___x_43_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_51_; 
v_reuseFailAlloc_51_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_51_, 0, v___x_46_);
lean_ctor_set(v_reuseFailAlloc_51_, 1, v_checked_40_);
v___x_48_ = v_reuseFailAlloc_51_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
lean_object* v___x_49_; uint8_t v_tag_50_; 
v___x_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_49_, 0, v___x_45_);
lean_ctor_set(v___x_49_, 1, v___x_48_);
v_tag_50_ = 1;
struct lean_results_1 _res = {v___x_49_, v_tag_50_};
return _res;
}
}
}
else
{
lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v_tag_57_; 
lean_dec(v_n_37_);
v___x_55_ = lean_box(0);
v___x_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v_a_38_);
v_tag_57_ = 1;
struct lean_results_1 _res = {v___x_56_, v_tag_57_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___redArg___boxed(lean_object* v_n_58_, lean_object* v_a_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___redArg(v_n_58_, v_a_59_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist(lean_object* v_n_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
return l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___redArg(v_n_61_, v_a_63_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___boxed(lean_object* v_n_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist(v_n_66_, v_a_67_, v_a_68_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec_ref(v_a_67_);
return v_res_69_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0(lean_object* v_00_u03b2_70_, lean_object* v_m_71_, lean_object* v_a_72_){
_start:
{
uint8_t v___x_73_; 
v___x_73_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(v_m_71_, v_a_72_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___boxed(lean_object* v_00_u03b2_74_, lean_object* v_m_75_, lean_object* v_a_76_){
_start:
{
uint8_t v_res_77_; lean_object* v_r_78_; 
v_res_77_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0(v_00_u03b2_74_, v_m_75_, v_a_76_);
lean_dec(v_a_76_);
lean_dec_ref(v_m_75_);
v_r_78_ = lean_box(v_res_77_);
return v_r_78_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0(lean_object* v_00_u03b2_79_, lean_object* v_a_80_, lean_object* v_x_81_){
_start:
{
uint8_t v___x_82_; 
v___x_82_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg(v_a_80_, v_x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___boxed(lean_object* v_00_u03b2_83_, lean_object* v_a_84_, lean_object* v_x_85_){
_start:
{
uint8_t v_res_86_; lean_object* v_r_87_; 
v_res_86_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0(v_00_u03b2_83_, v_a_84_, v_x_85_);
lean_dec(v_x_85_);
lean_dec(v_a_84_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___lam__0(lean_object* v___x_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v___x_91_; uint8_t v_tag_92_; 
v___x_91_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_88_);
lean_ctor_set(v___x_91_, 1, v___y_90_);
v_tag_92_ = 1;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___lam__0___boxed(lean_object* v___x_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
{
struct lean_results_1 _res = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___lam__0(v___x_93_, v___y_94_, v___y_95_);
v_res_96_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_96_, 0, _res.v0);
}
lean_dec_ref(v___y_94_);
return v_res_96_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0(lean_object* v_f_97_, lean_object* v_as_98_, size_t v_i_99_, size_t v_stop_100_, lean_object* v_b_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
uint8_t v___x_104_; 
v___x_104_ = lean_usize_dec_eq(v_i_99_, v_stop_100_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_105_ = lean_array_uget_borrowed(v_as_98_, v_i_99_);
lean_inc_ref(v_f_97_);
lean_inc_ref(v___y_102_);
lean_inc(v___x_105_);
v___x_106_ = lean_apply_3(v_f_97_, v___x_105_, v___y_102_, v___y_103_);
if (lean_ptr_tag(v___x_106_) == 0)
{
lean_dec_ref(v_f_97_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_106_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_106_);
lean_dec_ref(v___x_106_);
return _res;
}
else
{
lean_object* v_a_107_; lean_object* v_fst_108_; lean_object* v_snd_109_; size_t v___x_110_; size_t v___x_111_; 
v_a_107_ = lean_ctor_get(v___x_106_, 0);
lean_inc(v_a_107_);
lean_dec_ref_known(v___x_106_, 1);
v_fst_108_ = lean_ctor_get(v_a_107_, 0);
lean_inc(v_fst_108_);
v_snd_109_ = lean_ctor_get(v_a_107_, 1);
lean_inc(v_snd_109_);
lean_dec(v_a_107_);
v___x_110_ = ((size_t)1ULL);
v___x_111_ = lean_usize_add(v_i_99_, v___x_110_);
v_i_99_ = v___x_111_;
v_b_101_ = v_fst_108_;
v___y_103_ = v_snd_109_;
goto _start;
}
}
else
{
lean_object* v___x_114_; uint8_t v_tag_115_; 
lean_dec_ref(v_f_97_);
v___x_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_114_, 0, v_b_101_);
lean_ctor_set(v___x_114_, 1, v___y_103_);
v_tag_115_ = 1;
struct lean_results_1 _res = {v___x_114_, v_tag_115_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0___boxed(lean_object* v_f_116_, lean_object* v_as_117_, lean_object* v_i_118_, lean_object* v_stop_119_, lean_object* v_b_120_, lean_object* v___y_121_, lean_object* v___y_122_){
_start:
{
size_t v_i_boxed_123_; size_t v_stop_boxed_124_; lean_object* v_res_125_; 
v_i_boxed_123_ = lean_unbox_usize(v_i_118_);
lean_dec(v_i_118_);
v_stop_boxed_124_ = lean_unbox_usize(v_stop_119_);
lean_dec(v_stop_119_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0(v_f_116_, v_as_117_, v_i_boxed_123_, v_stop_boxed_124_, v_b_120_, v___y_121_, v___y_122_);
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
lean_dec_ref(v___y_121_);
lean_dec_ref(v_as_117_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__1(lean_object* v_f_126_, lean_object* v_as_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
if (!lean_is_scalar(v_as_127_))
{
lean_object* v_head_133_; lean_object* v_tail_134_; lean_object* v___x_135_; 
v_head_133_ = lean_ctor_get(v_as_127_, 0);
lean_inc(v_head_133_);
v_tail_134_ = lean_ctor_get(v_as_127_, 1);
lean_inc(v_tail_134_);
lean_dec_ref_known(v_as_127_, 2);
lean_inc_ref(v_f_126_);
lean_inc_ref(v___y_128_);
v___x_135_ = lean_apply_3(v_f_126_, v_head_133_, v___y_128_, v___y_129_);
if (lean_ptr_tag(v___x_135_) == 0)
{
lean_dec(v_tail_134_);
lean_dec_ref(v_f_126_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_135_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_135_);
lean_dec_ref(v___x_135_);
return _res;
}
else
{
lean_object* v_a_136_; lean_object* v_snd_137_; 
v_a_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_a_136_);
lean_dec_ref_known(v___x_135_, 1);
v_snd_137_ = lean_ctor_get(v_a_136_, 1);
lean_inc(v_snd_137_);
lean_dec(v_a_136_);
v_as_127_ = v_tail_134_;
v___y_129_ = v_snd_137_;
goto _start;
}
}
else
{
lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v_tag_132_; 
lean_dec_ref(v_f_126_);
v___x_130_ = lean_box(0);
v___x_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_131_, 0, v___x_130_);
lean_ctor_set(v___x_131_, 1, v___y_129_);
v_tag_132_ = 1;
struct lean_results_1 _res = {v___x_131_, v_tag_132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__1___boxed(lean_object* v_f_140_, lean_object* v_as_141_, lean_object* v___y_142_, lean_object* v___y_143_){
_start:
{
lean_object* v_res_144_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__1(v_f_140_, v_as_141_, v___y_142_, v___y_143_);
v_res_144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_144_, 0, _res.v0);
}
lean_dec_ref(v___y_142_);
return v_res_144_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__2(lean_object* v_f_145_, lean_object* v_as_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
if (!lean_is_scalar(v_as_146_))
{
lean_object* v_head_152_; lean_object* v_tail_153_; lean_object* v_ctor_154_; lean_object* v_rhs_155_; lean_object* v___x_156_; 
v_head_152_ = lean_ctor_get(v_as_146_, 0);
lean_inc(v_head_152_);
v_tail_153_ = lean_ctor_get(v_as_146_, 1);
lean_inc(v_tail_153_);
lean_dec_ref_known(v_as_146_, 2);
v_ctor_154_ = lean_ctor_get(v_head_152_, 0);
lean_inc(v_ctor_154_);
v_rhs_155_ = lean_ctor_get(v_head_152_, 2);
lean_inc_ref(v_rhs_155_);
lean_dec(v_head_152_);
lean_inc_ref(v_f_145_);
lean_inc_ref(v___y_147_);
v___x_156_ = lean_apply_3(v_f_145_, v_ctor_154_, v___y_147_, v___y_148_);
if (lean_ptr_tag(v___x_156_) == 0)
{
lean_dec_ref(v_rhs_155_);
lean_dec(v_tail_153_);
lean_dec_ref(v_f_145_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_156_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_156_);
lean_dec_ref(v___x_156_);
return _res;
}
else
{
lean_object* v_a_157_; lean_object* v_snd_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v___x_162_; 
v_a_157_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_a_157_);
lean_dec_ref_known(v___x_156_, 1);
v_snd_158_ = lean_ctor_get(v_a_157_, 1);
lean_inc(v_snd_158_);
lean_dec(v_a_157_);
v___x_159_ = lean_unsigned_to_nat(0u);
v___x_160_ = l_Lean_Expr_getUsedConstants(v_rhs_155_);
v___x_161_ = lean_array_get_size(v___x_160_);
v___x_162_ = lean_nat_dec_lt(v___x_159_, v___x_161_);
if (v___x_162_ == 0)
{
lean_dec_ref(v___x_160_);
v_as_146_ = v_tail_153_;
v___y_148_ = v_snd_158_;
goto _start;
}
else
{
lean_object* v___x_165_; size_t v___x_166_; size_t v___x_167_; lean_object* v___y_168_; uint8_t v___y_169_; 
v___x_165_ = lean_box(0);
v___x_166_ = ((size_t)0ULL);
v___x_167_ = lean_usize_of_nat(v___x_161_);
lean_inc_ref(v_f_145_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0(v_f_145_, v___x_160_, v___x_166_, v___x_167_, v___x_165_, v___y_147_, v_snd_158_);
v___y_168_ = _res.v0;
v___y_169_ = _res.v1;
}
lean_dec_ref(v___x_160_);
if (v___y_169_ == 0)
{
lean_dec(v_tail_153_);
lean_dec_ref(v_f_145_);
struct lean_results_1 _res = {v___y_168_, v___y_169_};
return _res;
}
else
{
lean_object* v_snd_170_; 
v_snd_170_ = lean_ctor_get(v___y_168_, 1);
lean_inc(v_snd_170_);
lean_dec(v___y_168_);
v_as_146_ = v_tail_153_;
v___y_148_ = v_snd_170_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v_tag_151_; 
lean_dec_ref(v_f_145_);
v___x_149_ = lean_box(0);
v___x_150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v___y_148_);
v_tag_151_ = 1;
struct lean_results_1 _res = {v___x_150_, v_tag_151_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__2___boxed(lean_object* v_f_173_, lean_object* v_as_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
lean_object* v_res_177_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__2(v_f_173_, v_as_174_, v___y_175_, v___y_176_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec_ref(v___y_175_);
return v_res_177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0(lean_object* v_info_182_, lean_object* v_f_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___y_211_; lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v___x_233_; 
v___x_207_ = l_Lean_ConstantInfo_type(v_info_182_);
v___x_208_ = l_Lean_Expr_getUsedConstants(v___x_207_);
v___x_209_ = lean_unsigned_to_nat(0u);
v___x_231_ = lean_array_get_size(v___x_208_);
v___x_232_ = lean_box(0);
v___x_233_ = lean_nat_dec_lt(v___x_209_, v___x_231_);
if (v___x_233_ == 0)
{
lean_object* v___f_234_; 
lean_dec_ref(v___x_208_);
v___f_234_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___closed__0));
v___y_211_ = v___f_234_;
goto v___jp_210_;
}
else
{
size_t v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_235_ = lean_usize_of_nat(v___x_231_);
v___x_236_ = ((lean_object*)(l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___boxed__const__1));
v___x_237_ = lean_box_usize(v___x_235_);
lean_inc_ref(v_f_183_);
v___x_238_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0___boxed), 7, 5);
lean_closure_set(v___x_238_, 0, v_f_183_);
lean_closure_set(v___x_238_, 1, v___x_208_);
lean_closure_set(v___x_238_, 2, v___x_236_);
lean_closure_set(v___x_238_, 3, v___x_237_);
lean_closure_set(v___x_238_, 4, v___x_232_);
v___y_211_ = v___x_238_;
goto v___jp_210_;
}
v___jp_186_:
{
switch(lean_ptr_tag(v_info_182_))
{
case 5:
{
lean_object* v_val_189_; lean_object* v_all_190_; lean_object* v_ctors_191_; lean_object* v___y_192_; uint8_t v___y_193_; 
v_val_189_ = lean_ctor_get(v_info_182_, 0);
lean_inc_ref(v_val_189_);
lean_dec_ref_known(v_info_182_, 1);
v_all_190_ = lean_ctor_get(v_val_189_, 3);
lean_inc(v_all_190_);
v_ctors_191_ = lean_ctor_get(v_val_189_, 4);
lean_inc(v_ctors_191_);
lean_dec_ref(v_val_189_);
lean_inc_ref(v_f_183_);
{
struct lean_results_1 _res = l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__1(v_f_183_, v_ctors_191_, v___y_187_, v___y_188_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
if (v___y_193_ == 0)
{
lean_dec(v_all_190_);
lean_dec_ref(v_f_183_);
struct lean_results_1 _res = {v___y_192_, v___y_193_};
return _res;
}
else
{
lean_object* v_snd_194_; 
v_snd_194_ = lean_ctor_get(v___y_192_, 1);
lean_inc(v_snd_194_);
lean_dec(v___y_192_);
return l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__1(v_f_183_, v_all_190_, v___y_187_, v_snd_194_);
}
}
case 6:
{
lean_object* v_val_197_; lean_object* v_induct_198_; lean_object* v___x_199_; 
v_val_197_ = lean_ctor_get(v_info_182_, 0);
lean_inc_ref(v_val_197_);
lean_dec_ref_known(v_info_182_, 1);
v_induct_198_ = lean_ctor_get(v_val_197_, 1);
lean_inc(v_induct_198_);
lean_dec_ref(v_val_197_);
lean_inc_ref(v___y_187_);
v___x_199_ = lean_apply_3(v_f_183_, v_induct_198_, v___y_187_, v___y_188_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_199_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_199_);
lean_dec_ref(v___x_199_);
return _res;
}
case 7:
{
lean_object* v_val_200_; lean_object* v_rules_201_; 
v_val_200_ = lean_ctor_get(v_info_182_, 0);
lean_inc_ref(v_val_200_);
lean_dec_ref_known(v_info_182_, 1);
v_rules_201_ = lean_ctor_get(v_val_200_, 6);
lean_inc(v_rules_201_);
lean_dec_ref(v_val_200_);
return l_List_forM___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__2(v_f_183_, v_rules_201_, v___y_187_, v___y_188_);
}
default: 
{
lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v_tag_206_; 
lean_dec_ref(v_f_183_);
lean_dec_ref(v_info_182_);
v___x_204_ = lean_box(0);
v___x_205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v___y_188_);
v_tag_206_ = 1;
struct lean_results_1 _res = {v___x_205_, v_tag_206_};
return _res;
}
}
}
v___jp_210_:
{
lean_object* v___x_212_; 
lean_inc_ref(v___y_184_);
v___x_212_ = lean_apply_2(v___y_211_, v___y_184_, v___y_185_);
if (lean_ptr_tag(v___x_212_) == 0)
{
lean_dec_ref(v_f_183_);
lean_dec_ref(v_info_182_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_212_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_212_);
lean_dec_ref(v___x_212_);
return _res;
}
else
{
lean_object* v_a_213_; lean_object* v_snd_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v_a_213_ = lean_ctor_get(v___x_212_, 0);
lean_inc(v_a_213_);
lean_dec_ref_known(v___x_212_, 1);
v_snd_214_ = lean_ctor_get(v_a_213_, 1);
lean_inc(v_snd_214_);
lean_dec(v_a_213_);
v___x_215_ = l_Lean_ConstantInfo_name(v_info_182_);
lean_inc_ref(v_f_183_);
lean_inc_ref(v___y_184_);
v___x_216_ = lean_apply_3(v_f_183_, v___x_215_, v___y_184_, v_snd_214_);
if (lean_ptr_tag(v___x_216_) == 0)
{
lean_dec_ref(v_f_183_);
lean_dec_ref(v_info_182_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_216_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_216_);
lean_dec_ref(v___x_216_);
return _res;
}
else
{
lean_object* v_a_217_; lean_object* v_snd_218_; uint8_t v___x_219_; lean_object* v___x_220_; 
v_a_217_ = lean_ctor_get(v___x_216_, 0);
lean_inc(v_a_217_);
lean_dec_ref_known(v___x_216_, 1);
v_snd_218_ = lean_ctor_get(v_a_217_, 1);
lean_inc(v_snd_218_);
lean_dec(v_a_217_);
v___x_219_ = 1;
lean_inc_ref(v_info_182_);
v___x_220_ = l_Lean_ConstantInfo_value_x3f(v_info_182_, v___x_219_);
if (lean_obj_tag(v___x_220_) == 1)
{
lean_object* v_val_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
v_val_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_221_);
lean_dec_ref_known(v___x_220_, 1);
v___x_222_ = l_Lean_Expr_getUsedConstants(v_val_221_);
v___x_223_ = lean_array_get_size(v___x_222_);
v___x_224_ = lean_nat_dec_lt(v___x_209_, v___x_223_);
if (v___x_224_ == 0)
{
lean_dec_ref(v___x_222_);
v___y_187_ = v___y_184_;
v___y_188_ = v_snd_218_;
goto v___jp_186_;
}
else
{
lean_object* v___x_225_; size_t v___x_226_; size_t v___x_227_; lean_object* v___y_228_; uint8_t v___y_229_; 
v___x_225_ = lean_box(0);
v___x_226_ = ((size_t)0ULL);
v___x_227_ = lean_usize_of_nat(v___x_223_);
lean_inc_ref(v_f_183_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0_spec__0(v_f_183_, v___x_222_, v___x_226_, v___x_227_, v___x_225_, v___y_184_, v_snd_218_);
v___y_228_ = _res.v0;
v___y_229_ = _res.v1;
}
lean_dec_ref(v___x_222_);
if (v___y_229_ == 0)
{
lean_dec_ref(v_f_183_);
lean_dec_ref(v_info_182_);
struct lean_results_1 _res = {v___y_228_, v___y_229_};
return _res;
}
else
{
lean_object* v_snd_230_; 
v_snd_230_ = lean_ctor_get(v___y_228_, 1);
lean_inc(v_snd_230_);
lean_dec(v___y_228_);
v___y_187_ = v___y_184_;
v___y_188_ = v_snd_230_;
goto v___jp_186_;
}
}
}
else
{
lean_dec(v___x_220_);
v___y_187_ = v___y_184_;
v___y_188_ = v_snd_218_;
goto v___jp_186_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0___boxed(lean_object* v_info_239_, lean_object* v_f_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0(v_info_239_, v_f_240_, v___y_241_, v___y_242_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec_ref(v___y_241_);
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts(lean_object* v_info_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v___x_248_; 
v___x_248_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts___closed__0));
return l_Lake_Check_runForUsedConsts___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts_spec__0(v_info_245_, v___x_248_, v_a_246_, v_a_247_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts___boxed(lean_object* v_info_251_, lean_object* v_a_252_, lean_object* v_a_253_){
_start:
{
lean_object* v_res_254_; 
{
struct lean_results_1 _res = l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts(v_info_251_, v_a_252_, v_a_253_);
v_res_254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_254_, 0, _res.v0);
}
lean_dec_ref(v_a_252_);
return v_res_254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___redArg(lean_object* v_a_255_, lean_object* v_x_256_){
_start:
{
if (!lean_is_scalar(v_x_256_))
{
lean_object* v_key_258_; lean_object* v_value_259_; lean_object* v_tail_260_; uint8_t v___x_261_; 
v_key_258_ = lean_ctor_get(v_x_256_, 0);
v_value_259_ = lean_ctor_get(v_x_256_, 1);
v_tail_260_ = lean_ctor_get(v_x_256_, 2);
v___x_261_ = lean_name_eq(v_key_258_, v_a_255_);
if (v___x_261_ == 0)
{
v_x_256_ = v_tail_260_;
goto _start;
}
else
{
lean_object* v___x_263_; 
lean_inc(v_value_259_);
v___x_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_263_, 0, v_value_259_);
return v___x_263_;
}
}
else
{
lean_object* v___x_257_; 
v___x_257_ = lean_box(0);
return v___x_257_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___redArg___boxed(lean_object* v_a_264_, lean_object* v_x_265_){
_start:
{
lean_object* v_res_266_; 
v_res_266_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___redArg(v_a_264_, v_x_265_);
lean_dec(v_x_265_);
lean_dec(v_a_264_);
return v_res_266_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(lean_object* v_m_267_, lean_object* v_a_268_){
_start:
{
lean_object* v_buckets_269_; lean_object* v___x_270_; uint64_t v___y_272_; 
v_buckets_269_ = lean_ctor_get(v_m_267_, 1);
v___x_270_ = lean_array_get_size(v_buckets_269_);
if (lean_obj_tag(v_a_268_) == 0)
{
uint64_t v___x_286_; 
v___x_286_ = 1723ULL;
v___y_272_ = v___x_286_;
goto v___jp_271_;
}
else
{
uint64_t v_hash_287_; 
v_hash_287_ = lean_ctor_get_uint64(v_a_268_, sizeof(void*)*2);
v___y_272_ = v_hash_287_;
goto v___jp_271_;
}
v___jp_271_:
{
uint64_t v___x_273_; uint64_t v___x_274_; uint64_t v_fold_275_; uint64_t v___x_276_; uint64_t v___x_277_; uint64_t v___x_278_; size_t v___x_279_; size_t v___x_280_; size_t v___x_281_; size_t v___x_282_; size_t v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_273_ = 32ULL;
v___x_274_ = lean_uint64_shift_right(v___y_272_, v___x_273_);
v_fold_275_ = lean_uint64_xor(v___y_272_, v___x_274_);
v___x_276_ = 16ULL;
v___x_277_ = lean_uint64_shift_right(v_fold_275_, v___x_276_);
v___x_278_ = lean_uint64_xor(v_fold_275_, v___x_277_);
v___x_279_ = lean_uint64_to_usize(v___x_278_);
v___x_280_ = lean_usize_of_nat(v___x_270_);
v___x_281_ = ((size_t)1ULL);
v___x_282_ = lean_usize_sub(v___x_280_, v___x_281_);
v___x_283_ = lean_usize_land(v___x_279_, v___x_282_);
v___x_284_ = lean_array_uget_borrowed(v_buckets_269_, v___x_283_);
v___x_285_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___redArg(v_a_268_, v___x_284_);
return v___x_285_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg___boxed(lean_object* v_m_288_, lean_object* v_a_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_m_288_, v_a_289_);
lean_dec(v_a_289_);
lean_dec_ref(v_m_288_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_x_291_, lean_object* v_x_292_){
_start:
{
if (!lean_is_scalar(v_x_292_))
{
lean_object* v_key_293_; lean_object* v_value_294_; lean_object* v_tail_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_321_; 
v_key_293_ = lean_ctor_get(v_x_292_, 0);
v_value_294_ = lean_ctor_get(v_x_292_, 1);
v_tail_295_ = lean_ctor_get(v_x_292_, 2);
v_isSharedCheck_321_ = !lean_is_exclusive(v_x_292_);
if (v_isSharedCheck_321_ == 0)
{
v___x_297_ = v_x_292_;
v_isShared_298_ = v_isSharedCheck_321_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_tail_295_);
lean_inc(v_value_294_);
lean_inc(v_key_293_);
lean_dec(v_x_292_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_321_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; uint64_t v___y_301_; 
v___x_299_ = lean_array_get_size(v_x_291_);
if (lean_obj_tag(v_key_293_) == 0)
{
uint64_t v___x_319_; 
v___x_319_ = 1723ULL;
v___y_301_ = v___x_319_;
goto v___jp_300_;
}
else
{
uint64_t v_hash_320_; 
v_hash_320_ = lean_ctor_get_uint64(v_key_293_, sizeof(void*)*2);
v___y_301_ = v_hash_320_;
goto v___jp_300_;
}
v___jp_300_:
{
uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v_fold_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; size_t v___x_308_; size_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; lean_object* v___x_313_; lean_object* v___x_315_; 
v___x_302_ = 32ULL;
v___x_303_ = lean_uint64_shift_right(v___y_301_, v___x_302_);
v_fold_304_ = lean_uint64_xor(v___y_301_, v___x_303_);
v___x_305_ = 16ULL;
v___x_306_ = lean_uint64_shift_right(v_fold_304_, v___x_305_);
v___x_307_ = lean_uint64_xor(v_fold_304_, v___x_306_);
v___x_308_ = lean_uint64_to_usize(v___x_307_);
v___x_309_ = lean_usize_of_nat(v___x_299_);
v___x_310_ = ((size_t)1ULL);
v___x_311_ = lean_usize_sub(v___x_309_, v___x_310_);
v___x_312_ = lean_usize_land(v___x_308_, v___x_311_);
v___x_313_ = lean_array_uget_borrowed(v_x_291_, v___x_312_);
lean_inc(v___x_313_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 2, v___x_313_);
v___x_315_ = v___x_297_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v_key_293_);
lean_ctor_set(v_reuseFailAlloc_318_, 1, v_value_294_);
lean_ctor_set(v_reuseFailAlloc_318_, 2, v___x_313_);
v___x_315_ = v_reuseFailAlloc_318_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
lean_object* v___x_316_; 
v___x_316_ = lean_array_uset(v_x_291_, v___x_312_, v___x_315_);
v_x_291_ = v___x_316_;
v_x_292_ = v_tail_295_;
goto _start;
}
}
}
}
else
{
return v_x_291_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1___redArg(lean_object* v_i_322_, lean_object* v_source_323_, lean_object* v_target_324_){
_start:
{
lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_325_ = lean_array_get_size(v_source_323_);
v___x_326_ = lean_nat_dec_lt(v_i_322_, v___x_325_);
if (v___x_326_ == 0)
{
lean_dec_ref(v_source_323_);
lean_dec(v_i_322_);
return v_target_324_;
}
else
{
lean_object* v_xs_327_; lean_object* v_es_328_; lean_object* v___x_329_; lean_object* v_source_330_; lean_object* v_target_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_xs_327_ = lean_ensure_exclusive_array(v_source_323_);
v_es_328_ = lean_array_fget_borrowed(v_xs_327_, v_i_322_);
v___x_329_ = lean_box(0);
v_source_330_ = lean_array_fset_exclusive_no_dec(v_xs_327_, v_i_322_, v___x_329_);
v_target_331_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1_spec__4___redArg(v_target_324_, v_es_328_);
v___x_332_ = lean_unsigned_to_nat(1u);
v___x_333_ = lean_nat_add(v_i_322_, v___x_332_);
lean_dec(v_i_322_);
v_i_322_ = v___x_333_;
v_source_323_ = v_source_330_;
v_target_324_ = v_target_331_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0___redArg(lean_object* v_data_335_){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v_nbuckets_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_336_ = lean_array_get_size(v_data_335_);
v___x_337_ = lean_unsigned_to_nat(2u);
v_nbuckets_338_ = lean_nat_mul(v___x_336_, v___x_337_);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = lean_box(0);
v___x_341_ = lean_mk_array(v_nbuckets_338_, v___x_340_);
v___x_342_ = lean_array_propagate_mark(v_data_335_, v___x_341_);
v___x_343_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1___redArg(v___x_339_, v_data_335_, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0___redArg(lean_object* v_m_344_, lean_object* v_a_345_, lean_object* v_b_346_){
_start:
{
lean_object* v_size_347_; lean_object* v_buckets_348_; lean_object* v___x_349_; uint64_t v___y_351_; 
v_size_347_ = lean_ctor_get(v_m_344_, 0);
v_buckets_348_ = lean_ctor_get(v_m_344_, 1);
v___x_349_ = lean_array_get_size(v_buckets_348_);
if (lean_obj_tag(v_a_345_) == 0)
{
uint64_t v___x_388_; 
v___x_388_ = 1723ULL;
v___y_351_ = v___x_388_;
goto v___jp_350_;
}
else
{
uint64_t v_hash_389_; 
v_hash_389_ = lean_ctor_get_uint64(v_a_345_, sizeof(void*)*2);
v___y_351_ = v_hash_389_;
goto v___jp_350_;
}
v___jp_350_:
{
uint64_t v___x_352_; uint64_t v___x_353_; uint64_t v_fold_354_; uint64_t v___x_355_; uint64_t v___x_356_; uint64_t v___x_357_; size_t v___x_358_; size_t v___x_359_; size_t v___x_360_; size_t v___x_361_; size_t v___x_362_; lean_object* v_bkt_363_; uint8_t v___x_364_; 
v___x_352_ = 32ULL;
v___x_353_ = lean_uint64_shift_right(v___y_351_, v___x_352_);
v_fold_354_ = lean_uint64_xor(v___y_351_, v___x_353_);
v___x_355_ = 16ULL;
v___x_356_ = lean_uint64_shift_right(v_fold_354_, v___x_355_);
v___x_357_ = lean_uint64_xor(v_fold_354_, v___x_356_);
v___x_358_ = lean_uint64_to_usize(v___x_357_);
v___x_359_ = lean_usize_of_nat(v___x_349_);
v___x_360_ = ((size_t)1ULL);
v___x_361_ = lean_usize_sub(v___x_359_, v___x_360_);
v___x_362_ = lean_usize_land(v___x_358_, v___x_361_);
v_bkt_363_ = lean_array_uget_borrowed(v_buckets_348_, v___x_362_);
v___x_364_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0_spec__0___redArg(v_a_345_, v_bkt_363_);
if (v___x_364_ == 0)
{
lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_385_; 
lean_inc_ref(v_buckets_348_);
lean_inc(v_size_347_);
v_isSharedCheck_385_ = !lean_is_exclusive(v_m_344_);
if (v_isSharedCheck_385_ == 0)
{
lean_object* v_unused_386_; lean_object* v_unused_387_; 
v_unused_386_ = lean_ctor_get(v_m_344_, 1);
lean_dec(v_unused_386_);
v_unused_387_ = lean_ctor_get(v_m_344_, 0);
lean_dec(v_unused_387_);
v___x_366_ = v_m_344_;
v_isShared_367_ = v_isSharedCheck_385_;
goto v_resetjp_365_;
}
else
{
lean_dec(v_m_344_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_385_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_368_; lean_object* v_size_x27_369_; lean_object* v___x_370_; lean_object* v_buckets_x27_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; uint8_t v___x_377_; 
v___x_368_ = lean_unsigned_to_nat(1u);
v_size_x27_369_ = lean_nat_add(v_size_347_, v___x_368_);
lean_dec(v_size_347_);
lean_inc(v_bkt_363_);
v___x_370_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_370_, 0, v_a_345_);
lean_ctor_set(v___x_370_, 1, v_b_346_);
lean_ctor_set(v___x_370_, 2, v_bkt_363_);
v_buckets_x27_371_ = lean_array_uset(v_buckets_348_, v___x_362_, v___x_370_);
v___x_372_ = lean_unsigned_to_nat(4u);
v___x_373_ = lean_nat_mul(v_size_x27_369_, v___x_372_);
v___x_374_ = lean_unsigned_to_nat(3u);
v___x_375_ = lean_nat_div(v___x_373_, v___x_374_);
lean_dec(v___x_373_);
v___x_376_ = lean_array_get_size(v_buckets_x27_371_);
v___x_377_ = lean_nat_dec_le(v___x_375_, v___x_376_);
lean_dec(v___x_375_);
if (v___x_377_ == 0)
{
lean_object* v_val_378_; lean_object* v___x_380_; 
v_val_378_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0___redArg(v_buckets_x27_371_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 1, v_val_378_);
lean_ctor_set(v___x_366_, 0, v_size_x27_369_);
v___x_380_ = v___x_366_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_size_x27_369_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_val_378_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
else
{
lean_object* v___x_383_; 
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 1, v_buckets_x27_371_);
lean_ctor_set(v___x_366_, 0, v_size_x27_369_);
v___x_383_ = v___x_366_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v_size_x27_369_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_buckets_x27_371_);
v___x_383_ = v_reuseFailAlloc_384_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
return v___x_383_;
}
}
}
}
else
{
lean_dec(v_b_346_);
lean_dec(v_a_345_);
return v_m_344_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___redArg(lean_object* v_as_390_, size_t v_i_391_, size_t v_stop_392_, lean_object* v_b_393_, lean_object* v___y_394_){
_start:
{
uint8_t v___x_395_; 
v___x_395_ = lean_usize_dec_eq(v_i_391_, v_stop_392_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; lean_object* v___y_397_; uint8_t v___y_398_; 
v___x_396_ = lean_array_uget_borrowed(v_as_390_, v_i_391_);
lean_inc(v___x_396_);
{
struct lean_results_1 _res = l___private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist___redArg(v___x_396_, v___y_394_);
v___y_397_ = _res.v0;
v___y_398_ = _res.v1;
}
if (v___y_398_ == 0)
{
struct lean_results_1 _res = {v___y_397_, v___y_398_};
return _res;
}
else
{
lean_object* v_fst_399_; lean_object* v_snd_400_; size_t v___x_401_; size_t v___x_402_; 
v_fst_399_ = lean_ctor_get(v___y_397_, 0);
lean_inc(v_fst_399_);
v_snd_400_ = lean_ctor_get(v___y_397_, 1);
lean_inc(v_snd_400_);
lean_dec(v___y_397_);
v___x_401_ = ((size_t)1ULL);
v___x_402_ = lean_usize_add(v_i_391_, v___x_401_);
v_i_391_ = v___x_402_;
v_b_393_ = v_fst_399_;
v___y_394_ = v_snd_400_;
goto _start;
}
}
else
{
lean_object* v___x_405_; uint8_t v_tag_406_; 
v___x_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_405_, 0, v_b_393_);
lean_ctor_set(v___x_405_, 1, v___y_394_);
v_tag_406_ = 1;
struct lean_results_1 _res = {v___x_405_, v_tag_406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___redArg___boxed(lean_object* v_as_407_, lean_object* v_i_408_, lean_object* v_stop_409_, lean_object* v_b_410_, lean_object* v___y_411_){
_start:
{
size_t v_i_boxed_412_; size_t v_stop_boxed_413_; lean_object* v_res_414_; 
v_i_boxed_412_ = lean_unbox_usize(v_i_408_);
lean_dec(v_i_408_);
v_stop_boxed_413_ = lean_unbox_usize(v_stop_409_);
lean_dec(v_stop_409_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___redArg(v_as_407_, v_i_boxed_412_, v_stop_boxed_413_, v_b_410_, v___y_411_);
v_res_414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_414_, 0, _res.v0);
}
lean_dec_ref(v_as_407_);
return v_res_414_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop(lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_worklist_421_; lean_object* v_checked_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v_worklist_421_ = lean_ctor_get(v_a_420_, 0);
v_checked_422_ = lean_ctor_get(v_a_420_, 1);
v___x_423_ = lean_array_get_size(v_worklist_421_);
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_nat_dec_eq(v___x_423_, v___x_424_);
if (v___x_425_ == 0)
{
lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_503_; 
lean_inc_ref(v_checked_422_);
lean_inc_ref(v_worklist_421_);
v_isSharedCheck_503_ = !lean_is_exclusive(v_a_420_);
if (v_isSharedCheck_503_ == 0)
{
lean_object* v_unused_504_; lean_object* v_unused_505_; 
v_unused_504_ = lean_ctor_get(v_a_420_, 1);
lean_dec(v_unused_504_);
v_unused_505_ = lean_ctor_get(v_a_420_, 0);
lean_dec(v_unused_505_);
v___x_427_ = v_a_420_;
v_isShared_428_ = v_isSharedCheck_503_;
goto v_resetjp_426_;
}
else
{
lean_dec(v_a_420_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_503_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___y_434_; lean_object* v_worklist_435_; lean_object* v_checked_436_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_429_ = lean_box(0);
v___x_430_ = lean_unsigned_to_nat(1u);
v___x_431_ = lean_nat_sub(v___x_423_, v___x_430_);
v___x_432_ = lean_array_get(v___x_429_, v_worklist_421_, v___x_431_);
lean_dec(v___x_431_);
v___x_449_ = lean_array_pop(v_worklist_421_);
lean_inc_ref(v_checked_422_);
lean_inc_ref(v___x_449_);
v___x_450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_450_, 0, v___x_449_);
lean_ctor_set(v___x_450_, 1, v_checked_422_);
v___x_451_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(v_checked_422_, v___x_432_);
if (v___x_451_ == 0)
{
lean_object* v_challenge_452_; lean_object* v_solution_453_; lean_object* v_definitionTargets_454_; lean_object* v_theoremTargets_455_; lean_object* v_constMap_456_; lean_object* v___x_457_; 
v_challenge_452_ = lean_ctor_get(v_a_419_, 0);
v_solution_453_ = lean_ctor_get(v_a_419_, 1);
v_definitionTargets_454_ = lean_ctor_get(v_a_419_, 2);
v_theoremTargets_455_ = lean_ctor_get(v_a_419_, 3);
v_constMap_456_ = lean_ctor_get(v_challenge_452_, 0);
v___x_457_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_constMap_456_, v___x_432_);
if (lean_obj_tag(v___x_457_) == 1)
{
lean_object* v_val_458_; lean_object* v_constMap_459_; lean_object* v___x_460_; 
v_val_458_ = lean_ctor_get(v___x_457_, 0);
lean_inc(v_val_458_);
lean_dec_ref_known(v___x_457_, 1);
v_constMap_459_ = lean_ctor_get(v_solution_453_, 0);
v___x_460_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_constMap_459_, v___x_432_);
if (lean_obj_tag(v___x_460_) == 1)
{
lean_object* v_val_461_; lean_object* v___x_473_; uint8_t v___x_474_; 
v_val_461_ = lean_ctor_get(v___x_460_, 0);
lean_inc(v_val_461_);
lean_dec_ref_known(v___x_460_, 1);
v___x_473_ = l_Lean_ConstantInfo_name(v_val_461_);
v___x_474_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(v_definitionTargets_454_, v___x_473_);
if (v___x_474_ == 0)
{
uint8_t v___x_475_; 
v___x_475_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_addWorklist_spec__0___redArg(v_theoremTargets_455_, v___x_473_);
lean_dec(v___x_473_);
if (v___x_475_ == 0)
{
uint8_t v___x_476_; 
lean_dec_ref(v___x_449_);
lean_dec_ref(v_checked_422_);
v___x_476_ = l_Lean_instBEqConstantInfo_beq(v_val_458_, v_val_461_);
lean_dec(v_val_458_);
if (v___x_476_ == 0)
{
uint8_t v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; uint8_t v_tag_483_; 
lean_dec(v_val_461_);
lean_dec_ref_known(v___x_450_, 2);
lean_del_object(v___x_427_);
v___x_477_ = 1;
v___x_478_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__0));
v___x_479_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_432_, v___x_477_);
v___x_480_ = lean_string_append(v___x_478_, v___x_479_);
lean_dec_ref(v___x_479_);
v___x_481_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_482_ = lean_string_append(v___x_480_, v___x_481_);
v_tag_483_ = 0;
struct lean_results_1 _res = {v___x_482_, v_tag_483_};
return _res;
}
else
{
lean_object* v___y_484_; uint8_t v___y_485_; 
{
struct lean_results_1 _res = l___private_Lake_Check_Compare_0__Lake_Check_Compare_addRelevantConsts(v_val_461_, v_a_419_, v___x_450_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
if (v___y_485_ == 0)
{
lean_dec(v___x_432_);
lean_del_object(v___x_427_);
struct lean_results_1 _res = {v___y_484_, v___y_485_};
return _res;
}
else
{
lean_object* v_snd_486_; 
v_snd_486_ = lean_ctor_get(v___y_484_, 1);
lean_inc(v_snd_486_);
lean_dec(v___y_484_);
v___y_445_ = v_a_419_;
v___y_446_ = v_snd_486_;
goto v___jp_444_;
}
}
}
else
{
lean_dec(v_val_458_);
goto v___jp_462_;
}
}
else
{
lean_dec(v___x_473_);
lean_dec(v_val_458_);
goto v___jp_462_;
}
v___jp_462_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_463_ = l_Lean_ConstantInfo_type(v_val_461_);
lean_dec(v_val_461_);
v___x_464_ = l_Lean_Expr_getUsedConstants(v___x_463_);
v___x_465_ = lean_array_get_size(v___x_464_);
v___x_466_ = lean_nat_dec_lt(v___x_424_, v___x_465_);
if (v___x_466_ == 0)
{
lean_dec_ref(v___x_464_);
lean_dec_ref_known(v___x_450_, 2);
v___y_434_ = v_a_419_;
v_worklist_435_ = v___x_449_;
v_checked_436_ = v_checked_422_;
goto v___jp_433_;
}
else
{
lean_object* v___x_467_; size_t v___x_468_; size_t v___x_469_; lean_object* v___y_470_; uint8_t v___y_471_; 
lean_dec_ref(v___x_449_);
lean_dec_ref(v_checked_422_);
v___x_467_ = lean_box(0);
v___x_468_ = ((size_t)0ULL);
v___x_469_ = lean_usize_of_nat(v___x_465_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___redArg(v___x_464_, v___x_468_, v___x_469_, v___x_467_, v___x_450_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
lean_dec_ref(v___x_464_);
if (v___y_471_ == 0)
{
lean_dec(v___x_432_);
lean_del_object(v___x_427_);
struct lean_results_1 _res = {v___y_470_, v___y_471_};
return _res;
}
else
{
lean_object* v_snd_472_; 
v_snd_472_ = lean_ctor_get(v___y_470_, 1);
lean_inc(v_snd_472_);
lean_dec(v___y_470_);
v___y_445_ = v_a_419_;
v___y_446_ = v_snd_472_;
goto v___jp_444_;
}
}
}
}
else
{
lean_object* v___x_487_; uint8_t v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; uint8_t v_tag_493_; 
lean_dec(v___x_460_);
lean_dec(v_val_458_);
lean_dec_ref_known(v___x_450_, 2);
lean_dec_ref(v___x_449_);
lean_del_object(v___x_427_);
lean_dec_ref(v_checked_422_);
v___x_487_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__2));
v___x_488_ = 1;
v___x_489_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_432_, v___x_488_);
v___x_490_ = lean_string_append(v___x_487_, v___x_489_);
lean_dec_ref(v___x_489_);
v___x_491_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_492_ = lean_string_append(v___x_490_, v___x_491_);
v_tag_493_ = 0;
struct lean_results_1 _res = {v___x_492_, v_tag_493_};
return _res;
}
}
else
{
lean_object* v___x_494_; uint8_t v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v_tag_500_; 
lean_dec(v___x_457_);
lean_dec_ref_known(v___x_450_, 2);
lean_dec_ref(v___x_449_);
lean_del_object(v___x_427_);
lean_dec_ref(v_checked_422_);
v___x_494_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__3));
v___x_495_ = 1;
v___x_496_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_432_, v___x_495_);
v___x_497_ = lean_string_append(v___x_494_, v___x_496_);
lean_dec_ref(v___x_496_);
v___x_498_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_499_ = lean_string_append(v___x_497_, v___x_498_);
v_tag_500_ = 0;
struct lean_results_1 _res = {v___x_499_, v_tag_500_};
return _res;
}
}
else
{
lean_dec_ref(v___x_449_);
lean_dec(v___x_432_);
lean_del_object(v___x_427_);
lean_dec_ref(v_checked_422_);
v_a_420_ = v___x_450_;
goto _start;
}
v___jp_433_:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_440_; 
v___x_437_ = lean_box(0);
v___x_438_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0___redArg(v_checked_436_, v___x_432_, v___x_437_);
if (v_isShared_428_ == 0)
{
lean_ctor_set(v___x_427_, 1, v___x_438_);
lean_ctor_set(v___x_427_, 0, v_worklist_435_);
v___x_440_ = v___x_427_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_worklist_435_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v___x_438_);
v___x_440_ = v_reuseFailAlloc_443_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
v_a_419_ = v___y_434_;
v_a_420_ = v___x_440_;
goto _start;
}
}
v___jp_444_:
{
lean_object* v_worklist_447_; lean_object* v_checked_448_; 
v_worklist_447_ = lean_ctor_get(v___y_446_, 0);
lean_inc_ref(v_worklist_447_);
v_checked_448_ = lean_ctor_get(v___y_446_, 1);
lean_inc_ref(v_checked_448_);
lean_dec_ref(v___y_446_);
v___y_434_ = v___y_445_;
v_worklist_435_ = v_worklist_447_;
v_checked_436_ = v_checked_448_;
goto v___jp_433_;
}
}
}
else
{
lean_object* v___x_506_; lean_object* v___x_507_; uint8_t v_tag_508_; 
v___x_506_ = lean_box(0);
v___x_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
lean_ctor_set(v___x_507_, 1, v_a_420_);
v_tag_508_ = 1;
struct lean_results_1 _res = {v___x_507_, v_tag_508_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___boxed(lean_object* v_a_509_, lean_object* v_a_510_){
_start:
{
lean_object* v_res_511_; 
{
struct lean_results_1 _res = l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop(v_a_509_, v_a_510_);
v_res_511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_511_, 0, _res.v0);
}
lean_dec_ref(v_a_509_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0(lean_object* v_00_u03b2_512_, lean_object* v_m_513_, lean_object* v_a_514_, lean_object* v_b_515_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0___redArg(v_m_513_, v_a_514_, v_b_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1(lean_object* v_00_u03b2_517_, lean_object* v_m_518_, lean_object* v_a_519_){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_m_518_, v_a_519_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___boxed(lean_object* v_00_u03b2_521_, lean_object* v_m_522_, lean_object* v_a_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1(v_00_u03b2_521_, v_m_522_, v_a_523_);
lean_dec(v_a_523_);
lean_dec_ref(v_m_522_);
return v_res_524_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2(lean_object* v_as_525_, size_t v_i_526_, size_t v_stop_527_, lean_object* v_b_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___redArg(v_as_525_, v_i_526_, v_stop_527_, v_b_528_, v___y_530_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2___boxed(lean_object* v_as_533_, lean_object* v_i_534_, lean_object* v_stop_535_, lean_object* v_b_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
size_t v_i_boxed_539_; size_t v_stop_boxed_540_; lean_object* v_res_541_; 
v_i_boxed_539_ = lean_unbox_usize(v_i_534_);
lean_dec(v_i_534_);
v_stop_boxed_540_ = lean_unbox_usize(v_stop_535_);
lean_dec(v_stop_535_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__2(v_as_533_, v_i_boxed_539_, v_stop_boxed_540_, v_b_536_, v___y_537_, v___y_538_);
v_res_541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_541_, 0, _res.v0);
}
lean_dec_ref(v___y_537_);
lean_dec_ref(v_as_533_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0(lean_object* v_00_u03b2_542_, lean_object* v_data_543_){
_start:
{
lean_object* v___x_544_; 
v___x_544_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0___redArg(v_data_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2(lean_object* v_00_u03b2_545_, lean_object* v_a_546_, lean_object* v_x_547_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___redArg(v_a_546_, v_x_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2___boxed(lean_object* v_00_u03b2_549_, lean_object* v_a_550_, lean_object* v_x_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1_spec__2(v_00_u03b2_549_, v_a_550_, v_x_551_);
lean_dec(v_x_551_);
lean_dec(v_a_550_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_553_, lean_object* v_i_554_, lean_object* v_source_555_, lean_object* v_target_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1___redArg(v_i_554_, v_source_555_, v_target_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_558_, lean_object* v_x_559_, lean_object* v_x_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0_spec__0_spec__1_spec__4___redArg(v_x_559_, v_x_560_);
return v___x_561_;
}
}
LEAN_EXPORT uint8_t l_Lake_Check_definitionHoleMatches(lean_object* v_challengeHole_562_, lean_object* v_solutionHole_563_){
_start:
{
lean_object* v_toConstantVal_564_; uint8_t v_safety_565_; lean_object* v_toConstantVal_566_; uint8_t v_safety_567_; uint8_t v___x_568_; 
v_toConstantVal_564_ = lean_ctor_get(v_challengeHole_562_, 0);
v_safety_565_ = lean_ctor_get_uint8(v_challengeHole_562_, sizeof(void*)*4);
v_toConstantVal_566_ = lean_ctor_get(v_solutionHole_563_, 0);
v_safety_567_ = lean_ctor_get_uint8(v_solutionHole_563_, sizeof(void*)*4);
v___x_568_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_564_, v_toConstantVal_566_);
if (v___x_568_ == 0)
{
return v___x_568_;
}
else
{
uint8_t v___x_569_; 
v___x_569_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_565_, v_safety_567_);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_definitionHoleMatches___boxed(lean_object* v_challengeHole_570_, lean_object* v_solutionHole_571_){
_start:
{
uint8_t v_res_572_; lean_object* v_r_573_; 
v_res_572_ = l_Lake_Check_definitionHoleMatches(v_challengeHole_570_, v_solutionHole_571_);
lean_dec_ref(v_solutionHole_571_);
lean_dec_ref(v_challengeHole_570_);
v_r_573_ = lean_box(v_res_572_);
return v_r_573_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2_spec__2(lean_object* v_as_574_, size_t v_sz_575_, size_t v_i_576_, lean_object* v_b_577_){
_start:
{
uint8_t v___x_578_; 
v___x_578_ = lean_usize_dec_lt(v_i_576_, v_sz_575_);
if (v___x_578_ == 0)
{
return v_b_577_;
}
else
{
lean_object* v_a_579_; lean_object* v___x_580_; lean_object* v_r_581_; size_t v___x_582_; size_t v___x_583_; 
v_a_579_ = lean_array_uget_borrowed(v_as_574_, v_i_576_);
v___x_580_ = lean_box(0);
lean_inc(v_a_579_);
v_r_581_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__0___redArg(v_b_577_, v_a_579_, v___x_580_);
v___x_582_ = ((size_t)1ULL);
v___x_583_ = lean_usize_add(v_i_576_, v___x_582_);
v_i_576_ = v___x_583_;
v_b_577_ = v_r_581_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2_spec__2___boxed(lean_object* v_as_585_, lean_object* v_sz_586_, lean_object* v_i_587_, lean_object* v_b_588_){
_start:
{
size_t v_sz_boxed_589_; size_t v_i_boxed_590_; lean_object* v_res_591_; 
v_sz_boxed_589_ = lean_unbox_usize(v_sz_586_);
lean_dec(v_sz_586_);
v_i_boxed_590_ = lean_unbox_usize(v_i_587_);
lean_dec(v_i_587_);
v_res_591_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2_spec__2(v_as_585_, v_sz_boxed_589_, v_i_boxed_590_, v_b_588_);
lean_dec_ref(v_as_585_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2(lean_object* v_m_592_, lean_object* v_l_593_){
_start:
{
size_t v_sz_594_; size_t v___x_595_; lean_object* v___x_596_; 
v_sz_594_ = lean_array_size(v_l_593_);
v___x_595_ = ((size_t)0ULL);
v___x_596_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2_spec__2(v_l_593_, v_sz_594_, v___x_595_, v_m_592_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2___boxed(lean_object* v_m_597_, lean_object* v_l_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2(v_m_597_, v_l_598_);
lean_dec_ref(v_l_598_);
return v_res_599_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1(lean_object* v_challenge_608_, lean_object* v_solution_609_, lean_object* v_as_610_, size_t v_sz_611_, size_t v_i_612_, lean_object* v_b_613_){
_start:
{
uint8_t v___x_614_; 
v___x_614_ = lean_usize_dec_lt(v_i_612_, v_sz_611_);
if (v___x_614_ == 0)
{
uint8_t v_tag_615_; 
v_tag_615_ = 1;
struct lean_results_1 _res = {v_b_613_, v_tag_615_};
return _res;
}
else
{
lean_object* v_constMap_616_; lean_object* v_a_617_; lean_object* v___x_618_; 
v_constMap_616_ = lean_ctor_get(v_challenge_608_, 0);
v_a_617_ = lean_array_uget_borrowed(v_as_610_, v_i_612_);
v___x_618_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_constMap_616_, v_a_617_);
if (lean_obj_tag(v___x_618_) == 1)
{
lean_object* v_val_619_; lean_object* v_constMap_620_; lean_object* v___x_621_; 
v_val_619_ = lean_ctor_get(v___x_618_, 0);
lean_inc(v_val_619_);
lean_dec_ref_known(v___x_618_, 1);
v_constMap_620_ = lean_ctor_get(v_solution_609_, 0);
v___x_621_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_constMap_620_, v_a_617_);
if (lean_obj_tag(v___x_621_) == 1)
{
if (lean_obj_tag(v_val_619_) == 1)
{
lean_object* v_val_622_; 
v_val_622_ = lean_ctor_get(v___x_621_, 0);
lean_inc(v_val_622_);
lean_dec_ref_known(v___x_621_, 1);
if (lean_obj_tag(v_val_622_) == 1)
{
lean_object* v_val_623_; lean_object* v_val_624_; lean_object* v_value_625_; lean_object* v___x_626_; lean_object* v___x_627_; uint8_t v___x_628_; 
v_val_623_ = lean_ctor_get(v_val_619_, 0);
lean_inc_ref(v_val_623_);
lean_dec_ref_known(v_val_619_, 1);
v_val_624_ = lean_ctor_get(v_val_622_, 0);
lean_inc_ref(v_val_624_);
lean_dec_ref_known(v_val_622_, 1);
v_value_625_ = lean_ctor_get(v_val_623_, 1);
v___x_626_ = l_Lean_Expr_getLambdaBody(v_value_625_);
v___x_627_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__1));
v___x_628_ = l_Lean_Expr_isAppOf(v___x_626_, v___x_627_);
lean_dec_ref(v___x_626_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; uint8_t v_tag_634_; 
lean_dec_ref(v_val_624_);
lean_dec_ref(v_val_623_);
lean_dec_ref(v_b_613_);
v___x_629_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__2));
lean_inc(v_a_617_);
v___x_630_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_617_, v___x_614_);
v___x_631_ = lean_string_append(v___x_629_, v___x_630_);
lean_dec_ref(v___x_630_);
v___x_632_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_633_ = lean_string_append(v___x_631_, v___x_632_);
v_tag_634_ = 0;
struct lean_results_1 _res = {v___x_633_, v_tag_634_};
return _res;
}
else
{
uint8_t v___x_635_; 
v___x_635_ = l_Lake_Check_definitionHoleMatches(v_val_623_, v_val_624_);
lean_dec_ref(v_val_623_);
if (v___x_635_ == 0)
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; uint8_t v_tag_641_; 
lean_dec_ref(v_val_624_);
lean_dec_ref(v_b_613_);
v___x_636_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__0));
lean_inc(v_a_617_);
v___x_637_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_617_, v___x_628_);
v___x_638_ = lean_string_append(v___x_636_, v___x_637_);
lean_dec_ref(v___x_637_);
v___x_639_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_640_ = lean_string_append(v___x_638_, v___x_639_);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_640_, v_tag_641_};
return _res;
}
else
{
lean_object* v_toConstantVal_642_; lean_object* v_name_643_; lean_object* v___x_644_; size_t v___x_645_; size_t v___x_646_; 
v_toConstantVal_642_ = lean_ctor_get(v_val_624_, 0);
lean_inc_ref(v_toConstantVal_642_);
lean_dec_ref(v_val_624_);
v_name_643_ = lean_ctor_get(v_toConstantVal_642_, 0);
lean_inc(v_name_643_);
lean_dec_ref(v_toConstantVal_642_);
v___x_644_ = lean_array_push(v_b_613_, v_name_643_);
v___x_645_ = ((size_t)1ULL);
v___x_646_ = lean_usize_add(v_i_612_, v___x_645_);
v_i_612_ = v___x_646_;
v_b_613_ = v___x_644_;
goto _start;
}
}
}
else
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; uint8_t v_tag_654_; 
lean_dec_ref_known(v_val_619_, 1);
lean_dec(v_val_622_);
lean_dec_ref(v_b_613_);
v___x_649_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__3));
lean_inc(v_a_617_);
v___x_650_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_617_, v___x_614_);
v___x_651_ = lean_string_append(v___x_649_, v___x_650_);
lean_dec_ref(v___x_650_);
v___x_652_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_653_ = lean_string_append(v___x_651_, v___x_652_);
v_tag_654_ = 0;
struct lean_results_1 _res = {v___x_653_, v_tag_654_};
return _res;
}
}
else
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; uint8_t v_tag_660_; 
lean_dec_ref_known(v___x_621_, 1);
lean_dec(v_val_619_);
lean_dec_ref(v_b_613_);
v___x_655_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__4));
lean_inc(v_a_617_);
v___x_656_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_617_, v___x_614_);
v___x_657_ = lean_string_append(v___x_655_, v___x_656_);
lean_dec_ref(v___x_656_);
v___x_658_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_659_ = lean_string_append(v___x_657_, v___x_658_);
v_tag_660_ = 0;
struct lean_results_1 _res = {v___x_659_, v_tag_660_};
return _res;
}
}
else
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v_tag_666_; 
lean_dec(v___x_621_);
lean_dec(v_val_619_);
lean_dec_ref(v_b_613_);
v___x_661_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__5));
lean_inc(v_a_617_);
v___x_662_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_617_, v___x_614_);
v___x_663_ = lean_string_append(v___x_661_, v___x_662_);
lean_dec_ref(v___x_662_);
v___x_664_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_665_ = lean_string_append(v___x_663_, v___x_664_);
v_tag_666_ = 0;
struct lean_results_1 _res = {v___x_665_, v_tag_666_};
return _res;
}
}
else
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; uint8_t v_tag_672_; 
lean_dec(v___x_618_);
lean_dec_ref(v_b_613_);
v___x_667_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__6));
lean_inc(v_a_617_);
v___x_668_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_617_, v___x_614_);
v___x_669_ = lean_string_append(v___x_667_, v___x_668_);
lean_dec_ref(v___x_668_);
v___x_670_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_671_ = lean_string_append(v___x_669_, v___x_670_);
v_tag_672_ = 0;
struct lean_results_1 _res = {v___x_671_, v_tag_672_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___boxed(lean_object* v_challenge_673_, lean_object* v_solution_674_, lean_object* v_as_675_, lean_object* v_sz_676_, lean_object* v_i_677_, lean_object* v_b_678_){
_start:
{
size_t v_sz_boxed_679_; size_t v_i_boxed_680_; lean_object* v_res_681_; 
v_sz_boxed_679_ = lean_unbox_usize(v_sz_676_);
lean_dec(v_sz_676_);
v_i_boxed_680_ = lean_unbox_usize(v_i_677_);
lean_dec(v_i_677_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1(v_challenge_673_, v_solution_674_, v_as_675_, v_sz_boxed_679_, v_i_boxed_680_, v_b_678_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec_ref(v_as_675_);
lean_dec_ref(v_solution_674_);
lean_dec_ref(v_challenge_673_);
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0(lean_object* v_challenge_684_, lean_object* v_solution_685_, lean_object* v_as_686_, size_t v_sz_687_, size_t v_i_688_, lean_object* v_b_689_){
_start:
{
uint8_t v___x_690_; 
v___x_690_ = lean_usize_dec_lt(v_i_688_, v_sz_687_);
if (v___x_690_ == 0)
{
uint8_t v_tag_691_; 
v_tag_691_ = 1;
struct lean_results_1 _res = {v_b_689_, v_tag_691_};
return _res;
}
else
{
lean_object* v_constMap_692_; lean_object* v_a_693_; lean_object* v_fst_702_; lean_object* v_snd_703_; lean_object* v___x_718_; 
v_constMap_692_ = lean_ctor_get(v_challenge_684_, 0);
v_a_693_ = lean_array_uget_borrowed(v_as_686_, v_i_688_);
v___x_718_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_constMap_692_, v_a_693_);
if (lean_obj_tag(v___x_718_) == 1)
{
lean_object* v_val_719_; lean_object* v_constMap_720_; lean_object* v___x_721_; 
v_val_719_ = lean_ctor_get(v___x_718_, 0);
lean_inc(v_val_719_);
lean_dec_ref_known(v___x_718_, 1);
v_constMap_720_ = lean_ctor_get(v_solution_685_, 0);
v___x_721_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lake_Check_Compare_0__Lake_Check_Compare_loop_spec__1___redArg(v_constMap_720_, v_a_693_);
if (lean_obj_tag(v___x_721_) == 1)
{
switch(lean_obj_tag(v_val_719_))
{
case 2:
{
lean_object* v_val_722_; 
v_val_722_ = lean_ctor_get(v___x_721_, 0);
lean_inc(v_val_722_);
lean_dec_ref_known(v___x_721_, 1);
if (lean_obj_tag(v_val_722_) == 2)
{
lean_object* v_val_723_; lean_object* v_val_724_; lean_object* v_toConstantVal_725_; lean_object* v_toConstantVal_726_; 
v_val_723_ = lean_ctor_get(v_val_719_, 0);
lean_inc_ref(v_val_723_);
lean_dec_ref_known(v_val_719_, 1);
v_val_724_ = lean_ctor_get(v_val_722_, 0);
lean_inc_ref(v_val_724_);
lean_dec_ref_known(v_val_722_, 1);
v_toConstantVal_725_ = lean_ctor_get(v_val_723_, 0);
lean_inc_ref(v_toConstantVal_725_);
lean_dec_ref(v_val_723_);
v_toConstantVal_726_ = lean_ctor_get(v_val_724_, 0);
lean_inc_ref(v_toConstantVal_726_);
lean_dec_ref(v_val_724_);
v_fst_702_ = v_toConstantVal_725_;
v_snd_703_ = v_toConstantVal_726_;
goto v___jp_701_;
}
else
{
lean_dec(v_val_722_);
lean_dec_ref_known(v_val_719_, 1);
lean_dec_ref(v_b_689_);
goto v___jp_694_;
}
}
case 0:
{
lean_object* v_val_727_; 
v_val_727_ = lean_ctor_get(v___x_721_, 0);
lean_inc(v_val_727_);
lean_dec_ref_known(v___x_721_, 1);
if (lean_obj_tag(v_val_727_) == 0)
{
lean_object* v_val_728_; lean_object* v_val_729_; lean_object* v_toConstantVal_730_; lean_object* v_toConstantVal_731_; 
v_val_728_ = lean_ctor_get(v_val_719_, 0);
lean_inc_ref(v_val_728_);
lean_dec_ref_known(v_val_719_, 1);
v_val_729_ = lean_ctor_get(v_val_727_, 0);
lean_inc_ref(v_val_729_);
lean_dec_ref_known(v_val_727_, 1);
v_toConstantVal_730_ = lean_ctor_get(v_val_728_, 0);
lean_inc_ref(v_toConstantVal_730_);
lean_dec_ref(v_val_728_);
v_toConstantVal_731_ = lean_ctor_get(v_val_729_, 0);
lean_inc_ref(v_toConstantVal_731_);
lean_dec_ref(v_val_729_);
v_fst_702_ = v_toConstantVal_730_;
v_snd_703_ = v_toConstantVal_731_;
goto v___jp_701_;
}
else
{
lean_dec_ref_known(v_val_719_, 1);
lean_dec(v_val_727_);
lean_dec_ref(v_b_689_);
goto v___jp_694_;
}
}
default: 
{
lean_dec_ref_known(v___x_721_, 1);
lean_dec(v_val_719_);
lean_dec_ref(v_b_689_);
goto v___jp_694_;
}
}
}
else
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; uint8_t v_tag_737_; 
lean_dec(v___x_721_);
lean_dec(v_val_719_);
lean_dec_ref(v_b_689_);
v___x_732_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__5));
lean_inc(v_a_693_);
v___x_733_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_693_, v___x_690_);
v___x_734_ = lean_string_append(v___x_732_, v___x_733_);
lean_dec_ref(v___x_733_);
v___x_735_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_736_ = lean_string_append(v___x_734_, v___x_735_);
v_tag_737_ = 0;
struct lean_results_1 _res = {v___x_736_, v_tag_737_};
return _res;
}
}
else
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; uint8_t v_tag_743_; 
lean_dec(v___x_718_);
lean_dec_ref(v_b_689_);
v___x_738_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1___closed__6));
lean_inc(v_a_693_);
v___x_739_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_693_, v___x_690_);
v___x_740_ = lean_string_append(v___x_738_, v___x_739_);
lean_dec_ref(v___x_739_);
v___x_741_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_742_ = lean_string_append(v___x_740_, v___x_741_);
v_tag_743_ = 0;
struct lean_results_1 _res = {v___x_742_, v_tag_743_};
return _res;
}
v___jp_694_:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v_tag_700_; 
v___x_695_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__0));
lean_inc(v_a_693_);
v___x_696_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_693_, v___x_690_);
v___x_697_ = lean_string_append(v___x_695_, v___x_696_);
lean_dec_ref(v___x_696_);
v___x_698_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_699_ = lean_string_append(v___x_697_, v___x_698_);
v_tag_700_ = 0;
struct lean_results_1 _res = {v___x_699_, v_tag_700_};
return _res;
}
v___jp_701_:
{
uint8_t v___x_704_; 
v___x_704_ = l_Lean_instBEqConstantVal_beq(v_fst_702_, v_snd_703_);
lean_dec_ref(v_snd_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; uint8_t v_tag_710_; 
lean_dec_ref(v_fst_702_);
lean_dec_ref(v_b_689_);
v___x_705_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___closed__1));
lean_inc(v_a_693_);
v___x_706_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_693_, v___x_690_);
v___x_707_ = lean_string_append(v___x_705_, v___x_706_);
lean_dec_ref(v___x_706_);
v___x_708_ = ((lean_object*)(l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop___closed__1));
v___x_709_ = lean_string_append(v___x_707_, v___x_708_);
v_tag_710_ = 0;
struct lean_results_1 _res = {v___x_709_, v_tag_710_};
return _res;
}
else
{
lean_object* v_type_711_; lean_object* v___x_712_; lean_object* v___x_713_; size_t v___x_714_; size_t v___x_715_; 
v_type_711_ = lean_ctor_get(v_fst_702_, 2);
lean_inc_ref(v_type_711_);
lean_dec_ref(v_fst_702_);
v___x_712_ = l_Lean_Expr_getUsedConstants(v_type_711_);
v___x_713_ = l_Array_append___redArg(v_b_689_, v___x_712_);
lean_dec_ref(v___x_712_);
v___x_714_ = ((size_t)1ULL);
v___x_715_ = lean_usize_add(v_i_688_, v___x_714_);
v_i_688_ = v___x_715_;
v_b_689_ = v___x_713_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0___boxed(lean_object* v_challenge_744_, lean_object* v_solution_745_, lean_object* v_as_746_, lean_object* v_sz_747_, lean_object* v_i_748_, lean_object* v_b_749_){
_start:
{
size_t v_sz_boxed_750_; size_t v_i_boxed_751_; lean_object* v_res_752_; 
v_sz_boxed_750_ = lean_unbox_usize(v_sz_747_);
lean_dec(v_sz_747_);
v_i_boxed_751_ = lean_unbox_usize(v_i_748_);
lean_dec(v_i_748_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0(v_challenge_744_, v_solution_745_, v_as_746_, v_sz_boxed_750_, v_i_boxed_751_, v_b_749_);
v_res_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_752_, 0, _res.v0);
}
lean_dec_ref(v_as_746_);
lean_dec_ref(v_solution_745_);
lean_dec_ref(v_challenge_744_);
return v_res_752_;
}
}
static lean_object* _init_l_Lake_Check_compareAt___closed__0(void){
_start:
{
lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_753_ = lean_box(0);
v___x_754_ = lean_unsigned_to_nat(16u);
v___x_755_ = lean_mk_array(v___x_754_, v___x_753_);
return v___x_755_;
}
}
static lean_object* _init_l_Lake_Check_compareAt___closed__1(void){
_start:
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_756_ = lean_obj_once(&l_Lake_Check_compareAt___closed__0, &l_Lake_Check_compareAt___closed__0_once, _init_l_Lake_Check_compareAt___closed__0);
v___x_757_ = lean_unsigned_to_nat(0u);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
lean_ctor_set(v___x_758_, 1, v___x_756_);
return v___x_758_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Check_compareAt(lean_object* v_challenge_759_, lean_object* v_solution_760_, lean_object* v_theoremTargets_761_, lean_object* v_definitionTargets_762_, lean_object* v_primitive_763_){
_start:
{
size_t v_sz_764_; size_t v___x_765_; lean_object* v___y_766_; uint8_t v___y_767_; 
v_sz_764_ = lean_array_size(v_theoremTargets_761_);
v___x_765_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__0(v_challenge_759_, v_solution_760_, v_theoremTargets_761_, v_sz_764_, v___x_765_, v_primitive_763_);
v___y_766_ = _res.v0;
v___y_767_ = _res.v1;
}
if (v___y_767_ == 0)
{
uint8_t v_tag_768_; 
lean_dec_ref(v_solution_760_);
lean_dec_ref(v_challenge_759_);
v_tag_768_ = 0;
struct lean_results_1 _res = {v___y_766_, v_tag_768_};
return _res;
}
else
{
size_t v_sz_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
v_sz_769_ = lean_array_size(v_definitionTargets_762_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Check_compareAt_spec__1(v_challenge_759_, v_solution_760_, v_definitionTargets_762_, v_sz_769_, v___x_765_, v___y_766_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
uint8_t v_tag_772_; 
lean_dec_ref(v_solution_760_);
lean_dec_ref(v_challenge_759_);
v_tag_772_ = 0;
struct lean_results_1 _res = {v___y_770_, v_tag_772_};
return _res;
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___y_778_; uint8_t v___y_779_; 
v___x_773_ = lean_obj_once(&l_Lake_Check_compareAt___closed__1, &l_Lake_Check_compareAt___closed__1_once, _init_l_Lake_Check_compareAt___closed__1);
v___x_774_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2(v___x_773_, v_definitionTargets_762_);
v___x_775_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___at___00Lake_Check_compareAt_spec__2(v___x_773_, v_theoremTargets_761_);
v___x_776_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_776_, 0, v_challenge_759_);
lean_ctor_set(v___x_776_, 1, v_solution_760_);
lean_ctor_set(v___x_776_, 2, v___x_774_);
lean_ctor_set(v___x_776_, 3, v___x_775_);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v___y_770_);
lean_ctor_set(v___x_777_, 1, v___x_773_);
{
struct lean_results_1 _res = l___private_Lake_Check_Compare_0__Lake_Check_Compare_loop(v___x_776_, v___x_777_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
lean_dec_ref_known(v___x_776_, 4);
if (v___y_779_ == 0)
{
uint8_t v_tag_780_; 
v_tag_780_ = 0;
struct lean_results_1 _res = {v___y_778_, v_tag_780_};
return _res;
}
else
{
lean_object* v_fst_781_; uint8_t v_tag_782_; 
v_fst_781_ = lean_ctor_get(v___y_778_, 0);
lean_inc(v_fst_781_);
lean_dec(v___y_778_);
v_tag_782_ = 1;
struct lean_results_1 _res = {v_fst_781_, v_tag_782_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Check_compareAt___boxed(lean_object* v_challenge_783_, lean_object* v_solution_784_, lean_object* v_theoremTargets_785_, lean_object* v_definitionTargets_786_, lean_object* v_primitive_787_){
_start:
{
lean_object* v_res_788_; 
{
struct lean_results_1 _res = l_Lake_Check_compareAt(v_challenge_783_, v_solution_784_, v_theoremTargets_785_, v_definitionTargets_786_, v_primitive_787_);
v_res_788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_788_, 0, _res.v0);
}
lean_dec_ref(v_definitionTargets_786_);
lean_dec_ref(v_theoremTargets_785_);
return v_res_788_;
}
}
lean_object* runtime_initialize_LeanExport_Parse(uint8_t builtin);
lean_object* runtime_initialize_Lake_Check_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashSet(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Check_Compare(uint8_t builtin) {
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
res = runtime_initialize_Std_Data_HashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Check_Compare(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_LeanExport_Parse(uint8_t builtin);
lean_object* initialize_Lake_Check_Util(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Std_Data_HashSet(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Check_Compare(uint8_t builtin) {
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
res = initialize_Std_Data_HashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Check_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Check_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Check_Compare(builtin);
}
#ifdef __cplusplus
}
#endif
