// Lean compiler output
// Module: Lean.Server.Completion.CompletionInfoSelection
// Imports: public import Lean.Server.Completion.SyntheticCompletion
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Syntax_eqWithInfo(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_String_instHashableRaw_hash(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_size_x3f(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_tailPos_x3f(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_Info_occursInOrOnBoundary(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_Range_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isMissing(lean_object*);
lean_object* l_Lean_Elab_Info_pos_x3f(lean_object*);
lean_object* l_Lean_Elab_InfoTree_foldInfo___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_Completion_findSyntheticCompletions(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zipIdx___redArg(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_containsHoverPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_containsHoverPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__0_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__1_value;
static const lean_string_object l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__2 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_findCompletionInfosAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__0(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0;
static lean_once_cell_t l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0_value;
static const lean_closure_object l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__1 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_Completion_findPrioritizedCompletionPartitionsAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq_spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = lean_name_eq(v_val_6_, v_val_7_);
return v___x_8_;
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq_spec__0___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_instBEqOption_beq___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq_spec__0(v_x_9_, v_x_10_);
lean_dec(v_x_10_);
lean_dec(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq(lean_object* v_a_13_, lean_object* v_a_14_){
_start:
{
switch(lean_ptr_tag(v_a_13_))
{
case 0:
{
if (lean_ptr_tag(v_a_14_) == 0)
{
lean_object* v_termInfo_15_; lean_object* v_toElabInfo_16_; lean_object* v_termInfo_17_; lean_object* v_toElabInfo_18_; lean_object* v_expr_19_; lean_object* v_stx_20_; lean_object* v_expr_21_; lean_object* v_stx_22_; uint8_t v___x_23_; 
v_termInfo_15_ = lean_ctor_get(v_a_13_, 0);
lean_inc_ref(v_termInfo_15_);
lean_dec_ref_known(v_a_13_, 2);
v_toElabInfo_16_ = lean_ctor_get(v_termInfo_15_, 0);
lean_inc_ref(v_toElabInfo_16_);
v_termInfo_17_ = lean_ctor_get(v_a_14_, 0);
lean_inc_ref(v_termInfo_17_);
lean_dec_ref_known(v_a_14_, 2);
v_toElabInfo_18_ = lean_ctor_get(v_termInfo_17_, 0);
lean_inc_ref(v_toElabInfo_18_);
v_expr_19_ = lean_ctor_get(v_termInfo_15_, 3);
lean_inc_ref(v_expr_19_);
lean_dec_ref(v_termInfo_15_);
v_stx_20_ = lean_ctor_get(v_toElabInfo_16_, 1);
lean_inc(v_stx_20_);
lean_dec_ref(v_toElabInfo_16_);
v_expr_21_ = lean_ctor_get(v_termInfo_17_, 3);
lean_inc_ref(v_expr_21_);
lean_dec_ref(v_termInfo_17_);
v_stx_22_ = lean_ctor_get(v_toElabInfo_18_, 1);
lean_inc(v_stx_22_);
lean_dec_ref(v_toElabInfo_18_);
v___x_23_ = l_Lean_Syntax_eqWithInfo(v_stx_20_, v_stx_22_);
if (v___x_23_ == 0)
{
lean_dec_ref(v_expr_21_);
lean_dec_ref(v_expr_19_);
return v___x_23_;
}
else
{
uint8_t v___x_24_; 
v___x_24_ = lean_expr_eqv(v_expr_19_, v_expr_21_);
lean_dec_ref(v_expr_21_);
lean_dec_ref(v_expr_19_);
return v___x_24_;
}
}
else
{
uint8_t v___x_25_; 
lean_dec_ref_known(v_a_13_, 2);
lean_dec_ref(v_a_14_);
v___x_25_ = 0;
return v___x_25_;
}
}
case 3:
{
if (lean_ptr_tag(v_a_14_) == 3)
{
lean_object* v_stx_26_; lean_object* v_id_27_; lean_object* v_structName_28_; lean_object* v_stx_29_; lean_object* v_id_30_; lean_object* v_structName_31_; uint8_t v___x_32_; 
v_stx_26_ = lean_ctor_get(v_a_13_, 0);
lean_inc(v_stx_26_);
v_id_27_ = lean_ctor_get(v_a_13_, 1);
lean_inc(v_id_27_);
v_structName_28_ = lean_ctor_get(v_a_13_, 3);
lean_inc(v_structName_28_);
lean_dec_ref_known(v_a_13_, 4);
v_stx_29_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_stx_29_);
v_id_30_ = lean_ctor_get(v_a_14_, 1);
lean_inc(v_id_30_);
v_structName_31_ = lean_ctor_get(v_a_14_, 3);
lean_inc(v_structName_31_);
lean_dec_ref_known(v_a_14_, 4);
v___x_32_ = l_Lean_Syntax_eqWithInfo(v_stx_26_, v_stx_29_);
if (v___x_32_ == 0)
{
lean_dec(v_structName_31_);
lean_dec(v_id_30_);
lean_dec(v_structName_28_);
lean_dec(v_id_27_);
return v___x_32_;
}
else
{
uint8_t v___x_33_; 
v___x_33_ = l_instBEqOption_beq___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq_spec__0(v_id_27_, v_id_30_);
lean_dec(v_id_30_);
lean_dec(v_id_27_);
if (v___x_33_ == 0)
{
lean_dec(v_structName_31_);
lean_dec(v_structName_28_);
return v___x_33_;
}
else
{
uint8_t v___x_34_; 
v___x_34_ = lean_name_eq(v_structName_28_, v_structName_31_);
lean_dec(v_structName_31_);
lean_dec(v_structName_28_);
return v___x_34_;
}
}
}
else
{
uint8_t v___x_35_; 
lean_dec_ref_known(v_a_13_, 4);
lean_dec_ref(v_a_14_);
v___x_35_ = 0;
return v___x_35_;
}
}
case 4:
{
if (lean_ptr_tag(v_a_14_) == 4)
{
lean_object* v_stx_36_; lean_object* v_stx_37_; uint8_t v___x_38_; 
v_stx_36_ = lean_ctor_get(v_a_13_, 0);
lean_inc(v_stx_36_);
lean_dec_ref_known(v_a_13_, 1);
v_stx_37_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_stx_37_);
lean_dec_ref_known(v_a_14_, 1);
v___x_38_ = l_Lean_Syntax_eqWithInfo(v_stx_36_, v_stx_37_);
return v___x_38_;
}
else
{
uint8_t v___x_39_; 
lean_dec_ref_known(v_a_13_, 1);
lean_dec_ref(v_a_14_);
v___x_39_ = 0;
return v___x_39_;
}
}
case 5:
{
if (lean_ptr_tag(v_a_14_) == 5)
{
lean_object* v_stx_40_; lean_object* v_stx_41_; uint8_t v___x_42_; 
v_stx_40_ = lean_ctor_get(v_a_13_, 0);
lean_inc(v_stx_40_);
lean_dec_ref_known(v_a_13_, 1);
v_stx_41_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_stx_41_);
lean_dec_ref_known(v_a_14_, 1);
v___x_42_ = l_Lean_Syntax_eqWithInfo(v_stx_40_, v_stx_41_);
return v___x_42_;
}
else
{
uint8_t v___x_43_; 
lean_dec_ref_known(v_a_13_, 1);
lean_dec_ref(v_a_14_);
v___x_43_ = 0;
return v___x_43_;
}
}
case 6:
{
if (lean_ptr_tag(v_a_14_) == 6)
{
lean_object* v_stx_44_; lean_object* v_stx_45_; uint8_t v___x_46_; 
v_stx_44_ = lean_ctor_get(v_a_13_, 0);
lean_inc(v_stx_44_);
lean_dec_ref_known(v_a_13_, 2);
v_stx_45_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_stx_45_);
lean_dec_ref_known(v_a_14_, 2);
v___x_46_ = l_Lean_Syntax_eqWithInfo(v_stx_44_, v_stx_45_);
return v___x_46_;
}
else
{
uint8_t v___x_47_; 
lean_dec_ref_known(v_a_13_, 2);
lean_dec_ref(v_a_14_);
v___x_47_ = 0;
return v___x_47_;
}
}
case 7:
{
if (lean_ptr_tag(v_a_14_) == 7)
{
lean_object* v_stx_48_; lean_object* v_stx_49_; uint8_t v___x_50_; 
v_stx_48_ = lean_ctor_get(v_a_13_, 0);
lean_inc(v_stx_48_);
lean_dec_ref_known(v_a_13_, 3);
v_stx_49_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_stx_49_);
lean_dec_ref_known(v_a_14_, 3);
v___x_50_ = l_Lean_Syntax_eqWithInfo(v_stx_48_, v_stx_49_);
return v___x_50_;
}
else
{
uint8_t v___x_51_; 
lean_dec_ref_known(v_a_13_, 3);
lean_dec_ref(v_a_14_);
v___x_51_ = 0;
return v___x_51_;
}
}
case 8:
{
if (lean_ptr_tag(v_a_14_) == 8)
{
lean_object* v_stx_52_; lean_object* v_stx_53_; uint8_t v___x_54_; 
v_stx_52_ = lean_ctor_get(v_a_13_, 0);
lean_inc(v_stx_52_);
lean_dec_ref_known(v_a_13_, 1);
v_stx_53_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_stx_53_);
lean_dec_ref_known(v_a_14_, 1);
v___x_54_ = l_Lean_Syntax_eqWithInfo(v_stx_52_, v_stx_53_);
return v___x_54_;
}
else
{
uint8_t v___x_55_; 
lean_dec_ref_known(v_a_13_, 1);
lean_dec_ref(v_a_14_);
v___x_55_ = 0;
return v___x_55_;
}
}
default: 
{
if (lean_ptr_tag(v_a_14_) == 1)
{
lean_object* v_stx_56_; lean_object* v_id_57_; lean_object* v_stx_58_; lean_object* v_id_59_; uint8_t v___x_60_; 
v_stx_56_ = lean_ctor_get(v_a_13_, 0);
lean_inc(v_stx_56_);
v_id_57_ = lean_ctor_get(v_a_13_, 1);
lean_inc(v_id_57_);
lean_dec_ref(v_a_13_);
v_stx_58_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_stx_58_);
v_id_59_ = lean_ctor_get(v_a_14_, 1);
lean_inc(v_id_59_);
lean_dec_ref_known(v_a_14_, 4);
v___x_60_ = l_Lean_Syntax_eqWithInfo(v_stx_56_, v_stx_58_);
if (v___x_60_ == 0)
{
lean_dec(v_id_59_);
lean_dec(v_id_57_);
return v___x_60_;
}
else
{
uint8_t v___x_61_; 
v___x_61_ = lean_name_eq(v_id_57_, v_id_59_);
lean_dec(v_id_59_);
lean_dec(v_id_57_);
return v___x_61_;
}
}
else
{
uint8_t v___x_62_; 
lean_dec_ref(v_a_14_);
lean_dec_ref(v_a_13_);
v___x_62_ = 0;
return v___x_62_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq___boxed(lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
uint8_t v_res_65_; lean_object* v_r_66_; 
v_res_65_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq(v_a_63_, v_a_64_);
v_r_66_ = lean_box(v_res_65_);
return v_r_66_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__0(lean_object* v_a_67_, lean_object* v_as_68_, size_t v_i_69_, size_t v_stop_70_){
_start:
{
uint8_t v___x_71_; 
v___x_71_ = lean_usize_dec_eq(v_i_69_, v_stop_70_);
if (v___x_71_ == 0)
{
lean_object* v___x_72_; lean_object* v_info_73_; lean_object* v_info_74_; uint8_t v___x_75_; 
v___x_72_ = lean_array_uget_borrowed(v_as_68_, v_i_69_);
v_info_73_ = lean_ctor_get(v___x_72_, 2);
v_info_74_ = lean_ctor_get(v_a_67_, 2);
lean_inc_ref(v_info_74_);
lean_inc_ref(v_info_73_);
v___x_75_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_eq(v_info_73_, v_info_74_);
if (v___x_75_ == 0)
{
size_t v___x_76_; size_t v___x_77_; 
v___x_76_ = ((size_t)1ULL);
v___x_77_ = lean_usize_add(v_i_69_, v___x_76_);
v_i_69_ = v___x_77_;
goto _start;
}
else
{
lean_dec_ref(v_a_67_);
return v___x_75_;
}
}
else
{
uint8_t v___x_79_; 
lean_dec_ref(v_a_67_);
v___x_79_ = 0;
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__0___boxed(lean_object* v_a_80_, lean_object* v_as_81_, lean_object* v_i_82_, lean_object* v_stop_83_){
_start:
{
size_t v_i_boxed_84_; size_t v_stop_boxed_85_; uint8_t v_res_86_; lean_object* v_r_87_; 
v_i_boxed_84_ = lean_unbox_usize(v_i_82_);
lean_dec(v_i_82_);
v_stop_boxed_85_ = lean_unbox_usize(v_stop_83_);
lean_dec(v_stop_83_);
v_res_86_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__0(v_a_80_, v_as_81_, v_i_boxed_84_, v_stop_boxed_85_);
lean_dec_ref(v_as_81_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__1(lean_object* v_as_88_, size_t v_sz_89_, size_t v_i_90_, lean_object* v_b_91_){
_start:
{
lean_object* v_a_93_; uint8_t v___x_97_; 
v___x_97_ = lean_usize_dec_lt(v_i_90_, v_sz_89_);
if (v___x_97_ == 0)
{
return v_b_91_;
}
else
{
lean_object* v_a_98_; lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v___x_103_; 
v_a_98_ = lean_array_uget_borrowed(v_as_88_, v_i_90_);
v___x_101_ = lean_unsigned_to_nat(0u);
v___x_102_ = lean_array_get_size(v_b_91_);
v___x_103_ = lean_nat_dec_lt(v___x_101_, v___x_102_);
if (v___x_103_ == 0)
{
goto v___jp_99_;
}
else
{
if (v___x_103_ == 0)
{
goto v___jp_99_;
}
else
{
size_t v___x_104_; size_t v___x_105_; uint8_t v___x_106_; 
v___x_104_ = ((size_t)0ULL);
v___x_105_ = lean_usize_of_nat(v___x_102_);
lean_inc(v_a_98_);
v___x_106_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__0(v_a_98_, v_b_91_, v___x_104_, v___x_105_);
if (v___x_106_ == 0)
{
goto v___jp_99_;
}
else
{
v_a_93_ = v_b_91_;
goto v___jp_92_;
}
}
}
v___jp_99_:
{
lean_object* v___x_100_; 
lean_inc(v_a_98_);
v___x_100_ = lean_array_push(v_b_91_, v_a_98_);
v_a_93_ = v___x_100_;
goto v___jp_92_;
}
}
v___jp_92_:
{
size_t v___x_94_; size_t v___x_95_; 
v___x_94_ = ((size_t)1ULL);
v___x_95_ = lean_usize_add(v_i_90_, v___x_94_);
v_i_90_ = v___x_95_;
v_b_91_ = v_a_93_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__1___boxed(lean_object* v_as_107_, lean_object* v_sz_108_, lean_object* v_i_109_, lean_object* v_b_110_){
_start:
{
size_t v_sz_boxed_111_; size_t v_i_boxed_112_; lean_object* v_res_113_; 
v_sz_boxed_111_ = lean_unbox_usize(v_sz_108_);
lean_dec(v_sz_108_);
v_i_boxed_112_ = lean_unbox_usize(v_i_109_);
lean_dec(v_i_109_);
v_res_113_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__1(v_as_107_, v_sz_boxed_111_, v_i_boxed_112_, v_b_110_);
lean_dec_ref(v_as_107_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos(lean_object* v_infos_116_){
_start:
{
lean_object* v_deduplicatedInfos_117_; size_t v_sz_118_; size_t v___x_119_; lean_object* v___x_120_; 
v_deduplicatedInfos_117_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos___closed__0));
v_sz_118_ = lean_array_size(v_infos_116_);
v___x_119_ = ((size_t)0ULL);
v___x_120_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos_spec__1(v_infos_116_, v_sz_118_, v___x_119_, v_deduplicatedInfos_117_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos___boxed(lean_object* v_infos_121_){
_start:
{
lean_object* v_res_122_; 
v_res_122_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos(v_infos_121_);
lean_dec_ref(v_infos_121_);
return v_res_122_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_containsHoverPos(lean_object* v_hoverPos_123_, lean_object* v_i_124_){
_start:
{
if (lean_ptr_tag(v_i_124_) == 5)
{
lean_object* v_stx_137_; lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v_stx_137_ = lean_ctor_get(v_i_124_, 0);
v___x_138_ = lean_unsigned_to_nat(1u);
v___x_139_ = l_Lean_Syntax_getArg(v_stx_137_, v___x_138_);
v___x_140_ = l_Lean_Syntax_isMissing(v___x_139_);
lean_dec(v___x_139_);
if (v___x_140_ == 0)
{
goto v___jp_128_;
}
else
{
lean_object* v___x_141_; 
lean_inc(v_stx_137_);
lean_dec_ref_known(v_i_124_, 1);
v___x_141_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_stx_137_, v___x_140_);
lean_dec(v_stx_137_);
if (lean_obj_tag(v___x_141_) == 1)
{
lean_object* v_val_142_; uint8_t v___x_143_; uint8_t v___x_144_; 
v_val_142_ = lean_ctor_get(v___x_141_, 0);
lean_inc(v_val_142_);
lean_dec_ref_known(v___x_141_, 1);
v___x_143_ = 0;
v___x_144_ = l_Lean_Syntax_Range_contains(v_val_142_, v_hoverPos_123_, v___x_143_);
lean_dec(v_val_142_);
return v___x_144_;
}
else
{
uint8_t v___x_145_; 
lean_dec(v___x_141_);
v___x_145_ = 0;
return v___x_145_;
}
}
}
else
{
goto v___jp_128_;
}
v___jp_125_:
{
lean_object* v___x_126_; uint8_t v___x_127_; 
v___x_126_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v___x_126_, 0, v_i_124_);
v___x_127_ = l_Lean_Elab_Info_occursInOrOnBoundary(v___x_126_, v_hoverPos_123_);
lean_dec_ref_known(v___x_126_, 1);
return v___x_127_;
}
v___jp_128_:
{
if (lean_ptr_tag(v_i_124_) == 7)
{
lean_object* v_id_x3f_129_; 
v_id_x3f_129_ = lean_ctor_get(v_i_124_, 1);
if (lean_obj_tag(v_id_x3f_129_) == 0)
{
lean_object* v_stx_130_; uint8_t v___x_131_; lean_object* v___x_132_; 
v_stx_130_ = lean_ctor_get(v_i_124_, 0);
lean_inc(v_stx_130_);
lean_dec_ref_known(v_i_124_, 3);
v___x_131_ = 1;
v___x_132_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_stx_130_, v___x_131_);
lean_dec(v_stx_130_);
if (lean_obj_tag(v___x_132_) == 1)
{
lean_object* v_val_133_; uint8_t v___x_134_; uint8_t v___x_135_; 
v_val_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_val_133_);
lean_dec_ref_known(v___x_132_, 1);
v___x_134_ = 0;
v___x_135_ = l_Lean_Syntax_Range_contains(v_val_133_, v_hoverPos_123_, v___x_134_);
lean_dec(v_val_133_);
return v___x_135_;
}
else
{
uint8_t v___x_136_; 
lean_dec(v___x_132_);
v___x_136_ = 0;
return v___x_136_;
}
}
else
{
goto v___jp_125_;
}
}
else
{
goto v___jp_125_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_containsHoverPos___boxed(lean_object* v_hoverPos_146_, lean_object* v_i_147_){
_start:
{
uint8_t v_res_148_; lean_object* v_r_149_; 
v_res_148_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_containsHoverPos(v_hoverPos_146_, v_i_147_);
lean_dec(v_hoverPos_146_);
v_r_149_ = lean_box(v_res_148_);
return v_r_149_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go_spec__0(lean_object* v_msg_150_){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_unsigned_to_nat(0u);
v___x_152_ = lean_panic_fn_borrowed(v___x_151_, v_msg_150_);
return v___x_152_;
}
}
static lean_object* _init_l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_156_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__2));
v___x_157_ = lean_unsigned_to_nat(14u);
v___x_158_ = lean_unsigned_to_nat(22u);
v___x_159_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__1));
v___x_160_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__0));
v___x_161_ = l_mkPanicMessageWithDecl(v___x_160_, v___x_159_, v___x_158_, v___x_157_, v___x_156_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go(lean_object* v_fileMap_162_, lean_object* v_hoverPos_163_, lean_object* v_hoverLine_164_, lean_object* v_ctx_165_, lean_object* v_info_166_, lean_object* v_best_167_){
_start:
{
if (lean_ptr_tag(v_info_166_) == 8)
{
lean_object* v_i_168_; lean_object* v___y_170_; lean_object* v___y_171_; lean_object* v___y_172_; lean_object* v___y_182_; lean_object* v___y_183_; lean_object* v___y_189_; uint8_t v___x_194_; 
v_i_168_ = lean_ctor_get(v_info_166_, 0);
lean_inc_ref_n(v_i_168_, 2);
v___x_194_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_containsHoverPos(v_hoverPos_163_, v_i_168_);
if (v___x_194_ == 0)
{
lean_dec_ref_known(v_info_166_, 1);
lean_dec_ref(v_i_168_);
lean_dec_ref(v_ctx_165_);
lean_dec_ref(v_fileMap_162_);
return v_best_167_;
}
else
{
lean_object* v___x_195_; 
v___x_195_ = l_Lean_Elab_Info_pos_x3f(v_info_166_);
if (!lean_is_scalar(v___x_195_))
{
lean_object* v_val_198_; 
v_val_198_ = lean_ctor_get(v___x_195_, 0);
lean_inc(v_val_198_);
lean_dec_ref_known(v___x_195_, 1);
v___y_189_ = v_val_198_;
goto v___jp_188_;
}
else
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = lean_obj_once(&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3, &l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3_once, _init_l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3);
v___x_197_ = l_panic___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go_spec__0(v___x_196_);
v___y_189_ = v___x_197_;
goto v___jp_188_;
}
}
v___jp_169_:
{
lean_object* v___x_173_; lean_object* v_line_174_; lean_object* v___x_175_; lean_object* v_line_176_; uint8_t v___x_177_; 
lean_inc_ref(v_fileMap_162_);
v___x_173_ = l_Lean_FileMap_toPosition(v_fileMap_162_, v___y_171_);
lean_dec(v___y_171_);
v_line_174_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_line_174_);
lean_dec_ref(v___x_173_);
v___x_175_ = l_Lean_FileMap_toPosition(v_fileMap_162_, v___y_170_);
lean_dec(v___y_170_);
v_line_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_line_176_);
lean_dec_ref(v___x_175_);
v___x_177_ = lean_nat_dec_eq(v_line_174_, v_hoverLine_164_);
if (v___x_177_ == 0)
{
lean_dec(v_line_176_);
lean_dec(v_line_174_);
lean_dec(v___y_172_);
lean_dec_ref(v_i_168_);
lean_dec_ref(v_ctx_165_);
return v_best_167_;
}
else
{
uint8_t v___x_178_; 
v___x_178_ = lean_nat_dec_eq(v_line_174_, v_line_176_);
lean_dec(v_line_176_);
lean_dec(v_line_174_);
if (v___x_178_ == 0)
{
lean_dec(v___y_172_);
lean_dec_ref(v_i_168_);
lean_dec_ref(v_ctx_165_);
return v_best_167_;
}
else
{
lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_179_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_179_, 0, v___y_172_);
lean_ctor_set(v___x_179_, 1, v_ctx_165_);
lean_ctor_set(v___x_179_, 2, v_i_168_);
v___x_180_ = lean_array_push(v_best_167_, v___x_179_);
return v___x_180_;
}
}
}
v___jp_181_:
{
uint8_t v___x_184_; 
v___x_184_ = lean_nat_dec_lt(v_hoverPos_163_, v___y_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; 
v___x_185_ = lean_box(0);
v___y_170_ = v___y_183_;
v___y_171_ = v___y_182_;
v___y_172_ = v___x_185_;
goto v___jp_169_;
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_nat_sub(v_hoverPos_163_, v___y_182_);
v___x_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_187_, 0, v___x_186_);
v___y_170_ = v___y_183_;
v___y_171_ = v___y_182_;
v___y_172_ = v___x_187_;
goto v___jp_169_;
}
}
v___jp_188_:
{
lean_object* v___x_190_; 
v___x_190_ = l_Lean_Elab_Info_tailPos_x3f(v_info_166_);
lean_dec_ref_known(v_info_166_, 1);
if (!lean_is_scalar(v___x_190_))
{
lean_object* v_val_193_; 
v_val_193_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_val_193_);
lean_dec_ref_known(v___x_190_, 1);
v___y_182_ = v___y_189_;
v___y_183_ = v_val_193_;
goto v___jp_181_;
}
else
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = lean_obj_once(&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3, &l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3_once, _init_l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___closed__3);
v___x_192_ = l_panic___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go_spec__0(v___x_191_);
v___y_182_ = v___y_189_;
v___y_183_ = v___x_192_;
goto v___jp_181_;
}
}
}
else
{
lean_dec_ref(v_info_166_);
lean_dec_ref(v_ctx_165_);
lean_dec_ref(v_fileMap_162_);
return v_best_167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___boxed(lean_object* v_fileMap_199_, lean_object* v_hoverPos_200_, lean_object* v_hoverLine_201_, lean_object* v_ctx_202_, lean_object* v_info_203_, lean_object* v_best_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go(v_fileMap_199_, v_hoverPos_200_, v_hoverLine_201_, v_ctx_202_, v_info_203_, v_best_204_);
lean_dec(v_hoverLine_201_);
lean_dec(v_hoverPos_200_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_findCompletionInfosAt(lean_object* v_fileMap_206_, lean_object* v_hoverPos_207_, lean_object* v_cmdStx_208_, lean_object* v_infoTree_209_){
_start:
{
uint8_t v_isComplete_211_; lean_object* v_completionInfoCandidates_212_; lean_object* v___x_216_; lean_object* v_line_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v_completionInfoCandidates_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
lean_inc_ref_n(v_fileMap_206_, 2);
v___x_216_ = l_Lean_FileMap_toPosition(v_fileMap_206_, v_hoverPos_207_);
v_line_217_ = lean_ctor_get(v___x_216_, 0);
lean_inc(v_line_217_);
lean_dec_ref(v___x_216_);
lean_inc(v_hoverPos_207_);
v___x_218_ = lean_alloc_closure((void*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_findCompletionInfosAt_go___boxed), 6, 3);
lean_closure_set(v___x_218_, 0, v_fileMap_206_);
lean_closure_set(v___x_218_, 1, v_hoverPos_207_);
lean_closure_set(v___x_218_, 2, v_line_217_);
v___x_219_ = lean_unsigned_to_nat(0u);
v___x_220_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos___closed__0));
lean_inc_ref(v_infoTree_209_);
v_completionInfoCandidates_221_ = l_Lean_Elab_InfoTree_foldInfo___redArg(v___x_218_, v___x_220_, v_infoTree_209_);
v___x_222_ = lean_array_get_size(v_completionInfoCandidates_221_);
v___x_223_ = lean_nat_dec_eq(v___x_222_, v___x_219_);
if (v___x_223_ == 0)
{
uint8_t v_isComplete_224_; 
lean_dec_ref(v_infoTree_209_);
lean_dec(v_cmdStx_208_);
lean_dec(v_hoverPos_207_);
lean_dec_ref(v_fileMap_206_);
v_isComplete_224_ = 1;
v_isComplete_211_ = v_isComplete_224_;
v_completionInfoCandidates_212_ = v_completionInfoCandidates_221_;
goto v___jp_210_;
}
else
{
lean_object* v_completionInfoCandidates_225_; uint8_t v_isComplete_226_; 
lean_dec(v_completionInfoCandidates_221_);
v_completionInfoCandidates_225_ = l_Lean_Server_Completion_findSyntheticCompletions(v_fileMap_206_, v_hoverPos_207_, v_cmdStx_208_, v_infoTree_209_);
v_isComplete_226_ = 0;
v_isComplete_211_ = v_isComplete_226_;
v_completionInfoCandidates_212_ = v_completionInfoCandidates_225_;
goto v___jp_210_;
}
v___jp_210_:
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_213_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_filterDuplicateCompletionInfos(v_completionInfoCandidates_212_);
lean_dec_ref(v_completionInfoCandidates_212_);
v___x_214_ = lean_box(v_isComplete_211_);
v___x_215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_215_, 0, v___x_213_);
lean_ctor_set(v___x_215_, 1, v___x_214_);
return v___x_215_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__0(lean_object* v_x_227_){
_start:
{
lean_object* v_fst_228_; lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_243_; 
v_fst_228_ = lean_ctor_get(v_x_227_, 0);
v_isSharedCheck_243_ = !lean_is_exclusive(v_x_227_);
if (v_isSharedCheck_243_ == 0)
{
lean_object* v_unused_244_; 
v_unused_244_ = lean_ctor_get(v_x_227_, 1);
lean_dec(v_unused_244_);
v___x_230_ = v_x_227_;
v_isShared_231_ = v_isSharedCheck_243_;
goto v_resetjp_229_;
}
else
{
lean_inc(v_fst_228_);
lean_dec(v_x_227_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_243_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v_info_232_; uint8_t v___y_234_; 
v_info_232_ = lean_ctor_get(v_fst_228_, 2);
lean_inc_ref(v_info_232_);
lean_dec(v_fst_228_);
if (lean_ptr_tag(v_info_232_) == 1)
{
uint8_t v___x_241_; 
v___x_241_ = 1;
v___y_234_ = v___x_241_;
goto v___jp_233_;
}
else
{
uint8_t v___x_242_; 
v___x_242_ = 0;
v___y_234_ = v___x_242_;
goto v___jp_233_;
}
v___jp_233_:
{
lean_object* v___x_235_; lean_object* v_size_x3f_236_; lean_object* v___x_237_; lean_object* v___x_239_; 
v___x_235_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v___x_235_, 0, v_info_232_);
v_size_x3f_236_ = l_Lean_Elab_Info_size_x3f(v___x_235_);
lean_dec_ref_known(v___x_235_, 1);
v___x_237_ = lean_box(v___y_234_);
if (v_isShared_231_ == 0)
{
lean_ctor_set(v___x_230_, 1, v_size_x3f_236_);
lean_ctor_set(v___x_230_, 0, v___x_237_);
v___x_239_ = v___x_230_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_237_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_size_x3f_236_);
v___x_239_ = v_reuseFailAlloc_240_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
return v___x_239_;
}
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__1(lean_object* v_x_245_, lean_object* v_x_246_){
_start:
{
lean_object* v_fst_247_; lean_object* v_fst_248_; lean_object* v_fst_249_; lean_object* v_snd_250_; lean_object* v_fst_251_; lean_object* v_snd_252_; 
v_fst_247_ = lean_ctor_get(v_x_245_, 0);
v_fst_248_ = lean_ctor_get(v_x_246_, 0);
v_fst_249_ = lean_ctor_get(v_fst_247_, 0);
v_snd_250_ = lean_ctor_get(v_fst_247_, 1);
v_fst_251_ = lean_ctor_get(v_fst_248_, 0);
v_snd_252_ = lean_ctor_get(v_fst_248_, 1);
if (!lean_is_scalar(v_snd_250_))
{
if (lean_obj_tag(v_snd_252_) == 0)
{
uint8_t v___x_266_; 
v___x_266_ = 1;
return v___x_266_;
}
else
{
goto v___jp_259_;
}
}
else
{
if (lean_obj_tag(v_snd_252_) == 1)
{
uint8_t v___x_265_; 
v___x_265_ = 0;
return v___x_265_;
}
else
{
goto v___jp_259_;
}
}
v___jp_253_:
{
if (lean_obj_tag(v_snd_250_) == 1)
{
if (lean_obj_tag(v_snd_252_) == 1)
{
lean_object* v_val_254_; lean_object* v_val_255_; uint8_t v___x_256_; 
v_val_254_ = lean_ctor_get(v_snd_250_, 0);
v_val_255_ = lean_ctor_get(v_snd_252_, 0);
v___x_256_ = lean_nat_dec_lt(v_val_254_, v_val_255_);
return v___x_256_;
}
else
{
uint8_t v___x_257_; 
v___x_257_ = 0;
return v___x_257_;
}
}
else
{
uint8_t v___x_258_; 
v___x_258_ = 0;
return v___x_258_;
}
}
v___jp_259_:
{
uint8_t v___x_260_; 
v___x_260_ = lean_unbox(v_fst_249_);
if (v___x_260_ == 0)
{
uint8_t v___x_261_; 
v___x_261_ = lean_unbox(v_fst_251_);
if (v___x_261_ == 1)
{
uint8_t v___x_262_; 
v___x_262_ = lean_unbox(v_fst_251_);
return v___x_262_;
}
else
{
goto v___jp_253_;
}
}
else
{
uint8_t v___x_263_; 
v___x_263_ = lean_unbox(v_fst_251_);
if (v___x_263_ == 0)
{
uint8_t v___x_264_; 
v___x_264_ = lean_unbox(v_fst_251_);
return v___x_264_;
}
else
{
goto v___jp_253_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__1___boxed(lean_object* v_x_267_, lean_object* v_x_268_){
_start:
{
uint8_t v_res_269_; lean_object* v_r_270_; 
v_res_269_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__1(v_x_267_, v_x_268_);
lean_dec_ref(v_x_268_);
lean_dec_ref(v_x_267_);
v_r_270_ = lean_box(v_res_269_);
return v_r_270_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(lean_object* v_x_271_, lean_object* v_x_272_){
_start:
{
if (!lean_is_scalar(v_x_272_))
{
lean_object* v_key_273_; lean_object* v_value_274_; lean_object* v_tail_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v_key_273_ = lean_ctor_get(v_x_272_, 0);
v_value_274_ = lean_ctor_get(v_x_272_, 1);
v_tail_275_ = lean_ctor_get(v_x_272_, 2);
lean_inc(v_value_274_);
lean_inc(v_key_273_);
v___x_276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_276_, 0, v_key_273_);
lean_ctor_set(v___x_276_, 1, v_value_274_);
v___x_277_ = lean_array_push(v_x_271_, v___x_276_);
v_x_271_ = v___x_277_;
v_x_272_ = v_tail_275_;
goto _start;
}
else
{
return v_x_271_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3___boxed(lean_object* v_x_279_, lean_object* v_x_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(v_x_279_, v_x_280_);
lean_dec(v_x_280_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(lean_object* v_as_282_, size_t v_i_283_, size_t v_stop_284_, lean_object* v_b_285_){
_start:
{
uint8_t v___x_286_; 
v___x_286_ = lean_usize_dec_eq(v_i_283_, v_stop_284_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; size_t v___x_289_; size_t v___x_290_; 
v___x_287_ = lean_array_uget_borrowed(v_as_282_, v_i_283_);
v___x_288_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(v_b_285_, v___x_287_);
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_add(v_i_283_, v___x_289_);
v_i_283_ = v___x_290_;
v_b_285_ = v___x_288_;
goto _start;
}
else
{
return v_b_285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4___boxed(lean_object* v_as_292_, lean_object* v_i_293_, lean_object* v_stop_294_, lean_object* v_b_295_){
_start:
{
size_t v_i_boxed_296_; size_t v_stop_boxed_297_; lean_object* v_res_298_; 
v_i_boxed_296_ = lean_unbox_usize(v_i_293_);
lean_dec(v_i_293_);
v_stop_boxed_297_ = lean_unbox_usize(v_stop_294_);
lean_dec(v_stop_294_);
v_res_298_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(v_as_292_, v_i_boxed_296_, v_stop_boxed_297_, v_b_295_);
lean_dec_ref(v_as_292_);
return v_res_298_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(size_t v_sz_299_, size_t v_i_300_, lean_object* v_bs_301_){
_start:
{
uint8_t v___x_302_; 
v___x_302_ = lean_usize_dec_lt(v_i_300_, v_sz_299_);
if (v___x_302_ == 0)
{
return v_bs_301_;
}
else
{
lean_object* v_v_303_; lean_object* v_snd_304_; lean_object* v___x_305_; lean_object* v_bs_x27_306_; size_t v___x_307_; size_t v___x_308_; lean_object* v___x_309_; 
v_v_303_ = lean_array_uget_borrowed(v_bs_301_, v_i_300_);
v_snd_304_ = lean_ctor_get(v_v_303_, 1);
lean_inc(v_snd_304_);
v___x_305_ = lean_unsigned_to_nat(0u);
v_bs_x27_306_ = lean_array_uset(v_bs_301_, v_i_300_, v___x_305_);
v___x_307_ = ((size_t)1ULL);
v___x_308_ = lean_usize_add(v_i_300_, v___x_307_);
v___x_309_ = lean_array_uset(v_bs_x27_306_, v_i_300_, v_snd_304_);
v_i_300_ = v___x_308_;
v_bs_301_ = v___x_309_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0___boxed(lean_object* v_sz_311_, lean_object* v_i_312_, lean_object* v_bs_313_){
_start:
{
size_t v_sz_boxed_314_; size_t v_i_boxed_315_; lean_object* v_res_316_; 
v_sz_boxed_314_ = lean_unbox_usize(v_sz_311_);
lean_dec(v_sz_311_);
v_i_boxed_315_ = lean_unbox_usize(v_i_312_);
lean_dec(v_i_312_);
v_res_316_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(v_sz_boxed_314_, v_i_boxed_315_, v_bs_313_);
return v_res_316_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(uint8_t v___x_317_, lean_object* v_x_318_, lean_object* v_x_319_){
_start:
{
lean_object* v_fst_320_; lean_object* v_fst_321_; lean_object* v_fst_322_; lean_object* v_snd_323_; lean_object* v_fst_324_; lean_object* v_snd_325_; 
v_fst_320_ = lean_ctor_get(v_x_318_, 0);
v_fst_321_ = lean_ctor_get(v_x_319_, 0);
v_fst_322_ = lean_ctor_get(v_fst_320_, 0);
v_snd_323_ = lean_ctor_get(v_fst_320_, 1);
v_fst_324_ = lean_ctor_get(v_fst_321_, 0);
v_snd_325_ = lean_ctor_get(v_fst_321_, 1);
if (!lean_is_scalar(v_snd_323_))
{
if (lean_obj_tag(v_snd_325_) == 0)
{
return v___x_317_;
}
else
{
goto v___jp_332_;
}
}
else
{
if (lean_obj_tag(v_snd_325_) == 1)
{
uint8_t v___x_338_; 
v___x_338_ = 0;
return v___x_338_;
}
else
{
goto v___jp_332_;
}
}
v___jp_326_:
{
if (lean_obj_tag(v_snd_323_) == 1)
{
if (lean_obj_tag(v_snd_325_) == 1)
{
lean_object* v_val_327_; lean_object* v_val_328_; uint8_t v___x_329_; 
v_val_327_ = lean_ctor_get(v_snd_323_, 0);
v_val_328_ = lean_ctor_get(v_snd_325_, 0);
v___x_329_ = lean_nat_dec_lt(v_val_327_, v_val_328_);
return v___x_329_;
}
else
{
uint8_t v___x_330_; 
v___x_330_ = 0;
return v___x_330_;
}
}
else
{
uint8_t v___x_331_; 
v___x_331_ = 0;
return v___x_331_;
}
}
v___jp_332_:
{
uint8_t v___x_333_; 
v___x_333_ = lean_unbox(v_fst_322_);
if (v___x_333_ == 0)
{
uint8_t v___x_334_; 
v___x_334_ = lean_unbox(v_fst_324_);
if (v___x_334_ == 1)
{
uint8_t v___x_335_; 
v___x_335_ = lean_unbox(v_fst_324_);
return v___x_335_;
}
else
{
goto v___jp_326_;
}
}
else
{
uint8_t v___x_336_; 
v___x_336_ = lean_unbox(v_fst_324_);
if (v___x_336_ == 0)
{
uint8_t v___x_337_; 
v___x_337_ = lean_unbox(v_fst_324_);
return v___x_337_;
}
else
{
goto v___jp_326_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0___boxed(lean_object* v___x_339_, lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
uint8_t v___x_1896__boxed_342_; uint8_t v_res_343_; lean_object* v_r_344_; 
v___x_1896__boxed_342_ = lean_unbox(v___x_339_);
v_res_343_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_1896__boxed_342_, v_x_340_, v_x_341_);
lean_dec_ref(v_x_341_);
lean_dec_ref(v_x_340_);
v_r_344_ = lean_box(v_res_343_);
return v_r_344_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(lean_object* v_as_345_, size_t v_lo_346_, size_t v_hi_347_, size_t v_i_348_, size_t v_k_349_){
_start:
{
uint8_t v___x_350_; 
v___x_350_ = lean_usize_dec_lt(v_k_349_, v_hi_347_);
if (v___x_350_ == 0)
{
uint8_t v___x_351_; 
v___x_351_ = lean_usize_dec_eq(v_lo_346_, v_hi_347_);
if (v___x_351_ == 0)
{
lean_object* v_as_352_; uint8_t v___x_353_; 
v_as_352_ = lean_array_uswap(v_as_345_, v_i_348_, v_hi_347_);
v___x_353_ = lean_usize_dec_le(v_hi_347_, v_i_348_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; size_t v___x_355_; size_t v___x_356_; 
v___x_354_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v_as_352_, v_lo_346_, v_i_348_, v_lo_346_, v_lo_346_);
v___x_355_ = ((size_t)1ULL);
v___x_356_ = lean_usize_add(v_i_348_, v___x_355_);
v_as_345_ = v___x_354_;
v_lo_346_ = v___x_356_;
v_i_348_ = v___x_356_;
v_k_349_ = v___x_356_;
goto _start;
}
else
{
return v_as_352_;
}
}
else
{
return v_as_345_;
}
}
else
{
lean_object* v___y_359_; uint8_t v___x_371_; 
v___x_371_ = lean_usize_dec_eq(v_k_349_, v_lo_346_);
if (v___x_371_ == 0)
{
v___y_359_ = v_as_345_;
goto v___jp_358_;
}
else
{
size_t v___x_372_; size_t v___x_373_; size_t v___x_374_; size_t v_mid_375_; lean_object* v___y_377_; lean_object* v___y_383_; lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_372_ = lean_usize_sub(v_hi_347_, v_lo_346_);
v___x_373_ = ((size_t)1ULL);
v___x_374_ = lean_usize_shift_right(v___x_372_, v___x_373_);
v_mid_375_ = lean_usize_add(v_lo_346_, v___x_374_);
v___x_388_ = lean_array_uget_borrowed(v_as_345_, v_mid_375_);
v___x_389_ = lean_array_uget_borrowed(v_as_345_, v_lo_346_);
v___x_390_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_350_, v___x_388_, v___x_389_);
if (v___x_390_ == 0)
{
v___y_383_ = v_as_345_;
goto v___jp_382_;
}
else
{
lean_object* v___x_391_; 
v___x_391_ = lean_array_uswap(v_as_345_, v_lo_346_, v_mid_375_);
v___y_383_ = v___x_391_;
goto v___jp_382_;
}
v___jp_376_:
{
lean_object* v___x_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v___x_378_ = lean_array_uget_borrowed(v___y_377_, v_mid_375_);
v___x_379_ = lean_array_uget_borrowed(v___y_377_, v_hi_347_);
v___x_380_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_350_, v___x_378_, v___x_379_);
if (v___x_380_ == 0)
{
v___y_359_ = v___y_377_;
goto v___jp_358_;
}
else
{
lean_object* v___x_381_; 
v___x_381_ = lean_array_uswap(v___y_377_, v_mid_375_, v_hi_347_);
v___y_359_ = v___x_381_;
goto v___jp_358_;
}
}
v___jp_382_:
{
lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_384_ = lean_array_uget_borrowed(v___y_383_, v_hi_347_);
v___x_385_ = lean_array_uget_borrowed(v___y_383_, v_lo_346_);
v___x_386_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_350_, v___x_384_, v___x_385_);
if (v___x_386_ == 0)
{
v___y_377_ = v___y_383_;
goto v___jp_376_;
}
else
{
lean_object* v___x_387_; 
v___x_387_ = lean_array_uswap(v___y_383_, v_lo_346_, v_hi_347_);
v___y_377_ = v___x_387_;
goto v___jp_376_;
}
}
}
v___jp_358_:
{
lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_360_ = lean_array_uget_borrowed(v___y_359_, v_k_349_);
v___x_361_ = lean_array_uget_borrowed(v___y_359_, v_hi_347_);
v___x_362_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_350_, v___x_360_, v___x_361_);
if (v___x_362_ == 0)
{
size_t v___x_363_; size_t v___x_364_; 
v___x_363_ = ((size_t)1ULL);
v___x_364_ = lean_usize_add(v_k_349_, v___x_363_);
v_as_345_ = v___y_359_;
v_k_349_ = v___x_364_;
goto _start;
}
else
{
lean_object* v___x_366_; size_t v___x_367_; size_t v___x_368_; size_t v___x_369_; 
v___x_366_ = lean_array_uswap(v___y_359_, v_i_348_, v_k_349_);
v___x_367_ = ((size_t)1ULL);
v___x_368_ = lean_usize_add(v_i_348_, v___x_367_);
v___x_369_ = lean_usize_add(v_k_349_, v___x_367_);
v_as_345_ = v___x_366_;
v_i_348_ = v___x_368_;
v_k_349_ = v___x_369_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___boxed(lean_object* v_as_392_, lean_object* v_lo_393_, lean_object* v_hi_394_, lean_object* v_i_395_, lean_object* v_k_396_){
_start:
{
size_t v_lo_boxed_397_; size_t v_hi_boxed_398_; size_t v_i_boxed_399_; size_t v_k_boxed_400_; lean_object* v_res_401_; 
v_lo_boxed_397_ = lean_unbox_usize(v_lo_393_);
lean_dec(v_lo_393_);
v_hi_boxed_398_ = lean_unbox_usize(v_hi_394_);
lean_dec(v_hi_394_);
v_i_boxed_399_ = lean_unbox_usize(v_i_395_);
lean_dec(v_i_395_);
v_k_boxed_400_ = lean_unbox_usize(v_k_396_);
lean_dec(v_k_396_);
v_res_401_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v_as_392_, v_lo_boxed_397_, v_hi_boxed_398_, v_i_boxed_399_, v_k_boxed_400_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8_spec__10___redArg(lean_object* v_x_402_, lean_object* v_x_403_){
_start:
{
if (!lean_is_scalar(v_x_403_))
{
lean_object* v_key_404_; lean_object* v_value_405_; lean_object* v_tail_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_444_; 
v_key_404_ = lean_ctor_get(v_x_403_, 0);
v_value_405_ = lean_ctor_get(v_x_403_, 1);
v_tail_406_ = lean_ctor_get(v_x_403_, 2);
v_isSharedCheck_444_ = !lean_is_exclusive(v_x_403_);
if (v_isSharedCheck_444_ == 0)
{
v___x_408_ = v_x_403_;
v_isShared_409_ = v_isSharedCheck_444_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_tail_406_);
lean_inc(v_value_405_);
lean_inc(v_key_404_);
lean_dec(v_x_403_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_444_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v_fst_410_; lean_object* v_snd_411_; lean_object* v___x_412_; uint64_t v___y_414_; uint64_t v___y_415_; uint64_t v___y_435_; uint8_t v___x_441_; 
v_fst_410_ = lean_ctor_get(v_key_404_, 0);
v_snd_411_ = lean_ctor_get(v_key_404_, 1);
v___x_412_ = lean_array_get_size(v_x_402_);
v___x_441_ = lean_unbox(v_fst_410_);
if (v___x_441_ == 0)
{
uint64_t v___x_442_; 
v___x_442_ = 13ULL;
v___y_435_ = v___x_442_;
goto v___jp_434_;
}
else
{
uint64_t v___x_443_; 
v___x_443_ = 11ULL;
v___y_435_ = v___x_443_;
goto v___jp_434_;
}
v___jp_413_:
{
uint64_t v___x_416_; uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v_fold_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v___x_422_; size_t v___x_423_; size_t v___x_424_; size_t v___x_425_; size_t v___x_426_; size_t v___x_427_; lean_object* v___x_428_; lean_object* v___x_430_; 
v___x_416_ = lean_uint64_mix_hash(v___y_414_, v___y_415_);
v___x_417_ = 32ULL;
v___x_418_ = lean_uint64_shift_right(v___x_416_, v___x_417_);
v_fold_419_ = lean_uint64_xor(v___x_416_, v___x_418_);
v___x_420_ = 16ULL;
v___x_421_ = lean_uint64_shift_right(v_fold_419_, v___x_420_);
v___x_422_ = lean_uint64_xor(v_fold_419_, v___x_421_);
v___x_423_ = lean_uint64_to_usize(v___x_422_);
v___x_424_ = lean_usize_of_nat(v___x_412_);
v___x_425_ = ((size_t)1ULL);
v___x_426_ = lean_usize_sub(v___x_424_, v___x_425_);
v___x_427_ = lean_usize_land(v___x_423_, v___x_426_);
v___x_428_ = lean_array_uget_borrowed(v_x_402_, v___x_427_);
lean_inc(v___x_428_);
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 2, v___x_428_);
v___x_430_ = v___x_408_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_433_; 
v_reuseFailAlloc_433_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_433_, 0, v_key_404_);
lean_ctor_set(v_reuseFailAlloc_433_, 1, v_value_405_);
lean_ctor_set(v_reuseFailAlloc_433_, 2, v___x_428_);
v___x_430_ = v_reuseFailAlloc_433_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
lean_object* v___x_431_; 
v___x_431_ = lean_array_uset(v_x_402_, v___x_427_, v___x_430_);
v_x_402_ = v___x_431_;
v_x_403_ = v_tail_406_;
goto _start;
}
}
v___jp_434_:
{
if (!lean_is_scalar(v_snd_411_))
{
lean_object* v_val_437_; uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; 
v_val_437_ = lean_ctor_get(v_snd_411_, 0);
v___x_438_ = l_String_instHashableRaw_hash(v_val_437_);
v___x_439_ = 13ULL;
v___x_440_ = lean_uint64_mix_hash(v___x_438_, v___x_439_);
v___y_414_ = v___y_435_;
v___y_415_ = v___x_440_;
goto v___jp_413_;
}
else
{
uint64_t v___x_436_; 
v___x_436_ = 11ULL;
v___y_414_ = v___y_435_;
v___y_415_ = v___x_436_;
goto v___jp_413_;
}
}
}
}
else
{
return v_x_402_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8___redArg(lean_object* v_i_445_, lean_object* v_source_446_, lean_object* v_target_447_){
_start:
{
lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_448_ = lean_array_get_size(v_source_446_);
v___x_449_ = lean_nat_dec_lt(v_i_445_, v___x_448_);
if (v___x_449_ == 0)
{
lean_dec_ref(v_source_446_);
lean_dec(v_i_445_);
return v_target_447_;
}
else
{
lean_object* v_xs_450_; lean_object* v_es_451_; lean_object* v___x_452_; lean_object* v_source_453_; lean_object* v_target_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v_xs_450_ = lean_ensure_exclusive_array(v_source_446_);
v_es_451_ = lean_array_fget_borrowed(v_xs_450_, v_i_445_);
v___x_452_ = lean_box(0);
v_source_453_ = lean_array_fset_exclusive_no_dec(v_xs_450_, v_i_445_, v___x_452_);
v_target_454_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8_spec__10___redArg(v_target_447_, v_es_451_);
v___x_455_ = lean_unsigned_to_nat(1u);
v___x_456_ = lean_nat_add(v_i_445_, v___x_455_);
lean_dec(v_i_445_);
v_i_445_ = v___x_456_;
v_source_446_ = v_source_453_;
v_target_447_ = v_target_454_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4___redArg(lean_object* v_data_458_){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v_nbuckets_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_459_ = lean_array_get_size(v_data_458_);
v___x_460_ = lean_unsigned_to_nat(2u);
v_nbuckets_461_ = lean_nat_mul(v___x_459_, v___x_460_);
v___x_462_ = lean_unsigned_to_nat(0u);
v___x_463_ = lean_box(0);
v___x_464_ = lean_mk_array(v_nbuckets_461_, v___x_463_);
v___x_465_ = lean_array_propagate_mark(v_data_458_, v___x_464_);
v___x_466_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8___redArg(v___x_462_, v_data_458_, v___x_465_);
return v___x_466_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3_spec__6(lean_object* v_x_467_, lean_object* v_x_468_){
_start:
{
if (!lean_is_scalar(v_x_467_))
{
if (!lean_is_scalar(v_x_468_))
{
lean_object* v_val_472_; lean_object* v_val_473_; uint8_t v_decide_474_; 
v_val_472_ = lean_ctor_get(v_x_467_, 0);
v_val_473_ = lean_ctor_get(v_x_468_, 0);
v_decide_474_ = lean_nat_dec_eq(v_val_472_, v_val_473_);
return v_decide_474_;
}
else
{
uint8_t v___x_471_; 
v___x_471_ = 0;
return v___x_471_;
}
}
else
{
if (!lean_is_scalar(v_x_468_))
{
uint8_t v___x_470_; 
v___x_470_ = 0;
return v___x_470_;
}
else
{
uint8_t v___x_469_; 
v___x_469_ = 1;
return v___x_469_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3_spec__6___boxed(lean_object* v_x_475_, lean_object* v_x_476_){
_start:
{
uint8_t v_res_477_; lean_object* v_r_478_; 
v_res_477_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3_spec__6(v_x_475_, v_x_476_);
lean_dec(v_x_476_);
lean_dec(v_x_475_);
v_r_478_ = lean_box(v_res_477_);
return v_r_478_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg(lean_object* v_a_479_, lean_object* v_x_480_){
_start:
{
if (!lean_is_scalar(v_x_480_))
{
lean_object* v_key_482_; lean_object* v_tail_483_; lean_object* v_fst_484_; lean_object* v_snd_485_; lean_object* v_fst_486_; lean_object* v_snd_487_; uint8_t v___x_491_; 
v_key_482_ = lean_ctor_get(v_x_480_, 0);
v_tail_483_ = lean_ctor_get(v_x_480_, 2);
v_fst_484_ = lean_ctor_get(v_key_482_, 0);
v_snd_485_ = lean_ctor_get(v_key_482_, 1);
v_fst_486_ = lean_ctor_get(v_a_479_, 0);
v_snd_487_ = lean_ctor_get(v_a_479_, 1);
v___x_491_ = lean_unbox(v_fst_486_);
if (v___x_491_ == 0)
{
uint8_t v___x_492_; 
v___x_492_ = lean_unbox(v_fst_484_);
if (v___x_492_ == 0)
{
goto v___jp_488_;
}
else
{
v_x_480_ = v_tail_483_;
goto _start;
}
}
else
{
uint8_t v___x_494_; 
v___x_494_ = lean_unbox(v_fst_484_);
if (v___x_494_ == 0)
{
v_x_480_ = v_tail_483_;
goto _start;
}
else
{
goto v___jp_488_;
}
}
v___jp_488_:
{
uint8_t v___x_489_; 
v___x_489_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3_spec__6(v_snd_485_, v_snd_487_);
if (v___x_489_ == 0)
{
v_x_480_ = v_tail_483_;
goto _start;
}
else
{
return v___x_489_;
}
}
}
else
{
uint8_t v___x_481_; 
v___x_481_ = 0;
return v___x_481_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v_a_496_, lean_object* v_x_497_){
_start:
{
uint8_t v_res_498_; lean_object* v_r_499_; 
v_res_498_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg(v_a_496_, v_x_497_);
lean_dec(v_x_497_);
lean_dec_ref(v_a_496_);
v_r_499_ = lean_box(v_res_498_);
return v_r_499_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0(lean_object* v_a_502_, lean_object* v_x_503_){
_start:
{
lean_object* v___y_505_; 
if (!lean_is_scalar(v_x_503_))
{
lean_object* v_val_509_; 
v_val_509_ = lean_ctor_get(v_x_503_, 0);
lean_inc(v_val_509_);
lean_dec_ref_known(v_x_503_, 1);
v___y_505_ = v_val_509_;
goto v___jp_504_;
}
else
{
lean_object* v___x_508_; 
v___x_508_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0___closed__0));
v___y_505_ = v___x_508_;
goto v___jp_504_;
}
v___jp_504_:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_array_push(v___y_505_, v_a_502_);
v___x_507_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg(lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_x_512_){
_start:
{
if (!lean_is_scalar(v_x_512_))
{
lean_object* v_key_517_; lean_object* v_value_518_; lean_object* v_tail_519_; lean_object* v___x_521_; uint8_t v_isShared_522_; uint8_t v_isSharedCheck_541_; 
v_key_517_ = lean_ctor_get(v_x_512_, 0);
v_value_518_ = lean_ctor_get(v_x_512_, 1);
v_tail_519_ = lean_ctor_get(v_x_512_, 2);
v_isSharedCheck_541_ = !lean_is_exclusive(v_x_512_);
if (v_isSharedCheck_541_ == 0)
{
v___x_521_ = v_x_512_;
v_isShared_522_ = v_isSharedCheck_541_;
goto v_resetjp_520_;
}
else
{
lean_inc(v_tail_519_);
lean_inc(v_value_518_);
lean_inc(v_key_517_);
lean_dec(v_x_512_);
v___x_521_ = lean_box(0);
v_isShared_522_ = v_isSharedCheck_541_;
goto v_resetjp_520_;
}
v_resetjp_520_:
{
lean_object* v_fst_528_; lean_object* v_snd_529_; lean_object* v_fst_530_; lean_object* v_snd_531_; uint8_t v___x_538_; 
v_fst_528_ = lean_ctor_get(v_key_517_, 0);
v_snd_529_ = lean_ctor_get(v_key_517_, 1);
v_fst_530_ = lean_ctor_get(v_a_511_, 0);
v_snd_531_ = lean_ctor_get(v_a_511_, 1);
v___x_538_ = lean_unbox(v_fst_530_);
if (v___x_538_ == 0)
{
uint8_t v___x_539_; 
v___x_539_ = lean_unbox(v_fst_528_);
if (v___x_539_ == 0)
{
goto v___jp_532_;
}
else
{
goto v___jp_523_;
}
}
else
{
uint8_t v___x_540_; 
v___x_540_ = lean_unbox(v_fst_528_);
if (v___x_540_ == 0)
{
goto v___jp_523_;
}
else
{
goto v___jp_532_;
}
}
v___jp_523_:
{
lean_object* v_tail_524_; lean_object* v___x_526_; 
v_tail_524_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg(v_a_510_, v_a_511_, v_tail_519_);
if (v_isShared_522_ == 0)
{
lean_ctor_set(v___x_521_, 2, v_tail_524_);
v___x_526_ = v___x_521_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_key_517_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_value_518_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_tail_524_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
v___jp_532_:
{
uint8_t v___x_533_; 
v___x_533_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3_spec__6(v_snd_529_, v_snd_531_);
if (v___x_533_ == 0)
{
goto v___jp_523_;
}
else
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v_val_536_; lean_object* v___x_537_; 
lean_del_object(v___x_521_);
lean_dec(v_key_517_);
v___x_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_534_, 0, v_value_518_);
v___x_535_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0(v_a_510_, v___x_534_);
v_val_536_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_val_536_);
lean_dec(v___x_535_);
v___x_537_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_537_, 0, v_a_511_);
lean_ctor_set(v___x_537_, 1, v_val_536_);
lean_ctor_set(v___x_537_, 2, v_tail_519_);
return v___x_537_;
}
}
}
}
else
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v_val_515_; lean_object* v___x_516_; 
v___x_513_ = lean_box(0);
v___x_514_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0(v_a_510_, v___x_513_);
v_val_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc(v_val_515_);
lean_dec(v___x_514_);
v___x_516_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_516_, 0, v_a_511_);
lean_ctor_set(v___x_516_, 1, v_val_515_);
lean_ctor_set(v___x_516_, 2, v_x_512_);
return v___x_516_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2___redArg(lean_object* v_a_542_, lean_object* v_m_543_, lean_object* v_a_544_){
_start:
{
lean_object* v___y_546_; size_t v___y_547_; lean_object* v___y_548_; lean_object* v___y_549_; lean_object* v_size_552_; lean_object* v_buckets_553_; lean_object* v___x_555_; uint8_t v_isShared_556_; uint8_t v_isSharedCheck_612_; 
v_size_552_ = lean_ctor_get(v_m_543_, 0);
v_buckets_553_ = lean_ctor_get(v_m_543_, 1);
v_isSharedCheck_612_ = !lean_is_exclusive(v_m_543_);
if (v_isSharedCheck_612_ == 0)
{
v___x_555_ = v_m_543_;
v_isShared_556_ = v_isSharedCheck_612_;
goto v_resetjp_554_;
}
else
{
lean_inc(v_buckets_553_);
lean_inc(v_size_552_);
lean_dec(v_m_543_);
v___x_555_ = lean_box(0);
v_isShared_556_ = v_isSharedCheck_612_;
goto v_resetjp_554_;
}
v___jp_545_:
{
lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_550_ = lean_array_uset(v___y_548_, v___y_547_, v___y_546_);
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v___y_549_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
return v___x_551_;
}
v_resetjp_554_:
{
lean_object* v_fst_557_; lean_object* v_snd_558_; lean_object* v___x_559_; uint64_t v___y_561_; uint64_t v___y_562_; uint64_t v___y_603_; uint8_t v___x_609_; 
v_fst_557_ = lean_ctor_get(v_a_544_, 0);
v_snd_558_ = lean_ctor_get(v_a_544_, 1);
v___x_559_ = lean_array_get_size(v_buckets_553_);
v___x_609_ = lean_unbox(v_fst_557_);
if (v___x_609_ == 0)
{
uint64_t v___x_610_; 
v___x_610_ = 13ULL;
v___y_603_ = v___x_610_;
goto v___jp_602_;
}
else
{
uint64_t v___x_611_; 
v___x_611_ = 11ULL;
v___y_603_ = v___x_611_;
goto v___jp_602_;
}
v___jp_560_:
{
uint64_t v___x_563_; uint64_t v___x_564_; uint64_t v___x_565_; uint64_t v_fold_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v___x_569_; size_t v___x_570_; size_t v___x_571_; size_t v___x_572_; size_t v___x_573_; size_t v___x_574_; lean_object* v_bkt_575_; uint8_t v___x_576_; 
v___x_563_ = lean_uint64_mix_hash(v___y_561_, v___y_562_);
v___x_564_ = 32ULL;
v___x_565_ = lean_uint64_shift_right(v___x_563_, v___x_564_);
v_fold_566_ = lean_uint64_xor(v___x_563_, v___x_565_);
v___x_567_ = 16ULL;
v___x_568_ = lean_uint64_shift_right(v_fold_566_, v___x_567_);
v___x_569_ = lean_uint64_xor(v_fold_566_, v___x_568_);
v___x_570_ = lean_uint64_to_usize(v___x_569_);
v___x_571_ = lean_usize_of_nat(v___x_559_);
v___x_572_ = ((size_t)1ULL);
v___x_573_ = lean_usize_sub(v___x_571_, v___x_572_);
v___x_574_ = lean_usize_land(v___x_570_, v___x_573_);
v_bkt_575_ = lean_array_uget_borrowed(v_buckets_553_, v___x_574_);
v___x_576_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg(v_a_544_, v_bkt_575_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v_size_x27_580_; lean_object* v___x_581_; lean_object* v_buckets_x27_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_577_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg___lam__0___closed__0));
v___x_578_ = lean_array_push(v___x_577_, v_a_542_);
v___x_579_ = lean_unsigned_to_nat(1u);
v_size_x27_580_ = lean_nat_add(v_size_552_, v___x_579_);
lean_dec(v_size_552_);
lean_inc(v_bkt_575_);
v___x_581_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_581_, 0, v_a_544_);
lean_ctor_set(v___x_581_, 1, v___x_578_);
lean_ctor_set(v___x_581_, 2, v_bkt_575_);
v_buckets_x27_582_ = lean_array_uset(v_buckets_553_, v___x_574_, v___x_581_);
v___x_583_ = lean_unsigned_to_nat(4u);
v___x_584_ = lean_nat_mul(v_size_x27_580_, v___x_583_);
v___x_585_ = lean_unsigned_to_nat(3u);
v___x_586_ = lean_nat_div(v___x_584_, v___x_585_);
lean_dec(v___x_584_);
v___x_587_ = lean_array_get_size(v_buckets_x27_582_);
v___x_588_ = lean_nat_dec_le(v___x_586_, v___x_587_);
lean_dec(v___x_586_);
if (v___x_588_ == 0)
{
lean_object* v_val_589_; lean_object* v___x_591_; 
v_val_589_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4___redArg(v_buckets_x27_582_);
if (v_isShared_556_ == 0)
{
lean_ctor_set(v___x_555_, 1, v_val_589_);
lean_ctor_set(v___x_555_, 0, v_size_x27_580_);
v___x_591_ = v___x_555_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_size_x27_580_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_val_589_);
v___x_591_ = v_reuseFailAlloc_592_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
return v___x_591_;
}
}
else
{
lean_object* v___x_594_; 
if (v_isShared_556_ == 0)
{
lean_ctor_set(v___x_555_, 1, v_buckets_x27_582_);
lean_ctor_set(v___x_555_, 0, v_size_x27_580_);
v___x_594_ = v___x_555_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v_size_x27_580_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_buckets_x27_582_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
return v___x_594_;
}
}
}
else
{
lean_object* v___x_596_; lean_object* v_buckets_x27_597_; lean_object* v_bkt_x27_598_; uint8_t v___x_599_; 
lean_inc(v_bkt_575_);
lean_del_object(v___x_555_);
v___x_596_ = lean_box(0);
v_buckets_x27_597_ = lean_array_uset(v_buckets_553_, v___x_574_, v___x_596_);
lean_inc_ref(v_a_544_);
v_bkt_x27_598_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg(v_a_542_, v_a_544_, v_bkt_575_);
v___x_599_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg(v_a_544_, v_bkt_x27_598_);
lean_dec_ref(v_a_544_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = lean_unsigned_to_nat(1u);
v___x_601_ = lean_nat_sub(v_size_552_, v___x_600_);
lean_dec(v_size_552_);
v___y_546_ = v_bkt_x27_598_;
v___y_547_ = v___x_574_;
v___y_548_ = v_buckets_x27_597_;
v___y_549_ = v___x_601_;
goto v___jp_545_;
}
else
{
v___y_546_ = v_bkt_x27_598_;
v___y_547_ = v___x_574_;
v___y_548_ = v_buckets_x27_597_;
v___y_549_ = v_size_552_;
goto v___jp_545_;
}
}
}
v___jp_602_:
{
if (!lean_is_scalar(v_snd_558_))
{
lean_object* v_val_605_; uint64_t v___x_606_; uint64_t v___x_607_; uint64_t v___x_608_; 
v_val_605_ = lean_ctor_get(v_snd_558_, 0);
v___x_606_ = l_String_instHashableRaw_hash(v_val_605_);
v___x_607_ = 13ULL;
v___x_608_ = lean_uint64_mix_hash(v___x_606_, v___x_607_);
v___y_561_ = v___y_603_;
v___y_562_ = v___x_608_;
goto v___jp_560_;
}
else
{
uint64_t v___x_604_; 
v___x_604_ = 11ULL;
v___y_561_ = v___y_603_;
v___y_562_ = v___x_604_;
goto v___jp_560_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(lean_object* v_key_613_, lean_object* v_as_614_, size_t v_sz_615_, size_t v_i_616_, lean_object* v_b_617_){
_start:
{
uint8_t v___x_618_; 
v___x_618_ = lean_usize_dec_lt(v_i_616_, v_sz_615_);
if (v___x_618_ == 0)
{
lean_dec_ref(v_key_613_);
return v_b_617_;
}
else
{
lean_object* v_a_619_; lean_object* v___x_620_; lean_object* v___x_621_; size_t v___x_622_; size_t v___x_623_; 
v_a_619_ = lean_array_uget_borrowed(v_as_614_, v_i_616_);
lean_inc_ref(v_key_613_);
lean_inc_n(v_a_619_, 2);
v___x_620_ = lean_apply_1(v_key_613_, v_a_619_);
v___x_621_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2___redArg(v_a_619_, v_b_617_, v___x_620_);
v___x_622_ = ((size_t)1ULL);
v___x_623_ = lean_usize_add(v_i_616_, v___x_622_);
v_i_616_ = v___x_623_;
v_b_617_ = v___x_621_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg___boxed(lean_object* v_key_625_, lean_object* v_as_626_, lean_object* v_sz_627_, lean_object* v_i_628_, lean_object* v_b_629_){
_start:
{
size_t v_sz_boxed_630_; size_t v_i_boxed_631_; lean_object* v_res_632_; 
v_sz_boxed_630_ = lean_unbox_usize(v_sz_627_);
lean_dec(v_sz_627_);
v_i_boxed_631_ = lean_unbox_usize(v_i_628_);
lean_dec(v_i_628_);
v_res_632_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(v_key_625_, v_as_626_, v_sz_boxed_630_, v_i_boxed_631_, v_b_629_);
lean_dec_ref(v_as_626_);
return v_res_632_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_633_ = lean_box(0);
v___x_634_ = lean_unsigned_to_nat(16u);
v___x_635_ = lean_mk_array(v___x_634_, v___x_633_);
return v___x_635_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v_groups_638_; 
v___x_636_ = lean_obj_once(&l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0, &l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0_once, _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0);
v___x_637_ = lean_unsigned_to_nat(0u);
v_groups_638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_638_, 0, v___x_637_);
lean_ctor_set(v_groups_638_, 1, v___x_636_);
return v_groups_638_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(lean_object* v_key_639_, lean_object* v_xs_640_){
_start:
{
lean_object* v_groups_641_; size_t v_sz_642_; size_t v___x_643_; lean_object* v___x_644_; 
v_groups_641_ = lean_obj_once(&l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1, &l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1_once, _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1);
v_sz_642_ = lean_array_size(v_xs_640_);
v___x_643_ = ((size_t)0ULL);
v___x_644_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(v_key_639_, v_xs_640_, v_sz_642_, v___x_643_, v_groups_641_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___boxed(lean_object* v_key_645_, lean_object* v_xs_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(v_key_645_, v_xs_646_);
lean_dec_ref(v_xs_646_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(lean_object* v_items_650_){
_start:
{
lean_object* v___y_652_; lean_object* v___f_656_; lean_object* v_partitions_657_; lean_object* v_size_658_; lean_object* v_buckets_659_; lean_object* v___f_660_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_680_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___f_656_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0));
v_partitions_657_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(v___f_656_, v_items_650_);
v_size_658_ = lean_ctor_get(v_partitions_657_, 0);
lean_inc(v_size_658_);
v_buckets_659_ = lean_ctor_get(v_partitions_657_, 1);
lean_inc_ref(v_buckets_659_);
lean_dec_ref(v_partitions_657_);
v___f_660_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__1));
v___x_687_ = lean_mk_empty_array_with_capacity(v_size_658_);
lean_dec(v_size_658_);
v___x_688_ = lean_unsigned_to_nat(0u);
v___x_689_ = lean_array_get_size(v_buckets_659_);
v___x_690_ = lean_nat_dec_lt(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
lean_dec_ref(v_buckets_659_);
v___y_680_ = v___x_687_;
goto v___jp_679_;
}
else
{
size_t v___x_691_; size_t v___x_692_; lean_object* v___x_693_; 
v___x_691_ = ((size_t)0ULL);
v___x_692_ = lean_usize_of_nat(v___x_689_);
v___x_693_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(v_buckets_659_, v___x_691_, v___x_692_, v___x_687_);
lean_dec_ref(v_buckets_659_);
v___y_680_ = v___x_693_;
goto v___jp_679_;
}
v___jp_651_:
{
size_t v_sz_653_; size_t v___x_654_; lean_object* v___x_655_; 
v_sz_653_ = lean_array_size(v___y_652_);
v___x_654_ = ((size_t)0ULL);
v___x_655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(v_sz_653_, v___x_654_, v___y_652_);
return v___x_655_;
}
v___jp_661_:
{
size_t v___x_666_; lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_666_ = lean_usize_of_nat(v___y_662_);
v___x_667_ = lean_usize_to_nat(v___x_666_);
v___x_668_ = lean_nat_dec_eq(v___x_667_, v___y_662_);
lean_dec(v___x_667_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; 
v___x_669_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_660_, v___y_662_, v___y_664_, v___y_663_, v___y_665_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_665_);
lean_dec(v___y_662_);
v___y_652_ = v___x_669_;
goto v___jp_651_;
}
else
{
size_t v_lo_670_; size_t v_hi_671_; lean_object* v___x_672_; 
lean_dec(v___y_662_);
v_lo_670_ = lean_usize_of_nat(v___y_663_);
lean_dec(v___y_663_);
v_hi_671_ = lean_usize_of_nat(v___y_665_);
lean_dec(v___y_665_);
v___x_672_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v___y_664_, v_lo_670_, v_hi_671_, v_lo_670_, v_lo_670_);
v___y_652_ = v___x_672_;
goto v___jp_651_;
}
}
v___jp_673_:
{
uint8_t v___x_678_; 
v___x_678_ = lean_nat_dec_le(v___y_677_, v___y_675_);
if (v___x_678_ == 0)
{
lean_dec(v___y_675_);
lean_inc(v___y_677_);
v___y_662_ = v___y_674_;
v___y_663_ = v___y_677_;
v___y_664_ = v___y_676_;
v___y_665_ = v___y_677_;
goto v___jp_661_;
}
else
{
v___y_662_ = v___y_674_;
v___y_663_ = v___y_677_;
v___y_664_ = v___y_676_;
v___y_665_ = v___y_675_;
goto v___jp_661_;
}
}
v___jp_679_:
{
lean_object* v___x_681_; lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_681_ = lean_array_get_size(v___y_680_);
v___x_682_ = lean_unsigned_to_nat(0u);
v___x_683_ = lean_nat_dec_eq(v___x_681_, v___x_682_);
if (v___x_683_ == 0)
{
lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_684_ = lean_unsigned_to_nat(1u);
v___x_685_ = lean_nat_sub(v___x_681_, v___x_684_);
v___x_686_ = lean_nat_dec_le(v___x_682_, v___x_685_);
if (v___x_686_ == 0)
{
lean_inc(v___x_685_);
v___y_674_ = v___x_681_;
v___y_675_ = v___x_685_;
v___y_676_ = v___y_680_;
v___y_677_ = v___x_685_;
goto v___jp_673_;
}
else
{
v___y_674_ = v___x_681_;
v___y_675_ = v___x_685_;
v___y_676_ = v___y_680_;
v___y_677_ = v___x_682_;
goto v___jp_673_;
}
}
else
{
v___y_652_ = v___y_680_;
goto v___jp_651_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___boxed(lean_object* v_items_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(v_items_694_);
lean_dec_ref(v_items_694_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1(lean_object* v_n_696_, lean_object* v_as_697_, size_t v_lo_698_, size_t v_hi_699_, size_t v_i_700_, size_t v_k_701_, lean_object* v_hli_702_, lean_object* v_hik_703_, lean_object* v_hkh_704_, lean_object* v_hhn_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v_as_697_, v_lo_698_, v_hi_699_, v_i_700_, v_k_701_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___boxed(lean_object* v_n_707_, lean_object* v_as_708_, lean_object* v_lo_709_, lean_object* v_hi_710_, lean_object* v_i_711_, lean_object* v_k_712_, lean_object* v_hli_713_, lean_object* v_hik_714_, lean_object* v_hkh_715_, lean_object* v_hhn_716_){
_start:
{
size_t v_lo_boxed_717_; size_t v_hi_boxed_718_; size_t v_i_boxed_719_; size_t v_k_boxed_720_; lean_object* v_res_721_; 
v_lo_boxed_717_ = lean_unbox_usize(v_lo_709_);
lean_dec(v_lo_709_);
v_hi_boxed_718_ = lean_unbox_usize(v_hi_710_);
lean_dec(v_hi_710_);
v_i_boxed_719_ = lean_unbox_usize(v_i_711_);
lean_dec(v_i_711_);
v_k_boxed_720_ = lean_unbox_usize(v_k_712_);
lean_dec(v_k_712_);
v_res_721_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1(v_n_707_, v_as_708_, v_lo_boxed_717_, v_hi_boxed_718_, v_i_boxed_719_, v_k_boxed_720_, v_hli_713_, v_hik_714_, v_hkh_715_, v_hhn_716_);
lean_dec(v_n_707_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2(lean_object* v_00_u03b2_722_, lean_object* v_key_723_, lean_object* v_xs_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(v_key_723_, v_xs_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___boxed(lean_object* v_00_u03b2_726_, lean_object* v_key_727_, lean_object* v_xs_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2(v_00_u03b2_726_, v_key_727_, v_xs_728_);
lean_dec_ref(v_xs_728_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2(lean_object* v_00_u03b2_730_, lean_object* v_a_731_, lean_object* v_m_732_, lean_object* v_a_733_){
_start:
{
lean_object* v___x_734_; 
v___x_734_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2___redArg(v_a_731_, v_m_732_, v_a_733_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3(lean_object* v_00_u03b2_735_, lean_object* v_key_736_, lean_object* v_as_737_, size_t v_sz_738_, size_t v_i_739_, lean_object* v_b_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(v_key_736_, v_as_737_, v_sz_738_, v_i_739_, v_b_740_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___boxed(lean_object* v_00_u03b2_742_, lean_object* v_key_743_, lean_object* v_as_744_, lean_object* v_sz_745_, lean_object* v_i_746_, lean_object* v_b_747_){
_start:
{
size_t v_sz_boxed_748_; size_t v_i_boxed_749_; lean_object* v_res_750_; 
v_sz_boxed_748_ = lean_unbox_usize(v_sz_745_);
lean_dec(v_sz_745_);
v_i_boxed_749_ = lean_unbox_usize(v_i_746_);
lean_dec(v_i_746_);
v_res_750_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3(v_00_u03b2_742_, v_key_743_, v_as_744_, v_sz_boxed_748_, v_i_boxed_749_, v_b_747_);
lean_dec_ref(v_as_744_);
return v_res_750_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3(lean_object* v_00_u03b2_751_, lean_object* v_a_752_, lean_object* v_x_753_){
_start:
{
uint8_t v___x_754_; 
v___x_754_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___redArg(v_a_752_, v_x_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3___boxed(lean_object* v_00_u03b2_755_, lean_object* v_a_756_, lean_object* v_x_757_){
_start:
{
uint8_t v_res_758_; lean_object* v_r_759_; 
v_res_758_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__3(v_00_u03b2_755_, v_a_756_, v_x_757_);
lean_dec(v_x_757_);
lean_dec_ref(v_a_756_);
v_r_759_ = lean_box(v_res_758_);
return v_r_759_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4(lean_object* v_00_u03b2_760_, lean_object* v_data_761_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4___redArg(v_data_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5(lean_object* v_00_u03b2_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_x_766_){
_start:
{
lean_object* v___x_767_; 
v___x_767_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__5___redArg(v_a_764_, v_a_765_, v_x_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_768_, lean_object* v_i_769_, lean_object* v_source_770_, lean_object* v_target_771_){
_start:
{
lean_object* v___x_772_; 
v___x_772_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8___redArg(v_i_769_, v_source_770_, v_target_771_);
return v___x_772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8_spec__10(lean_object* v_00_u03b2_773_, lean_object* v_x_774_, lean_object* v_x_775_){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__2_spec__4_spec__8_spec__10___redArg(v_x_774_, v_x_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_findPrioritizedCompletionPartitionsAt(lean_object* v_fileMap_777_, lean_object* v_hoverPos_778_, lean_object* v_cmdStx_779_, lean_object* v_infoTree_780_){
_start:
{
lean_object* v___x_781_; lean_object* v_fst_782_; lean_object* v_snd_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_793_; 
v___x_781_ = l_Lean_Server_Completion_findCompletionInfosAt(v_fileMap_777_, v_hoverPos_778_, v_cmdStx_779_, v_infoTree_780_);
v_fst_782_ = lean_ctor_get(v___x_781_, 0);
v_snd_783_ = lean_ctor_get(v___x_781_, 1);
v_isSharedCheck_793_ = !lean_is_exclusive(v___x_781_);
if (v_isSharedCheck_793_ == 0)
{
v___x_785_ = v___x_781_;
v_isShared_786_ = v_isSharedCheck_793_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_snd_783_);
lean_inc(v_fst_782_);
lean_dec(v___x_781_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_793_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v_partitions_789_; lean_object* v___x_791_; 
v___x_787_ = lean_unsigned_to_nat(0u);
v___x_788_ = l_Array_zipIdx___redArg(v_fst_782_, v___x_787_);
v_partitions_789_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(v___x_788_);
lean_dec_ref(v___x_788_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 0, v_partitions_789_);
v___x_791_ = v___x_785_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v_partitions_789_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_snd_783_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
return v___x_791_;
}
}
}
}
lean_object* runtime_initialize_Lean_Server_Completion_SyntheticCompletion(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_Completion_CompletionInfoSelection(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_Completion_SyntheticCompletion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_Completion_CompletionInfoSelection(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_Completion_SyntheticCompletion(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_Completion_CompletionInfoSelection(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_Completion_SyntheticCompletion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Completion_CompletionInfoSelection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_Completion_CompletionInfoSelection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_Completion_CompletionInfoSelection(builtin);
}
#ifdef __cplusplus
}
#endif
