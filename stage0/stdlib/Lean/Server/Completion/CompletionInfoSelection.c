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
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_String_instHashableRaw_hash(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_size_x3f(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0;
static lean_once_cell_t l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0 = (const lean_object*)&l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9_spec__11(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(lean_object* v_x_245_, lean_object* v_x_246_){
_start:
{
if (!lean_is_scalar(v_x_246_))
{
lean_object* v_key_247_; lean_object* v_value_248_; lean_object* v_tail_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v_key_247_ = lean_ctor_get(v_x_246_, 0);
v_value_248_ = lean_ctor_get(v_x_246_, 1);
v_tail_249_ = lean_ctor_get(v_x_246_, 2);
lean_inc(v_value_248_);
lean_inc(v_key_247_);
v___x_250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_250_, 0, v_key_247_);
lean_ctor_set(v___x_250_, 1, v_value_248_);
v___x_251_ = lean_array_push(v_x_245_, v___x_250_);
v_x_245_ = v___x_251_;
v_x_246_ = v_tail_249_;
goto _start;
}
else
{
return v_x_245_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3___boxed(lean_object* v_x_253_, lean_object* v_x_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(v_x_253_, v_x_254_);
lean_dec(v_x_254_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(lean_object* v_as_256_, size_t v_i_257_, size_t v_stop_258_, lean_object* v_b_259_){
_start:
{
uint8_t v___x_260_; 
v___x_260_ = lean_usize_dec_eq(v_i_257_, v_stop_258_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; lean_object* v___x_262_; size_t v___x_263_; size_t v___x_264_; 
v___x_261_ = lean_array_uget_borrowed(v_as_256_, v_i_257_);
v___x_262_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__3(v_b_259_, v___x_261_);
v___x_263_ = ((size_t)1ULL);
v___x_264_ = lean_usize_add(v_i_257_, v___x_263_);
v_i_257_ = v___x_264_;
v_b_259_ = v___x_262_;
goto _start;
}
else
{
return v_b_259_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4___boxed(lean_object* v_as_266_, lean_object* v_i_267_, lean_object* v_stop_268_, lean_object* v_b_269_){
_start:
{
size_t v_i_boxed_270_; size_t v_stop_boxed_271_; lean_object* v_res_272_; 
v_i_boxed_270_ = lean_unbox_usize(v_i_267_);
lean_dec(v_i_267_);
v_stop_boxed_271_ = lean_unbox_usize(v_stop_268_);
lean_dec(v_stop_268_);
v_res_272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(v_as_266_, v_i_boxed_270_, v_stop_boxed_271_, v_b_269_);
lean_dec_ref(v_as_266_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(size_t v_sz_273_, size_t v_i_274_, lean_object* v_bs_275_){
_start:
{
uint8_t v___x_276_; 
v___x_276_ = lean_usize_dec_lt(v_i_274_, v_sz_273_);
if (v___x_276_ == 0)
{
return v_bs_275_;
}
else
{
lean_object* v_v_277_; lean_object* v_snd_278_; lean_object* v___x_279_; lean_object* v_bs_x27_280_; size_t v___x_281_; size_t v___x_282_; lean_object* v___x_283_; 
v_v_277_ = lean_array_uget_borrowed(v_bs_275_, v_i_274_);
v_snd_278_ = lean_ctor_get(v_v_277_, 1);
lean_inc(v_snd_278_);
v___x_279_ = lean_unsigned_to_nat(0u);
v_bs_x27_280_ = lean_array_uset(v_bs_275_, v_i_274_, v___x_279_);
v___x_281_ = ((size_t)1ULL);
v___x_282_ = lean_usize_add(v_i_274_, v___x_281_);
v___x_283_ = lean_array_uset(v_bs_x27_280_, v_i_274_, v_snd_278_);
v_i_274_ = v___x_282_;
v_bs_275_ = v___x_283_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0___boxed(lean_object* v_sz_285_, lean_object* v_i_286_, lean_object* v_bs_287_){
_start:
{
size_t v_sz_boxed_288_; size_t v_i_boxed_289_; lean_object* v_res_290_; 
v_sz_boxed_288_ = lean_unbox_usize(v_sz_285_);
lean_dec(v_sz_285_);
v_i_boxed_289_ = lean_unbox_usize(v_i_286_);
lean_dec(v_i_286_);
v_res_290_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(v_sz_boxed_288_, v_i_boxed_289_, v_bs_287_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___redArg(lean_object* v_hi_291_, lean_object* v_pivot_292_, lean_object* v_as_293_, lean_object* v_i_294_, lean_object* v_k_295_){
_start:
{
uint8_t v___x_306_; 
v___x_306_ = lean_nat_dec_lt(v_k_295_, v_hi_291_);
if (v___x_306_ == 0)
{
lean_object* v___x_307_; lean_object* v___x_308_; 
lean_dec(v_k_295_);
v___x_307_ = lean_array_fswap(v_as_293_, v_i_294_, v_hi_291_);
v___x_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_308_, 0, v_i_294_);
lean_ctor_set(v___x_308_, 1, v___x_307_);
return v___x_308_;
}
else
{
lean_object* v___x_309_; lean_object* v_fst_310_; lean_object* v_fst_311_; lean_object* v_fst_312_; lean_object* v_snd_313_; lean_object* v_fst_314_; lean_object* v_snd_315_; 
v___x_309_ = lean_array_fget_borrowed(v_as_293_, v_k_295_);
v_fst_310_ = lean_ctor_get(v___x_309_, 0);
v_fst_311_ = lean_ctor_get(v_pivot_292_, 0);
v_fst_312_ = lean_ctor_get(v_fst_310_, 0);
v_snd_313_ = lean_ctor_get(v_fst_310_, 1);
v_fst_314_ = lean_ctor_get(v_fst_311_, 0);
v_snd_315_ = lean_ctor_get(v_fst_311_, 1);
if (!lean_is_scalar(v_snd_313_))
{
if (lean_obj_tag(v_snd_315_) == 0)
{
goto v___jp_300_;
}
else
{
goto v___jp_320_;
}
}
else
{
if (lean_obj_tag(v_snd_315_) == 1)
{
goto v___jp_296_;
}
else
{
goto v___jp_320_;
}
}
v___jp_316_:
{
if (lean_obj_tag(v_snd_313_) == 1)
{
if (lean_obj_tag(v_snd_315_) == 1)
{
lean_object* v_val_317_; lean_object* v_val_318_; uint8_t v___x_319_; 
v_val_317_ = lean_ctor_get(v_snd_313_, 0);
v_val_318_ = lean_ctor_get(v_snd_315_, 0);
v___x_319_ = lean_nat_dec_lt(v_val_317_, v_val_318_);
if (v___x_319_ == 0)
{
goto v___jp_296_;
}
else
{
goto v___jp_300_;
}
}
else
{
goto v___jp_296_;
}
}
else
{
goto v___jp_296_;
}
}
v___jp_320_:
{
uint8_t v___x_321_; 
v___x_321_ = lean_unbox(v_fst_312_);
if (v___x_321_ == 0)
{
uint8_t v___x_322_; 
v___x_322_ = lean_unbox(v_fst_314_);
if (v___x_322_ == 1)
{
goto v___jp_300_;
}
else
{
goto v___jp_316_;
}
}
else
{
uint8_t v___x_323_; 
v___x_323_ = lean_unbox(v_fst_314_);
if (v___x_323_ == 0)
{
goto v___jp_296_;
}
else
{
goto v___jp_316_;
}
}
}
}
v___jp_296_:
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v_k_295_, v___x_297_);
lean_dec(v_k_295_);
v_k_295_ = v___x_298_;
goto _start;
}
v___jp_300_:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_301_ = lean_array_fswap(v_as_293_, v_i_294_, v_k_295_);
v___x_302_ = lean_unsigned_to_nat(1u);
v___x_303_ = lean_nat_add(v_i_294_, v___x_302_);
lean_dec(v_i_294_);
v___x_304_ = lean_nat_add(v_k_295_, v___x_302_);
lean_dec(v_k_295_);
v_as_293_ = v___x_301_;
v_i_294_ = v___x_303_;
v_k_295_ = v___x_304_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___redArg___boxed(lean_object* v_hi_324_, lean_object* v_pivot_325_, lean_object* v_as_326_, lean_object* v_i_327_, lean_object* v_k_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___redArg(v_hi_324_, v_pivot_325_, v_as_326_, v_i_327_, v_k_328_);
lean_dec_ref(v_pivot_325_);
lean_dec(v_hi_324_);
return v_res_329_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(uint8_t v___x_330_, lean_object* v_x_331_, lean_object* v_x_332_){
_start:
{
lean_object* v_fst_333_; lean_object* v_fst_334_; lean_object* v_fst_335_; lean_object* v_snd_336_; lean_object* v_fst_337_; lean_object* v_snd_338_; 
v_fst_333_ = lean_ctor_get(v_x_331_, 0);
v_fst_334_ = lean_ctor_get(v_x_332_, 0);
v_fst_335_ = lean_ctor_get(v_fst_333_, 0);
v_snd_336_ = lean_ctor_get(v_fst_333_, 1);
v_fst_337_ = lean_ctor_get(v_fst_334_, 0);
v_snd_338_ = lean_ctor_get(v_fst_334_, 1);
if (!lean_is_scalar(v_snd_336_))
{
if (lean_obj_tag(v_snd_338_) == 0)
{
return v___x_330_;
}
else
{
goto v___jp_345_;
}
}
else
{
if (lean_obj_tag(v_snd_338_) == 1)
{
uint8_t v___x_351_; 
v___x_351_ = 0;
return v___x_351_;
}
else
{
goto v___jp_345_;
}
}
v___jp_339_:
{
if (lean_obj_tag(v_snd_336_) == 1)
{
if (lean_obj_tag(v_snd_338_) == 1)
{
lean_object* v_val_340_; lean_object* v_val_341_; uint8_t v___x_342_; 
v_val_340_ = lean_ctor_get(v_snd_336_, 0);
v_val_341_ = lean_ctor_get(v_snd_338_, 0);
v___x_342_ = lean_nat_dec_lt(v_val_340_, v_val_341_);
return v___x_342_;
}
else
{
uint8_t v___x_343_; 
v___x_343_ = 0;
return v___x_343_;
}
}
else
{
uint8_t v___x_344_; 
v___x_344_ = 0;
return v___x_344_;
}
}
v___jp_345_:
{
uint8_t v___x_346_; 
v___x_346_ = lean_unbox(v_fst_335_);
if (v___x_346_ == 0)
{
uint8_t v___x_347_; 
v___x_347_ = lean_unbox(v_fst_337_);
if (v___x_347_ == 1)
{
uint8_t v___x_348_; 
v___x_348_ = lean_unbox(v_fst_337_);
return v___x_348_;
}
else
{
goto v___jp_339_;
}
}
else
{
uint8_t v___x_349_; 
v___x_349_ = lean_unbox(v_fst_337_);
if (v___x_349_ == 0)
{
uint8_t v___x_350_; 
v___x_350_ = lean_unbox(v_fst_337_);
return v___x_350_;
}
else
{
goto v___jp_339_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0___boxed(lean_object* v___x_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
uint8_t v___x_1932__boxed_355_; uint8_t v_res_356_; lean_object* v_r_357_; 
v___x_1932__boxed_355_ = lean_unbox(v___x_352_);
v_res_356_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_1932__boxed_355_, v_x_353_, v_x_354_);
lean_dec_ref(v_x_354_);
lean_dec_ref(v_x_353_);
v_r_357_ = lean_box(v_res_356_);
return v_r_357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(lean_object* v_n_358_, lean_object* v_as_359_, lean_object* v_lo_360_, lean_object* v_hi_361_){
_start:
{
lean_object* v___y_363_; uint8_t v___x_373_; 
v___x_373_ = lean_nat_dec_lt(v_lo_360_, v_hi_361_);
if (v___x_373_ == 0)
{
lean_dec(v_lo_360_);
return v_as_359_;
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v_mid_376_; lean_object* v___y_378_; lean_object* v___y_384_; lean_object* v___x_389_; lean_object* v___x_390_; uint8_t v___x_391_; 
v___x_374_ = lean_nat_add(v_lo_360_, v_hi_361_);
v___x_375_ = lean_unsigned_to_nat(1u);
v_mid_376_ = lean_nat_shiftr(v___x_374_, v___x_375_);
lean_dec(v___x_374_);
v___x_389_ = lean_array_fget_borrowed(v_as_359_, v_mid_376_);
v___x_390_ = lean_array_fget_borrowed(v_as_359_, v_lo_360_);
v___x_391_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_373_, v___x_389_, v___x_390_);
if (v___x_391_ == 0)
{
v___y_384_ = v_as_359_;
goto v___jp_383_;
}
else
{
lean_object* v___x_392_; 
v___x_392_ = lean_array_fswap(v_as_359_, v_lo_360_, v_mid_376_);
v___y_384_ = v___x_392_;
goto v___jp_383_;
}
v___jp_377_:
{
lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_379_ = lean_array_fget_borrowed(v___y_378_, v_mid_376_);
v___x_380_ = lean_array_fget_borrowed(v___y_378_, v_hi_361_);
v___x_381_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_373_, v___x_379_, v___x_380_);
if (v___x_381_ == 0)
{
lean_dec(v_mid_376_);
v___y_363_ = v___y_378_;
goto v___jp_362_;
}
else
{
lean_object* v___x_382_; 
v___x_382_ = lean_array_fswap(v___y_378_, v_mid_376_, v_hi_361_);
lean_dec(v_mid_376_);
v___y_363_ = v___x_382_;
goto v___jp_362_;
}
}
v___jp_383_:
{
lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
v___x_385_ = lean_array_fget_borrowed(v___y_384_, v_hi_361_);
v___x_386_ = lean_array_fget_borrowed(v___y_384_, v_lo_360_);
v___x_387_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___lam__0(v___x_373_, v___x_385_, v___x_386_);
if (v___x_387_ == 0)
{
v___y_378_ = v___y_384_;
goto v___jp_377_;
}
else
{
lean_object* v___x_388_; 
v___x_388_ = lean_array_fswap(v___y_384_, v_lo_360_, v_hi_361_);
v___y_378_ = v___x_388_;
goto v___jp_377_;
}
}
}
v___jp_362_:
{
lean_object* v_pivot_364_; lean_object* v___x_365_; lean_object* v_fst_366_; lean_object* v_snd_367_; uint8_t v___x_368_; 
v_pivot_364_ = lean_array_fget(v___y_363_, v_hi_361_);
lean_inc_n(v_lo_360_, 2);
v___x_365_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___redArg(v_hi_361_, v_pivot_364_, v___y_363_, v_lo_360_, v_lo_360_);
lean_dec(v_pivot_364_);
v_fst_366_ = lean_ctor_get(v___x_365_, 0);
lean_inc(v_fst_366_);
v_snd_367_ = lean_ctor_get(v___x_365_, 1);
lean_inc(v_snd_367_);
lean_dec_ref(v___x_365_);
v___x_368_ = lean_nat_dec_le(v_hi_361_, v_fst_366_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_369_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v_n_358_, v_snd_367_, v_lo_360_, v_fst_366_);
v___x_370_ = lean_unsigned_to_nat(1u);
v___x_371_ = lean_nat_add(v_fst_366_, v___x_370_);
lean_dec(v_fst_366_);
v_as_359_ = v___x_369_;
v_lo_360_ = v___x_371_;
goto _start;
}
else
{
lean_dec(v_fst_366_);
lean_dec(v_lo_360_);
return v_snd_367_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg___boxed(lean_object* v_n_393_, lean_object* v_as_394_, lean_object* v_lo_395_, lean_object* v_hi_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v_n_393_, v_as_394_, v_lo_395_, v_hi_396_);
lean_dec(v_hi_396_);
lean_dec(v_n_393_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9_spec__11___redArg(lean_object* v_x_398_, lean_object* v_x_399_){
_start:
{
if (!lean_is_scalar(v_x_399_))
{
lean_object* v_key_400_; lean_object* v_value_401_; lean_object* v_tail_402_; lean_object* v___x_404_; uint8_t v_isShared_405_; uint8_t v_isSharedCheck_440_; 
v_key_400_ = lean_ctor_get(v_x_399_, 0);
v_value_401_ = lean_ctor_get(v_x_399_, 1);
v_tail_402_ = lean_ctor_get(v_x_399_, 2);
v_isSharedCheck_440_ = !lean_is_exclusive(v_x_399_);
if (v_isSharedCheck_440_ == 0)
{
v___x_404_ = v_x_399_;
v_isShared_405_ = v_isSharedCheck_440_;
goto v_resetjp_403_;
}
else
{
lean_inc(v_tail_402_);
lean_inc(v_value_401_);
lean_inc(v_key_400_);
lean_dec(v_x_399_);
v___x_404_ = lean_box(0);
v_isShared_405_ = v_isSharedCheck_440_;
goto v_resetjp_403_;
}
v_resetjp_403_:
{
lean_object* v_fst_406_; lean_object* v_snd_407_; lean_object* v___x_408_; uint64_t v___y_410_; uint64_t v___y_411_; uint64_t v___y_431_; uint8_t v___x_437_; 
v_fst_406_ = lean_ctor_get(v_key_400_, 0);
v_snd_407_ = lean_ctor_get(v_key_400_, 1);
v___x_408_ = lean_array_get_size(v_x_398_);
v___x_437_ = lean_unbox(v_fst_406_);
if (v___x_437_ == 0)
{
uint64_t v___x_438_; 
v___x_438_ = 13ULL;
v___y_431_ = v___x_438_;
goto v___jp_430_;
}
else
{
uint64_t v___x_439_; 
v___x_439_ = 11ULL;
v___y_431_ = v___x_439_;
goto v___jp_430_;
}
v___jp_409_:
{
uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; uint64_t v_fold_415_; uint64_t v___x_416_; uint64_t v___x_417_; uint64_t v___x_418_; size_t v___x_419_; size_t v___x_420_; size_t v___x_421_; size_t v___x_422_; size_t v___x_423_; lean_object* v___x_424_; lean_object* v___x_426_; 
v___x_412_ = lean_uint64_mix_hash(v___y_410_, v___y_411_);
v___x_413_ = 32ULL;
v___x_414_ = lean_uint64_shift_right(v___x_412_, v___x_413_);
v_fold_415_ = lean_uint64_xor(v___x_412_, v___x_414_);
v___x_416_ = 16ULL;
v___x_417_ = lean_uint64_shift_right(v_fold_415_, v___x_416_);
v___x_418_ = lean_uint64_xor(v_fold_415_, v___x_417_);
v___x_419_ = lean_uint64_to_usize(v___x_418_);
v___x_420_ = lean_usize_of_nat(v___x_408_);
v___x_421_ = ((size_t)1ULL);
v___x_422_ = lean_usize_sub(v___x_420_, v___x_421_);
v___x_423_ = lean_usize_land(v___x_419_, v___x_422_);
v___x_424_ = lean_array_uget_borrowed(v_x_398_, v___x_423_);
lean_inc(v___x_424_);
if (v_isShared_405_ == 0)
{
lean_ctor_set(v___x_404_, 2, v___x_424_);
v___x_426_ = v___x_404_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v_key_400_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_value_401_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v___x_424_);
v___x_426_ = v_reuseFailAlloc_429_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
lean_object* v___x_427_; 
v___x_427_ = lean_array_uset(v_x_398_, v___x_423_, v___x_426_);
v_x_398_ = v___x_427_;
v_x_399_ = v_tail_402_;
goto _start;
}
}
v___jp_430_:
{
if (!lean_is_scalar(v_snd_407_))
{
lean_object* v_val_433_; uint64_t v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; 
v_val_433_ = lean_ctor_get(v_snd_407_, 0);
v___x_434_ = l_String_instHashableRaw_hash(v_val_433_);
v___x_435_ = 13ULL;
v___x_436_ = lean_uint64_mix_hash(v___x_434_, v___x_435_);
v___y_410_ = v___y_431_;
v___y_411_ = v___x_436_;
goto v___jp_409_;
}
else
{
uint64_t v___x_432_; 
v___x_432_ = 11ULL;
v___y_410_ = v___y_431_;
v___y_411_ = v___x_432_;
goto v___jp_409_;
}
}
}
}
else
{
return v_x_398_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9___redArg(lean_object* v_i_441_, lean_object* v_source_442_, lean_object* v_target_443_){
_start:
{
lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_444_ = lean_array_get_size(v_source_442_);
v___x_445_ = lean_nat_dec_lt(v_i_441_, v___x_444_);
if (v___x_445_ == 0)
{
lean_dec_ref(v_source_442_);
lean_dec(v_i_441_);
return v_target_443_;
}
else
{
lean_object* v_xs_446_; lean_object* v_es_447_; lean_object* v___x_448_; lean_object* v_source_449_; lean_object* v_target_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v_xs_446_ = lean_ensure_exclusive_array(v_source_442_);
v_es_447_ = lean_array_fget_borrowed(v_xs_446_, v_i_441_);
v___x_448_ = lean_box(0);
v_source_449_ = lean_array_fset_exclusive_no_dec(v_xs_446_, v_i_441_, v___x_448_);
v_target_450_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9_spec__11___redArg(v_target_443_, v_es_447_);
v___x_451_ = lean_unsigned_to_nat(1u);
v___x_452_ = lean_nat_add(v_i_441_, v___x_451_);
lean_dec(v_i_441_);
v_i_441_ = v___x_452_;
v_source_442_ = v_source_449_;
v_target_443_ = v_target_450_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5___redArg(lean_object* v_data_454_){
_start:
{
lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_nbuckets_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_455_ = lean_array_get_size(v_data_454_);
v___x_456_ = lean_unsigned_to_nat(2u);
v_nbuckets_457_ = lean_nat_mul(v___x_455_, v___x_456_);
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = lean_box(0);
v___x_460_ = lean_mk_array(v_nbuckets_457_, v___x_459_);
v___x_461_ = lean_array_propagate_mark(v_data_454_, v___x_460_);
v___x_462_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9___redArg(v___x_458_, v_data_454_, v___x_461_);
return v___x_462_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4_spec__7(lean_object* v_x_463_, lean_object* v_x_464_){
_start:
{
if (!lean_is_scalar(v_x_463_))
{
if (!lean_is_scalar(v_x_464_))
{
lean_object* v_val_468_; lean_object* v_val_469_; uint8_t v_decide_470_; 
v_val_468_ = lean_ctor_get(v_x_463_, 0);
v_val_469_ = lean_ctor_get(v_x_464_, 0);
v_decide_470_ = lean_nat_dec_eq(v_val_468_, v_val_469_);
return v_decide_470_;
}
else
{
uint8_t v___x_467_; 
v___x_467_ = 0;
return v___x_467_;
}
}
else
{
if (!lean_is_scalar(v_x_464_))
{
uint8_t v___x_466_; 
v___x_466_ = 0;
return v___x_466_;
}
else
{
uint8_t v___x_465_; 
v___x_465_ = 1;
return v___x_465_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4_spec__7___boxed(lean_object* v_x_471_, lean_object* v_x_472_){
_start:
{
uint8_t v_res_473_; lean_object* v_r_474_; 
v_res_473_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4_spec__7(v_x_471_, v_x_472_);
lean_dec(v_x_472_);
lean_dec(v_x_471_);
v_r_474_ = lean_box(v_res_473_);
return v_r_474_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg(lean_object* v_a_475_, lean_object* v_x_476_){
_start:
{
if (!lean_is_scalar(v_x_476_))
{
lean_object* v_key_478_; lean_object* v_tail_479_; lean_object* v_fst_480_; lean_object* v_snd_481_; lean_object* v_fst_482_; lean_object* v_snd_483_; uint8_t v___x_487_; 
v_key_478_ = lean_ctor_get(v_x_476_, 0);
v_tail_479_ = lean_ctor_get(v_x_476_, 2);
v_fst_480_ = lean_ctor_get(v_key_478_, 0);
v_snd_481_ = lean_ctor_get(v_key_478_, 1);
v_fst_482_ = lean_ctor_get(v_a_475_, 0);
v_snd_483_ = lean_ctor_get(v_a_475_, 1);
v___x_487_ = lean_unbox(v_fst_482_);
if (v___x_487_ == 0)
{
uint8_t v___x_488_; 
v___x_488_ = lean_unbox(v_fst_480_);
if (v___x_488_ == 0)
{
goto v___jp_484_;
}
else
{
v_x_476_ = v_tail_479_;
goto _start;
}
}
else
{
uint8_t v___x_490_; 
v___x_490_ = lean_unbox(v_fst_480_);
if (v___x_490_ == 0)
{
v_x_476_ = v_tail_479_;
goto _start;
}
else
{
goto v___jp_484_;
}
}
v___jp_484_:
{
uint8_t v___x_485_; 
v___x_485_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4_spec__7(v_snd_481_, v_snd_483_);
if (v___x_485_ == 0)
{
v_x_476_ = v_tail_479_;
goto _start;
}
else
{
return v___x_485_;
}
}
}
else
{
uint8_t v___x_477_; 
v___x_477_ = 0;
return v___x_477_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_a_492_, lean_object* v_x_493_){
_start:
{
uint8_t v_res_494_; lean_object* v_r_495_; 
v_res_494_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg(v_a_492_, v_x_493_);
lean_dec(v_x_493_);
lean_dec_ref(v_a_492_);
v_r_495_ = lean_box(v_res_494_);
return v_r_495_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0(lean_object* v_a_498_, lean_object* v_x_499_){
_start:
{
lean_object* v___y_501_; 
if (!lean_is_scalar(v_x_499_))
{
lean_object* v_val_505_; 
v_val_505_ = lean_ctor_get(v_x_499_, 0);
lean_inc(v_val_505_);
lean_dec_ref_known(v_x_499_, 1);
v___y_501_ = v_val_505_;
goto v___jp_500_;
}
else
{
lean_object* v___x_504_; 
v___x_504_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0___closed__0));
v___y_501_ = v___x_504_;
goto v___jp_500_;
}
v___jp_500_:
{
lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_502_ = lean_array_push(v___y_501_, v_a_498_);
v___x_503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
return v___x_503_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg(lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_x_508_){
_start:
{
if (!lean_is_scalar(v_x_508_))
{
lean_object* v_key_513_; lean_object* v_value_514_; lean_object* v_tail_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_537_; 
v_key_513_ = lean_ctor_get(v_x_508_, 0);
v_value_514_ = lean_ctor_get(v_x_508_, 1);
v_tail_515_ = lean_ctor_get(v_x_508_, 2);
v_isSharedCheck_537_ = !lean_is_exclusive(v_x_508_);
if (v_isSharedCheck_537_ == 0)
{
v___x_517_ = v_x_508_;
v_isShared_518_ = v_isSharedCheck_537_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_tail_515_);
lean_inc(v_value_514_);
lean_inc(v_key_513_);
lean_dec(v_x_508_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_537_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
lean_object* v_fst_524_; lean_object* v_snd_525_; lean_object* v_fst_526_; lean_object* v_snd_527_; uint8_t v___x_534_; 
v_fst_524_ = lean_ctor_get(v_key_513_, 0);
v_snd_525_ = lean_ctor_get(v_key_513_, 1);
v_fst_526_ = lean_ctor_get(v_a_507_, 0);
v_snd_527_ = lean_ctor_get(v_a_507_, 1);
v___x_534_ = lean_unbox(v_fst_526_);
if (v___x_534_ == 0)
{
uint8_t v___x_535_; 
v___x_535_ = lean_unbox(v_fst_524_);
if (v___x_535_ == 0)
{
goto v___jp_528_;
}
else
{
goto v___jp_519_;
}
}
else
{
uint8_t v___x_536_; 
v___x_536_ = lean_unbox(v_fst_524_);
if (v___x_536_ == 0)
{
goto v___jp_519_;
}
else
{
goto v___jp_528_;
}
}
v___jp_519_:
{
lean_object* v_tail_520_; lean_object* v___x_522_; 
v_tail_520_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg(v_a_506_, v_a_507_, v_tail_515_);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 2, v_tail_520_);
v___x_522_ = v___x_517_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v_key_513_);
lean_ctor_set(v_reuseFailAlloc_523_, 1, v_value_514_);
lean_ctor_set(v_reuseFailAlloc_523_, 2, v_tail_520_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
return v___x_522_;
}
}
v___jp_528_:
{
uint8_t v___x_529_; 
v___x_529_ = l_instBEqOption_beq___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4_spec__7(v_snd_525_, v_snd_527_);
if (v___x_529_ == 0)
{
goto v___jp_519_;
}
else
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v_val_532_; lean_object* v___x_533_; 
lean_del_object(v___x_517_);
lean_dec(v_key_513_);
v___x_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_530_, 0, v_value_514_);
v___x_531_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0(v_a_506_, v___x_530_);
v_val_532_ = lean_ctor_get(v___x_531_, 0);
lean_inc(v_val_532_);
lean_dec(v___x_531_);
v___x_533_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_533_, 0, v_a_507_);
lean_ctor_set(v___x_533_, 1, v_val_532_);
lean_ctor_set(v___x_533_, 2, v_tail_515_);
return v___x_533_;
}
}
}
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v_val_511_; lean_object* v___x_512_; 
v___x_509_ = lean_box(0);
v___x_510_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0(v_a_506_, v___x_509_);
v_val_511_ = lean_ctor_get(v___x_510_, 0);
lean_inc(v_val_511_);
lean_dec(v___x_510_);
v___x_512_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_512_, 0, v_a_507_);
lean_ctor_set(v___x_512_, 1, v_val_511_);
lean_ctor_set(v___x_512_, 2, v_x_508_);
return v___x_512_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(lean_object* v_a_538_, lean_object* v_m_539_, lean_object* v_a_540_){
_start:
{
size_t v___y_542_; lean_object* v___y_543_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v_size_548_; lean_object* v_buckets_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_608_; 
v_size_548_ = lean_ctor_get(v_m_539_, 0);
v_buckets_549_ = lean_ctor_get(v_m_539_, 1);
v_isSharedCheck_608_ = !lean_is_exclusive(v_m_539_);
if (v_isSharedCheck_608_ == 0)
{
v___x_551_ = v_m_539_;
v_isShared_552_ = v_isSharedCheck_608_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_buckets_549_);
lean_inc(v_size_548_);
lean_dec(v_m_539_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_608_;
goto v_resetjp_550_;
}
v___jp_541_:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = lean_array_uset(v___y_544_, v___y_542_, v___y_543_);
v___x_547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_547_, 0, v___y_545_);
lean_ctor_set(v___x_547_, 1, v___x_546_);
return v___x_547_;
}
v_resetjp_550_:
{
lean_object* v_fst_553_; lean_object* v_snd_554_; lean_object* v___x_555_; uint64_t v___y_557_; uint64_t v___y_558_; uint64_t v___y_599_; uint8_t v___x_605_; 
v_fst_553_ = lean_ctor_get(v_a_540_, 0);
v_snd_554_ = lean_ctor_get(v_a_540_, 1);
v___x_555_ = lean_array_get_size(v_buckets_549_);
v___x_605_ = lean_unbox(v_fst_553_);
if (v___x_605_ == 0)
{
uint64_t v___x_606_; 
v___x_606_ = 13ULL;
v___y_599_ = v___x_606_;
goto v___jp_598_;
}
else
{
uint64_t v___x_607_; 
v___x_607_ = 11ULL;
v___y_599_ = v___x_607_;
goto v___jp_598_;
}
v___jp_556_:
{
uint64_t v___x_559_; uint64_t v___x_560_; uint64_t v___x_561_; uint64_t v_fold_562_; uint64_t v___x_563_; uint64_t v___x_564_; uint64_t v___x_565_; size_t v___x_566_; size_t v___x_567_; size_t v___x_568_; size_t v___x_569_; size_t v___x_570_; lean_object* v_bkt_571_; uint8_t v___x_572_; 
v___x_559_ = lean_uint64_mix_hash(v___y_557_, v___y_558_);
v___x_560_ = 32ULL;
v___x_561_ = lean_uint64_shift_right(v___x_559_, v___x_560_);
v_fold_562_ = lean_uint64_xor(v___x_559_, v___x_561_);
v___x_563_ = 16ULL;
v___x_564_ = lean_uint64_shift_right(v_fold_562_, v___x_563_);
v___x_565_ = lean_uint64_xor(v_fold_562_, v___x_564_);
v___x_566_ = lean_uint64_to_usize(v___x_565_);
v___x_567_ = lean_usize_of_nat(v___x_555_);
v___x_568_ = ((size_t)1ULL);
v___x_569_ = lean_usize_sub(v___x_567_, v___x_568_);
v___x_570_ = lean_usize_land(v___x_566_, v___x_569_);
v_bkt_571_ = lean_array_uget_borrowed(v_buckets_549_, v___x_570_);
v___x_572_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg(v_a_540_, v_bkt_571_);
if (v___x_572_ == 0)
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v_size_x27_576_; lean_object* v___x_577_; lean_object* v_buckets_x27_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; uint8_t v___x_584_; 
v___x_573_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg___lam__0___closed__0));
v___x_574_ = lean_array_push(v___x_573_, v_a_538_);
v___x_575_ = lean_unsigned_to_nat(1u);
v_size_x27_576_ = lean_nat_add(v_size_548_, v___x_575_);
lean_dec(v_size_548_);
lean_inc(v_bkt_571_);
v___x_577_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_577_, 0, v_a_540_);
lean_ctor_set(v___x_577_, 1, v___x_574_);
lean_ctor_set(v___x_577_, 2, v_bkt_571_);
v_buckets_x27_578_ = lean_array_uset(v_buckets_549_, v___x_570_, v___x_577_);
v___x_579_ = lean_unsigned_to_nat(4u);
v___x_580_ = lean_nat_mul(v_size_x27_576_, v___x_579_);
v___x_581_ = lean_unsigned_to_nat(3u);
v___x_582_ = lean_nat_div(v___x_580_, v___x_581_);
lean_dec(v___x_580_);
v___x_583_ = lean_array_get_size(v_buckets_x27_578_);
v___x_584_ = lean_nat_dec_le(v___x_582_, v___x_583_);
lean_dec(v___x_582_);
if (v___x_584_ == 0)
{
lean_object* v_val_585_; lean_object* v___x_587_; 
v_val_585_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5___redArg(v_buckets_x27_578_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 1, v_val_585_);
lean_ctor_set(v___x_551_, 0, v_size_x27_576_);
v___x_587_ = v___x_551_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v_size_x27_576_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_val_585_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
else
{
lean_object* v___x_590_; 
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 1, v_buckets_x27_578_);
lean_ctor_set(v___x_551_, 0, v_size_x27_576_);
v___x_590_ = v___x_551_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_size_x27_576_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_buckets_x27_578_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
else
{
lean_object* v___x_592_; lean_object* v_buckets_x27_593_; lean_object* v_bkt_x27_594_; uint8_t v___x_595_; 
lean_inc(v_bkt_571_);
lean_del_object(v___x_551_);
v___x_592_ = lean_box(0);
v_buckets_x27_593_ = lean_array_uset(v_buckets_549_, v___x_570_, v___x_592_);
lean_inc_ref(v_a_540_);
v_bkt_x27_594_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg(v_a_538_, v_a_540_, v_bkt_571_);
v___x_595_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg(v_a_540_, v_bkt_x27_594_);
lean_dec_ref(v_a_540_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = lean_unsigned_to_nat(1u);
v___x_597_ = lean_nat_sub(v_size_548_, v___x_596_);
lean_dec(v_size_548_);
v___y_542_ = v___x_570_;
v___y_543_ = v_bkt_x27_594_;
v___y_544_ = v_buckets_x27_593_;
v___y_545_ = v___x_597_;
goto v___jp_541_;
}
else
{
v___y_542_ = v___x_570_;
v___y_543_ = v_bkt_x27_594_;
v___y_544_ = v_buckets_x27_593_;
v___y_545_ = v_size_548_;
goto v___jp_541_;
}
}
}
v___jp_598_:
{
if (!lean_is_scalar(v_snd_554_))
{
lean_object* v_val_601_; uint64_t v___x_602_; uint64_t v___x_603_; uint64_t v___x_604_; 
v_val_601_ = lean_ctor_get(v_snd_554_, 0);
v___x_602_ = l_String_instHashableRaw_hash(v_val_601_);
v___x_603_ = 13ULL;
v___x_604_ = lean_uint64_mix_hash(v___x_602_, v___x_603_);
v___y_557_ = v___y_599_;
v___y_558_ = v___x_604_;
goto v___jp_556_;
}
else
{
uint64_t v___x_600_; 
v___x_600_ = 11ULL;
v___y_557_ = v___y_599_;
v___y_558_ = v___x_600_;
goto v___jp_556_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___redArg(lean_object* v_key_609_, lean_object* v_as_610_, size_t v_sz_611_, size_t v_i_612_, lean_object* v_b_613_){
_start:
{
uint8_t v___x_614_; 
v___x_614_ = lean_usize_dec_lt(v_i_612_, v_sz_611_);
if (v___x_614_ == 0)
{
lean_dec_ref(v_key_609_);
return v_b_613_;
}
else
{
lean_object* v_a_615_; lean_object* v___x_616_; lean_object* v___x_617_; size_t v___x_618_; size_t v___x_619_; 
v_a_615_ = lean_array_uget_borrowed(v_as_610_, v_i_612_);
lean_inc_ref(v_key_609_);
lean_inc_n(v_a_615_, 2);
v___x_616_ = lean_apply_1(v_key_609_, v_a_615_);
v___x_617_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(v_a_615_, v_b_613_, v___x_616_);
v___x_618_ = ((size_t)1ULL);
v___x_619_ = lean_usize_add(v_i_612_, v___x_618_);
v_i_612_ = v___x_619_;
v_b_613_ = v___x_617_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___redArg___boxed(lean_object* v_key_621_, lean_object* v_as_622_, lean_object* v_sz_623_, lean_object* v_i_624_, lean_object* v_b_625_){
_start:
{
size_t v_sz_boxed_626_; size_t v_i_boxed_627_; lean_object* v_res_628_; 
v_sz_boxed_626_ = lean_unbox_usize(v_sz_623_);
lean_dec(v_sz_623_);
v_i_boxed_627_ = lean_unbox_usize(v_i_624_);
lean_dec(v_i_624_);
v_res_628_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___redArg(v_key_621_, v_as_622_, v_sz_boxed_626_, v_i_boxed_627_, v_b_625_);
lean_dec_ref(v_as_622_);
return v_res_628_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_629_ = lean_box(0);
v___x_630_ = lean_unsigned_to_nat(16u);
v___x_631_ = lean_mk_array(v___x_630_, v___x_629_);
return v___x_631_;
}
}
static lean_object* _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v_groups_634_; 
v___x_632_ = lean_obj_once(&l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0, &l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0_once, _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__0);
v___x_633_ = lean_unsigned_to_nat(0u);
v_groups_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_groups_634_, 0, v___x_633_);
lean_ctor_set(v_groups_634_, 1, v___x_632_);
return v_groups_634_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(lean_object* v_key_635_, lean_object* v_xs_636_){
_start:
{
lean_object* v_groups_637_; size_t v_sz_638_; size_t v___x_639_; lean_object* v___x_640_; 
v_groups_637_ = lean_obj_once(&l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1, &l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1_once, _init_l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___closed__1);
v_sz_638_ = lean_array_size(v_xs_636_);
v___x_639_ = ((size_t)0ULL);
v___x_640_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___redArg(v_key_635_, v_xs_636_, v_sz_638_, v___x_639_, v_groups_637_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg___boxed(lean_object* v_key_641_, lean_object* v_xs_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(v_key_641_, v_xs_642_);
lean_dec_ref(v_xs_642_);
return v_res_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(lean_object* v_items_645_){
_start:
{
lean_object* v___y_647_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v___y_654_; lean_object* v___y_655_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___y_664_; lean_object* v___f_671_; lean_object* v_partitions_672_; lean_object* v_size_673_; lean_object* v_buckets_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v___f_671_ = ((lean_object*)(l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___closed__0));
v_partitions_672_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(v___f_671_, v_items_645_);
v_size_673_ = lean_ctor_get(v_partitions_672_, 0);
lean_inc(v_size_673_);
v_buckets_674_ = lean_ctor_get(v_partitions_672_, 1);
lean_inc_ref(v_buckets_674_);
lean_dec_ref(v_partitions_672_);
v___x_675_ = lean_mk_empty_array_with_capacity(v_size_673_);
lean_dec(v_size_673_);
v___x_676_ = lean_unsigned_to_nat(0u);
v___x_677_ = lean_array_get_size(v_buckets_674_);
v___x_678_ = lean_nat_dec_lt(v___x_676_, v___x_677_);
if (v___x_678_ == 0)
{
lean_dec_ref(v_buckets_674_);
v___y_664_ = v___x_675_;
goto v___jp_663_;
}
else
{
size_t v___x_679_; size_t v___x_680_; lean_object* v___x_681_; 
v___x_679_ = ((size_t)0ULL);
v___x_680_ = lean_usize_of_nat(v___x_677_);
v___x_681_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__4(v_buckets_674_, v___x_679_, v___x_680_, v___x_675_);
lean_dec_ref(v_buckets_674_);
v___y_664_ = v___x_681_;
goto v___jp_663_;
}
v___jp_646_:
{
size_t v_sz_648_; size_t v___x_649_; lean_object* v___x_650_; 
v_sz_648_ = lean_array_size(v___y_647_);
v___x_649_ = ((size_t)0ULL);
v___x_650_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__0(v_sz_648_, v___x_649_, v___y_647_);
return v___x_650_;
}
v___jp_651_:
{
lean_object* v___x_656_; 
v___x_656_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v___y_653_, v___y_654_, v___y_652_, v___y_655_);
lean_dec(v___y_655_);
lean_dec(v___y_653_);
v___y_647_ = v___x_656_;
goto v___jp_646_;
}
v___jp_657_:
{
uint8_t v___x_662_; 
v___x_662_ = lean_nat_dec_le(v___y_661_, v___y_658_);
if (v___x_662_ == 0)
{
lean_dec(v___y_658_);
lean_inc(v___y_661_);
v___y_652_ = v___y_661_;
v___y_653_ = v___y_659_;
v___y_654_ = v___y_660_;
v___y_655_ = v___y_661_;
goto v___jp_651_;
}
else
{
v___y_652_ = v___y_661_;
v___y_653_ = v___y_659_;
v___y_654_ = v___y_660_;
v___y_655_ = v___y_658_;
goto v___jp_651_;
}
}
v___jp_663_:
{
lean_object* v___x_665_; lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_665_ = lean_array_get_size(v___y_664_);
v___x_666_ = lean_unsigned_to_nat(0u);
v___x_667_ = lean_nat_dec_eq(v___x_665_, v___x_666_);
if (v___x_667_ == 0)
{
lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_668_ = lean_unsigned_to_nat(1u);
v___x_669_ = lean_nat_sub(v___x_665_, v___x_668_);
v___x_670_ = lean_nat_dec_le(v___x_666_, v___x_669_);
if (v___x_670_ == 0)
{
lean_inc(v___x_669_);
v___y_658_ = v___x_669_;
v___y_659_ = v___x_665_;
v___y_660_ = v___y_664_;
v___y_661_ = v___x_669_;
goto v___jp_657_;
}
else
{
v___y_658_ = v___x_669_;
v___y_659_ = v___x_665_;
v___y_660_ = v___y_664_;
v___y_661_ = v___x_666_;
goto v___jp_657_;
}
}
else
{
v___y_647_ = v___y_664_;
goto v___jp_646_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions___boxed(lean_object* v_items_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(v_items_682_);
lean_dec_ref(v_items_682_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1(lean_object* v_n_684_, lean_object* v_as_685_, lean_object* v_lo_686_, lean_object* v_hi_687_, lean_object* v_w_688_, lean_object* v_hlo_689_, lean_object* v_hhi_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___redArg(v_n_684_, v_as_685_, v_lo_686_, v_hi_687_);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1___boxed(lean_object* v_n_692_, lean_object* v_as_693_, lean_object* v_lo_694_, lean_object* v_hi_695_, lean_object* v_w_696_, lean_object* v_hlo_697_, lean_object* v_hhi_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1(v_n_692_, v_as_693_, v_lo_694_, v_hi_695_, v_w_696_, v_hlo_697_, v_hhi_698_);
lean_dec(v_hi_695_);
lean_dec(v_n_692_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2(lean_object* v_00_u03b2_700_, lean_object* v_key_701_, lean_object* v_xs_702_){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___redArg(v_key_701_, v_xs_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2___boxed(lean_object* v_00_u03b2_704_, lean_object* v_key_705_, lean_object* v_xs_706_){
_start:
{
lean_object* v_res_707_; 
v_res_707_ = l_Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2(v_00_u03b2_704_, v_key_705_, v_xs_706_);
lean_dec_ref(v_xs_706_);
return v_res_707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1(lean_object* v_n_708_, lean_object* v_lo_709_, lean_object* v_hi_710_, lean_object* v_hhi_711_, lean_object* v_pivot_712_, lean_object* v_as_713_, lean_object* v_i_714_, lean_object* v_k_715_, lean_object* v_ilo_716_, lean_object* v_ik_717_, lean_object* v_w_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___redArg(v_hi_710_, v_pivot_712_, v_as_713_, v_i_714_, v_k_715_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1___boxed(lean_object* v_n_720_, lean_object* v_lo_721_, lean_object* v_hi_722_, lean_object* v_hhi_723_, lean_object* v_pivot_724_, lean_object* v_as_725_, lean_object* v_i_726_, lean_object* v_k_727_, lean_object* v_ilo_728_, lean_object* v_ik_729_, lean_object* v_w_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__1_spec__1(v_n_720_, v_lo_721_, v_hi_722_, v_hhi_723_, v_pivot_724_, v_as_725_, v_i_726_, v_k_727_, v_ilo_728_, v_ik_729_, v_w_730_);
lean_dec_ref(v_pivot_724_);
lean_dec(v_hi_722_);
lean_dec(v_lo_721_);
lean_dec(v_n_720_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3(lean_object* v_00_u03b2_732_, lean_object* v_a_733_, lean_object* v_m_734_, lean_object* v_a_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3___redArg(v_a_733_, v_m_734_, v_a_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4(lean_object* v_00_u03b2_737_, lean_object* v_key_738_, lean_object* v_as_739_, size_t v_sz_740_, size_t v_i_741_, lean_object* v_b_742_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___redArg(v_key_738_, v_as_739_, v_sz_740_, v_i_741_, v_b_742_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4___boxed(lean_object* v_00_u03b2_744_, lean_object* v_key_745_, lean_object* v_as_746_, lean_object* v_sz_747_, lean_object* v_i_748_, lean_object* v_b_749_){
_start:
{
size_t v_sz_boxed_750_; size_t v_i_boxed_751_; lean_object* v_res_752_; 
v_sz_boxed_750_ = lean_unbox_usize(v_sz_747_);
lean_dec(v_sz_747_);
v_i_boxed_751_ = lean_unbox_usize(v_i_748_);
lean_dec(v_i_748_);
v_res_752_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__4(v_00_u03b2_744_, v_key_745_, v_as_746_, v_sz_boxed_750_, v_i_boxed_751_, v_b_749_);
lean_dec_ref(v_as_746_);
return v_res_752_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_753_, lean_object* v_a_754_, lean_object* v_x_755_){
_start:
{
uint8_t v___x_756_; 
v___x_756_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___redArg(v_a_754_, v_x_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b2_757_, lean_object* v_a_758_, lean_object* v_x_759_){
_start:
{
uint8_t v_res_760_; lean_object* v_r_761_; 
v_res_760_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__4(v_00_u03b2_757_, v_a_758_, v_x_759_);
lean_dec(v_x_759_);
lean_dec_ref(v_a_758_);
v_r_761_ = lean_box(v_res_760_);
return v_r_761_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_762_, lean_object* v_data_763_){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5___redArg(v_data_763_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_x_768_){
_start:
{
lean_object* v___x_769_; 
v___x_769_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__6___redArg(v_a_766_, v_a_767_, v_x_768_);
return v___x_769_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_770_, lean_object* v_i_771_, lean_object* v_source_772_, lean_object* v_target_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9___redArg(v_i_771_, v_source_772_, v_target_773_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9_spec__11(lean_object* v_00_u03b2_775_, lean_object* v_x_776_, lean_object* v_x_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00Array_groupByKey___at___00__private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions_spec__2_spec__3_spec__5_spec__9_spec__11___redArg(v_x_776_, v_x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_Completion_findPrioritizedCompletionPartitionsAt(lean_object* v_fileMap_779_, lean_object* v_hoverPos_780_, lean_object* v_cmdStx_781_, lean_object* v_infoTree_782_){
_start:
{
lean_object* v___x_783_; lean_object* v_fst_784_; lean_object* v_snd_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_795_; 
v___x_783_ = l_Lean_Server_Completion_findCompletionInfosAt(v_fileMap_779_, v_hoverPos_780_, v_cmdStx_781_, v_infoTree_782_);
v_fst_784_ = lean_ctor_get(v___x_783_, 0);
v_snd_785_ = lean_ctor_get(v___x_783_, 1);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_783_);
if (v_isSharedCheck_795_ == 0)
{
v___x_787_ = v___x_783_;
v_isShared_788_ = v_isSharedCheck_795_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_snd_785_);
lean_inc(v_fst_784_);
lean_dec(v___x_783_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_795_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v_partitions_791_; lean_object* v___x_793_; 
v___x_789_ = lean_unsigned_to_nat(0u);
v___x_790_ = l_Array_zipIdx___redArg(v_fst_784_, v___x_789_);
v_partitions_791_ = l___private_Lean_Server_Completion_CompletionInfoSelection_0__Lean_Server_Completion_computePrioritizedCompletionPartitions(v___x_790_);
lean_dec_ref(v___x_790_);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v_partitions_791_);
v___x_793_ = v___x_787_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_partitions_791_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_snd_785_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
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
