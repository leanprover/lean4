// Lean compiler output
// Module: Lean.Meta.Tactic.FunIndCollect
// Imports: public import Lean.Meta.Tactic.Util public import Lean.Meta.Tactic.FunIndInfo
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
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Lean_mkPtrSet___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_filter(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Meta_FunInd_instHashableCall_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_instHashableCall_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_FunInd_instHashableCall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_FunInd_instHashableCall_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_FunInd_instHashableCall___closed__0 = (const lean_object*)&l_Lean_Meta_FunInd_instHashableCall___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_FunInd_instHashableCall = (const lean_object*)&l_Lean_Meta_FunInd_instHashableCall___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_FunInd_instBEqCall_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_instBEqCall_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_FunInd_instBEqCall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_FunInd_instBEqCall_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_FunInd_instBEqCall___closed__0 = (const lean_object*)&l_Lean_Meta_FunInd_instBEqCall___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_FunInd_instBEqCall = (const lean_object*)&l_Lean_Meta_FunInd_instBEqCall___closed__0_value;
static const lean_array_object l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__0 = (const lean_object*)&l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__0_value;
static lean_once_cell_t l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__1;
static lean_once_cell_t l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__2;
static lean_once_cell_t l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls;
LEAN_EXPORT uint8_t l_Lean_Meta_FunInd_SeenCalls_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_isEmpty___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_SeenCalls_push(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_push___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_FunInd_SeenCalls_uniques___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_uniques___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_FunInd_SeenCalls_uniques___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_FunInd_SeenCalls_uniques___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_uniques(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_uniques___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_saveFunInd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_saveFunInd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_saveFunInd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_saveFunInd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_visitApp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_visitApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_FunInd_Collector_visit_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_FunInd_Collector_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_main___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_main___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_FunInd_Collector_main___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_FunInd_Collector_main___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_collect_unsafe__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_collect_unsafe__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_collect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_collect___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Meta_FunInd_instHashableCall_hash(lean_object* v_t_1_){
_start:
{
lean_object* v_expr_2_; lean_object* v_relevantArgs_3_; uint64_t v___x_4_; uint64_t v___x_5_; uint64_t v___x_6_; 
v_expr_2_ = lean_ctor_get(v_t_1_, 0);
v_relevantArgs_3_ = lean_ctor_get(v_t_1_, 1);
v___x_4_ = l_Lean_Expr_hash(v_expr_2_);
v___x_5_ = l_Lean_Expr_hash(v_relevantArgs_3_);
v___x_6_ = lean_uint64_mix_hash(v___x_4_, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_instHashableCall_hash___boxed(lean_object* v_t_7_){
_start:
{
uint64_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_Lean_Meta_FunInd_instHashableCall_hash(v_t_7_);
lean_dec_ref(v_t_7_);
v_r_9_ = lean_box_uint64(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_FunInd_instBEqCall_beq(lean_object* v_x_12_, lean_object* v_x_13_){
_start:
{
lean_object* v_expr_14_; lean_object* v_relevantArgs_15_; lean_object* v_expr_16_; lean_object* v_relevantArgs_17_; uint8_t v___x_18_; 
v_expr_14_ = lean_ctor_get(v_x_12_, 0);
v_relevantArgs_15_ = lean_ctor_get(v_x_12_, 1);
v_expr_16_ = lean_ctor_get(v_x_13_, 0);
v_relevantArgs_17_ = lean_ctor_get(v_x_13_, 1);
v___x_18_ = lean_expr_eqv(v_expr_14_, v_expr_16_);
if (v___x_18_ == 0)
{
return v___x_18_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = lean_expr_eqv(v_relevantArgs_15_, v_relevantArgs_17_);
return v___x_19_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_instBEqCall_beq___boxed(lean_object* v_x_20_, lean_object* v_x_21_){
_start:
{
uint8_t v_res_22_; lean_object* v_r_23_; 
v_res_22_ = l_Lean_Meta_FunInd_instBEqCall_beq(v_x_20_, v_x_21_);
lean_dec_ref(v_x_21_);
lean_dec_ref(v_x_20_);
v_r_23_ = lean_box(v_res_22_);
return v_r_23_;
}
}
static lean_object* _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__1(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_28_ = lean_box(0);
v___x_29_ = lean_unsigned_to_nat(16u);
v___x_30_ = lean_mk_array(v___x_29_, v___x_28_);
return v___x_30_;
}
}
static lean_object* _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__2(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_obj_once(&l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__1, &l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__1_once, _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__1);
v___x_32_ = lean_unsigned_to_nat(0u);
v___x_33_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_31_);
return v___x_33_;
}
}
static lean_object* _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_obj_once(&l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__2, &l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__2_once, _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__2);
v___x_35_ = ((lean_object*)(l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__0));
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v___x_34_);
return v___x_36_;
}
}
static lean_object* _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls(void){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_obj_once(&l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3, &l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3_once, _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3);
return v___x_37_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_FunInd_SeenCalls_isEmpty(lean_object* v_sc_38_){
_start:
{
lean_object* v_calls_39_; lean_object* v___x_40_; lean_object* v___x_41_; uint8_t v___x_42_; 
v_calls_39_ = lean_ctor_get(v_sc_38_, 0);
v___x_40_ = lean_array_get_size(v_calls_39_);
v___x_41_ = lean_unsigned_to_nat(0u);
v___x_42_ = lean_nat_dec_eq(v___x_40_, v___x_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_isEmpty___boxed(lean_object* v_sc_43_){
_start:
{
uint8_t v_res_44_; lean_object* v_r_45_; 
v_res_44_ = l_Lean_Meta_FunInd_SeenCalls_isEmpty(v_sc_43_);
lean_dec_ref(v_sc_43_);
v_r_45_ = lean_box(v_res_44_);
return v_r_45_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___redArg(lean_object* v_xs_46_, lean_object* v_ys_47_, lean_object* v_x_48_){
_start:
{
lean_object* v_zero_49_; uint8_t v_isZero_50_; 
v_zero_49_ = lean_unsigned_to_nat(0u);
v_isZero_50_ = lean_nat_dec_eq(v_x_48_, v_zero_49_);
if (v_isZero_50_ == 1)
{
lean_dec(v_x_48_);
return v_isZero_50_;
}
else
{
lean_object* v_one_51_; lean_object* v_n_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v_one_51_ = lean_unsigned_to_nat(1u);
v_n_52_ = lean_nat_sub(v_x_48_, v_one_51_);
lean_dec(v_x_48_);
v___x_53_ = lean_array_fget_borrowed(v_xs_46_, v_n_52_);
v___x_54_ = lean_array_fget_borrowed(v_ys_47_, v_n_52_);
v___x_55_ = lean_expr_eqv(v___x_53_, v___x_54_);
if (v___x_55_ == 0)
{
lean_dec(v_n_52_);
return v___x_55_;
}
else
{
v_x_48_ = v_n_52_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_xs_57_, lean_object* v_ys_58_, lean_object* v_x_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___redArg(v_xs_57_, v_ys_58_, v_x_59_);
lean_dec_ref(v_ys_58_);
lean_dec_ref(v_xs_57_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg(lean_object* v_a_62_, lean_object* v_x_63_){
_start:
{
if (!lean_is_scalar(v_x_63_))
{
lean_object* v_key_65_; lean_object* v_tail_66_; lean_object* v_fst_67_; lean_object* v_snd_68_; lean_object* v_fst_69_; lean_object* v_snd_70_; uint8_t v___x_71_; 
v_key_65_ = lean_ctor_get(v_x_63_, 0);
v_tail_66_ = lean_ctor_get(v_x_63_, 2);
v_fst_67_ = lean_ctor_get(v_key_65_, 0);
v_snd_68_ = lean_ctor_get(v_key_65_, 1);
v_fst_69_ = lean_ctor_get(v_a_62_, 0);
v_snd_70_ = lean_ctor_get(v_a_62_, 1);
v___x_71_ = lean_name_eq(v_fst_67_, v_fst_69_);
if (v___x_71_ == 0)
{
v_x_63_ = v_tail_66_;
goto _start;
}
else
{
lean_object* v___x_73_; lean_object* v___x_74_; uint8_t v___x_75_; 
v___x_73_ = lean_array_get_size(v_snd_68_);
v___x_74_ = lean_array_get_size(v_snd_70_);
v___x_75_ = lean_nat_dec_eq(v___x_73_, v___x_74_);
if (v___x_75_ == 0)
{
v_x_63_ = v_tail_66_;
goto _start;
}
else
{
uint8_t v___x_77_; 
v___x_77_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___redArg(v_snd_68_, v_snd_70_, v___x_73_);
if (v___x_77_ == 0)
{
v_x_63_ = v_tail_66_;
goto _start;
}
else
{
return v___x_77_;
}
}
}
}
else
{
uint8_t v___x_64_; 
v___x_64_ = 0;
return v___x_64_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg___boxed(lean_object* v_a_79_, lean_object* v_x_80_){
_start:
{
uint8_t v_res_81_; lean_object* v_r_82_; 
v_res_81_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg(v_a_79_, v_x_80_);
lean_dec(v_x_80_);
lean_dec_ref(v_a_79_);
v_r_82_ = lean_box(v_res_81_);
return v_r_82_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2(lean_object* v_as_83_, size_t v_i_84_, size_t v_stop_85_, uint64_t v_b_86_){
_start:
{
uint8_t v___x_87_; 
v___x_87_ = lean_usize_dec_eq(v_i_84_, v_stop_85_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; uint64_t v___x_89_; uint64_t v___x_90_; size_t v___x_91_; size_t v___x_92_; 
v___x_88_ = lean_array_uget_borrowed(v_as_83_, v_i_84_);
v___x_89_ = l_Lean_Expr_hash(v___x_88_);
v___x_90_ = lean_uint64_mix_hash(v_b_86_, v___x_89_);
v___x_91_ = ((size_t)1ULL);
v___x_92_ = lean_usize_add(v_i_84_, v___x_91_);
v_i_84_ = v___x_92_;
v_b_86_ = v___x_90_;
goto _start;
}
else
{
return v_b_86_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2___boxed(lean_object* v_as_94_, lean_object* v_i_95_, lean_object* v_stop_96_, lean_object* v_b_97_){
_start:
{
size_t v_i_boxed_98_; size_t v_stop_boxed_99_; uint64_t v_b_boxed_100_; uint64_t v_res_101_; lean_object* v_r_102_; 
v_i_boxed_98_ = lean_unbox_usize(v_i_95_);
lean_dec(v_i_95_);
v_stop_boxed_99_ = lean_unbox_usize(v_stop_96_);
lean_dec(v_stop_96_);
v_b_boxed_100_ = lean_unbox_uint64(v_b_97_);
lean_dec_ref(v_b_97_);
v_res_101_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2(v_as_94_, v_i_boxed_98_, v_stop_boxed_99_, v_b_boxed_100_);
lean_dec_ref(v_as_94_);
v_r_102_ = lean_box_uint64(v_res_101_);
return v_r_102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6_spec__7___redArg(lean_object* v_x_103_, lean_object* v_x_104_){
_start:
{
if (!lean_is_scalar(v_x_104_))
{
lean_object* v_key_105_; lean_object* v_value_106_; lean_object* v_tail_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_146_; 
v_key_105_ = lean_ctor_get(v_x_104_, 0);
v_value_106_ = lean_ctor_get(v_x_104_, 1);
v_tail_107_ = lean_ctor_get(v_x_104_, 2);
v_isSharedCheck_146_ = !lean_is_exclusive(v_x_104_);
if (v_isSharedCheck_146_ == 0)
{
v___x_109_ = v_x_104_;
v_isShared_110_ = v_isSharedCheck_146_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_tail_107_);
lean_inc(v_value_106_);
lean_inc(v_key_105_);
lean_dec(v_x_104_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_146_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v_fst_111_; lean_object* v_snd_112_; lean_object* v___x_113_; uint64_t v___y_115_; uint64_t v___y_116_; uint64_t v___y_136_; 
v_fst_111_ = lean_ctor_get(v_key_105_, 0);
v_snd_112_ = lean_ctor_get(v_key_105_, 1);
v___x_113_ = lean_array_get_size(v_x_103_);
if (lean_obj_tag(v_fst_111_) == 0)
{
uint64_t v___x_144_; 
v___x_144_ = 1723ULL;
v___y_136_ = v___x_144_;
goto v___jp_135_;
}
else
{
uint64_t v_hash_145_; 
v_hash_145_ = lean_ctor_get_uint64(v_fst_111_, sizeof(void*)*2);
v___y_136_ = v_hash_145_;
goto v___jp_135_;
}
v___jp_114_:
{
uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v_fold_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; size_t v___x_124_; size_t v___x_125_; size_t v___x_126_; size_t v___x_127_; size_t v___x_128_; lean_object* v___x_129_; lean_object* v___x_131_; 
v___x_117_ = lean_uint64_mix_hash(v___y_115_, v___y_116_);
v___x_118_ = 32ULL;
v___x_119_ = lean_uint64_shift_right(v___x_117_, v___x_118_);
v_fold_120_ = lean_uint64_xor(v___x_117_, v___x_119_);
v___x_121_ = 16ULL;
v___x_122_ = lean_uint64_shift_right(v_fold_120_, v___x_121_);
v___x_123_ = lean_uint64_xor(v_fold_120_, v___x_122_);
v___x_124_ = lean_uint64_to_usize(v___x_123_);
v___x_125_ = lean_usize_of_nat(v___x_113_);
v___x_126_ = ((size_t)1ULL);
v___x_127_ = lean_usize_sub(v___x_125_, v___x_126_);
v___x_128_ = lean_usize_land(v___x_124_, v___x_127_);
v___x_129_ = lean_array_uget_borrowed(v_x_103_, v___x_128_);
lean_inc(v___x_129_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 2, v___x_129_);
v___x_131_ = v___x_109_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v_key_105_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_value_106_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v___x_129_);
v___x_131_ = v_reuseFailAlloc_134_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_132_; 
v___x_132_ = lean_array_uset(v_x_103_, v___x_128_, v___x_131_);
v_x_103_ = v___x_132_;
v_x_104_ = v_tail_107_;
goto _start;
}
}
v___jp_135_:
{
uint64_t v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_137_ = 7ULL;
v___x_138_ = lean_unsigned_to_nat(0u);
v___x_139_ = lean_array_get_size(v_snd_112_);
v___x_140_ = lean_nat_dec_lt(v___x_138_, v___x_139_);
if (v___x_140_ == 0)
{
v___y_115_ = v___y_136_;
v___y_116_ = v___x_137_;
goto v___jp_114_;
}
else
{
size_t v___x_141_; size_t v___x_142_; uint64_t v___x_143_; 
v___x_141_ = ((size_t)0ULL);
v___x_142_ = lean_usize_of_nat(v___x_139_);
v___x_143_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2(v_snd_112_, v___x_141_, v___x_142_, v___x_137_);
v___y_115_ = v___y_136_;
v___y_116_ = v___x_143_;
goto v___jp_114_;
}
}
}
}
else
{
return v_x_103_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6___redArg(lean_object* v_i_147_, lean_object* v_source_148_, lean_object* v_target_149_){
_start:
{
lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_150_ = lean_array_get_size(v_source_148_);
v___x_151_ = lean_nat_dec_lt(v_i_147_, v___x_150_);
if (v___x_151_ == 0)
{
lean_dec_ref(v_source_148_);
lean_dec(v_i_147_);
return v_target_149_;
}
else
{
lean_object* v_xs_152_; lean_object* v_es_153_; lean_object* v___x_154_; lean_object* v_source_155_; lean_object* v_target_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v_xs_152_ = lean_ensure_exclusive_array(v_source_148_);
v_es_153_ = lean_array_fget_borrowed(v_xs_152_, v_i_147_);
v___x_154_ = lean_box(0);
v_source_155_ = lean_array_fset_exclusive_no_dec(v_xs_152_, v_i_147_, v___x_154_);
v_target_156_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6_spec__7___redArg(v_target_149_, v_es_153_);
v___x_157_ = lean_unsigned_to_nat(1u);
v___x_158_ = lean_nat_add(v_i_147_, v___x_157_);
lean_dec(v_i_147_);
v_i_147_ = v___x_158_;
v_source_148_ = v_source_155_;
v_target_149_ = v_target_156_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4___redArg(lean_object* v_data_160_){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v_nbuckets_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_161_ = lean_array_get_size(v_data_160_);
v___x_162_ = lean_unsigned_to_nat(2u);
v_nbuckets_163_ = lean_nat_mul(v___x_161_, v___x_162_);
v___x_164_ = lean_unsigned_to_nat(0u);
v___x_165_ = lean_box(0);
v___x_166_ = lean_mk_array(v_nbuckets_163_, v___x_165_);
v___x_167_ = lean_array_propagate_mark(v_data_160_, v___x_166_);
v___x_168_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6___redArg(v___x_164_, v_data_160_, v___x_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2___redArg(lean_object* v_m_169_, lean_object* v_a_170_, lean_object* v_b_171_){
_start:
{
lean_object* v_size_172_; lean_object* v_buckets_173_; lean_object* v_fst_174_; lean_object* v_snd_175_; lean_object* v___x_176_; uint64_t v___y_178_; uint64_t v___y_179_; uint64_t v___y_218_; 
v_size_172_ = lean_ctor_get(v_m_169_, 0);
v_buckets_173_ = lean_ctor_get(v_m_169_, 1);
v_fst_174_ = lean_ctor_get(v_a_170_, 0);
v_snd_175_ = lean_ctor_get(v_a_170_, 1);
v___x_176_ = lean_array_get_size(v_buckets_173_);
if (lean_obj_tag(v_fst_174_) == 0)
{
uint64_t v___x_226_; 
v___x_226_ = 1723ULL;
v___y_218_ = v___x_226_;
goto v___jp_217_;
}
else
{
uint64_t v_hash_227_; 
v_hash_227_ = lean_ctor_get_uint64(v_fst_174_, sizeof(void*)*2);
v___y_218_ = v_hash_227_;
goto v___jp_217_;
}
v___jp_177_:
{
uint64_t v___x_180_; uint64_t v___x_181_; uint64_t v___x_182_; uint64_t v_fold_183_; uint64_t v___x_184_; uint64_t v___x_185_; uint64_t v___x_186_; size_t v___x_187_; size_t v___x_188_; size_t v___x_189_; size_t v___x_190_; size_t v___x_191_; lean_object* v_bkt_192_; uint8_t v___x_193_; 
v___x_180_ = lean_uint64_mix_hash(v___y_178_, v___y_179_);
v___x_181_ = 32ULL;
v___x_182_ = lean_uint64_shift_right(v___x_180_, v___x_181_);
v_fold_183_ = lean_uint64_xor(v___x_180_, v___x_182_);
v___x_184_ = 16ULL;
v___x_185_ = lean_uint64_shift_right(v_fold_183_, v___x_184_);
v___x_186_ = lean_uint64_xor(v_fold_183_, v___x_185_);
v___x_187_ = lean_uint64_to_usize(v___x_186_);
v___x_188_ = lean_usize_of_nat(v___x_176_);
v___x_189_ = ((size_t)1ULL);
v___x_190_ = lean_usize_sub(v___x_188_, v___x_189_);
v___x_191_ = lean_usize_land(v___x_187_, v___x_190_);
v_bkt_192_ = lean_array_uget_borrowed(v_buckets_173_, v___x_191_);
v___x_193_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg(v_a_170_, v_bkt_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_214_; 
lean_inc_ref(v_buckets_173_);
lean_inc(v_size_172_);
v_isSharedCheck_214_ = !lean_is_exclusive(v_m_169_);
if (v_isSharedCheck_214_ == 0)
{
lean_object* v_unused_215_; lean_object* v_unused_216_; 
v_unused_215_ = lean_ctor_get(v_m_169_, 1);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v_m_169_, 0);
lean_dec(v_unused_216_);
v___x_195_ = v_m_169_;
v_isShared_196_ = v_isSharedCheck_214_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_m_169_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_214_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v_size_x27_198_; lean_object* v___x_199_; lean_object* v_buckets_x27_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_197_ = lean_unsigned_to_nat(1u);
v_size_x27_198_ = lean_nat_add(v_size_172_, v___x_197_);
lean_dec(v_size_172_);
lean_inc(v_bkt_192_);
v___x_199_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_199_, 0, v_a_170_);
lean_ctor_set(v___x_199_, 1, v_b_171_);
lean_ctor_set(v___x_199_, 2, v_bkt_192_);
v_buckets_x27_200_ = lean_array_uset(v_buckets_173_, v___x_191_, v___x_199_);
v___x_201_ = lean_unsigned_to_nat(4u);
v___x_202_ = lean_nat_mul(v_size_x27_198_, v___x_201_);
v___x_203_ = lean_unsigned_to_nat(3u);
v___x_204_ = lean_nat_div(v___x_202_, v___x_203_);
lean_dec(v___x_202_);
v___x_205_ = lean_array_get_size(v_buckets_x27_200_);
v___x_206_ = lean_nat_dec_le(v___x_204_, v___x_205_);
lean_dec(v___x_204_);
if (v___x_206_ == 0)
{
lean_object* v_val_207_; lean_object* v___x_209_; 
v_val_207_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4___redArg(v_buckets_x27_200_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 1, v_val_207_);
lean_ctor_set(v___x_195_, 0, v_size_x27_198_);
v___x_209_ = v___x_195_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v_size_x27_198_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v_val_207_);
v___x_209_ = v_reuseFailAlloc_210_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
return v___x_209_;
}
}
else
{
lean_object* v___x_212_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 1, v_buckets_x27_200_);
lean_ctor_set(v___x_195_, 0, v_size_x27_198_);
v___x_212_ = v___x_195_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v_size_x27_198_);
lean_ctor_set(v_reuseFailAlloc_213_, 1, v_buckets_x27_200_);
v___x_212_ = v_reuseFailAlloc_213_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
return v___x_212_;
}
}
}
}
else
{
lean_dec(v_b_171_);
lean_dec_ref(v_a_170_);
return v_m_169_;
}
}
v___jp_217_:
{
uint64_t v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_219_ = 7ULL;
v___x_220_ = lean_unsigned_to_nat(0u);
v___x_221_ = lean_array_get_size(v_snd_175_);
v___x_222_ = lean_nat_dec_lt(v___x_220_, v___x_221_);
if (v___x_222_ == 0)
{
v___y_178_ = v___y_218_;
v___y_179_ = v___x_219_;
goto v___jp_177_;
}
else
{
size_t v___x_223_; size_t v___x_224_; uint64_t v___x_225_; 
v___x_223_ = ((size_t)0ULL);
v___x_224_ = lean_usize_of_nat(v___x_221_);
v___x_225_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2(v_snd_175_, v___x_223_, v___x_224_, v___x_219_);
v___y_178_ = v___y_218_;
v___y_179_ = v___x_225_;
goto v___jp_177_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___redArg(lean_object* v_m_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_buckets_230_; lean_object* v_fst_231_; lean_object* v_snd_232_; lean_object* v___x_233_; uint64_t v___y_235_; uint64_t v___y_236_; uint64_t v___y_252_; 
v_buckets_230_ = lean_ctor_get(v_m_228_, 1);
v_fst_231_ = lean_ctor_get(v_a_229_, 0);
v_snd_232_ = lean_ctor_get(v_a_229_, 1);
v___x_233_ = lean_array_get_size(v_buckets_230_);
if (lean_obj_tag(v_fst_231_) == 0)
{
uint64_t v___x_260_; 
v___x_260_ = 1723ULL;
v___y_252_ = v___x_260_;
goto v___jp_251_;
}
else
{
uint64_t v_hash_261_; 
v_hash_261_ = lean_ctor_get_uint64(v_fst_231_, sizeof(void*)*2);
v___y_252_ = v_hash_261_;
goto v___jp_251_;
}
v___jp_234_:
{
uint64_t v___x_237_; uint64_t v___x_238_; uint64_t v___x_239_; uint64_t v_fold_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v___x_243_; size_t v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v___x_247_; size_t v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_237_ = lean_uint64_mix_hash(v___y_235_, v___y_236_);
v___x_238_ = 32ULL;
v___x_239_ = lean_uint64_shift_right(v___x_237_, v___x_238_);
v_fold_240_ = lean_uint64_xor(v___x_237_, v___x_239_);
v___x_241_ = 16ULL;
v___x_242_ = lean_uint64_shift_right(v_fold_240_, v___x_241_);
v___x_243_ = lean_uint64_xor(v_fold_240_, v___x_242_);
v___x_244_ = lean_uint64_to_usize(v___x_243_);
v___x_245_ = lean_usize_of_nat(v___x_233_);
v___x_246_ = ((size_t)1ULL);
v___x_247_ = lean_usize_sub(v___x_245_, v___x_246_);
v___x_248_ = lean_usize_land(v___x_244_, v___x_247_);
v___x_249_ = lean_array_uget_borrowed(v_buckets_230_, v___x_248_);
v___x_250_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg(v_a_229_, v___x_249_);
return v___x_250_;
}
v___jp_251_:
{
uint64_t v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v___x_256_; 
v___x_253_ = 7ULL;
v___x_254_ = lean_unsigned_to_nat(0u);
v___x_255_ = lean_array_get_size(v_snd_232_);
v___x_256_ = lean_nat_dec_lt(v___x_254_, v___x_255_);
if (v___x_256_ == 0)
{
v___y_235_ = v___y_252_;
v___y_236_ = v___x_253_;
goto v___jp_234_;
}
else
{
size_t v___x_257_; size_t v___x_258_; uint64_t v___x_259_; 
v___x_257_ = ((size_t)0ULL);
v___x_258_ = lean_usize_of_nat(v___x_255_);
v___x_259_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__2(v_snd_232_, v___x_257_, v___x_258_, v___x_253_);
v___y_235_ = v___y_252_;
v___y_236_ = v___x_259_;
goto v___jp_234_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___redArg___boxed(lean_object* v_m_262_, lean_object* v_a_263_){
_start:
{
uint8_t v_res_264_; lean_object* v_r_265_; 
v_res_264_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___redArg(v_m_262_, v_a_263_);
lean_dec_ref(v_a_263_);
lean_dec_ref(v_m_262_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___redArg(lean_object* v_calls_266_, lean_object* v_as_267_, size_t v_sz_268_, size_t v_i_269_, lean_object* v_b_270_){
_start:
{
lean_object* v_a_273_; uint8_t v___x_278_; 
v___x_278_ = lean_usize_dec_lt(v_i_269_, v_sz_268_);
if (v___x_278_ == 0)
{
uint8_t v_tag_279_; 
lean_dec_ref(v_calls_266_);
v_tag_279_ = 0;
struct lean_results_1 _res = {v_b_270_, v_tag_279_};
return _res;
}
else
{
lean_object* v_snd_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_337_; 
v_snd_280_ = lean_ctor_get(v_b_270_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v_b_270_);
if (v_isSharedCheck_337_ == 0)
{
lean_object* v_unused_338_; 
v_unused_338_ = lean_ctor_get(v_b_270_, 0);
lean_dec(v_unused_338_);
v___x_282_ = v_b_270_;
v_isShared_283_ = v_isSharedCheck_337_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_snd_280_);
lean_dec(v_b_270_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_337_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v_snd_284_; lean_object* v_fst_285_; lean_object* v___x_287_; uint8_t v_isShared_288_; uint8_t v_isSharedCheck_336_; 
v_snd_284_ = lean_ctor_get(v_snd_280_, 1);
v_fst_285_ = lean_ctor_get(v_snd_280_, 0);
v_isSharedCheck_336_ = !lean_is_exclusive(v_snd_280_);
if (v_isSharedCheck_336_ == 0)
{
v___x_287_ = v_snd_280_;
v_isShared_288_ = v_isSharedCheck_336_;
goto v_resetjp_286_;
}
else
{
lean_inc(v_snd_284_);
lean_inc(v_fst_285_);
lean_dec(v_snd_280_);
v___x_287_ = lean_box(0);
v_isShared_288_ = v_isSharedCheck_336_;
goto v_resetjp_286_;
}
v_resetjp_286_:
{
lean_object* v_array_289_; lean_object* v_start_290_; lean_object* v_stop_291_; lean_object* v___x_292_; uint8_t v___x_293_; 
v_array_289_ = lean_ctor_get(v_snd_284_, 0);
v_start_290_ = lean_ctor_get(v_snd_284_, 1);
v_stop_291_ = lean_ctor_get(v_snd_284_, 2);
v___x_292_ = lean_box(0);
v___x_293_ = lean_nat_dec_lt(v_start_290_, v_stop_291_);
if (v___x_293_ == 0)
{
lean_object* v___x_295_; 
lean_dec_ref(v_calls_266_);
if (v_isShared_288_ == 0)
{
v___x_295_ = v___x_287_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v_fst_285_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_snd_284_);
v___x_295_ = v_reuseFailAlloc_300_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_297_; 
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v___x_295_);
lean_ctor_set(v___x_282_, 0, v___x_292_);
v___x_297_ = v___x_282_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v___x_295_);
v___x_297_ = v_reuseFailAlloc_299_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
uint8_t v_tag_298_; 
v_tag_298_ = 0;
struct lean_results_1 _res = {v___x_297_, v_tag_298_};
return _res;
}
}
}
else
{
lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_332_; 
lean_inc(v_stop_291_);
lean_inc(v_start_290_);
lean_inc_ref(v_array_289_);
v_isSharedCheck_332_ = !lean_is_exclusive(v_snd_284_);
if (v_isSharedCheck_332_ == 0)
{
lean_object* v_unused_333_; lean_object* v_unused_334_; lean_object* v_unused_335_; 
v_unused_333_ = lean_ctor_get(v_snd_284_, 2);
lean_dec(v_unused_333_);
v_unused_334_ = lean_ctor_get(v_snd_284_, 1);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_snd_284_, 0);
lean_dec(v_unused_335_);
v___x_302_ = v_snd_284_;
v_isShared_303_ = v_isSharedCheck_332_;
goto v_resetjp_301_;
}
else
{
lean_dec(v_snd_284_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_332_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v_a_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_309_; 
v_a_304_ = lean_array_uget_borrowed(v_as_267_, v_i_269_);
v___x_305_ = lean_array_fget(v_array_289_, v_start_290_);
v___x_306_ = lean_unsigned_to_nat(1u);
v___x_307_ = lean_nat_add(v_start_290_, v___x_306_);
lean_dec(v_start_290_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 1, v___x_307_);
v___x_309_ = v___x_302_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_array_289_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v___x_307_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v_stop_291_);
v___x_309_ = v_reuseFailAlloc_331_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
uint8_t v___x_325_; 
v___x_325_ = lean_unbox(v___x_305_);
if (v___x_325_ == 2)
{
uint8_t v___x_326_; 
v___x_326_ = l_Lean_Expr_isFVar(v_a_304_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; uint8_t v_tag_330_; 
lean_dec(v___x_305_);
lean_del_object(v___x_287_);
lean_del_object(v___x_282_);
v___x_327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_327_, 0, v_calls_266_);
v___x_328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_328_, 0, v_fst_285_);
lean_ctor_set(v___x_328_, 1, v___x_309_);
v___x_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_327_);
lean_ctor_set(v___x_329_, 1, v___x_328_);
v_tag_330_ = 0;
struct lean_results_1 _res = {v___x_329_, v_tag_330_};
return _res;
}
else
{
goto v___jp_310_;
}
}
else
{
goto v___jp_310_;
}
v___jp_310_:
{
uint8_t v___x_311_; 
v___x_311_ = lean_unbox(v___x_305_);
lean_dec(v___x_305_);
if (v___x_311_ == 0)
{
lean_object* v___x_313_; 
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 1, v___x_309_);
v___x_313_ = v___x_287_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_fst_285_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v___x_309_);
v___x_313_ = v_reuseFailAlloc_317_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
lean_object* v___x_315_; 
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v___x_313_);
lean_ctor_set(v___x_282_, 0, v___x_292_);
v___x_315_ = v___x_282_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v___x_313_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
v_a_273_ = v___x_315_;
goto v___jp_272_;
}
}
}
else
{
lean_object* v___x_318_; lean_object* v___x_320_; 
lean_inc(v_a_304_);
v___x_318_ = lean_array_push(v_fst_285_, v_a_304_);
if (v_isShared_288_ == 0)
{
lean_ctor_set(v___x_287_, 1, v___x_309_);
lean_ctor_set(v___x_287_, 0, v___x_318_);
v___x_320_ = v___x_287_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v___x_309_);
v___x_320_ = v_reuseFailAlloc_324_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
lean_object* v___x_322_; 
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v___x_320_);
lean_ctor_set(v___x_282_, 0, v___x_292_);
v___x_322_ = v___x_282_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v___x_320_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
v_a_273_ = v___x_322_;
goto v___jp_272_;
}
}
}
}
}
}
}
}
}
}
v___jp_272_:
{
size_t v___x_274_; size_t v___x_275_; 
v___x_274_ = ((size_t)1ULL);
v___x_275_ = lean_usize_add(v_i_269_, v___x_274_);
v_i_269_ = v___x_275_;
v_b_270_ = v_a_273_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___redArg___boxed(lean_object* v_calls_339_, lean_object* v_as_340_, lean_object* v_sz_341_, lean_object* v_i_342_, lean_object* v_b_343_, lean_object* v___y_344_){
_start:
{
size_t v_sz_boxed_345_; size_t v_i_boxed_346_; lean_object* v_res_347_; 
v_sz_boxed_345_ = lean_unbox_usize(v_sz_341_);
lean_dec(v_sz_341_);
v_i_boxed_346_ = lean_unbox_usize(v_i_342_);
lean_dec(v_i_342_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___redArg(v_calls_339_, v_as_340_, v_sz_boxed_345_, v_i_boxed_346_, v_b_343_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec_ref(v_as_340_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_SeenCalls_push(lean_object* v_e_348_, lean_object* v_funIndInfo_349_, lean_object* v_args_350_, lean_object* v_calls_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_funName_357_; lean_object* v_params_358_; lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v_funName_357_ = lean_ctor_get(v_funIndInfo_349_, 0);
lean_inc(v_funName_357_);
v_params_358_ = lean_ctor_get(v_funIndInfo_349_, 3);
lean_inc_ref(v_params_358_);
lean_dec_ref(v_funIndInfo_349_);
v___x_359_ = lean_array_get_size(v_params_358_);
v___x_360_ = lean_array_get_size(v_args_350_);
v___x_361_ = lean_nat_dec_eq(v___x_359_, v___x_360_);
if (v___x_361_ == 0)
{
uint8_t v_tag_362_; 
lean_dec_ref(v_params_358_);
lean_dec(v_funName_357_);
lean_dec_ref(v_e_348_);
v_tag_362_ = 0;
struct lean_results_1 _res = {v_calls_351_, v_tag_362_};
return _res;
}
else
{
lean_object* v___x_363_; lean_object* v_keys_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; size_t v_sz_369_; size_t v___x_370_; lean_object* v___y_371_; uint8_t v___y_372_; 
v___x_363_ = lean_unsigned_to_nat(0u);
v_keys_364_ = ((lean_object*)(l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__0));
v___x_365_ = l_Array_toSubarray___redArg(v_params_358_, v___x_363_, v___x_359_);
v___x_366_ = lean_box(0);
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v_keys_364_);
lean_ctor_set(v___x_367_, 1, v___x_365_);
v___x_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_366_);
lean_ctor_set(v___x_368_, 1, v___x_367_);
v_sz_369_ = lean_array_size(v_args_350_);
v___x_370_ = ((size_t)0ULL);
lean_inc_ref(v_calls_351_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___redArg(v_calls_351_, v_args_350_, v_sz_369_, v___x_370_, v___x_368_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
if (v___y_372_ == 0)
{
lean_object* v_fst_373_; 
v_fst_373_ = lean_ctor_get(v___y_371_, 0);
if (!lean_is_scalar(v_fst_373_))
{
lean_object* v_val_401_; uint8_t v_tag_402_; 
lean_inc_ref(v_fst_373_);
lean_dec(v___y_371_);
lean_dec(v_funName_357_);
lean_dec_ref(v_calls_351_);
lean_dec_ref(v_e_348_);
v_val_401_ = lean_ctor_get(v_fst_373_, 0);
lean_inc(v_val_401_);
lean_dec_ref_known(v_fst_373_, 1);
v_tag_402_ = 0;
struct lean_results_1 _res = {v_val_401_, v_tag_402_};
return _res;
}
else
{
lean_object* v_snd_374_; lean_object* v_fst_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_399_; 
v_snd_374_ = lean_ctor_get(v___y_371_, 1);
lean_inc(v_snd_374_);
lean_dec(v___y_371_);
v_fst_375_ = lean_ctor_get(v_snd_374_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v_snd_374_);
if (v_isSharedCheck_399_ == 0)
{
lean_object* v_unused_400_; 
v_unused_400_ = lean_ctor_get(v_snd_374_, 1);
lean_dec(v_unused_400_);
v___x_377_ = v_snd_374_;
v_isShared_378_ = v_isSharedCheck_399_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_fst_375_);
lean_dec(v_snd_374_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_399_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v_calls_379_; lean_object* v_seen_380_; lean_object* v___x_382_; 
v_calls_379_ = lean_ctor_get(v_calls_351_, 0);
v_seen_380_ = lean_ctor_get(v_calls_351_, 1);
if (v_isShared_378_ == 0)
{
lean_ctor_set(v___x_377_, 1, v_fst_375_);
lean_ctor_set(v___x_377_, 0, v_funName_357_);
v___x_382_ = v___x_377_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_funName_357_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v_fst_375_);
v___x_382_ = v_reuseFailAlloc_398_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
uint8_t v___x_383_; 
v___x_383_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___redArg(v_seen_380_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_394_; 
lean_inc_ref(v_seen_380_);
lean_inc_ref(v_calls_379_);
v_isSharedCheck_394_ = !lean_is_exclusive(v_calls_351_);
if (v_isSharedCheck_394_ == 0)
{
lean_object* v_unused_395_; lean_object* v_unused_396_; 
v_unused_395_ = lean_ctor_get(v_calls_351_, 1);
lean_dec(v_unused_395_);
v_unused_396_ = lean_ctor_get(v_calls_351_, 0);
lean_dec(v_unused_396_);
v___x_385_ = v_calls_351_;
v_isShared_386_ = v_isSharedCheck_394_;
goto v_resetjp_384_;
}
else
{
lean_dec(v_calls_351_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_394_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_391_; 
v___x_387_ = lean_array_push(v_calls_379_, v_e_348_);
v___x_388_ = lean_box(0);
v___x_389_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2___redArg(v_seen_380_, v___x_382_, v___x_388_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 1, v___x_389_);
lean_ctor_set(v___x_385_, 0, v___x_387_);
v___x_391_ = v___x_385_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v___x_389_);
v___x_391_ = v_reuseFailAlloc_393_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
uint8_t v_tag_392_; 
v_tag_392_ = 0;
struct lean_results_1 _res = {v___x_391_, v_tag_392_};
return _res;
}
}
}
else
{
uint8_t v_tag_397_; 
lean_dec_ref(v___x_382_);
lean_dec_ref(v_e_348_);
v_tag_397_ = 0;
struct lean_results_1 _res = {v_calls_351_, v_tag_397_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_403_; 
lean_dec(v_funName_357_);
lean_dec_ref(v_calls_351_);
lean_dec_ref(v_e_348_);
v_tag_403_ = 1;
struct lean_results_1 _res = {v___y_371_, v_tag_403_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_push___boxed(lean_object* v_e_404_, lean_object* v_funIndInfo_405_, lean_object* v_args_406_, lean_object* v_calls_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
lean_object* v_res_413_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_SeenCalls_push(v_e_404_, v_funIndInfo_405_, v_args_406_, v_calls_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v_a_411_);
lean_dec_ref(v_a_410_);
lean_dec(v_a_409_);
lean_dec_ref(v_a_408_);
lean_dec_ref(v_args_406_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0(lean_object* v_calls_414_, lean_object* v_as_415_, size_t v_sz_416_, size_t v_i_417_, lean_object* v_b_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___redArg(v_calls_414_, v_as_415_, v_sz_416_, v_i_417_, v_b_418_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0___boxed(lean_object* v_calls_426_, lean_object* v_as_427_, lean_object* v_sz_428_, lean_object* v_i_429_, lean_object* v_b_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
size_t v_sz_boxed_436_; size_t v_i_boxed_437_; lean_object* v_res_438_; 
v_sz_boxed_436_ = lean_unbox_usize(v_sz_428_);
lean_dec(v_sz_428_);
v_i_boxed_437_ = lean_unbox_usize(v_i_429_);
lean_dec(v_i_429_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_push_spec__0(v_calls_426_, v_as_427_, v_sz_boxed_436_, v_i_boxed_437_, v_b_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
v_res_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_438_, 0, _res.v0);
}
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
lean_dec_ref(v_as_427_);
return v_res_438_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1(lean_object* v_00_u03b2_439_, lean_object* v_m_440_, lean_object* v_a_441_){
_start:
{
uint8_t v___x_442_; 
v___x_442_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___redArg(v_m_440_, v_a_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1___boxed(lean_object* v_00_u03b2_443_, lean_object* v_m_444_, lean_object* v_a_445_){
_start:
{
uint8_t v_res_446_; lean_object* v_r_447_; 
v_res_446_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1(v_00_u03b2_443_, v_m_444_, v_a_445_);
lean_dec_ref(v_a_445_);
lean_dec_ref(v_m_444_);
v_r_447_ = lean_box(v_res_446_);
return v_r_447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2(lean_object* v_00_u03b2_448_, lean_object* v_m_449_, lean_object* v_a_450_, lean_object* v_b_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2___redArg(v_m_449_, v_a_450_, v_b_451_);
return v___x_452_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1(lean_object* v_00_u03b2_453_, lean_object* v_a_454_, lean_object* v_x_455_){
_start:
{
uint8_t v___x_456_; 
v___x_456_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___redArg(v_a_454_, v_x_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1___boxed(lean_object* v_00_u03b2_457_, lean_object* v_a_458_, lean_object* v_x_459_){
_start:
{
uint8_t v_res_460_; lean_object* v_r_461_; 
v_res_460_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1(v_00_u03b2_457_, v_a_458_, v_x_459_);
lean_dec(v_x_459_);
lean_dec_ref(v_a_458_);
v_r_461_ = lean_box(v_res_460_);
return v_r_461_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4(lean_object* v_00_u03b2_462_, lean_object* v_data_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4___redArg(v_data_463_);
return v___x_464_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2(lean_object* v_xs_465_, lean_object* v_ys_466_, lean_object* v_hsz_467_, lean_object* v_x_468_, lean_object* v_x_469_){
_start:
{
uint8_t v___x_470_; 
v___x_470_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___redArg(v_xs_465_, v_ys_466_, v_x_468_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2___boxed(lean_object* v_xs_471_, lean_object* v_ys_472_, lean_object* v_hsz_473_, lean_object* v_x_474_, lean_object* v_x_475_){
_start:
{
uint8_t v_res_476_; lean_object* v_r_477_; 
v_res_476_ = l_Array_isEqvAux___at___00Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_SeenCalls_push_spec__1_spec__1_spec__2(v_xs_471_, v_ys_472_, v_hsz_473_, v_x_474_, v_x_475_);
lean_dec_ref(v_ys_472_);
lean_dec_ref(v_xs_471_);
v_r_477_ = lean_box(v_res_476_);
return v_r_477_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_478_, lean_object* v_i_479_, lean_object* v_source_480_, lean_object* v_target_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6___redArg(v_i_479_, v_source_480_, v_target_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6_spec__7(lean_object* v_00_u03b2_483_, lean_object* v_x_484_, lean_object* v_x_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_SeenCalls_push_spec__2_spec__4_spec__6_spec__7___redArg(v_x_484_, v_x_485_);
return v___x_486_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_FunInd_SeenCalls_uniques___lam__0(lean_object* v_snd_487_, lean_object* v_x_488_){
_start:
{
uint8_t v___x_489_; 
v___x_489_ = l_Lean_NameSet_contains(v_snd_487_, v_x_488_);
if (v___x_489_ == 0)
{
uint8_t v___x_490_; 
v___x_490_ = 1;
return v___x_490_;
}
else
{
uint8_t v___x_491_; 
v___x_491_ = 0;
return v___x_491_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_uniques___lam__0___boxed(lean_object* v_snd_492_, lean_object* v_x_493_){
_start:
{
uint8_t v_res_494_; lean_object* v_r_495_; 
v_res_494_ = l_Lean_Meta_FunInd_SeenCalls_uniques___lam__0(v_snd_492_, v_x_493_);
lean_dec(v_x_493_);
lean_dec(v_snd_492_);
v_r_495_ = lean_box(v_res_494_);
return v_r_495_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__0(lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
if (!lean_is_scalar(v_a_496_))
{
lean_object* v_key_499_; lean_object* v_tail_500_; lean_object* v_fst_501_; lean_object* v_fst_502_; lean_object* v_snd_503_; lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_523_; 
v_key_499_ = lean_ctor_get(v_a_496_, 0);
lean_inc(v_key_499_);
v_tail_500_ = lean_ctor_get(v_a_496_, 2);
lean_inc(v_tail_500_);
lean_dec_ref_known(v_a_496_, 3);
v_fst_501_ = lean_ctor_get(v_key_499_, 0);
lean_inc(v_fst_501_);
lean_dec(v_key_499_);
v_fst_502_ = lean_ctor_get(v_a_497_, 0);
v_snd_503_ = lean_ctor_get(v_a_497_, 1);
v_isSharedCheck_523_ = !lean_is_exclusive(v_a_497_);
if (v_isSharedCheck_523_ == 0)
{
v___x_505_ = v_a_497_;
v_isShared_506_ = v_isSharedCheck_523_;
goto v_resetjp_504_;
}
else
{
lean_inc(v_snd_503_);
lean_inc(v_fst_502_);
lean_dec(v_a_497_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_523_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
uint8_t v___x_507_; 
v___x_507_ = l_Lean_NameSet_contains(v_snd_503_, v_fst_501_);
if (v___x_507_ == 0)
{
uint8_t v___x_508_; 
v___x_508_ = l_Lean_NameSet_contains(v_fst_502_, v_fst_501_);
if (v___x_508_ == 0)
{
lean_object* v___x_509_; lean_object* v___x_511_; 
v___x_509_ = l_Lean_NameSet_insert(v_fst_502_, v_fst_501_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v___x_509_);
v___x_511_ = v___x_505_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v___x_509_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_snd_503_);
v___x_511_ = v_reuseFailAlloc_513_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
v_a_496_ = v_tail_500_;
v_a_497_ = v___x_511_;
goto _start;
}
}
else
{
lean_object* v___x_514_; lean_object* v___x_516_; 
v___x_514_ = l_Lean_NameSet_insert(v_snd_503_, v_fst_501_);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 1, v___x_514_);
v___x_516_ = v___x_505_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_fst_502_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v___x_514_);
v___x_516_ = v_reuseFailAlloc_518_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
v_a_496_ = v_tail_500_;
v_a_497_ = v___x_516_;
goto _start;
}
}
}
else
{
lean_object* v___x_520_; 
lean_dec(v_fst_501_);
if (v_isShared_506_ == 0)
{
v___x_520_ = v___x_505_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_fst_502_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_snd_503_);
v___x_520_ = v_reuseFailAlloc_522_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
v_a_496_ = v_tail_500_;
v_a_497_ = v___x_520_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_498_; 
v___x_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_498_, 0, v_a_497_);
return v___x_498_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__1(lean_object* v_as_524_, size_t v_sz_525_, size_t v_i_526_, lean_object* v_b_527_){
_start:
{
uint8_t v___x_528_; 
v___x_528_ = lean_usize_dec_lt(v_i_526_, v_sz_525_);
if (v___x_528_ == 0)
{
return v_b_527_;
}
else
{
lean_object* v_a_529_; lean_object* v___x_530_; 
v_a_529_ = lean_array_uget_borrowed(v_as_524_, v_i_526_);
lean_inc(v_a_529_);
v___x_530_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__0(v_a_529_, v_b_527_);
if (lean_ptr_tag(v___x_530_) == 0)
{
lean_object* v_a_531_; 
v_a_531_ = lean_ctor_get(v___x_530_, 0);
lean_inc(v_a_531_);
lean_dec_ref_known(v___x_530_, 1);
return v_a_531_;
}
else
{
lean_object* v_a_532_; size_t v___x_533_; size_t v___x_534_; 
v_a_532_ = lean_ctor_get(v___x_530_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___x_530_, 1);
v___x_533_ = ((size_t)1ULL);
v___x_534_ = lean_usize_add(v_i_526_, v___x_533_);
v_i_526_ = v___x_534_;
v_b_527_ = v_a_532_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__1___boxed(lean_object* v_as_536_, lean_object* v_sz_537_, lean_object* v_i_538_, lean_object* v_b_539_){
_start:
{
size_t v_sz_boxed_540_; size_t v_i_boxed_541_; lean_object* v_res_542_; 
v_sz_boxed_540_ = lean_unbox_usize(v_sz_537_);
lean_dec(v_sz_537_);
v_i_boxed_541_ = lean_unbox_usize(v_i_538_);
lean_dec(v_i_538_);
v_res_542_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__1(v_as_536_, v_sz_boxed_540_, v_i_boxed_541_, v_b_539_);
lean_dec_ref(v_as_536_);
return v_res_542_;
}
}
static lean_object* _init_l_Lean_Meta_FunInd_SeenCalls_uniques___closed__0(void){
_start:
{
lean_object* v_seen_543_; lean_object* v___x_544_; 
v_seen_543_ = l_Lean_NameSet_empty;
v___x_544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_544_, 0, v_seen_543_);
lean_ctor_set(v___x_544_, 1, v_seen_543_);
return v___x_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_uniques(lean_object* v_calls_545_){
_start:
{
lean_object* v_seen_546_; lean_object* v___x_547_; lean_object* v_buckets_548_; size_t v_sz_549_; size_t v___x_550_; lean_object* v___x_551_; lean_object* v_fst_552_; lean_object* v_snd_553_; lean_object* v___f_554_; lean_object* v___x_555_; 
v_seen_546_ = lean_ctor_get(v_calls_545_, 1);
v___x_547_ = lean_obj_once(&l_Lean_Meta_FunInd_SeenCalls_uniques___closed__0, &l_Lean_Meta_FunInd_SeenCalls_uniques___closed__0_once, _init_l_Lean_Meta_FunInd_SeenCalls_uniques___closed__0);
v_buckets_548_ = lean_ctor_get(v_seen_546_, 1);
v_sz_549_ = lean_array_size(v_buckets_548_);
v___x_550_ = ((size_t)0ULL);
v___x_551_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_FunInd_SeenCalls_uniques_spec__1(v_buckets_548_, v_sz_549_, v___x_550_, v___x_547_);
v_fst_552_ = lean_ctor_get(v___x_551_, 0);
lean_inc(v_fst_552_);
v_snd_553_ = lean_ctor_get(v___x_551_, 1);
lean_inc(v_snd_553_);
lean_dec_ref(v___x_551_);
v___f_554_ = lean_alloc_closure((void*)(l_Lean_Meta_FunInd_SeenCalls_uniques___lam__0___boxed), 2, 1);
lean_closure_set(v___f_554_, 0, v_snd_553_);
v___x_555_ = l_Lean_NameSet_filter(v___f_554_, v_fst_552_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_SeenCalls_uniques___boxed(lean_object* v_calls_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_Lean_Meta_FunInd_SeenCalls_uniques(v_calls_556_);
lean_dec_ref(v_calls_556_);
return v_res_557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_saveFunInd___redArg(lean_object* v_e_558_, lean_object* v_funIndInfo_559_, lean_object* v_args_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_){
_start:
{
lean_object* v___x_567_; lean_object* v___y_568_; uint8_t v___y_569_; 
v___x_567_ = lean_st_ref_get(v_a_561_);
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_SeenCalls_push(v_e_558_, v_funIndInfo_559_, v_args_560_, v___x_567_, v_a_562_, v_a_563_, v_a_564_, v_a_565_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
if (v___y_569_ == 0)
{
lean_object* v___x_570_; lean_object* v___x_571_; uint8_t v_tag_572_; 
v___x_570_ = lean_box(0);
v___x_571_ = lean_st_ref_swap(v_a_561_, v___y_568_);
lean_dec(v___x_571_);
v_tag_572_ = 0;
struct lean_results_1 _res = {v___x_570_, v_tag_572_};
return _res;
}
else
{
uint8_t v_tag_573_; 
v_tag_573_ = 1;
struct lean_results_1 _res = {v___y_568_, v_tag_573_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_saveFunInd___redArg___boxed(lean_object* v_e_574_, lean_object* v_funIndInfo_575_, lean_object* v_args_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_saveFunInd___redArg(v_e_574_, v_funIndInfo_575_, v_args_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v_a_581_);
lean_dec_ref(v_a_580_);
lean_dec(v_a_579_);
lean_dec_ref(v_a_578_);
lean_dec(v_a_577_);
lean_dec_ref(v_args_576_);
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_saveFunInd(lean_object* v_e_584_, lean_object* v_funIndInfo_585_, lean_object* v_args_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
return l_Lean_Meta_FunInd_Collector_saveFunInd___redArg(v_e_584_, v_funIndInfo_585_, v_args_586_, v_a_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_saveFunInd___boxed(lean_object* v_e_596_, lean_object* v_funIndInfo_597_, lean_object* v_args_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_){
_start:
{
lean_object* v_res_606_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_saveFunInd(v_e_596_, v_funIndInfo_597_, v_args_598_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_);
v_res_606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_606_, 0, _res.v0);
}
lean_dec(v_a_604_);
lean_dec_ref(v_a_603_);
lean_dec(v_a_602_);
lean_dec_ref(v_a_601_);
lean_dec(v_a_600_);
lean_dec_ref(v_a_599_);
lean_dec_ref(v_args_598_);
return v_res_606_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_visitApp___redArg(lean_object* v_e_607_, lean_object* v_funIndInfo_608_, lean_object* v_args_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_){
_start:
{
return l_Lean_Meta_FunInd_Collector_saveFunInd___redArg(v_e_607_, v_funIndInfo_608_, v_args_609_, v_a_610_, v_a_611_, v_a_612_, v_a_613_, v_a_614_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_visitApp___redArg___boxed(lean_object* v_e_618_, lean_object* v_funIndInfo_619_, lean_object* v_args_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_){
_start:
{
lean_object* v_res_627_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visitApp___redArg(v_e_618_, v_funIndInfo_619_, v_args_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_);
v_res_627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_627_, 0, _res.v0);
}
lean_dec(v_a_625_);
lean_dec_ref(v_a_624_);
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
lean_dec(v_a_621_);
lean_dec_ref(v_args_620_);
return v_res_627_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_visitApp(lean_object* v_e_628_, lean_object* v_funIndInfo_629_, lean_object* v_args_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
return l_Lean_Meta_FunInd_Collector_saveFunInd___redArg(v_e_628_, v_funIndInfo_629_, v_args_630_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_visitApp___boxed(lean_object* v_e_640_, lean_object* v_funIndInfo_641_, lean_object* v_args_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_res_650_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visitApp(v_e_640_, v_funIndInfo_641_, v_args_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec_ref(v_args_642_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4_spec__5___redArg(lean_object* v_x_651_, lean_object* v_x_652_){
_start:
{
if (!lean_is_scalar(v_x_652_))
{
lean_object* v_key_653_; lean_object* v_value_654_; lean_object* v_tail_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_681_; 
v_key_653_ = lean_ctor_get(v_x_652_, 0);
v_value_654_ = lean_ctor_get(v_x_652_, 1);
v_tail_655_ = lean_ctor_get(v_x_652_, 2);
v_isSharedCheck_681_ = !lean_is_exclusive(v_x_652_);
if (v_isSharedCheck_681_ == 0)
{
v___x_657_ = v_x_652_;
v_isShared_658_ = v_isSharedCheck_681_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_tail_655_);
lean_inc(v_value_654_);
lean_inc(v_key_653_);
lean_dec(v_x_652_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_681_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_659_; size_t v___x_660_; uint64_t v___x_661_; uint64_t v___x_662_; uint64_t v___x_663_; uint64_t v___x_664_; uint64_t v___x_665_; uint64_t v_fold_666_; uint64_t v___x_667_; uint64_t v___x_668_; uint64_t v___x_669_; size_t v___x_670_; size_t v___x_671_; size_t v___x_672_; size_t v___x_673_; size_t v___x_674_; lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_659_ = lean_array_get_size(v_x_651_);
v___x_660_ = lean_ptr_addr(v_key_653_);
v___x_661_ = lean_usize_to_uint64(v___x_660_);
v___x_662_ = 11ULL;
v___x_663_ = lean_uint64_mix_hash(v___x_661_, v___x_662_);
v___x_664_ = 32ULL;
v___x_665_ = lean_uint64_shift_right(v___x_663_, v___x_664_);
v_fold_666_ = lean_uint64_xor(v___x_663_, v___x_665_);
v___x_667_ = 16ULL;
v___x_668_ = lean_uint64_shift_right(v_fold_666_, v___x_667_);
v___x_669_ = lean_uint64_xor(v_fold_666_, v___x_668_);
v___x_670_ = lean_uint64_to_usize(v___x_669_);
v___x_671_ = lean_usize_of_nat(v___x_659_);
v___x_672_ = ((size_t)1ULL);
v___x_673_ = lean_usize_sub(v___x_671_, v___x_672_);
v___x_674_ = lean_usize_land(v___x_670_, v___x_673_);
v___x_675_ = lean_array_uget_borrowed(v_x_651_, v___x_674_);
lean_inc(v___x_675_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 2, v___x_675_);
v___x_677_ = v___x_657_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_key_653_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_value_654_);
lean_ctor_set(v_reuseFailAlloc_680_, 2, v___x_675_);
v___x_677_ = v_reuseFailAlloc_680_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_678_; 
v___x_678_ = lean_array_uset(v_x_651_, v___x_674_, v___x_677_);
v_x_651_ = v___x_678_;
v_x_652_ = v_tail_655_;
goto _start;
}
}
}
else
{
return v_x_651_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4___redArg(lean_object* v_i_682_, lean_object* v_source_683_, lean_object* v_target_684_){
_start:
{
lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_685_ = lean_array_get_size(v_source_683_);
v___x_686_ = lean_nat_dec_lt(v_i_682_, v___x_685_);
if (v___x_686_ == 0)
{
lean_dec_ref(v_source_683_);
lean_dec(v_i_682_);
return v_target_684_;
}
else
{
lean_object* v_xs_687_; lean_object* v_es_688_; lean_object* v___x_689_; lean_object* v_source_690_; lean_object* v_target_691_; lean_object* v___x_692_; lean_object* v___x_693_; 
v_xs_687_ = lean_ensure_exclusive_array(v_source_683_);
v_es_688_ = lean_array_fget_borrowed(v_xs_687_, v_i_682_);
v___x_689_ = lean_box(0);
v_source_690_ = lean_array_fset_exclusive_no_dec(v_xs_687_, v_i_682_, v___x_689_);
v_target_691_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4_spec__5___redArg(v_target_684_, v_es_688_);
v___x_692_ = lean_unsigned_to_nat(1u);
v___x_693_ = lean_nat_add(v_i_682_, v___x_692_);
lean_dec(v_i_682_);
v_i_682_ = v___x_693_;
v_source_683_ = v_source_690_;
v_target_684_ = v_target_691_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3___redArg(lean_object* v_data_695_){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v_nbuckets_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_696_ = lean_array_get_size(v_data_695_);
v___x_697_ = lean_unsigned_to_nat(2u);
v_nbuckets_698_ = lean_nat_mul(v___x_696_, v___x_697_);
v___x_699_ = lean_unsigned_to_nat(0u);
v___x_700_ = lean_box(0);
v___x_701_ = lean_mk_array(v_nbuckets_698_, v___x_700_);
v___x_702_ = lean_array_propagate_mark(v_data_695_, v___x_701_);
v___x_703_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4___redArg(v___x_699_, v_data_695_, v___x_702_);
return v___x_703_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg(lean_object* v_a_704_, lean_object* v_x_705_){
_start:
{
if (!lean_is_scalar(v_x_705_))
{
lean_object* v_key_707_; lean_object* v_tail_708_; size_t v___x_709_; size_t v___x_710_; uint8_t v___x_711_; 
v_key_707_ = lean_ctor_get(v_x_705_, 0);
v_tail_708_ = lean_ctor_get(v_x_705_, 2);
v___x_709_ = lean_ptr_addr(v_key_707_);
v___x_710_ = lean_ptr_addr(v_a_704_);
v___x_711_ = lean_usize_dec_eq(v___x_709_, v___x_710_);
if (v___x_711_ == 0)
{
v_x_705_ = v_tail_708_;
goto _start;
}
else
{
return v___x_711_;
}
}
else
{
uint8_t v___x_706_; 
v___x_706_ = 0;
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg___boxed(lean_object* v_a_713_, lean_object* v_x_714_){
_start:
{
uint8_t v_res_715_; lean_object* v_r_716_; 
v_res_715_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg(v_a_713_, v_x_714_);
lean_dec(v_x_714_);
lean_dec_ref(v_a_713_);
v_r_716_ = lean_box(v_res_715_);
return v_r_716_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2___redArg(lean_object* v_m_717_, lean_object* v_a_718_, lean_object* v_b_719_){
_start:
{
lean_object* v_size_720_; lean_object* v_buckets_721_; lean_object* v___x_722_; size_t v___x_723_; uint64_t v___x_724_; uint64_t v___x_725_; uint64_t v___x_726_; uint64_t v___x_727_; uint64_t v___x_728_; uint64_t v_fold_729_; uint64_t v___x_730_; uint64_t v___x_731_; uint64_t v___x_732_; size_t v___x_733_; size_t v___x_734_; size_t v___x_735_; size_t v___x_736_; size_t v___x_737_; lean_object* v_bkt_738_; uint8_t v___x_739_; 
v_size_720_ = lean_ctor_get(v_m_717_, 0);
v_buckets_721_ = lean_ctor_get(v_m_717_, 1);
v___x_722_ = lean_array_get_size(v_buckets_721_);
v___x_723_ = lean_ptr_addr(v_a_718_);
v___x_724_ = lean_usize_to_uint64(v___x_723_);
v___x_725_ = 11ULL;
v___x_726_ = lean_uint64_mix_hash(v___x_724_, v___x_725_);
v___x_727_ = 32ULL;
v___x_728_ = lean_uint64_shift_right(v___x_726_, v___x_727_);
v_fold_729_ = lean_uint64_xor(v___x_726_, v___x_728_);
v___x_730_ = 16ULL;
v___x_731_ = lean_uint64_shift_right(v_fold_729_, v___x_730_);
v___x_732_ = lean_uint64_xor(v_fold_729_, v___x_731_);
v___x_733_ = lean_uint64_to_usize(v___x_732_);
v___x_734_ = lean_usize_of_nat(v___x_722_);
v___x_735_ = ((size_t)1ULL);
v___x_736_ = lean_usize_sub(v___x_734_, v___x_735_);
v___x_737_ = lean_usize_land(v___x_733_, v___x_736_);
v_bkt_738_ = lean_array_uget_borrowed(v_buckets_721_, v___x_737_);
v___x_739_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg(v_a_718_, v_bkt_738_);
if (v___x_739_ == 0)
{
lean_object* v___x_741_; uint8_t v_isShared_742_; uint8_t v_isSharedCheck_760_; 
lean_inc_ref(v_buckets_721_);
lean_inc(v_size_720_);
v_isSharedCheck_760_ = !lean_is_exclusive(v_m_717_);
if (v_isSharedCheck_760_ == 0)
{
lean_object* v_unused_761_; lean_object* v_unused_762_; 
v_unused_761_ = lean_ctor_get(v_m_717_, 1);
lean_dec(v_unused_761_);
v_unused_762_ = lean_ctor_get(v_m_717_, 0);
lean_dec(v_unused_762_);
v___x_741_ = v_m_717_;
v_isShared_742_ = v_isSharedCheck_760_;
goto v_resetjp_740_;
}
else
{
lean_dec(v_m_717_);
v___x_741_ = lean_box(0);
v_isShared_742_ = v_isSharedCheck_760_;
goto v_resetjp_740_;
}
v_resetjp_740_:
{
lean_object* v___x_743_; lean_object* v_size_x27_744_; lean_object* v___x_745_; lean_object* v_buckets_x27_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; uint8_t v___x_752_; 
v___x_743_ = lean_unsigned_to_nat(1u);
v_size_x27_744_ = lean_nat_add(v_size_720_, v___x_743_);
lean_dec(v_size_720_);
lean_inc(v_bkt_738_);
v___x_745_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_745_, 0, v_a_718_);
lean_ctor_set(v___x_745_, 1, v_b_719_);
lean_ctor_set(v___x_745_, 2, v_bkt_738_);
v_buckets_x27_746_ = lean_array_uset(v_buckets_721_, v___x_737_, v___x_745_);
v___x_747_ = lean_unsigned_to_nat(4u);
v___x_748_ = lean_nat_mul(v_size_x27_744_, v___x_747_);
v___x_749_ = lean_unsigned_to_nat(3u);
v___x_750_ = lean_nat_div(v___x_748_, v___x_749_);
lean_dec(v___x_748_);
v___x_751_ = lean_array_get_size(v_buckets_x27_746_);
v___x_752_ = lean_nat_dec_le(v___x_750_, v___x_751_);
lean_dec(v___x_750_);
if (v___x_752_ == 0)
{
lean_object* v_val_753_; lean_object* v___x_755_; 
v_val_753_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3___redArg(v_buckets_x27_746_);
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v_val_753_);
lean_ctor_set(v___x_741_, 0, v_size_x27_744_);
v___x_755_ = v___x_741_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_size_x27_744_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v_val_753_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
return v___x_755_;
}
}
else
{
lean_object* v___x_758_; 
if (v_isShared_742_ == 0)
{
lean_ctor_set(v___x_741_, 1, v_buckets_x27_746_);
lean_ctor_set(v___x_741_, 0, v_size_x27_744_);
v___x_758_ = v___x_741_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_size_x27_744_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_buckets_x27_746_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
return v___x_758_;
}
}
}
}
else
{
lean_dec(v_b_719_);
lean_dec_ref(v_a_718_);
return v_m_717_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___redArg(lean_object* v_m_763_, lean_object* v_a_764_){
_start:
{
lean_object* v_buckets_765_; lean_object* v___x_766_; size_t v___x_767_; uint64_t v___x_768_; uint64_t v___x_769_; uint64_t v___x_770_; uint64_t v___x_771_; uint64_t v___x_772_; uint64_t v_fold_773_; uint64_t v___x_774_; uint64_t v___x_775_; uint64_t v___x_776_; size_t v___x_777_; size_t v___x_778_; size_t v___x_779_; size_t v___x_780_; size_t v___x_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
v_buckets_765_ = lean_ctor_get(v_m_763_, 1);
v___x_766_ = lean_array_get_size(v_buckets_765_);
v___x_767_ = lean_ptr_addr(v_a_764_);
v___x_768_ = lean_usize_to_uint64(v___x_767_);
v___x_769_ = 11ULL;
v___x_770_ = lean_uint64_mix_hash(v___x_768_, v___x_769_);
v___x_771_ = 32ULL;
v___x_772_ = lean_uint64_shift_right(v___x_770_, v___x_771_);
v_fold_773_ = lean_uint64_xor(v___x_770_, v___x_772_);
v___x_774_ = 16ULL;
v___x_775_ = lean_uint64_shift_right(v_fold_773_, v___x_774_);
v___x_776_ = lean_uint64_xor(v_fold_773_, v___x_775_);
v___x_777_ = lean_uint64_to_usize(v___x_776_);
v___x_778_ = lean_usize_of_nat(v___x_766_);
v___x_779_ = ((size_t)1ULL);
v___x_780_ = lean_usize_sub(v___x_778_, v___x_779_);
v___x_781_ = lean_usize_land(v___x_777_, v___x_780_);
v___x_782_ = lean_array_uget_borrowed(v_buckets_765_, v___x_781_);
v___x_783_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg(v_a_764_, v___x_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___redArg___boxed(lean_object* v_m_784_, lean_object* v_a_785_){
_start:
{
uint8_t v_res_786_; lean_object* v_r_787_; 
v_res_786_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___redArg(v_m_784_, v_a_785_);
lean_dec_ref(v_a_785_);
lean_dec_ref(v_m_784_);
v_r_787_ = lean_box(v_res_786_);
return v_r_787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_visit(lean_object* v_e_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_){
_start:
{
lean_object* v_d_798_; lean_object* v_b_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_802_; lean_object* v___y_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_816_; lean_object* v___y_817_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v_f_830_; lean_object* v_args_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; lean_object* v___x_847_; uint8_t v___x_848_; 
v___x_847_ = lean_st_ref_get(v_a_789_);
v___x_848_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___redArg(v___x_847_, v_e_788_);
lean_dec(v___x_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___x_849_ = lean_st_ref_take(v_a_789_);
v___x_850_ = lean_box(0);
lean_inc_ref(v_e_788_);
v___x_851_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2___redArg(v___x_849_, v_e_788_, v___x_850_);
v___x_852_ = lean_st_ref_put(v_a_789_, v___x_851_);
switch(lean_ptr_tag(v_e_788_))
{
case 7:
{
lean_object* v_binderType_853_; lean_object* v_body_854_; 
v_binderType_853_ = lean_ctor_get(v_e_788_, 1);
lean_inc_ref(v_binderType_853_);
v_body_854_ = lean_ctor_get(v_e_788_, 2);
lean_inc_ref(v_body_854_);
lean_dec_ref_known(v_e_788_, 3);
v_d_798_ = v_binderType_853_;
v_b_799_ = v_body_854_;
v___y_800_ = v_a_789_;
v___y_801_ = v_a_790_;
v___y_802_ = v_a_791_;
v___y_803_ = v_a_792_;
v___y_804_ = v_a_793_;
v___y_805_ = v_a_794_;
v___y_806_ = v_a_795_;
goto v___jp_797_;
}
case 6:
{
lean_object* v_binderType_855_; lean_object* v_body_856_; 
v_binderType_855_ = lean_ctor_get(v_e_788_, 1);
lean_inc_ref(v_binderType_855_);
v_body_856_ = lean_ctor_get(v_e_788_, 2);
lean_inc_ref(v_body_856_);
lean_dec_ref_known(v_e_788_, 3);
v_d_798_ = v_binderType_855_;
v_b_799_ = v_body_856_;
v___y_800_ = v_a_789_;
v___y_801_ = v_a_790_;
v___y_802_ = v_a_791_;
v___y_803_ = v_a_792_;
v___y_804_ = v_a_793_;
v___y_805_ = v_a_794_;
v___y_806_ = v_a_795_;
goto v___jp_797_;
}
case 10:
{
lean_object* v_expr_857_; 
v_expr_857_ = lean_ctor_get(v_e_788_, 1);
lean_inc_ref(v_expr_857_);
lean_dec_ref_known(v_e_788_, 2);
v_e_788_ = v_expr_857_;
goto _start;
}
case 8:
{
lean_object* v_type_860_; lean_object* v_value_861_; lean_object* v_body_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v_type_860_ = lean_ctor_get(v_e_788_, 1);
lean_inc_ref(v_type_860_);
v_value_861_ = lean_ctor_get(v_e_788_, 2);
lean_inc_ref(v_value_861_);
v_body_862_ = lean_ctor_get(v_e_788_, 3);
lean_inc_ref(v_body_862_);
lean_dec_ref_known(v_e_788_, 4);
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v_type_860_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_object* v___y_865_; uint8_t v___y_866_; 
lean_dec(v___y_863_);
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v_value_861_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
if (v___y_866_ == 0)
{
lean_dec(v___y_865_);
v_e_788_ = v_body_862_;
goto _start;
}
else
{
lean_dec_ref(v_body_862_);
struct lean_results_1 _res = {v___y_865_, v___y_866_};
return _res;
}
}
else
{
lean_dec_ref(v_body_862_);
lean_dec_ref(v_value_861_);
struct lean_results_1 _res = {v___y_863_, v___y_864_};
return _res;
}
}
case 5:
{
lean_object* v___x_869_; uint8_t v___x_870_; 
v___x_869_ = l_Lean_Expr_getAppFn(v_e_788_);
v___x_870_ = l_Lean_Expr_isApp(v_e_788_);
if (v___x_870_ == 0)
{
lean_object* v___x_871_; 
v___x_871_ = ((lean_object*)(l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__0));
v_f_830_ = v___x_869_;
v_args_831_ = v___x_871_;
v___y_832_ = v_a_789_;
v___y_833_ = v_a_790_;
v___y_834_ = v_a_791_;
v___y_835_ = v_a_792_;
v___y_836_ = v_a_793_;
v___y_837_ = v_a_794_;
v___y_838_ = v_a_795_;
goto v___jp_829_;
}
else
{
lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_872_ = l_Lean_Expr_getAppNumArgs(v_e_788_);
v___x_873_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_872_, v_e_788_);
lean_dec(v___x_872_);
v_f_830_ = v___x_869_;
v_args_831_ = v___x_873_;
v___y_832_ = v_a_789_;
v___y_833_ = v_a_790_;
v___y_834_ = v_a_791_;
v___y_835_ = v_a_792_;
v___y_836_ = v_a_793_;
v___y_837_ = v_a_794_;
v___y_838_ = v_a_795_;
goto v___jp_829_;
}
}
case 11:
{
lean_object* v_struct_874_; 
v_struct_874_ = lean_ctor_get(v_e_788_, 2);
lean_inc_ref(v_struct_874_);
lean_dec_ref_known(v_e_788_, 3);
v_e_788_ = v_struct_874_;
goto _start;
}
default: 
{
uint8_t v_tag_877_; 
lean_dec_ref(v_e_788_);
v_tag_877_ = 0;
struct lean_results_1 _res = {v___x_850_, v_tag_877_};
return _res;
}
}
}
else
{
lean_object* v___x_878_; uint8_t v_tag_879_; 
lean_dec_ref(v_e_788_);
v___x_878_ = lean_box(0);
v_tag_879_ = 0;
struct lean_results_1 _res = {v___x_878_, v_tag_879_};
return _res;
}
v___jp_797_:
{
lean_object* v___y_807_; uint8_t v___y_808_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v_d_798_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
if (v___y_808_ == 0)
{
lean_dec(v___y_807_);
v_e_788_ = v_b_799_;
v_a_789_ = v___y_800_;
v_a_790_ = v___y_801_;
v_a_791_ = v___y_802_;
v_a_792_ = v___y_803_;
v_a_793_ = v___y_804_;
v_a_794_ = v___y_805_;
v_a_795_ = v___y_806_;
goto _start;
}
else
{
lean_dec_ref(v_b_799_);
struct lean_results_1 _res = {v___y_807_, v___y_808_};
return _res;
}
}
v___jp_811_:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_820_ = lean_unsigned_to_nat(0u);
v___x_821_ = lean_array_get_size(v___y_812_);
v___x_822_ = lean_box(0);
v___x_823_ = lean_nat_dec_lt(v___x_820_, v___x_821_);
if (v___x_823_ == 0)
{
uint8_t v_tag_824_; 
lean_dec_ref(v___y_812_);
v_tag_824_ = 0;
struct lean_results_1 _res = {v___x_822_, v_tag_824_};
return _res;
}
else
{
size_t v___x_825_; size_t v___x_826_; lean_object* v___y_827_; uint8_t v___y_828_; 
v___x_825_ = ((size_t)0ULL);
v___x_826_ = lean_usize_of_nat(v___x_821_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_FunInd_Collector_visit_spec__0(v___y_812_, v___x_825_, v___x_826_, v___x_822_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
lean_dec_ref(v___y_812_);
struct lean_results_1 _res = {v___y_827_, v___y_828_};
return _res;
}
}
v___jp_829_:
{
if (lean_ptr_tag(v_f_830_) == 4)
{
lean_object* v_declName_839_; lean_object* v_funName_840_; uint8_t v___x_841_; 
v_declName_839_ = lean_ctor_get(v_f_830_, 0);
lean_inc(v_declName_839_);
lean_dec_ref_known(v_f_830_, 2);
v_funName_840_ = lean_ctor_get(v___y_833_, 0);
v___x_841_ = lean_name_eq(v_declName_839_, v_funName_840_);
lean_dec(v_declName_839_);
if (v___x_841_ == 0)
{
lean_dec_ref(v_e_788_);
v___y_812_ = v_args_831_;
v___y_813_ = v___y_832_;
v___y_814_ = v___y_833_;
v___y_815_ = v___y_834_;
v___y_816_ = v___y_835_;
v___y_817_ = v___y_836_;
v___y_818_ = v___y_837_;
v___y_819_ = v___y_838_;
goto v___jp_811_;
}
else
{
uint8_t v___x_842_; 
v___x_842_ = l_Lean_Expr_hasLooseBVars(v_e_788_);
if (v___x_842_ == 0)
{
lean_object* v___y_843_; uint8_t v___y_844_; 
lean_inc_ref(v___y_833_);
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_saveFunInd___redArg(v_e_788_, v___y_833_, v_args_831_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v___y_843_ = _res.v0;
v___y_844_ = _res.v1;
}
if (v___y_844_ == 0)
{
lean_dec(v___y_843_);
v___y_812_ = v_args_831_;
v___y_813_ = v___y_832_;
v___y_814_ = v___y_833_;
v___y_815_ = v___y_834_;
v___y_816_ = v___y_835_;
v___y_817_ = v___y_836_;
v___y_818_ = v___y_837_;
v___y_819_ = v___y_838_;
goto v___jp_811_;
}
else
{
lean_dec_ref(v_args_831_);
struct lean_results_1 _res = {v___y_843_, v___y_844_};
return _res;
}
}
else
{
lean_dec_ref(v_e_788_);
v___y_812_ = v_args_831_;
v___y_813_ = v___y_832_;
v___y_814_ = v___y_833_;
v___y_815_ = v___y_834_;
v___y_816_ = v___y_835_;
v___y_817_ = v___y_836_;
v___y_818_ = v___y_837_;
v___y_819_ = v___y_838_;
goto v___jp_811_;
}
}
}
else
{
lean_object* v___y_845_; uint8_t v___y_846_; 
lean_dec_ref(v_e_788_);
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v_f_830_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
lean_dec(v___y_845_);
v___y_812_ = v_args_831_;
v___y_813_ = v___y_832_;
v___y_814_ = v___y_833_;
v___y_815_ = v___y_834_;
v___y_816_ = v___y_835_;
v___y_817_ = v___y_836_;
v___y_818_ = v___y_837_;
v___y_819_ = v___y_838_;
goto v___jp_811_;
}
else
{
lean_dec_ref(v_args_831_);
struct lean_results_1 _res = {v___y_845_, v___y_846_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_FunInd_Collector_visit_spec__0(lean_object* v_as_880_, size_t v_i_881_, size_t v_stop_882_, lean_object* v_b_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_){
_start:
{
uint8_t v___x_892_; 
v___x_892_ = lean_usize_dec_eq(v_i_881_, v_stop_882_);
if (v___x_892_ == 0)
{
lean_object* v___x_893_; lean_object* v___y_894_; uint8_t v___y_895_; 
v___x_893_ = lean_array_uget_borrowed(v_as_880_, v_i_881_);
lean_inc(v___x_893_);
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___x_893_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, v___y_890_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
if (v___y_895_ == 0)
{
size_t v___x_896_; size_t v___x_897_; 
v___x_896_ = ((size_t)1ULL);
v___x_897_ = lean_usize_add(v_i_881_, v___x_896_);
v_i_881_ = v___x_897_;
v_b_883_ = v___y_894_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_894_, v___y_895_};
return _res;
}
}
else
{
uint8_t v_tag_900_; 
v_tag_900_ = 0;
struct lean_results_1 _res = {v_b_883_, v_tag_900_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_FunInd_Collector_visit_spec__0___boxed(lean_object* v_as_901_, lean_object* v_i_902_, lean_object* v_stop_903_, lean_object* v_b_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
size_t v_i_boxed_913_; size_t v_stop_boxed_914_; lean_object* v_res_915_; 
v_i_boxed_913_ = lean_unbox_usize(v_i_902_);
lean_dec(v_i_902_);
v_stop_boxed_914_ = lean_unbox_usize(v_stop_903_);
lean_dec(v_stop_903_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_FunInd_Collector_visit_spec__0(v_as_901_, v_i_boxed_913_, v_stop_boxed_914_, v_b_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___y_905_);
lean_dec_ref(v_as_901_);
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_visit___boxed(lean_object* v_e_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
lean_object* v_res_925_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v_e_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
lean_dec(v_a_923_);
lean_dec_ref(v_a_922_);
lean_dec(v_a_921_);
lean_dec_ref(v_a_920_);
lean_dec(v_a_919_);
lean_dec_ref(v_a_918_);
lean_dec(v_a_917_);
return v_res_925_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1(lean_object* v_00_u03b2_926_, lean_object* v_m_927_, lean_object* v_a_928_){
_start:
{
uint8_t v___x_929_; 
v___x_929_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___redArg(v_m_927_, v_a_928_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1___boxed(lean_object* v_00_u03b2_930_, lean_object* v_m_931_, lean_object* v_a_932_){
_start:
{
uint8_t v_res_933_; lean_object* v_r_934_; 
v_res_933_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1(v_00_u03b2_930_, v_m_931_, v_a_932_);
lean_dec_ref(v_a_932_);
lean_dec_ref(v_m_931_);
v_r_934_ = lean_box(v_res_933_);
return v_r_934_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2(lean_object* v_00_u03b2_935_, lean_object* v_m_936_, lean_object* v_a_937_, lean_object* v_b_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2___redArg(v_m_936_, v_a_937_, v_b_938_);
return v___x_939_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1(lean_object* v_00_u03b2_940_, lean_object* v_a_941_, lean_object* v_x_942_){
_start:
{
uint8_t v___x_943_; 
v___x_943_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___redArg(v_a_941_, v_x_942_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1___boxed(lean_object* v_00_u03b2_944_, lean_object* v_a_945_, lean_object* v_x_946_){
_start:
{
uint8_t v_res_947_; lean_object* v_r_948_; 
v_res_947_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_FunInd_Collector_visit_spec__1_spec__1(v_00_u03b2_944_, v_a_945_, v_x_946_);
lean_dec(v_x_946_);
lean_dec_ref(v_a_945_);
v_r_948_ = lean_box(v_res_947_);
return v_r_948_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3(lean_object* v_00_u03b2_949_, lean_object* v_data_950_){
_start:
{
lean_object* v___x_951_; 
v___x_951_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3___redArg(v_data_950_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_952_, lean_object* v_i_953_, lean_object* v_source_954_, lean_object* v_target_955_){
_start:
{
lean_object* v___x_956_; 
v___x_956_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4___redArg(v_i_953_, v_source_954_, v_target_955_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_957_, lean_object* v_x_958_, lean_object* v_x_959_){
_start:
{
lean_object* v___x_960_; 
v___x_960_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Meta_FunInd_Collector_visit_spec__2_spec__3_spec__4_spec__5___redArg(v_x_958_, v_x_959_);
return v___x_960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(lean_object* v_e_961_, lean_object* v___y_962_){
_start:
{
uint8_t v___x_964_; 
v___x_964_ = l_Lean_Expr_hasMVar(v_e_961_);
if (v___x_964_ == 0)
{
uint8_t v_tag_965_; 
v_tag_965_ = 0;
struct lean_results_1 _res = {v_e_961_, v_tag_965_};
return _res;
}
else
{
lean_object* v___x_966_; lean_object* v_mctx_967_; lean_object* v___x_968_; lean_object* v_fst_969_; lean_object* v_snd_970_; lean_object* v___x_971_; lean_object* v_cache_972_; lean_object* v_zetaDeltaFVarIds_973_; lean_object* v_postponed_974_; lean_object* v_diag_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_984_; 
v___x_966_ = lean_st_ref_get(v___y_962_);
v_mctx_967_ = lean_ctor_get(v___x_966_, 0);
lean_inc_ref(v_mctx_967_);
lean_dec(v___x_966_);
v___x_968_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_961_, v_mctx_967_);
v_fst_969_ = lean_ctor_get(v___x_968_, 0);
lean_inc(v_fst_969_);
v_snd_970_ = lean_ctor_get(v___x_968_, 1);
lean_inc(v_snd_970_);
lean_dec_ref(v___x_968_);
v___x_971_ = lean_st_ref_take(v___y_962_);
v_cache_972_ = lean_ctor_get(v___x_971_, 1);
v_zetaDeltaFVarIds_973_ = lean_ctor_get(v___x_971_, 2);
v_postponed_974_ = lean_ctor_get(v___x_971_, 3);
v_diag_975_ = lean_ctor_get(v___x_971_, 4);
v_isSharedCheck_984_ = !lean_is_exclusive(v___x_971_);
if (v_isSharedCheck_984_ == 0)
{
lean_object* v_unused_985_; 
v_unused_985_ = lean_ctor_get(v___x_971_, 0);
lean_dec(v_unused_985_);
v___x_977_ = v___x_971_;
v_isShared_978_ = v_isSharedCheck_984_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_diag_975_);
lean_inc(v_postponed_974_);
lean_inc(v_zetaDeltaFVarIds_973_);
lean_inc(v_cache_972_);
lean_dec(v___x_971_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_984_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_980_; 
if (v_isShared_978_ == 0)
{
lean_ctor_set(v___x_977_, 0, v_snd_970_);
v___x_980_ = v___x_977_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v_snd_970_);
lean_ctor_set(v_reuseFailAlloc_983_, 1, v_cache_972_);
lean_ctor_set(v_reuseFailAlloc_983_, 2, v_zetaDeltaFVarIds_973_);
lean_ctor_set(v_reuseFailAlloc_983_, 3, v_postponed_974_);
lean_ctor_set(v_reuseFailAlloc_983_, 4, v_diag_975_);
v___x_980_ = v_reuseFailAlloc_983_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
lean_object* v___x_981_; uint8_t v_tag_982_; 
v___x_981_ = lean_st_ref_put(v___y_962_, v___x_980_);
v_tag_982_ = 0;
struct lean_results_1 _res = {v_fst_969_, v_tag_982_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg___boxed(lean_object* v_e_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
lean_object* v_res_989_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v_e_986_, v___y_987_);
v_res_989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_989_, 0, _res.v0);
}
lean_dec(v___y_987_);
return v_res_989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0(lean_object* v_e_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v_e_990_, v___y_995_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___boxed(lean_object* v_e_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0(v_e_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2_spec__5(lean_object* v_as_1011_, size_t v_sz_1012_, size_t v_i_1013_, lean_object* v_b_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
uint8_t v___x_1023_; 
v___x_1023_ = lean_usize_dec_lt(v_i_1013_, v_sz_1012_);
if (v___x_1023_ == 0)
{
uint8_t v_tag_1024_; 
v_tag_1024_ = 0;
struct lean_results_1 _res = {v_b_1014_, v_tag_1024_};
return _res;
}
else
{
lean_object* v_snd_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1058_; 
v_snd_1025_ = lean_ctor_get(v_b_1014_, 1);
v_isSharedCheck_1058_ = !lean_is_exclusive(v_b_1014_);
if (v_isSharedCheck_1058_ == 0)
{
lean_object* v_unused_1059_; 
v_unused_1059_ = lean_ctor_get(v_b_1014_, 0);
lean_dec(v_unused_1059_);
v___x_1027_ = v_b_1014_;
v_isShared_1028_ = v_isSharedCheck_1058_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_snd_1025_);
lean_dec(v_b_1014_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1058_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1029_; lean_object* v_a_1031_; lean_object* v_a_1039_; 
v___x_1029_ = lean_box(0);
v_a_1039_ = lean_array_uget_borrowed(v_as_1011_, v_i_1013_);
if (!lean_is_scalar(v_a_1039_))
{
lean_object* v_val_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
lean_dec(v_snd_1025_);
v_val_1040_ = lean_ctor_get(v_a_1039_, 0);
v___x_1041_ = lean_box(0);
v___x_1042_ = l_Lean_LocalDecl_isAuxDecl(v_val_1040_);
if (v___x_1042_ == 0)
{
lean_object* v___x_1043_; 
v___x_1043_ = l_Lean_LocalDecl_value_x3f(v_val_1040_, v___x_1042_);
if (lean_obj_tag(v___x_1043_) == 1)
{
lean_object* v_val_1044_; lean_object* v___y_1045_; uint8_t v___y_1046_; 
v_val_1044_ = lean_ctor_get(v___x_1043_, 0);
lean_inc(v_val_1044_);
lean_dec_ref_known(v___x_1043_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v_val_1044_, v___y_1019_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
if (v___y_1046_ == 0)
{
lean_object* v___y_1047_; uint8_t v___y_1048_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1045_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v___y_1047_ = _res.v0;
v___y_1048_ = _res.v1;
}
if (v___y_1048_ == 0)
{
lean_dec(v___y_1047_);
v_a_1031_ = v___x_1041_;
goto v___jp_1030_;
}
else
{
uint8_t v_tag_1049_; 
lean_del_object(v___x_1027_);
v_tag_1049_ = 1;
struct lean_results_1 _res = {v___y_1047_, v_tag_1049_};
return _res;
}
}
else
{
uint8_t v_tag_1050_; 
lean_del_object(v___x_1027_);
v_tag_1050_ = 1;
struct lean_results_1 _res = {v___y_1045_, v_tag_1050_};
return _res;
}
}
else
{
lean_object* v___x_1051_; lean_object* v___y_1052_; uint8_t v___y_1053_; 
lean_dec(v___x_1043_);
v___x_1051_ = l_Lean_LocalDecl_type(v_val_1040_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v___x_1051_, v___y_1019_);
v___y_1052_ = _res.v0;
v___y_1053_ = _res.v1;
}
if (v___y_1053_ == 0)
{
lean_object* v___y_1054_; uint8_t v___y_1055_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1052_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v___y_1054_ = _res.v0;
v___y_1055_ = _res.v1;
}
if (v___y_1055_ == 0)
{
lean_dec(v___y_1054_);
v_a_1031_ = v___x_1041_;
goto v___jp_1030_;
}
else
{
uint8_t v_tag_1056_; 
lean_del_object(v___x_1027_);
v_tag_1056_ = 1;
struct lean_results_1 _res = {v___y_1054_, v_tag_1056_};
return _res;
}
}
else
{
uint8_t v_tag_1057_; 
lean_del_object(v___x_1027_);
v_tag_1057_ = 1;
struct lean_results_1 _res = {v___y_1052_, v_tag_1057_};
return _res;
}
}
}
else
{
v_a_1031_ = v___x_1041_;
goto v___jp_1030_;
}
}
else
{
v_a_1031_ = v_snd_1025_;
goto v___jp_1030_;
}
v___jp_1030_:
{
lean_object* v___x_1033_; 
if (v_isShared_1028_ == 0)
{
lean_ctor_set(v___x_1027_, 1, v_a_1031_);
lean_ctor_set(v___x_1027_, 0, v___x_1029_);
v___x_1033_ = v___x_1027_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v___x_1029_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v_a_1031_);
v___x_1033_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
size_t v___x_1034_; size_t v___x_1035_; 
v___x_1034_ = ((size_t)1ULL);
v___x_1035_ = lean_usize_add(v_i_1013_, v___x_1034_);
v_i_1013_ = v___x_1035_;
v_b_1014_ = v___x_1033_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2_spec__5___boxed(lean_object* v_as_1060_, lean_object* v_sz_1061_, lean_object* v_i_1062_, lean_object* v_b_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
size_t v_sz_boxed_1072_; size_t v_i_boxed_1073_; lean_object* v_res_1074_; 
v_sz_boxed_1072_ = lean_unbox_usize(v_sz_1061_);
lean_dec(v_sz_1061_);
v_i_boxed_1073_ = lean_unbox_usize(v_i_1062_);
lean_dec(v_i_1062_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2_spec__5(v_as_1060_, v_sz_boxed_1072_, v_i_boxed_1073_, v_b_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v___y_1070_);
lean_dec_ref(v___y_1069_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec_ref(v_as_1060_);
return v_res_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2(lean_object* v_as_1075_, size_t v_sz_1076_, size_t v_i_1077_, lean_object* v_b_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
uint8_t v___x_1087_; 
v___x_1087_ = lean_usize_dec_lt(v_i_1077_, v_sz_1076_);
if (v___x_1087_ == 0)
{
uint8_t v_tag_1088_; 
v_tag_1088_ = 0;
struct lean_results_1 _res = {v_b_1078_, v_tag_1088_};
return _res;
}
else
{
lean_object* v_snd_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1122_; 
v_snd_1089_ = lean_ctor_get(v_b_1078_, 1);
v_isSharedCheck_1122_ = !lean_is_exclusive(v_b_1078_);
if (v_isSharedCheck_1122_ == 0)
{
lean_object* v_unused_1123_; 
v_unused_1123_ = lean_ctor_get(v_b_1078_, 0);
lean_dec(v_unused_1123_);
v___x_1091_ = v_b_1078_;
v_isShared_1092_ = v_isSharedCheck_1122_;
goto v_resetjp_1090_;
}
else
{
lean_inc(v_snd_1089_);
lean_dec(v_b_1078_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1122_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1093_; lean_object* v_a_1095_; lean_object* v_a_1103_; 
v___x_1093_ = lean_box(0);
v_a_1103_ = lean_array_uget_borrowed(v_as_1075_, v_i_1077_);
if (!lean_is_scalar(v_a_1103_))
{
lean_object* v_val_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
lean_dec(v_snd_1089_);
v_val_1104_ = lean_ctor_get(v_a_1103_, 0);
v___x_1105_ = lean_box(0);
v___x_1106_ = l_Lean_LocalDecl_isAuxDecl(v_val_1104_);
if (v___x_1106_ == 0)
{
lean_object* v___x_1107_; 
v___x_1107_ = l_Lean_LocalDecl_value_x3f(v_val_1104_, v___x_1106_);
if (lean_obj_tag(v___x_1107_) == 1)
{
lean_object* v_val_1108_; lean_object* v___y_1109_; uint8_t v___y_1110_; 
v_val_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc(v_val_1108_);
lean_dec_ref_known(v___x_1107_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v_val_1108_, v___y_1083_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
if (v___y_1110_ == 0)
{
lean_object* v___y_1111_; uint8_t v___y_1112_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1109_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
v___y_1111_ = _res.v0;
v___y_1112_ = _res.v1;
}
if (v___y_1112_ == 0)
{
lean_dec(v___y_1111_);
v_a_1095_ = v___x_1105_;
goto v___jp_1094_;
}
else
{
uint8_t v_tag_1113_; 
lean_del_object(v___x_1091_);
v_tag_1113_ = 1;
struct lean_results_1 _res = {v___y_1111_, v_tag_1113_};
return _res;
}
}
else
{
uint8_t v_tag_1114_; 
lean_del_object(v___x_1091_);
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1114_};
return _res;
}
}
else
{
lean_object* v___x_1115_; lean_object* v___y_1116_; uint8_t v___y_1117_; 
lean_dec(v___x_1107_);
v___x_1115_ = l_Lean_LocalDecl_type(v_val_1104_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v___x_1115_, v___y_1083_);
v___y_1116_ = _res.v0;
v___y_1117_ = _res.v1;
}
if (v___y_1117_ == 0)
{
lean_object* v___y_1118_; uint8_t v___y_1119_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1116_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
v___y_1118_ = _res.v0;
v___y_1119_ = _res.v1;
}
if (v___y_1119_ == 0)
{
lean_dec(v___y_1118_);
v_a_1095_ = v___x_1105_;
goto v___jp_1094_;
}
else
{
uint8_t v_tag_1120_; 
lean_del_object(v___x_1091_);
v_tag_1120_ = 1;
struct lean_results_1 _res = {v___y_1118_, v_tag_1120_};
return _res;
}
}
else
{
uint8_t v_tag_1121_; 
lean_del_object(v___x_1091_);
v_tag_1121_ = 1;
struct lean_results_1 _res = {v___y_1116_, v_tag_1121_};
return _res;
}
}
}
else
{
v_a_1095_ = v___x_1105_;
goto v___jp_1094_;
}
}
else
{
v_a_1095_ = v_snd_1089_;
goto v___jp_1094_;
}
v___jp_1094_:
{
lean_object* v___x_1097_; 
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 1, v_a_1095_);
lean_ctor_set(v___x_1091_, 0, v___x_1093_);
v___x_1097_ = v___x_1091_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1093_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_a_1095_);
v___x_1097_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
size_t v___x_1098_; size_t v___x_1099_; 
v___x_1098_ = ((size_t)1ULL);
v___x_1099_ = lean_usize_add(v_i_1077_, v___x_1098_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2_spec__5(v_as_1075_, v_sz_1076_, v___x_1099_, v___x_1097_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2___boxed(lean_object* v_as_1124_, lean_object* v_sz_1125_, lean_object* v_i_1126_, lean_object* v_b_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
size_t v_sz_boxed_1136_; size_t v_i_boxed_1137_; lean_object* v_res_1138_; 
v_sz_boxed_1136_ = lean_unbox_usize(v_sz_1125_);
lean_dec(v_sz_1125_);
v_i_boxed_1137_ = lean_unbox_usize(v_i_1126_);
lean_dec(v_i_1126_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2(v_as_1124_, v_sz_boxed_1136_, v_i_boxed_1137_, v_b_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_);
v_res_1138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1138_, 0, _res.v0);
}
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec(v___y_1128_);
lean_dec_ref(v_as_1124_);
return v_res_1138_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_1139_, size_t v_sz_1140_, size_t v_i_1141_, lean_object* v_b_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_){
_start:
{
uint8_t v___x_1151_; 
v___x_1151_ = lean_usize_dec_lt(v_i_1141_, v_sz_1140_);
if (v___x_1151_ == 0)
{
uint8_t v_tag_1152_; 
v_tag_1152_ = 0;
struct lean_results_1 _res = {v_b_1142_, v_tag_1152_};
return _res;
}
else
{
lean_object* v_snd_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1186_; 
v_snd_1153_ = lean_ctor_get(v_b_1142_, 1);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_b_1142_);
if (v_isSharedCheck_1186_ == 0)
{
lean_object* v_unused_1187_; 
v_unused_1187_ = lean_ctor_get(v_b_1142_, 0);
lean_dec(v_unused_1187_);
v___x_1155_ = v_b_1142_;
v_isShared_1156_ = v_isSharedCheck_1186_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_snd_1153_);
lean_dec(v_b_1142_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1186_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1157_; lean_object* v_a_1159_; lean_object* v_a_1167_; 
v___x_1157_ = lean_box(0);
v_a_1167_ = lean_array_uget_borrowed(v_as_1139_, v_i_1141_);
if (!lean_is_scalar(v_a_1167_))
{
lean_object* v_val_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; 
lean_dec(v_snd_1153_);
v_val_1168_ = lean_ctor_get(v_a_1167_, 0);
v___x_1169_ = lean_box(0);
v___x_1170_ = l_Lean_LocalDecl_isAuxDecl(v_val_1168_);
if (v___x_1170_ == 0)
{
lean_object* v___x_1171_; 
v___x_1171_ = l_Lean_LocalDecl_value_x3f(v_val_1168_, v___x_1170_);
if (lean_obj_tag(v___x_1171_) == 1)
{
lean_object* v_val_1172_; lean_object* v___y_1173_; uint8_t v___y_1174_; 
v_val_1172_ = lean_ctor_get(v___x_1171_, 0);
lean_inc(v_val_1172_);
lean_dec_ref_known(v___x_1171_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v_val_1172_, v___y_1147_);
v___y_1173_ = _res.v0;
v___y_1174_ = _res.v1;
}
if (v___y_1174_ == 0)
{
lean_object* v___y_1175_; uint8_t v___y_1176_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1173_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v___y_1175_ = _res.v0;
v___y_1176_ = _res.v1;
}
if (v___y_1176_ == 0)
{
lean_dec(v___y_1175_);
v_a_1159_ = v___x_1169_;
goto v___jp_1158_;
}
else
{
uint8_t v_tag_1177_; 
lean_del_object(v___x_1155_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1175_, v_tag_1177_};
return _res;
}
}
else
{
uint8_t v_tag_1178_; 
lean_del_object(v___x_1155_);
v_tag_1178_ = 1;
struct lean_results_1 _res = {v___y_1173_, v_tag_1178_};
return _res;
}
}
else
{
lean_object* v___x_1179_; lean_object* v___y_1180_; uint8_t v___y_1181_; 
lean_dec(v___x_1171_);
v___x_1179_ = l_Lean_LocalDecl_type(v_val_1168_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v___x_1179_, v___y_1147_);
v___y_1180_ = _res.v0;
v___y_1181_ = _res.v1;
}
if (v___y_1181_ == 0)
{
lean_object* v___y_1182_; uint8_t v___y_1183_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1180_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v___y_1182_ = _res.v0;
v___y_1183_ = _res.v1;
}
if (v___y_1183_ == 0)
{
lean_dec(v___y_1182_);
v_a_1159_ = v___x_1169_;
goto v___jp_1158_;
}
else
{
uint8_t v_tag_1184_; 
lean_del_object(v___x_1155_);
v_tag_1184_ = 1;
struct lean_results_1 _res = {v___y_1182_, v_tag_1184_};
return _res;
}
}
else
{
uint8_t v_tag_1185_; 
lean_del_object(v___x_1155_);
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___y_1180_, v_tag_1185_};
return _res;
}
}
}
else
{
v_a_1159_ = v___x_1169_;
goto v___jp_1158_;
}
}
else
{
v_a_1159_ = v_snd_1153_;
goto v___jp_1158_;
}
v___jp_1158_:
{
lean_object* v___x_1161_; 
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 1, v_a_1159_);
lean_ctor_set(v___x_1155_, 0, v___x_1157_);
v___x_1161_ = v___x_1155_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v___x_1157_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v_a_1159_);
v___x_1161_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
size_t v___x_1162_; size_t v___x_1163_; 
v___x_1162_ = ((size_t)1ULL);
v___x_1163_ = lean_usize_add(v_i_1141_, v___x_1162_);
v_i_1141_ = v___x_1163_;
v_b_1142_ = v___x_1161_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_1188_, lean_object* v_sz_1189_, lean_object* v_i_1190_, lean_object* v_b_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
size_t v_sz_boxed_1200_; size_t v_i_boxed_1201_; lean_object* v_res_1202_; 
v_sz_boxed_1200_ = lean_unbox_usize(v_sz_1189_);
lean_dec(v_sz_1189_);
v_i_boxed_1201_ = lean_unbox_usize(v_i_1190_);
lean_dec(v_i_1190_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3_spec__4(v_as_1188_, v_sz_boxed_1200_, v_i_boxed_1201_, v_b_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec(v___y_1194_);
lean_dec_ref(v___y_1193_);
lean_dec(v___y_1192_);
lean_dec_ref(v_as_1188_);
return v_res_1202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3(lean_object* v_as_1203_, size_t v_sz_1204_, size_t v_i_1205_, lean_object* v_b_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
uint8_t v___x_1215_; 
v___x_1215_ = lean_usize_dec_lt(v_i_1205_, v_sz_1204_);
if (v___x_1215_ == 0)
{
uint8_t v_tag_1216_; 
v_tag_1216_ = 0;
struct lean_results_1 _res = {v_b_1206_, v_tag_1216_};
return _res;
}
else
{
lean_object* v_snd_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1250_; 
v_snd_1217_ = lean_ctor_get(v_b_1206_, 1);
v_isSharedCheck_1250_ = !lean_is_exclusive(v_b_1206_);
if (v_isSharedCheck_1250_ == 0)
{
lean_object* v_unused_1251_; 
v_unused_1251_ = lean_ctor_get(v_b_1206_, 0);
lean_dec(v_unused_1251_);
v___x_1219_ = v_b_1206_;
v_isShared_1220_ = v_isSharedCheck_1250_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_snd_1217_);
lean_dec(v_b_1206_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1250_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; lean_object* v_a_1223_; lean_object* v_a_1231_; 
v___x_1221_ = lean_box(0);
v_a_1231_ = lean_array_uget_borrowed(v_as_1203_, v_i_1205_);
if (!lean_is_scalar(v_a_1231_))
{
lean_object* v_val_1232_; lean_object* v___x_1233_; uint8_t v___x_1234_; 
lean_dec(v_snd_1217_);
v_val_1232_ = lean_ctor_get(v_a_1231_, 0);
v___x_1233_ = lean_box(0);
v___x_1234_ = l_Lean_LocalDecl_isAuxDecl(v_val_1232_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1235_; 
v___x_1235_ = l_Lean_LocalDecl_value_x3f(v_val_1232_, v___x_1234_);
if (lean_obj_tag(v___x_1235_) == 1)
{
lean_object* v_val_1236_; lean_object* v___y_1237_; uint8_t v___y_1238_; 
v_val_1236_ = lean_ctor_get(v___x_1235_, 0);
lean_inc(v_val_1236_);
lean_dec_ref_known(v___x_1235_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v_val_1236_, v___y_1211_);
v___y_1237_ = _res.v0;
v___y_1238_ = _res.v1;
}
if (v___y_1238_ == 0)
{
lean_object* v___y_1239_; uint8_t v___y_1240_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1237_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1239_ = _res.v0;
v___y_1240_ = _res.v1;
}
if (v___y_1240_ == 0)
{
lean_dec(v___y_1239_);
v_a_1223_ = v___x_1233_;
goto v___jp_1222_;
}
else
{
uint8_t v_tag_1241_; 
lean_del_object(v___x_1219_);
v_tag_1241_ = 1;
struct lean_results_1 _res = {v___y_1239_, v_tag_1241_};
return _res;
}
}
else
{
uint8_t v_tag_1242_; 
lean_del_object(v___x_1219_);
v_tag_1242_ = 1;
struct lean_results_1 _res = {v___y_1237_, v_tag_1242_};
return _res;
}
}
else
{
lean_object* v___x_1243_; lean_object* v___y_1244_; uint8_t v___y_1245_; 
lean_dec(v___x_1235_);
v___x_1243_ = l_Lean_LocalDecl_type(v_val_1232_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v___x_1243_, v___y_1211_);
v___y_1244_ = _res.v0;
v___y_1245_ = _res.v1;
}
if (v___y_1245_ == 0)
{
lean_object* v___y_1246_; uint8_t v___y_1247_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_visit(v___y_1244_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
if (v___y_1247_ == 0)
{
lean_dec(v___y_1246_);
v_a_1223_ = v___x_1233_;
goto v___jp_1222_;
}
else
{
uint8_t v_tag_1248_; 
lean_del_object(v___x_1219_);
v_tag_1248_ = 1;
struct lean_results_1 _res = {v___y_1246_, v_tag_1248_};
return _res;
}
}
else
{
uint8_t v_tag_1249_; 
lean_del_object(v___x_1219_);
v_tag_1249_ = 1;
struct lean_results_1 _res = {v___y_1244_, v_tag_1249_};
return _res;
}
}
}
else
{
v_a_1223_ = v___x_1233_;
goto v___jp_1222_;
}
}
else
{
v_a_1223_ = v_snd_1217_;
goto v___jp_1222_;
}
v___jp_1222_:
{
lean_object* v___x_1225_; 
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 1, v_a_1223_);
lean_ctor_set(v___x_1219_, 0, v___x_1221_);
v___x_1225_ = v___x_1219_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v___x_1221_);
lean_ctor_set(v_reuseFailAlloc_1230_, 1, v_a_1223_);
v___x_1225_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
size_t v___x_1226_; size_t v___x_1227_; 
v___x_1226_ = ((size_t)1ULL);
v___x_1227_ = lean_usize_add(v_i_1205_, v___x_1226_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3_spec__4(v_as_1203_, v_sz_1204_, v___x_1227_, v___x_1225_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1252_, lean_object* v_sz_1253_, lean_object* v_i_1254_, lean_object* v_b_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
size_t v_sz_boxed_1264_; size_t v_i_boxed_1265_; lean_object* v_res_1266_; 
v_sz_boxed_1264_ = lean_unbox_usize(v_sz_1253_);
lean_dec(v_sz_1253_);
v_i_boxed_1265_ = lean_unbox_usize(v_i_1254_);
lean_dec(v_i_1254_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3(v_as_1252_, v_sz_boxed_1264_, v_i_boxed_1265_, v_b_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_);
v_res_1266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1266_, 0, _res.v0);
}
lean_dec(v___y_1262_);
lean_dec_ref(v___y_1261_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec(v___y_1256_);
lean_dec_ref(v_as_1252_);
return v_res_1266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1(lean_object* v_init_1267_, lean_object* v_n_1268_, lean_object* v_b_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
if (lean_ptr_tag(v_n_1268_) == 0)
{
lean_object* v_cs_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; size_t v_sz_1281_; size_t v___x_1282_; lean_object* v___y_1283_; uint8_t v___y_1284_; 
v_cs_1278_ = lean_ctor_get(v_n_1268_, 0);
v___x_1279_ = lean_box(0);
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v_b_1269_);
v_sz_1281_ = lean_array_size(v_cs_1278_);
v___x_1282_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__2(v_init_1267_, v_cs_1278_, v_sz_1281_, v___x_1282_, v___x_1280_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_);
v___y_1283_ = _res.v0;
v___y_1284_ = _res.v1;
}
if (v___y_1284_ == 0)
{
lean_object* v_fst_1285_; 
v_fst_1285_ = lean_ctor_get(v___y_1283_, 0);
if (!lean_is_scalar(v_fst_1285_))
{
lean_object* v_val_1289_; uint8_t v_tag_1290_; 
lean_inc_ref(v_fst_1285_);
lean_dec(v___y_1283_);
v_val_1289_ = lean_ctor_get(v_fst_1285_, 0);
lean_inc(v_val_1289_);
lean_dec_ref_known(v_fst_1285_, 1);
v_tag_1290_ = 0;
struct lean_results_1 _res = {v_val_1289_, v_tag_1290_};
return _res;
}
else
{
lean_object* v_snd_1286_; lean_object* v___x_1287_; uint8_t v_tag_1288_; 
v_snd_1286_ = lean_ctor_get(v___y_1283_, 1);
lean_inc(v_snd_1286_);
lean_dec(v___y_1283_);
v___x_1287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1287_, 0, v_snd_1286_);
v_tag_1288_ = 0;
struct lean_results_1 _res = {v___x_1287_, v_tag_1288_};
return _res;
}
}
else
{
uint8_t v_tag_1291_; 
v_tag_1291_ = 1;
struct lean_results_1 _res = {v___y_1283_, v_tag_1291_};
return _res;
}
}
else
{
lean_object* v_vs_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; size_t v_sz_1295_; size_t v___x_1296_; lean_object* v___y_1297_; uint8_t v___y_1298_; 
v_vs_1292_ = lean_ctor_get(v_n_1268_, 0);
v___x_1293_ = lean_box(0);
v___x_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
lean_ctor_set(v___x_1294_, 1, v_b_1269_);
v_sz_1295_ = lean_array_size(v_vs_1292_);
v___x_1296_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__3(v_vs_1292_, v_sz_1295_, v___x_1296_, v___x_1294_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_);
v___y_1297_ = _res.v0;
v___y_1298_ = _res.v1;
}
if (v___y_1298_ == 0)
{
lean_object* v_fst_1299_; 
v_fst_1299_ = lean_ctor_get(v___y_1297_, 0);
if (!lean_is_scalar(v_fst_1299_))
{
lean_object* v_val_1303_; uint8_t v_tag_1304_; 
lean_inc_ref(v_fst_1299_);
lean_dec(v___y_1297_);
v_val_1303_ = lean_ctor_get(v_fst_1299_, 0);
lean_inc(v_val_1303_);
lean_dec_ref_known(v_fst_1299_, 1);
v_tag_1304_ = 0;
struct lean_results_1 _res = {v_val_1303_, v_tag_1304_};
return _res;
}
else
{
lean_object* v_snd_1300_; lean_object* v___x_1301_; uint8_t v_tag_1302_; 
v_snd_1300_ = lean_ctor_get(v___y_1297_, 1);
lean_inc(v_snd_1300_);
lean_dec(v___y_1297_);
v___x_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1301_, 0, v_snd_1300_);
v_tag_1302_ = 0;
struct lean_results_1 _res = {v___x_1301_, v_tag_1302_};
return _res;
}
}
else
{
uint8_t v_tag_1305_; 
v_tag_1305_ = 1;
struct lean_results_1 _res = {v___y_1297_, v_tag_1305_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__2(lean_object* v_init_1306_, lean_object* v_as_1307_, size_t v_sz_1308_, size_t v_i_1309_, lean_object* v_b_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
uint8_t v___x_1319_; 
v___x_1319_ = lean_usize_dec_lt(v_i_1309_, v_sz_1308_);
if (v___x_1319_ == 0)
{
uint8_t v_tag_1320_; 
v_tag_1320_ = 0;
struct lean_results_1 _res = {v_b_1310_, v_tag_1320_};
return _res;
}
else
{
lean_object* v_snd_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1343_; 
v_snd_1321_ = lean_ctor_get(v_b_1310_, 1);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_b_1310_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; 
v_unused_1344_ = lean_ctor_get(v_b_1310_, 0);
lean_dec(v_unused_1344_);
v___x_1323_ = v_b_1310_;
v_isShared_1324_ = v_isSharedCheck_1343_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_snd_1321_);
lean_dec(v_b_1310_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1343_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
lean_object* v___x_1325_; lean_object* v_a_1326_; lean_object* v___y_1327_; uint8_t v___y_1328_; 
v___x_1325_ = lean_box(0);
v_a_1326_ = lean_array_uget_borrowed(v_as_1307_, v_i_1309_);
lean_inc(v_snd_1321_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1(v_init_1306_, v_a_1326_, v_snd_1321_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
if (v___y_1328_ == 0)
{
if (lean_obj_tag(v___y_1327_) == 0)
{
lean_object* v___x_1329_; lean_object* v___x_1331_; 
v___x_1329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1329_, 0, v___y_1327_);
if (v_isShared_1324_ == 0)
{
lean_ctor_set(v___x_1323_, 0, v___x_1329_);
v___x_1331_ = v___x_1323_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v___x_1329_);
lean_ctor_set(v_reuseFailAlloc_1333_, 1, v_snd_1321_);
v___x_1331_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
uint8_t v_tag_1332_; 
v_tag_1332_ = 0;
struct lean_results_1 _res = {v___x_1331_, v_tag_1332_};
return _res;
}
}
else
{
lean_object* v_a_1334_; lean_object* v___x_1336_; 
lean_dec(v_snd_1321_);
v_a_1334_ = lean_ctor_get(v___y_1327_, 0);
lean_inc(v_a_1334_);
lean_dec_ref_known(v___y_1327_, 1);
if (v_isShared_1324_ == 0)
{
lean_ctor_set(v___x_1323_, 1, v_a_1334_);
lean_ctor_set(v___x_1323_, 0, v___x_1325_);
v___x_1336_ = v___x_1323_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v___x_1325_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_a_1334_);
v___x_1336_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
size_t v___x_1337_; size_t v___x_1338_; 
v___x_1337_ = ((size_t)1ULL);
v___x_1338_ = lean_usize_add(v_i_1309_, v___x_1337_);
v_i_1309_ = v___x_1338_;
v_b_1310_ = v___x_1336_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1342_; 
lean_del_object(v___x_1323_);
lean_dec(v_snd_1321_);
v_tag_1342_ = 1;
struct lean_results_1 _res = {v___y_1327_, v_tag_1342_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__2___boxed(lean_object* v_init_1345_, lean_object* v_as_1346_, lean_object* v_sz_1347_, lean_object* v_i_1348_, lean_object* v_b_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
size_t v_sz_boxed_1358_; size_t v_i_boxed_1359_; lean_object* v_res_1360_; 
v_sz_boxed_1358_ = lean_unbox_usize(v_sz_1347_);
lean_dec(v_sz_1347_);
v_i_boxed_1359_ = lean_unbox_usize(v_i_1348_);
lean_dec(v_i_1348_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1_spec__2(v_init_1345_, v_as_1346_, v_sz_boxed_1358_, v_i_boxed_1359_, v_b_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
v_res_1360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1360_, 0, _res.v0);
}
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
lean_dec(v___y_1350_);
lean_dec_ref(v_as_1346_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1___boxed(lean_object* v_init_1361_, lean_object* v_n_1362_, lean_object* v_b_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
lean_object* v_res_1372_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1(v_init_1361_, v_n_1362_, v_b_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_);
v_res_1372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1372_, 0, _res.v0);
}
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
lean_dec(v___y_1368_);
lean_dec_ref(v___y_1367_);
lean_dec(v___y_1366_);
lean_dec_ref(v___y_1365_);
lean_dec(v___y_1364_);
lean_dec_ref(v_n_1362_);
return v_res_1372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1(lean_object* v_t_1373_, lean_object* v_init_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_){
_start:
{
lean_object* v_root_1383_; lean_object* v_tail_1384_; lean_object* v___y_1385_; uint8_t v___y_1386_; 
v_root_1383_ = lean_ctor_get(v_t_1373_, 0);
v_tail_1384_ = lean_ctor_get(v_t_1373_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__1(v_init_1374_, v_root_1383_, v_init_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_);
v___y_1385_ = _res.v0;
v___y_1386_ = _res.v1;
}
if (v___y_1386_ == 0)
{
if (lean_obj_tag(v___y_1385_) == 0)
{
lean_object* v_a_1387_; uint8_t v_tag_1388_; 
v_a_1387_ = lean_ctor_get(v___y_1385_, 0);
lean_inc(v_a_1387_);
lean_dec_ref_known(v___y_1385_, 1);
v_tag_1388_ = 0;
struct lean_results_1 _res = {v_a_1387_, v_tag_1388_};
return _res;
}
else
{
lean_object* v_a_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; size_t v_sz_1392_; size_t v___x_1393_; lean_object* v___y_1394_; uint8_t v___y_1395_; 
v_a_1389_ = lean_ctor_get(v___y_1385_, 0);
lean_inc(v_a_1389_);
lean_dec_ref_known(v___y_1385_, 1);
v___x_1390_ = lean_box(0);
v___x_1391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1391_, 0, v___x_1390_);
lean_ctor_set(v___x_1391_, 1, v_a_1389_);
v_sz_1392_ = lean_array_size(v_tail_1384_);
v___x_1393_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1_spec__2(v_tail_1384_, v_sz_1392_, v___x_1393_, v___x_1391_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_);
v___y_1394_ = _res.v0;
v___y_1395_ = _res.v1;
}
if (v___y_1395_ == 0)
{
lean_object* v_fst_1396_; 
v_fst_1396_ = lean_ctor_get(v___y_1394_, 0);
if (!lean_is_scalar(v_fst_1396_))
{
lean_object* v_val_1399_; uint8_t v_tag_1400_; 
lean_inc_ref(v_fst_1396_);
lean_dec(v___y_1394_);
v_val_1399_ = lean_ctor_get(v_fst_1396_, 0);
lean_inc(v_val_1399_);
lean_dec_ref_known(v_fst_1396_, 1);
v_tag_1400_ = 0;
struct lean_results_1 _res = {v_val_1399_, v_tag_1400_};
return _res;
}
else
{
lean_object* v_snd_1397_; uint8_t v_tag_1398_; 
v_snd_1397_ = lean_ctor_get(v___y_1394_, 1);
lean_inc(v_snd_1397_);
lean_dec(v___y_1394_);
v_tag_1398_ = 0;
struct lean_results_1 _res = {v_snd_1397_, v_tag_1398_};
return _res;
}
}
else
{
uint8_t v_tag_1401_; 
v_tag_1401_ = 1;
struct lean_results_1 _res = {v___y_1394_, v_tag_1401_};
return _res;
}
}
}
else
{
uint8_t v_tag_1402_; 
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___y_1385_, v_tag_1402_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1___boxed(lean_object* v_t_1403_, lean_object* v_init_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v_res_1413_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1(v_t_1403_, v_init_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_);
v_res_1413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1413_, 0, _res.v0);
}
lean_dec(v___y_1411_);
lean_dec_ref(v___y_1410_);
lean_dec(v___y_1409_);
lean_dec_ref(v___y_1408_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec_ref(v_t_1403_);
return v_res_1413_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go(lean_object* v_mvarId_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_){
_start:
{
lean_object* v_lctx_1423_; lean_object* v_decls_1424_; lean_object* v___x_1425_; lean_object* v___y_1426_; uint8_t v___y_1427_; 
v_lctx_1423_ = lean_ctor_get(v_a_1418_, 2);
v_decls_1424_ = lean_ctor_get(v_lctx_1423_, 1);
v___x_1425_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__1(v_decls_1424_, v___x_1425_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
v___y_1426_ = _res.v0;
v___y_1427_ = _res.v1;
}
if (v___y_1427_ == 0)
{
lean_object* v___y_1428_; uint8_t v___y_1429_; 
lean_dec(v___y_1426_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1414_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
lean_object* v___y_1430_; uint8_t v___y_1431_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go_spec__0___redArg(v___y_1428_, v_a_1419_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
return l_Lean_Meta_FunInd_Collector_visit(v___y_1430_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_);
}
else
{
uint8_t v_tag_1434_; 
v_tag_1434_ = 1;
struct lean_results_1 _res = {v___y_1430_, v_tag_1434_};
return _res;
}
}
else
{
uint8_t v_tag_1435_; 
v_tag_1435_ = 1;
struct lean_results_1 _res = {v___y_1428_, v_tag_1435_};
return _res;
}
}
else
{
lean_dec(v_mvarId_1414_);
struct lean_results_1 _res = {v___y_1426_, v___y_1427_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go___boxed(lean_object* v_mvarId_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_){
_start:
{
lean_object* v_res_1445_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go(v_mvarId_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_);
v_res_1445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1445_, 0, _res.v0);
}
lean_dec(v_a_1443_);
lean_dec_ref(v_a_1442_);
lean_dec(v_a_1441_);
lean_dec_ref(v_a_1440_);
lean_dec(v_a_1439_);
lean_dec_ref(v_a_1438_);
lean_dec(v_a_1437_);
return v_res_1445_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___redArg(lean_object* v_mvarId_1446_, lean_object* v_x_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v___y_1453_; uint8_t v___y_1454_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1446_, v_x_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v___y_1453_ = _res.v0;
v___y_1454_ = _res.v1;
}
if (v___y_1454_ == 0)
{
uint8_t v_tag_1455_; 
v_tag_1455_ = 0;
struct lean_results_1 _res = {v___y_1453_, v_tag_1455_};
return _res;
}
else
{
uint8_t v_tag_1456_; 
v_tag_1456_ = 1;
struct lean_results_1 _res = {v___y_1453_, v_tag_1456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___redArg___boxed(lean_object* v_mvarId_1457_, lean_object* v_x_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___redArg(v_mvarId_1457_, v_x_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
return v_res_1464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0(lean_object* v_00_u03b1_1465_, lean_object* v_mvarId_1466_, lean_object* v_x_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___redArg(v_mvarId_1466_, v_x_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___boxed(lean_object* v_00_u03b1_1475_, lean_object* v_mvarId_1476_, lean_object* v_x_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_){
_start:
{
lean_object* v_res_1483_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0(v_00_u03b1_1475_, v_mvarId_1476_, v_x_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_);
v_res_1483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1483_, 0, _res.v0);
}
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
return v_res_1483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_main___lam__0(lean_object* v___x_1484_, lean_object* v___x_1485_, lean_object* v_mvarId_1486_, lean_object* v_needle_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___y_1495_; uint8_t v___y_1496_; 
v___x_1493_ = lean_st_mk_ref(v___x_1484_);
v___x_1494_ = lean_st_mk_ref(v___x_1485_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_Collector_main_go(v_mvarId_1486_, v___x_1494_, v_needle_1487_, v___x_1493_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_);
v___y_1495_ = _res.v0;
v___y_1496_ = _res.v1;
}
if (v___y_1496_ == 0)
{
lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v_calls_1499_; uint8_t v_tag_1500_; 
lean_dec(v___y_1495_);
v___x_1497_ = lean_st_ref_get(v___x_1494_);
lean_dec(v___x_1494_);
lean_dec(v___x_1497_);
v___x_1498_ = lean_st_ref_get(v___x_1493_);
lean_dec(v___x_1493_);
v_calls_1499_ = lean_ctor_get(v___x_1498_, 0);
lean_inc_ref(v_calls_1499_);
lean_dec(v___x_1498_);
v_tag_1500_ = 0;
struct lean_results_1 _res = {v_calls_1499_, v_tag_1500_};
return _res;
}
else
{
uint8_t v_tag_1501_; 
lean_dec(v___x_1494_);
lean_dec(v___x_1493_);
v_tag_1501_ = 1;
struct lean_results_1 _res = {v___y_1495_, v_tag_1501_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_main___lam__0___boxed(lean_object* v___x_1502_, lean_object* v___x_1503_, lean_object* v_mvarId_1504_, lean_object* v_needle_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_res_1511_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_main___lam__0(v___x_1502_, v___x_1503_, v_mvarId_1504_, v_needle_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
v_res_1511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1511_, 0, _res.v0);
}
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec_ref(v_needle_1505_);
return v_res_1511_;
}
}
static lean_object* _init_l_Lean_Meta_FunInd_Collector_main___closed__0(void){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1512_ = lean_unsigned_to_nat(64u);
v___x_1513_ = l_Lean_mkPtrSet___redArg(v___x_1512_);
return v___x_1513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_Collector_main(lean_object* v_needle_1514_, lean_object* v_mvarId_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_){
_start:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___f_1523_; 
v___x_1521_ = lean_obj_once(&l_Lean_Meta_FunInd_Collector_main___closed__0, &l_Lean_Meta_FunInd_Collector_main___closed__0_once, _init_l_Lean_Meta_FunInd_Collector_main___closed__0);
v___x_1522_ = lean_obj_once(&l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3, &l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3_once, _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls___closed__3);
lean_inc(v_mvarId_1515_);
v___f_1523_ = lean_alloc_closure((void*)(l_Lean_Meta_FunInd_Collector_main___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1523_, 0, v___x_1522_);
lean_closure_set(v___f_1523_, 1, v___x_1521_);
lean_closure_set(v___f_1523_, 2, v_mvarId_1515_);
lean_closure_set(v___f_1523_, 3, v_needle_1514_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_FunInd_Collector_main_spec__0___redArg(v_mvarId_1515_, v___f_1523_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_Collector_main___boxed(lean_object* v_needle_1526_, lean_object* v_mvarId_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_){
_start:
{
lean_object* v_res_1533_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_Collector_main(v_needle_1526_, v_mvarId_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_);
v_res_1533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1533_, 0, _res.v0);
}
lean_dec(v_a_1531_);
lean_dec_ref(v_a_1530_);
lean_dec(v_a_1529_);
lean_dec_ref(v_a_1528_);
return v_res_1533_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_collect_unsafe__1(lean_object* v_needle_1534_, lean_object* v_mvarId_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_){
_start:
{
return l_Lean_Meta_FunInd_Collector_main(v_needle_1534_, v_mvarId_1535_, v_a_1536_, v_a_1537_, v_a_1538_, v_a_1539_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_collect_unsafe__1___boxed(lean_object* v_needle_1543_, lean_object* v_mvarId_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_){
_start:
{
lean_object* v_res_1550_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_FunIndCollect_0__Lean_Meta_FunInd_collect_unsafe__1(v_needle_1543_, v_mvarId_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
v_res_1550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1550_, 0, _res.v0);
}
lean_dec(v_a_1548_);
lean_dec_ref(v_a_1547_);
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
return v_res_1550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_FunInd_collect(lean_object* v_needle_1551_, lean_object* v_mvarId_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_){
_start:
{
return l_Lean_Meta_FunInd_Collector_main(v_needle_1551_, v_mvarId_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_FunInd_collect___boxed(lean_object* v_needle_1560_, lean_object* v_mvarId_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_){
_start:
{
lean_object* v_res_1567_; 
{
struct lean_results_1 _res = l_Lean_Meta_FunInd_collect(v_needle_1560_, v_mvarId_1561_, v_a_1562_, v_a_1563_, v_a_1564_, v_a_1565_);
v_res_1567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1567_, 0, _res.v0);
}
lean_dec(v_a_1565_);
lean_dec_ref(v_a_1564_);
lean_dec(v_a_1563_);
lean_dec_ref(v_a_1562_);
return v_res_1567_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_FunIndInfo(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_FunIndCollect(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_FunIndInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls = _init_l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls();
lean_mark_persistent(l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_FunIndCollect(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_FunIndInfo(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_FunIndCollect(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_FunIndInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_FunIndCollect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_FunIndCollect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_FunIndCollect(builtin);
}
#ifdef __cplusplus
}
#endif
