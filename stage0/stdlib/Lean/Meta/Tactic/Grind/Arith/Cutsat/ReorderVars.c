// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.ReorderVars
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types import Lean.Meta.Tactic.Grind.Arith.Cutsat.EqCnstr import Lean.Meta.Tactic.Grind.Arith.Cutsat.DvdCnstr import Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr import Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv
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
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
uint8_t l_Lean_PersistentArray_isEmpty___redArg(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArray_default___redArg();
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Array_range(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_norm(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGoalStackDepth___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_norm(lean_object*);
uint8_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_le(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_instBEqPoly_beq(lean_object*, lean_object*);
uint64_t l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__0_value),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__7_value),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__2_value),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__3_value),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__4_value),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__5_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__8_value),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__6_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__37(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__28(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__34(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__22(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "old2new: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "reorder"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__6_value;
static const lean_array_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__7_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "search"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__8_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__5_value),LEAN_SCALAR_PTR_LITERAL(87, 130, 109, 65, 232, 6, 169, 172)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__9_value),LEAN_SCALAR_PTR_LITERAL(116, 65, 210, 255, 142, 133, 148, 120)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__6_value),LEAN_SCALAR_PTR_LITERAL(236, 159, 191, 181, 87, 7, 198, 44)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "new2old: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__5_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__6_value),LEAN_SCALAR_PTR_LITERAL(144, 165, 104, 86, 70, 21, 218, 13)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "reordering variables, epoch: "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__16_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed__const__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(lean_object* v_a_5_, lean_object* v_x_6_, lean_object* v_a_7_){
_start:
{
lean_object* v___x_9_; lean_object* v___y_11_; lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_9_ = lean_box(0);
v___x_14_ = lean_array_get_size(v_a_7_);
v___x_15_ = lean_nat_dec_lt(v_x_6_, v___x_14_);
if (v___x_15_ == 0)
{
lean_dec(v_a_5_);
v___y_11_ = v_a_7_;
goto v___jp_10_;
}
else
{
lean_object* v_v_16_; lean_object* v_maxLowerCoeff_17_; lean_object* v_maxUpperCoeff_18_; lean_object* v_maxDvdCoeff_19_; lean_object* v_minCoeff_20_; lean_object* v_penalty_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_33_; 
v_v_16_ = lean_array_fget(v_a_7_, v_x_6_);
v_maxLowerCoeff_17_ = lean_ctor_get(v_v_16_, 0);
v_maxUpperCoeff_18_ = lean_ctor_get(v_v_16_, 1);
v_maxDvdCoeff_19_ = lean_ctor_get(v_v_16_, 2);
v_minCoeff_20_ = lean_ctor_get(v_v_16_, 3);
v_penalty_21_ = lean_ctor_get(v_v_16_, 4);
v_isSharedCheck_33_ = !lean_is_exclusive(v_v_16_);
if (v_isSharedCheck_33_ == 0)
{
v___x_23_ = v_v_16_;
v_isShared_24_ = v_isSharedCheck_33_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_penalty_21_);
lean_inc(v_minCoeff_20_);
lean_inc(v_maxDvdCoeff_19_);
lean_inc(v_maxUpperCoeff_18_);
lean_inc(v_maxLowerCoeff_17_);
lean_dec(v_v_16_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_33_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v_xs_x27_25_; lean_object* v___y_27_; uint8_t v___x_32_; 
v_xs_x27_25_ = lean_array_fset(v_a_7_, v_x_6_, v___x_9_);
v___x_32_ = lean_nat_dec_le(v_a_5_, v_maxLowerCoeff_17_);
if (v___x_32_ == 0)
{
lean_dec(v_maxLowerCoeff_17_);
v___y_27_ = v_a_5_;
goto v___jp_26_;
}
else
{
lean_dec(v_a_5_);
v___y_27_ = v_maxLowerCoeff_17_;
goto v___jp_26_;
}
v___jp_26_:
{
lean_object* v___x_29_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 0, v___y_27_);
v___x_29_ = v___x_23_;
goto v_reusejp_28_;
}
else
{
lean_object* v_reuseFailAlloc_31_; 
v_reuseFailAlloc_31_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_31_, 0, v___y_27_);
lean_ctor_set(v_reuseFailAlloc_31_, 1, v_maxUpperCoeff_18_);
lean_ctor_set(v_reuseFailAlloc_31_, 2, v_maxDvdCoeff_19_);
lean_ctor_set(v_reuseFailAlloc_31_, 3, v_minCoeff_20_);
lean_ctor_set(v_reuseFailAlloc_31_, 4, v_penalty_21_);
v___x_29_ = v_reuseFailAlloc_31_;
goto v_reusejp_28_;
}
v_reusejp_28_:
{
lean_object* v___x_30_; 
v___x_30_ = lean_array_fset(v_xs_x27_25_, v_x_6_, v___x_29_);
v___y_11_ = v___x_30_;
goto v___jp_10_;
}
}
}
}
v___jp_10_:
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v___x_9_);
lean_ctor_set(v___x_12_, 1, v___y_11_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg___boxed(lean_object* v_a_34_, lean_object* v_x_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(v_a_34_, v_x_35_, v_a_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v_x_35_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower(lean_object* v_a_39_, lean_object* v_x_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(v_a_39_, v_x_40_, v_a_41_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___boxed(lean_object* v_a_55_, lean_object* v_x_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower(v_a_55_, v_x_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec(v_a_58_);
lean_dec(v_x_56_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(lean_object* v_a_70_, lean_object* v_x_71_, lean_object* v_a_72_){
_start:
{
lean_object* v___x_74_; lean_object* v___y_76_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_74_ = lean_box(0);
v___x_79_ = lean_array_get_size(v_a_72_);
v___x_80_ = lean_nat_dec_lt(v_x_71_, v___x_79_);
if (v___x_80_ == 0)
{
lean_dec(v_a_70_);
v___y_76_ = v_a_72_;
goto v___jp_75_;
}
else
{
lean_object* v_v_81_; lean_object* v_maxLowerCoeff_82_; lean_object* v_maxUpperCoeff_83_; lean_object* v_maxDvdCoeff_84_; lean_object* v_minCoeff_85_; lean_object* v_penalty_86_; lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_98_; 
v_v_81_ = lean_array_fget(v_a_72_, v_x_71_);
v_maxLowerCoeff_82_ = lean_ctor_get(v_v_81_, 0);
v_maxUpperCoeff_83_ = lean_ctor_get(v_v_81_, 1);
v_maxDvdCoeff_84_ = lean_ctor_get(v_v_81_, 2);
v_minCoeff_85_ = lean_ctor_get(v_v_81_, 3);
v_penalty_86_ = lean_ctor_get(v_v_81_, 4);
v_isSharedCheck_98_ = !lean_is_exclusive(v_v_81_);
if (v_isSharedCheck_98_ == 0)
{
v___x_88_ = v_v_81_;
v_isShared_89_ = v_isSharedCheck_98_;
goto v_resetjp_87_;
}
else
{
lean_inc(v_penalty_86_);
lean_inc(v_minCoeff_85_);
lean_inc(v_maxDvdCoeff_84_);
lean_inc(v_maxUpperCoeff_83_);
lean_inc(v_maxLowerCoeff_82_);
lean_dec(v_v_81_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_98_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
lean_object* v_xs_x27_90_; lean_object* v___y_92_; uint8_t v___x_97_; 
v_xs_x27_90_ = lean_array_fset(v_a_72_, v_x_71_, v___x_74_);
v___x_97_ = lean_nat_dec_le(v_a_70_, v_maxUpperCoeff_83_);
if (v___x_97_ == 0)
{
lean_dec(v_maxUpperCoeff_83_);
v___y_92_ = v_a_70_;
goto v___jp_91_;
}
else
{
lean_dec(v_a_70_);
v___y_92_ = v_maxUpperCoeff_83_;
goto v___jp_91_;
}
v___jp_91_:
{
lean_object* v___x_94_; 
if (v_isShared_89_ == 0)
{
lean_ctor_set(v___x_88_, 1, v___y_92_);
v___x_94_ = v___x_88_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_96_; 
v_reuseFailAlloc_96_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_96_, 0, v_maxLowerCoeff_82_);
lean_ctor_set(v_reuseFailAlloc_96_, 1, v___y_92_);
lean_ctor_set(v_reuseFailAlloc_96_, 2, v_maxDvdCoeff_84_);
lean_ctor_set(v_reuseFailAlloc_96_, 3, v_minCoeff_85_);
lean_ctor_set(v_reuseFailAlloc_96_, 4, v_penalty_86_);
v___x_94_ = v_reuseFailAlloc_96_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
lean_object* v___x_95_; 
v___x_95_ = lean_array_fset(v_xs_x27_90_, v_x_71_, v___x_94_);
v___y_76_ = v___x_95_;
goto v___jp_75_;
}
}
}
}
v___jp_75_:
{
lean_object* v___x_77_; uint8_t v_tag_78_; 
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_74_);
lean_ctor_set(v___x_77_, 1, v___y_76_);
v_tag_78_ = 0;
struct lean_results_1 _res = {v___x_77_, v_tag_78_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg___boxed(lean_object* v_a_99_, lean_object* v_x_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(v_a_99_, v_x_100_, v_a_101_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec(v_x_100_);
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper(lean_object* v_a_104_, lean_object* v_x_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(v_a_104_, v_x_105_, v_a_106_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___boxed(lean_object* v_a_120_, lean_object* v_x_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper(v_a_120_, v_x_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec(v_a_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
lean_dec(v_a_124_);
lean_dec(v_a_123_);
lean_dec(v_x_121_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(lean_object* v_a_135_, lean_object* v_x_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_139_; lean_object* v___y_141_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_139_ = lean_box(0);
v___x_144_ = lean_array_get_size(v_a_137_);
v___x_145_ = lean_nat_dec_lt(v_x_136_, v___x_144_);
if (v___x_145_ == 0)
{
lean_dec(v_a_135_);
v___y_141_ = v_a_137_;
goto v___jp_140_;
}
else
{
lean_object* v_v_146_; lean_object* v_maxLowerCoeff_147_; lean_object* v_maxUpperCoeff_148_; lean_object* v_maxDvdCoeff_149_; lean_object* v_minCoeff_150_; lean_object* v_penalty_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_165_; 
v_v_146_ = lean_array_fget(v_a_137_, v_x_136_);
v_maxLowerCoeff_147_ = lean_ctor_get(v_v_146_, 0);
v_maxUpperCoeff_148_ = lean_ctor_get(v_v_146_, 1);
v_maxDvdCoeff_149_ = lean_ctor_get(v_v_146_, 2);
v_minCoeff_150_ = lean_ctor_get(v_v_146_, 3);
v_penalty_151_ = lean_ctor_get(v_v_146_, 4);
v_isSharedCheck_165_ = !lean_is_exclusive(v_v_146_);
if (v_isSharedCheck_165_ == 0)
{
v___x_153_ = v_v_146_;
v_isShared_154_ = v_isSharedCheck_165_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_penalty_151_);
lean_inc(v_minCoeff_150_);
lean_inc(v_maxDvdCoeff_149_);
lean_inc(v_maxUpperCoeff_148_);
lean_inc(v_maxLowerCoeff_147_);
lean_dec(v_v_146_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_165_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v_xs_x27_155_; lean_object* v___y_157_; lean_object* v___x_162_; uint8_t v___x_163_; 
v_xs_x27_155_ = lean_array_fset(v_a_137_, v_x_136_, v___x_139_);
v___x_162_ = lean_unsigned_to_nat(0u);
v___x_163_ = lean_nat_dec_eq(v_minCoeff_150_, v___x_162_);
if (v___x_163_ == 0)
{
uint8_t v___x_164_; 
v___x_164_ = lean_nat_dec_le(v_a_135_, v_minCoeff_150_);
if (v___x_164_ == 0)
{
lean_dec(v_a_135_);
v___y_157_ = v_minCoeff_150_;
goto v___jp_156_;
}
else
{
lean_dec(v_minCoeff_150_);
v___y_157_ = v_a_135_;
goto v___jp_156_;
}
}
else
{
lean_dec(v_minCoeff_150_);
v___y_157_ = v_a_135_;
goto v___jp_156_;
}
v___jp_156_:
{
lean_object* v___x_159_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 3, v___y_157_);
v___x_159_ = v___x_153_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v_maxLowerCoeff_147_);
lean_ctor_set(v_reuseFailAlloc_161_, 1, v_maxUpperCoeff_148_);
lean_ctor_set(v_reuseFailAlloc_161_, 2, v_maxDvdCoeff_149_);
lean_ctor_set(v_reuseFailAlloc_161_, 3, v___y_157_);
lean_ctor_set(v_reuseFailAlloc_161_, 4, v_penalty_151_);
v___x_159_ = v_reuseFailAlloc_161_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
lean_object* v___x_160_; 
v___x_160_ = lean_array_fset(v_xs_x27_155_, v_x_136_, v___x_159_);
v___y_141_ = v___x_160_;
goto v___jp_140_;
}
}
}
}
v___jp_140_:
{
lean_object* v___x_142_; uint8_t v_tag_143_; 
v___x_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_139_);
lean_ctor_set(v___x_142_, 1, v___y_141_);
v_tag_143_ = 0;
struct lean_results_1 _res = {v___x_142_, v_tag_143_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg___boxed(lean_object* v_a_166_, lean_object* v_x_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(v_a_166_, v_x_167_, v_a_168_);
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
lean_dec(v_x_167_);
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin(lean_object* v_a_171_, lean_object* v_x_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(v_a_171_, v_x_172_, v_a_173_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___boxed(lean_object* v_a_187_, lean_object* v_x_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin(v_a_187_, v_x_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_);
v_res_201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_201_, 0, _res.v0);
}
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec(v_a_190_);
lean_dec(v_x_188_);
return v_res_201_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_202_ = lean_unsigned_to_nat(0u);
v___x_203_ = lean_nat_to_int(v___x_202_);
return v___x_203_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(lean_object* v_a_204_, lean_object* v_x_205_, lean_object* v_a_206_){
_start:
{
lean_object* v___x_208_; lean_object* v___y_209_; uint8_t v___y_210_; lean_object* v_snd_211_; lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_208_ = lean_nat_abs(v_a_204_);
lean_inc(v___x_208_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(v___x_208_, v_x_205_, v_a_206_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
v_snd_211_ = lean_ctor_get(v___y_209_, 1);
lean_inc(v_snd_211_);
lean_dec(v___y_209_);
v___x_212_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0);
v___x_213_ = lean_int_dec_lt(v_a_204_, v___x_212_);
if (v___x_213_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(v___x_208_, v_x_205_, v_snd_211_);
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(v___x_208_, v_x_205_, v_snd_211_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___boxed(lean_object* v_a_218_, lean_object* v_x_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(v_a_218_, v_x_219_, v_a_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v_x_219_);
lean_dec(v_a_218_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff(lean_object* v_a_223_, lean_object* v_x_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(v_a_223_, v_x_224_, v_a_225_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___boxed(lean_object* v_a_239_, lean_object* v_x_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v_res_253_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff(v_a_239_, v_x_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_);
v_res_253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_253_, 0, _res.v0);
}
lean_dec(v_a_251_);
lean_dec_ref(v_a_250_);
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec(v_a_243_);
lean_dec(v_a_242_);
lean_dec(v_x_240_);
lean_dec(v_a_239_);
return v_res_253_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(lean_object* v_a_254_, lean_object* v_x_255_, lean_object* v_a_256_){
_start:
{
lean_object* v___x_258_; lean_object* v___y_260_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_258_ = lean_box(0);
v___x_263_ = lean_array_get_size(v_a_256_);
v___x_264_ = lean_nat_dec_lt(v_x_255_, v___x_263_);
if (v___x_264_ == 0)
{
lean_dec(v_a_254_);
v___y_260_ = v_a_256_;
goto v___jp_259_;
}
else
{
lean_object* v_v_265_; lean_object* v_maxLowerCoeff_266_; lean_object* v_maxUpperCoeff_267_; lean_object* v_maxDvdCoeff_268_; lean_object* v_minCoeff_269_; lean_object* v_penalty_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_282_; 
v_v_265_ = lean_array_fget(v_a_256_, v_x_255_);
v_maxLowerCoeff_266_ = lean_ctor_get(v_v_265_, 0);
v_maxUpperCoeff_267_ = lean_ctor_get(v_v_265_, 1);
v_maxDvdCoeff_268_ = lean_ctor_get(v_v_265_, 2);
v_minCoeff_269_ = lean_ctor_get(v_v_265_, 3);
v_penalty_270_ = lean_ctor_get(v_v_265_, 4);
v_isSharedCheck_282_ = !lean_is_exclusive(v_v_265_);
if (v_isSharedCheck_282_ == 0)
{
v___x_272_ = v_v_265_;
v_isShared_273_ = v_isSharedCheck_282_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_penalty_270_);
lean_inc(v_minCoeff_269_);
lean_inc(v_maxDvdCoeff_268_);
lean_inc(v_maxUpperCoeff_267_);
lean_inc(v_maxLowerCoeff_266_);
lean_dec(v_v_265_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_282_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v_xs_x27_274_; lean_object* v___y_276_; uint8_t v___x_281_; 
v_xs_x27_274_ = lean_array_fset(v_a_256_, v_x_255_, v___x_258_);
v___x_281_ = lean_nat_dec_le(v_a_254_, v_maxDvdCoeff_268_);
if (v___x_281_ == 0)
{
lean_dec(v_maxDvdCoeff_268_);
v___y_276_ = v_a_254_;
goto v___jp_275_;
}
else
{
lean_dec(v_a_254_);
v___y_276_ = v_maxDvdCoeff_268_;
goto v___jp_275_;
}
v___jp_275_:
{
lean_object* v___x_278_; 
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 2, v___y_276_);
v___x_278_ = v___x_272_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v_maxLowerCoeff_266_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v_maxUpperCoeff_267_);
lean_ctor_set(v_reuseFailAlloc_280_, 2, v___y_276_);
lean_ctor_set(v_reuseFailAlloc_280_, 3, v_minCoeff_269_);
lean_ctor_set(v_reuseFailAlloc_280_, 4, v_penalty_270_);
v___x_278_ = v_reuseFailAlloc_280_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
lean_object* v___x_279_; 
v___x_279_ = lean_array_fset(v_xs_x27_274_, v_x_255_, v___x_278_);
v___y_260_ = v___x_279_;
goto v___jp_259_;
}
}
}
}
v___jp_259_:
{
lean_object* v___x_261_; uint8_t v_tag_262_; 
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v___x_258_);
lean_ctor_set(v___x_261_, 1, v___y_260_);
v_tag_262_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg___boxed(lean_object* v_a_283_, lean_object* v_x_284_, lean_object* v_a_285_, lean_object* v_a_286_){
_start:
{
lean_object* v_res_287_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(v_a_283_, v_x_284_, v_a_285_);
v_res_287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_287_, 0, _res.v0);
}
lean_dec(v_x_284_);
return v_res_287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd(lean_object* v_a_288_, lean_object* v_x_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(v_a_288_, v_x_289_, v_a_290_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___boxed(lean_object* v_a_304_, lean_object* v_x_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd(v_a_304_, v_x_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_);
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
lean_dec_ref(v_a_309_);
lean_dec(v_a_308_);
lean_dec(v_a_307_);
lean_dec(v_x_305_);
return v_res_318_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(lean_object* v_a_319_, lean_object* v_a_320_){
_start:
{
if (lean_ptr_tag(v_a_319_) == 0)
{
lean_object* v___x_322_; lean_object* v___x_323_; uint8_t v_tag_324_; 
v___x_322_ = lean_box(0);
v___x_323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v_a_320_);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
else
{
lean_object* v_k_325_; lean_object* v_v_326_; lean_object* v_p_327_; lean_object* v___y_328_; uint8_t v___y_329_; lean_object* v_snd_330_; 
v_k_325_ = lean_ctor_get(v_a_319_, 0);
v_v_326_ = lean_ctor_get(v_a_319_, 1);
v_p_327_ = lean_ctor_get(v_a_319_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(v_k_325_, v_v_326_, v_a_320_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
v_snd_330_ = lean_ctor_get(v___y_328_, 1);
lean_inc(v_snd_330_);
lean_dec(v___y_328_);
v_a_319_ = v_p_327_;
v_a_320_ = v_snd_330_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg___boxed(lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_){
_start:
{
lean_object* v_res_336_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_a_333_, v_a_334_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
lean_dec_ref(v_a_333_);
return v_res_336_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly(lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_a_337_, v_a_338_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___boxed(lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly(v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v_a_363_);
lean_dec_ref(v_a_362_);
lean_dec(v_a_361_);
lean_dec_ref(v_a_360_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec(v_a_355_);
lean_dec(v_a_354_);
lean_dec_ref(v_a_352_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(lean_object* v_keys_366_, lean_object* v_vals_367_, lean_object* v_k_368_, lean_object* v_miss_369_, size_t v_i_370_){
_start:
{
size_t v___x_371_; uint8_t v___x_372_; 
v___x_371_ = lean_array_size(v_keys_366_);
v___x_372_ = lean_usize_dec_lt(v_i_370_, v___x_371_);
if (v___x_372_ == 0)
{
lean_inc(v_miss_369_);
return v_miss_369_;
}
else
{
lean_object* v_key_373_; size_t v___x_374_; size_t v___x_375_; uint8_t v___x_376_; 
v_key_373_ = lean_array_uget_borrowed(v_keys_366_, v_i_370_);
v___x_374_ = lean_ptr_addr(v_k_368_);
v___x_375_ = lean_ptr_addr(v_key_373_);
v___x_376_ = lean_usize_dec_eq(v___x_374_, v___x_375_);
if (v___x_376_ == 0)
{
size_t v___x_377_; size_t v___x_378_; 
v___x_377_ = ((size_t)1ULL);
v___x_378_ = lean_usize_add(v_i_370_, v___x_377_);
v_i_370_ = v___x_378_;
goto _start;
}
else
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = lean_array_uget_borrowed(v_vals_367_, v_i_370_);
lean_inc(v___x_380_);
v___x_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
return v___x_381_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg___boxed(lean_object* v_keys_382_, lean_object* v_vals_383_, lean_object* v_k_384_, lean_object* v_miss_385_, lean_object* v_i_386_){
_start:
{
size_t v_i_boxed_387_; lean_object* v_res_388_; 
v_i_boxed_387_ = lean_unbox_usize(v_i_386_);
lean_dec(v_i_386_);
v_res_388_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_keys_382_, v_vals_383_, v_k_384_, v_miss_385_, v_i_boxed_387_);
lean_dec(v_miss_385_);
lean_dec_ref(v_k_384_);
lean_dec_ref(v_vals_383_);
lean_dec_ref(v_keys_382_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(lean_object* v_x_389_, size_t v_x_390_, lean_object* v_x_391_){
_start:
{
if (lean_ptr_tag(v_x_389_) == 0)
{
lean_object* v_es_392_; lean_object* v___x_393_; size_t v___x_394_; size_t v___x_395_; lean_object* v_j_396_; lean_object* v___x_397_; 
v_es_392_ = lean_ctor_get(v_x_389_, 0);
v___x_393_ = lean_box(2);
v___x_394_ = ((size_t)31ULL);
v___x_395_ = lean_usize_land(v_x_390_, v___x_394_);
v_j_396_ = lean_usize_to_nat(v___x_395_);
v___x_397_ = lean_array_get_borrowed(v___x_393_, v_es_392_, v_j_396_);
lean_dec(v_j_396_);
switch(lean_obj_tag(v___x_397_))
{
case 0:
{
lean_object* v_key_398_; lean_object* v_val_399_; size_t v___x_400_; size_t v___x_401_; uint8_t v___x_402_; 
v_key_398_ = lean_ctor_get(v___x_397_, 0);
v_val_399_ = lean_ctor_get(v___x_397_, 1);
v___x_400_ = lean_ptr_addr(v_x_391_);
v___x_401_ = lean_ptr_addr(v_key_398_);
v___x_402_ = lean_usize_dec_eq(v___x_400_, v___x_401_);
if (v___x_402_ == 0)
{
lean_object* v___x_403_; 
v___x_403_ = lean_box(0);
return v___x_403_;
}
else
{
lean_object* v___x_404_; 
lean_inc(v_val_399_);
v___x_404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_404_, 0, v_val_399_);
return v___x_404_;
}
}
case 1:
{
lean_object* v_node_405_; size_t v___x_406_; size_t v___x_407_; 
v_node_405_ = lean_ctor_get(v___x_397_, 0);
v___x_406_ = ((size_t)5ULL);
v___x_407_ = lean_usize_shift_right(v_x_390_, v___x_406_);
v_x_389_ = v_node_405_;
v_x_390_ = v___x_407_;
goto _start;
}
case 2:
{
lean_object* v___x_409_; 
v___x_409_ = lean_box(0);
return v___x_409_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_410_; lean_object* v_vs_411_; lean_object* v___x_412_; size_t v_i_413_; lean_object* v___x_414_; 
v_ks_410_ = lean_ctor_get(v_x_389_, 0);
v_vs_411_ = lean_ctor_get(v_x_389_, 1);
v___x_412_ = lean_box(0);
v_i_413_ = ((size_t)0ULL);
v___x_414_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_ks_410_, v_vs_411_, v_x_391_, v___x_412_, v_i_413_);
return v___x_414_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg___boxed(lean_object* v_x_415_, lean_object* v_x_416_, lean_object* v_x_417_){
_start:
{
size_t v_x_30941__boxed_418_; lean_object* v_res_419_; 
v_x_30941__boxed_418_ = lean_unbox_usize(v_x_416_);
lean_dec(v_x_416_);
v_res_419_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_415_, v_x_30941__boxed_418_, v_x_417_);
lean_dec_ref(v_x_417_);
lean_dec_ref(v_x_415_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(lean_object* v_x_420_, lean_object* v_x_421_){
_start:
{
size_t v___x_422_; size_t v___x_423_; size_t v___x_424_; uint64_t v___x_425_; size_t v___x_426_; lean_object* v___x_427_; 
v___x_422_ = lean_ptr_addr(v_x_421_);
v___x_423_ = ((size_t)3ULL);
v___x_424_ = lean_usize_shift_right(v___x_422_, v___x_423_);
v___x_425_ = lean_usize_to_uint64(v___x_424_);
v___x_426_ = lean_uint64_to_usize(v___x_425_);
v___x_427_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_420_, v___x_426_, v_x_421_);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg___boxed(lean_object* v_x_428_, lean_object* v_x_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_x_428_, v_x_429_);
lean_dec_ref(v_x_429_);
lean_dec_ref(v_x_428_);
return v_res_430_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(lean_object* v_as_434_, size_t v_sz_435_, size_t v_i_436_, lean_object* v_b_437_, lean_object* v___y_438_){
_start:
{
uint8_t v___x_440_; 
v___x_440_ = lean_usize_dec_lt(v_i_436_, v_sz_435_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; uint8_t v_tag_442_; 
v___x_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_441_, 0, v_b_437_);
lean_ctor_set(v___x_441_, 1, v___y_438_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v___x_441_, v_tag_442_};
return _res;
}
else
{
lean_object* v_a_443_; lean_object* v_p_444_; lean_object* v___y_445_; uint8_t v___y_446_; 
lean_dec_ref(v_b_437_);
v_a_443_ = lean_array_uget_borrowed(v_as_434_, v_i_436_);
v_p_444_ = lean_ctor_get(v_a_443_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_444_, v___y_438_);
v___y_445_ = _res.v0;
v___y_446_ = _res.v1;
}
if (v___y_446_ == 0)
{
lean_object* v_snd_447_; lean_object* v___x_448_; size_t v___x_449_; size_t v___x_450_; 
v_snd_447_ = lean_ctor_get(v___y_445_, 1);
lean_inc(v_snd_447_);
lean_dec(v___y_445_);
v___x_448_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_449_ = ((size_t)1ULL);
v___x_450_ = lean_usize_add(v_i_436_, v___x_449_);
v_i_436_ = v___x_450_;
v_b_437_ = v___x_448_;
v___y_438_ = v_snd_447_;
goto _start;
}
else
{
uint8_t v_tag_453_; 
v_tag_453_ = 1;
struct lean_results_1 _res = {v___y_445_, v_tag_453_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_as_454_, lean_object* v_sz_455_, lean_object* v_i_456_, lean_object* v_b_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
size_t v_sz_boxed_460_; size_t v_i_boxed_461_; lean_object* v_res_462_; 
v_sz_boxed_460_ = lean_unbox_usize(v_sz_455_);
lean_dec(v_sz_455_);
v_i_boxed_461_ = lean_unbox_usize(v_i_456_);
lean_dec(v_i_456_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_454_, v_sz_boxed_460_, v_i_boxed_461_, v_b_457_, v___y_458_);
v_res_462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_462_, 0, _res.v0);
}
lean_dec_ref(v_as_454_);
return v_res_462_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(lean_object* v_as_463_, size_t v_sz_464_, size_t v_i_465_, lean_object* v_b_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
uint8_t v___x_479_; 
v___x_479_ = lean_usize_dec_lt(v_i_465_, v_sz_464_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; uint8_t v_tag_481_; 
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v_b_466_);
lean_ctor_set(v___x_480_, 1, v___y_467_);
v_tag_481_ = 0;
struct lean_results_1 _res = {v___x_480_, v_tag_481_};
return _res;
}
else
{
lean_object* v_a_482_; lean_object* v_p_483_; lean_object* v___y_484_; uint8_t v___y_485_; 
lean_dec_ref(v_b_466_);
v_a_482_ = lean_array_uget_borrowed(v_as_463_, v_i_465_);
v_p_483_ = lean_ctor_get(v_a_482_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_483_, v___y_467_);
v___y_484_ = _res.v0;
v___y_485_ = _res.v1;
}
if (v___y_485_ == 0)
{
lean_object* v_snd_486_; lean_object* v___x_487_; size_t v___x_488_; size_t v___x_489_; 
v_snd_486_ = lean_ctor_get(v___y_484_, 1);
lean_inc(v_snd_486_);
lean_dec(v___y_484_);
v___x_487_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_488_ = ((size_t)1ULL);
v___x_489_ = lean_usize_add(v_i_465_, v___x_488_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_463_, v_sz_464_, v___x_489_, v___x_487_, v_snd_486_);
}
else
{
uint8_t v_tag_492_; 
v_tag_492_ = 1;
struct lean_results_1 _res = {v___y_484_, v_tag_492_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1___boxed(lean_object* v_as_493_, lean_object* v_sz_494_, lean_object* v_i_495_, lean_object* v_b_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
size_t v_sz_boxed_509_; size_t v_i_boxed_510_; lean_object* v_res_511_; 
v_sz_boxed_509_ = lean_unbox_usize(v_sz_494_);
lean_dec(v_sz_494_);
v_i_boxed_510_ = lean_unbox_usize(v_i_495_);
lean_dec(v_i_495_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(v_as_493_, v_sz_boxed_509_, v_i_boxed_510_, v_b_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
v_res_511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_511_, 0, _res.v0);
}
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
lean_dec(v___y_503_);
lean_dec_ref(v___y_502_);
lean_dec(v___y_501_);
lean_dec_ref(v___y_500_);
lean_dec(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v_as_493_);
return v_res_511_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(lean_object* v_as_515_, size_t v_sz_516_, size_t v_i_517_, lean_object* v_b_518_, lean_object* v___y_519_){
_start:
{
uint8_t v___x_521_; 
v___x_521_ = lean_usize_dec_lt(v_i_517_, v_sz_516_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; uint8_t v_tag_523_; 
v___x_522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_522_, 0, v_b_518_);
lean_ctor_set(v___x_522_, 1, v___y_519_);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
else
{
lean_object* v_a_524_; lean_object* v_p_525_; lean_object* v___y_526_; uint8_t v___y_527_; 
lean_dec_ref(v_b_518_);
v_a_524_ = lean_array_uget_borrowed(v_as_515_, v_i_517_);
v_p_525_ = lean_ctor_get(v_a_524_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_525_, v___y_519_);
v___y_526_ = _res.v0;
v___y_527_ = _res.v1;
}
if (v___y_527_ == 0)
{
lean_object* v_snd_528_; lean_object* v___x_529_; size_t v___x_530_; size_t v___x_531_; 
v_snd_528_ = lean_ctor_get(v___y_526_, 1);
lean_inc(v_snd_528_);
lean_dec(v___y_526_);
v___x_529_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0));
v___x_530_ = ((size_t)1ULL);
v___x_531_ = lean_usize_add(v_i_517_, v___x_530_);
v_i_517_ = v___x_531_;
v_b_518_ = v___x_529_;
v___y_519_ = v_snd_528_;
goto _start;
}
else
{
uint8_t v_tag_534_; 
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_526_, v_tag_534_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_535_, lean_object* v_sz_536_, lean_object* v_i_537_, lean_object* v_b_538_, lean_object* v___y_539_, lean_object* v___y_540_){
_start:
{
size_t v_sz_boxed_541_; size_t v_i_boxed_542_; lean_object* v_res_543_; 
v_sz_boxed_541_ = lean_unbox_usize(v_sz_536_);
lean_dec(v_sz_536_);
v_i_boxed_542_ = lean_unbox_usize(v_i_537_);
lean_dec(v_i_537_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_535_, v_sz_boxed_541_, v_i_boxed_542_, v_b_538_, v___y_539_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec_ref(v_as_535_);
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(lean_object* v_as_544_, size_t v_sz_545_, size_t v_i_546_, lean_object* v_b_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
uint8_t v___x_560_; 
v___x_560_ = lean_usize_dec_lt(v_i_546_, v_sz_545_);
if (v___x_560_ == 0)
{
lean_object* v___x_561_; uint8_t v_tag_562_; 
v___x_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_561_, 0, v_b_547_);
lean_ctor_set(v___x_561_, 1, v___y_548_);
v_tag_562_ = 0;
struct lean_results_1 _res = {v___x_561_, v_tag_562_};
return _res;
}
else
{
lean_object* v_a_563_; lean_object* v_p_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
lean_dec_ref(v_b_547_);
v_a_563_ = lean_array_uget_borrowed(v_as_544_, v_i_546_);
v_p_564_ = lean_ctor_get(v_a_563_, 0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_564_, v___y_548_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v_snd_567_; lean_object* v___x_568_; size_t v___x_569_; size_t v___x_570_; 
v_snd_567_ = lean_ctor_get(v___y_565_, 1);
lean_inc(v_snd_567_);
lean_dec(v___y_565_);
v___x_568_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0));
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_i_546_, v___x_569_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_544_, v_sz_545_, v___x_570_, v___x_568_, v_snd_567_);
}
else
{
uint8_t v_tag_573_; 
v_tag_573_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_573_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2___boxed(lean_object* v_as_574_, lean_object* v_sz_575_, lean_object* v_i_576_, lean_object* v_b_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
size_t v_sz_boxed_590_; size_t v_i_boxed_591_; lean_object* v_res_592_; 
v_sz_boxed_590_ = lean_unbox_usize(v_sz_575_);
lean_dec(v_sz_575_);
v_i_boxed_591_ = lean_unbox_usize(v_i_576_);
lean_dec(v_i_576_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(v_as_574_, v_sz_boxed_590_, v_i_boxed_591_, v_b_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec(v___y_579_);
lean_dec_ref(v_as_574_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(lean_object* v_init_593_, lean_object* v_n_594_, lean_object* v_b_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
if (lean_ptr_tag(v_n_594_) == 0)
{
lean_object* v_cs_608_; lean_object* v___x_609_; lean_object* v___x_610_; size_t v_sz_611_; size_t v___x_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
v_cs_608_ = lean_ctor_get(v_n_594_, 0);
v___x_609_ = lean_box(0);
v___x_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_610_, 0, v___x_609_);
lean_ctor_set(v___x_610_, 1, v_b_595_);
v_sz_611_ = lean_array_size(v_cs_608_);
v___x_612_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(v_init_593_, v_cs_608_, v_sz_611_, v___x_612_, v___x_610_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_object* v_fst_615_; lean_object* v_fst_616_; 
v_fst_615_ = lean_ctor_get(v___y_613_, 0);
lean_inc(v_fst_615_);
v_fst_616_ = lean_ctor_get(v_fst_615_, 0);
if (!lean_is_scalar(v_fst_616_))
{
lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_638_; 
lean_inc_ref(v_fst_616_);
v_isSharedCheck_638_ = !lean_is_exclusive(v_fst_615_);
if (v_isSharedCheck_638_ == 0)
{
lean_object* v_unused_639_; lean_object* v_unused_640_; 
v_unused_639_ = lean_ctor_get(v_fst_615_, 1);
lean_dec(v_unused_639_);
v_unused_640_ = lean_ctor_get(v_fst_615_, 0);
lean_dec(v_unused_640_);
v___x_630_ = v_fst_615_;
v_isShared_631_ = v_isSharedCheck_638_;
goto v_resetjp_629_;
}
else
{
lean_dec(v_fst_615_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_638_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v_snd_632_; lean_object* v_val_633_; lean_object* v___x_635_; 
v_snd_632_ = lean_ctor_get(v___y_613_, 1);
lean_inc(v_snd_632_);
lean_dec(v___y_613_);
v_val_633_ = lean_ctor_get(v_fst_616_, 0);
lean_inc(v_val_633_);
lean_dec_ref_known(v_fst_616_, 1);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 1, v_snd_632_);
lean_ctor_set(v___x_630_, 0, v_val_633_);
v___x_635_ = v___x_630_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_val_633_);
lean_ctor_set(v_reuseFailAlloc_637_, 1, v_snd_632_);
v___x_635_ = v_reuseFailAlloc_637_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
uint8_t v_tag_636_; 
v_tag_636_ = 0;
struct lean_results_1 _res = {v___x_635_, v_tag_636_};
return _res;
}
}
}
else
{
lean_object* v_snd_617_; lean_object* v_snd_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_627_; 
v_snd_617_ = lean_ctor_get(v___y_613_, 1);
lean_inc(v_snd_617_);
lean_dec(v___y_613_);
v_snd_618_ = lean_ctor_get(v_fst_615_, 1);
v_isSharedCheck_627_ = !lean_is_exclusive(v_fst_615_);
if (v_isSharedCheck_627_ == 0)
{
lean_object* v_unused_628_; 
v_unused_628_ = lean_ctor_get(v_fst_615_, 0);
lean_dec(v_unused_628_);
v___x_620_ = v_fst_615_;
v_isShared_621_ = v_isSharedCheck_627_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_snd_618_);
lean_dec(v_fst_615_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_627_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_622_; lean_object* v___x_624_; 
v___x_622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_622_, 0, v_snd_618_);
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 1, v_snd_617_);
lean_ctor_set(v___x_620_, 0, v___x_622_);
v___x_624_ = v___x_620_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v___x_622_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v_snd_617_);
v___x_624_ = v_reuseFailAlloc_626_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
uint8_t v_tag_625_; 
v_tag_625_ = 0;
struct lean_results_1 _res = {v___x_624_, v_tag_625_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_641_; 
v_tag_641_ = 1;
struct lean_results_1 _res = {v___y_613_, v_tag_641_};
return _res;
}
}
else
{
lean_object* v_vs_642_; lean_object* v___x_643_; lean_object* v___x_644_; size_t v_sz_645_; size_t v___x_646_; lean_object* v___y_647_; uint8_t v___y_648_; 
v_vs_642_ = lean_ctor_get(v_n_594_, 0);
v___x_643_ = lean_box(0);
v___x_644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_644_, 0, v___x_643_);
lean_ctor_set(v___x_644_, 1, v_b_595_);
v_sz_645_ = lean_array_size(v_vs_642_);
v___x_646_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(v_vs_642_, v_sz_645_, v___x_646_, v___x_644_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v___y_647_ = _res.v0;
v___y_648_ = _res.v1;
}
if (v___y_648_ == 0)
{
lean_object* v_fst_649_; lean_object* v_fst_650_; 
v_fst_649_ = lean_ctor_get(v___y_647_, 0);
lean_inc(v_fst_649_);
v_fst_650_ = lean_ctor_get(v_fst_649_, 0);
if (!lean_is_scalar(v_fst_650_))
{
lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_672_; 
lean_inc_ref(v_fst_650_);
v_isSharedCheck_672_ = !lean_is_exclusive(v_fst_649_);
if (v_isSharedCheck_672_ == 0)
{
lean_object* v_unused_673_; lean_object* v_unused_674_; 
v_unused_673_ = lean_ctor_get(v_fst_649_, 1);
lean_dec(v_unused_673_);
v_unused_674_ = lean_ctor_get(v_fst_649_, 0);
lean_dec(v_unused_674_);
v___x_664_ = v_fst_649_;
v_isShared_665_ = v_isSharedCheck_672_;
goto v_resetjp_663_;
}
else
{
lean_dec(v_fst_649_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_672_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v_snd_666_; lean_object* v_val_667_; lean_object* v___x_669_; 
v_snd_666_ = lean_ctor_get(v___y_647_, 1);
lean_inc(v_snd_666_);
lean_dec(v___y_647_);
v_val_667_ = lean_ctor_get(v_fst_650_, 0);
lean_inc(v_val_667_);
lean_dec_ref_known(v_fst_650_, 1);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 1, v_snd_666_);
lean_ctor_set(v___x_664_, 0, v_val_667_);
v___x_669_ = v___x_664_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_val_667_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_snd_666_);
v___x_669_ = v_reuseFailAlloc_671_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
uint8_t v_tag_670_; 
v_tag_670_ = 0;
struct lean_results_1 _res = {v___x_669_, v_tag_670_};
return _res;
}
}
}
else
{
lean_object* v_snd_651_; lean_object* v_snd_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_661_; 
v_snd_651_ = lean_ctor_get(v___y_647_, 1);
lean_inc(v_snd_651_);
lean_dec(v___y_647_);
v_snd_652_ = lean_ctor_get(v_fst_649_, 1);
v_isSharedCheck_661_ = !lean_is_exclusive(v_fst_649_);
if (v_isSharedCheck_661_ == 0)
{
lean_object* v_unused_662_; 
v_unused_662_ = lean_ctor_get(v_fst_649_, 0);
lean_dec(v_unused_662_);
v___x_654_ = v_fst_649_;
v_isShared_655_ = v_isSharedCheck_661_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_snd_652_);
lean_dec(v_fst_649_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_661_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___x_658_; 
v___x_656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_656_, 0, v_snd_652_);
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 1, v_snd_651_);
lean_ctor_set(v___x_654_, 0, v___x_656_);
v___x_658_ = v___x_654_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v___x_656_);
lean_ctor_set(v_reuseFailAlloc_660_, 1, v_snd_651_);
v___x_658_ = v_reuseFailAlloc_660_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
uint8_t v_tag_659_; 
v_tag_659_ = 0;
struct lean_results_1 _res = {v___x_658_, v_tag_659_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_675_; 
v_tag_675_ = 1;
struct lean_results_1 _res = {v___y_647_, v_tag_675_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(lean_object* v_init_676_, lean_object* v_as_677_, size_t v_sz_678_, size_t v_i_679_, lean_object* v_b_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_){
_start:
{
uint8_t v___x_693_; 
v___x_693_ = lean_usize_dec_lt(v_i_679_, v_sz_678_);
if (v___x_693_ == 0)
{
lean_object* v___x_694_; uint8_t v_tag_695_; 
v___x_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_694_, 0, v_b_680_);
lean_ctor_set(v___x_694_, 1, v___y_681_);
v_tag_695_ = 0;
struct lean_results_1 _res = {v___x_694_, v_tag_695_};
return _res;
}
else
{
lean_object* v_snd_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_734_; 
v_snd_696_ = lean_ctor_get(v_b_680_, 1);
v_isSharedCheck_734_ = !lean_is_exclusive(v_b_680_);
if (v_isSharedCheck_734_ == 0)
{
lean_object* v_unused_735_; 
v_unused_735_ = lean_ctor_get(v_b_680_, 0);
lean_dec(v_unused_735_);
v___x_698_ = v_b_680_;
v_isShared_699_ = v_isSharedCheck_734_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_snd_696_);
lean_dec(v_b_680_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_734_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v_a_701_; lean_object* v___y_702_; uint8_t v___y_703_; 
v___x_700_ = lean_box(0);
v_a_701_ = lean_array_uget_borrowed(v_as_677_, v_i_679_);
lean_inc(v_snd_696_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_676_, v_a_701_, v_snd_696_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_);
v___y_702_ = _res.v0;
v___y_703_ = _res.v1;
}
if (v___y_703_ == 0)
{
lean_object* v_fst_704_; 
v_fst_704_ = lean_ctor_get(v___y_702_, 0);
lean_inc(v_fst_704_);
if (lean_obj_tag(v_fst_704_) == 0)
{
lean_object* v_snd_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_717_; 
v_snd_705_ = lean_ctor_get(v___y_702_, 1);
v_isSharedCheck_717_ = !lean_is_exclusive(v___y_702_);
if (v_isSharedCheck_717_ == 0)
{
lean_object* v_unused_718_; 
v_unused_718_ = lean_ctor_get(v___y_702_, 0);
lean_dec(v_unused_718_);
v___x_707_ = v___y_702_;
v_isShared_708_ = v_isSharedCheck_717_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_snd_705_);
lean_dec(v___y_702_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_717_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_709_; lean_object* v___x_711_; 
v___x_709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_709_, 0, v_fst_704_);
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 1, v_snd_696_);
lean_ctor_set(v___x_707_, 0, v___x_709_);
v___x_711_ = v___x_707_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v___x_709_);
lean_ctor_set(v_reuseFailAlloc_716_, 1, v_snd_696_);
v___x_711_ = v_reuseFailAlloc_716_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_713_; 
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v_snd_705_);
lean_ctor_set(v___x_698_, 0, v___x_711_);
v___x_713_ = v___x_698_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v___x_711_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_snd_705_);
v___x_713_ = v_reuseFailAlloc_715_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
uint8_t v_tag_714_; 
v_tag_714_ = 0;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
}
}
}
else
{
lean_object* v_snd_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_731_; 
lean_del_object(v___x_698_);
lean_dec(v_snd_696_);
v_snd_719_ = lean_ctor_get(v___y_702_, 1);
v_isSharedCheck_731_ = !lean_is_exclusive(v___y_702_);
if (v_isSharedCheck_731_ == 0)
{
lean_object* v_unused_732_; 
v_unused_732_ = lean_ctor_get(v___y_702_, 0);
lean_dec(v_unused_732_);
v___x_721_ = v___y_702_;
v_isShared_722_ = v_isSharedCheck_731_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_snd_719_);
lean_dec(v___y_702_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_731_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v_a_723_; lean_object* v___x_725_; 
v_a_723_ = lean_ctor_get(v_fst_704_, 0);
lean_inc(v_a_723_);
lean_dec_ref_known(v_fst_704_, 1);
if (v_isShared_722_ == 0)
{
lean_ctor_set(v___x_721_, 1, v_a_723_);
lean_ctor_set(v___x_721_, 0, v___x_700_);
v___x_725_ = v___x_721_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_700_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_a_723_);
v___x_725_ = v_reuseFailAlloc_730_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
size_t v___x_726_; size_t v___x_727_; 
v___x_726_ = ((size_t)1ULL);
v___x_727_ = lean_usize_add(v_i_679_, v___x_726_);
v_i_679_ = v___x_727_;
v_b_680_ = v___x_725_;
v___y_681_ = v_snd_719_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_733_; 
lean_del_object(v___x_698_);
lean_dec(v_snd_696_);
v_tag_733_ = 1;
struct lean_results_1 _res = {v___y_702_, v_tag_733_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_init_736_ = _args[0];
lean_object* v_as_737_ = _args[1];
lean_object* v_sz_738_ = _args[2];
lean_object* v_i_739_ = _args[3];
lean_object* v_b_740_ = _args[4];
lean_object* v___y_741_ = _args[5];
lean_object* v___y_742_ = _args[6];
lean_object* v___y_743_ = _args[7];
lean_object* v___y_744_ = _args[8];
lean_object* v___y_745_ = _args[9];
lean_object* v___y_746_ = _args[10];
lean_object* v___y_747_ = _args[11];
lean_object* v___y_748_ = _args[12];
lean_object* v___y_749_ = _args[13];
lean_object* v___y_750_ = _args[14];
lean_object* v___y_751_ = _args[15];
lean_object* v___y_752_ = _args[16];
_start:
{
size_t v_sz_boxed_753_; size_t v_i_boxed_754_; lean_object* v_res_755_; 
v_sz_boxed_753_ = lean_unbox_usize(v_sz_738_);
lean_dec(v_sz_738_);
v_i_boxed_754_ = lean_unbox_usize(v_i_739_);
lean_dec(v_i_739_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(v_init_736_, v_as_737_, v_sz_boxed_753_, v_i_boxed_754_, v_b_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v_res_755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_755_, 0, _res.v0);
}
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec(v___y_743_);
lean_dec(v___y_742_);
lean_dec_ref(v_as_737_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0___boxed(lean_object* v_init_756_, lean_object* v_n_757_, lean_object* v_b_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
lean_object* v_res_771_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_756_, v_n_757_, v_b_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_);
v_res_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_771_, 0, _res.v0);
}
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
lean_dec(v___y_767_);
lean_dec_ref(v___y_766_);
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
lean_dec(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v_n_757_);
return v_res_771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(lean_object* v_t_772_, lean_object* v_init_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
lean_object* v_b_787_; lean_object* v___y_788_; lean_object* v_root_791_; lean_object* v_tail_792_; lean_object* v___y_793_; uint8_t v___y_794_; 
v_root_791_ = lean_ctor_get(v_t_772_, 0);
v_tail_792_ = lean_ctor_get(v_t_772_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_773_, v_root_791_, v_init_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
v___y_793_ = _res.v0;
v___y_794_ = _res.v1;
}
if (v___y_794_ == 0)
{
lean_object* v_fst_795_; 
v_fst_795_ = lean_ctor_get(v___y_793_, 0);
lean_inc(v_fst_795_);
if (lean_obj_tag(v_fst_795_) == 0)
{
lean_object* v_snd_796_; lean_object* v_a_797_; 
v_snd_796_ = lean_ctor_get(v___y_793_, 1);
lean_inc(v_snd_796_);
lean_dec(v___y_793_);
v_a_797_ = lean_ctor_get(v_fst_795_, 0);
lean_inc(v_a_797_);
lean_dec_ref_known(v_fst_795_, 1);
v_b_787_ = v_a_797_;
v___y_788_ = v_snd_796_;
goto v___jp_786_;
}
else
{
lean_object* v_snd_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_827_; 
v_snd_798_ = lean_ctor_get(v___y_793_, 1);
v_isSharedCheck_827_ = !lean_is_exclusive(v___y_793_);
if (v_isSharedCheck_827_ == 0)
{
lean_object* v_unused_828_; 
v_unused_828_ = lean_ctor_get(v___y_793_, 0);
lean_dec(v_unused_828_);
v___x_800_ = v___y_793_;
v_isShared_801_ = v_isSharedCheck_827_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_snd_798_);
lean_dec(v___y_793_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_827_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
lean_object* v_a_802_; lean_object* v___x_803_; lean_object* v___x_805_; 
v_a_802_ = lean_ctor_get(v_fst_795_, 0);
lean_inc(v_a_802_);
lean_dec_ref_known(v_fst_795_, 1);
v___x_803_ = lean_box(0);
if (v_isShared_801_ == 0)
{
lean_ctor_set(v___x_800_, 1, v_a_802_);
lean_ctor_set(v___x_800_, 0, v___x_803_);
v___x_805_ = v___x_800_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_803_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v_a_802_);
v___x_805_ = v_reuseFailAlloc_826_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
size_t v_sz_806_; size_t v___x_807_; lean_object* v___y_808_; uint8_t v___y_809_; 
v_sz_806_ = lean_array_size(v_tail_792_);
v___x_807_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(v_tail_792_, v_sz_806_, v___x_807_, v___x_805_, v_snd_798_, v___y_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
if (v___y_809_ == 0)
{
lean_object* v_fst_810_; lean_object* v_fst_811_; 
v_fst_810_ = lean_ctor_get(v___y_808_, 0);
lean_inc(v_fst_810_);
v_fst_811_ = lean_ctor_get(v_fst_810_, 0);
if (!lean_is_scalar(v_fst_811_))
{
lean_object* v_snd_823_; lean_object* v_val_824_; 
lean_inc_ref(v_fst_811_);
lean_dec(v_fst_810_);
v_snd_823_ = lean_ctor_get(v___y_808_, 1);
lean_inc(v_snd_823_);
lean_dec(v___y_808_);
v_val_824_ = lean_ctor_get(v_fst_811_, 0);
lean_inc(v_val_824_);
lean_dec_ref_known(v_fst_811_, 1);
v_b_787_ = v_val_824_;
v___y_788_ = v_snd_823_;
goto v___jp_786_;
}
else
{
lean_object* v_snd_812_; lean_object* v_snd_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_821_; 
v_snd_812_ = lean_ctor_get(v___y_808_, 1);
lean_inc(v_snd_812_);
lean_dec(v___y_808_);
v_snd_813_ = lean_ctor_get(v_fst_810_, 1);
v_isSharedCheck_821_ = !lean_is_exclusive(v_fst_810_);
if (v_isSharedCheck_821_ == 0)
{
lean_object* v_unused_822_; 
v_unused_822_ = lean_ctor_get(v_fst_810_, 0);
lean_dec(v_unused_822_);
v___x_815_ = v_fst_810_;
v_isShared_816_ = v_isSharedCheck_821_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_snd_813_);
lean_dec(v_fst_810_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_821_;
goto v_resetjp_814_;
}
v_resetjp_814_:
{
lean_object* v___x_818_; 
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 1, v_snd_812_);
lean_ctor_set(v___x_815_, 0, v_snd_813_);
v___x_818_ = v___x_815_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_snd_813_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_snd_812_);
v___x_818_ = v_reuseFailAlloc_820_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
uint8_t v_tag_819_; 
v_tag_819_ = 0;
struct lean_results_1 _res = {v___x_818_, v_tag_819_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_825_; 
v_tag_825_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_825_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_829_; 
v_tag_829_ = 1;
struct lean_results_1 _res = {v___y_793_, v_tag_829_};
return _res;
}
v___jp_786_:
{
lean_object* v___x_789_; uint8_t v_tag_790_; 
v___x_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_789_, 0, v_b_787_);
lean_ctor_set(v___x_789_, 1, v___y_788_);
v_tag_790_ = 0;
struct lean_results_1 _res = {v___x_789_, v_tag_790_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0___boxed(lean_object* v_t_830_, lean_object* v_init_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_){
_start:
{
lean_object* v_res_844_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v_t_830_, v_init_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_);
v_res_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_844_, 0, _res.v0);
}
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
lean_dec(v___y_834_);
lean_dec(v___y_833_);
lean_dec_ref(v_t_830_);
return v_res_844_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(lean_object* v_xs_845_, lean_object* v_i_846_){
_start:
{
lean_object* v_size_847_; uint8_t v___x_848_; 
v_size_847_ = lean_ctor_get(v_xs_845_, 2);
v___x_848_ = lean_nat_dec_lt(v_i_846_, v_size_847_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0___boxed(lean_object* v_xs_849_, lean_object* v_i_850_){
_start:
{
uint8_t v_res_851_; lean_object* v_r_852_; 
v_res_851_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_xs_849_, v_i_850_);
lean_dec(v_i_850_);
lean_dec_ref(v_xs_849_);
v_r_852_ = lean_box(v_res_851_);
return v_r_852_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_853_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(lean_object* v_a_854_, lean_object* v___x_855_, lean_object* v_range_856_, lean_object* v_b_857_, lean_object* v_i_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_stop_871_; lean_object* v_step_872_; uint8_t v___x_873_; 
v_stop_871_ = lean_ctor_get(v_range_856_, 1);
v_step_872_ = lean_ctor_get(v_range_856_, 2);
v___x_873_ = lean_nat_dec_lt(v_i_858_, v_stop_871_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; uint8_t v_tag_875_; 
lean_dec(v_i_858_);
v___x_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_874_, 0, v_b_857_);
lean_ctor_set(v___x_874_, 1, v___y_859_);
v_tag_875_ = 0;
struct lean_results_1 _res = {v___x_874_, v_tag_875_};
return _res;
}
else
{
lean_object* v_dvds_876_; lean_object* v_lowers_877_; lean_object* v_uppers_878_; lean_object* v_penalties_879_; lean_object* v_size_880_; lean_object* v___x_881_; lean_object* v_snd_883_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___x_896_; lean_object* v___y_898_; lean_object* v___y_899_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; lean_object* v___x_917_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___y_925_; lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_928_; lean_object* v___y_929_; lean_object* v___y_930_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v___y_943_; lean_object* v___y_944_; lean_object* v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v___y_957_; lean_object* v___x_977_; uint8_t v___x_978_; 
v_dvds_876_ = lean_ctor_get(v_a_854_, 5);
v_lowers_877_ = lean_ctor_get(v_a_854_, 6);
v_uppers_878_ = lean_ctor_get(v_a_854_, 7);
v_penalties_879_ = lean_ctor_get(v_a_854_, 16);
v_size_880_ = lean_ctor_get(v___x_855_, 2);
v___x_881_ = lean_box(0);
v___x_896_ = lean_box(0);
v___x_917_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0);
v___x_977_ = l_Lean_instInhabitedExpr;
v___x_978_ = lean_nat_dec_lt(v_i_858_, v_size_880_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; 
v___x_979_ = l_outOfBounds___redArg(v___x_977_);
v___y_957_ = v___x_979_;
goto v___jp_956_;
}
else
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_PersistentArray_get_x21___redArg(v___x_977_, v___x_855_, v_i_858_);
v___y_957_ = v___x_980_;
goto v___jp_956_;
}
v___jp_882_:
{
lean_object* v___x_884_; 
v___x_884_ = lean_nat_add(v_i_858_, v_step_872_);
lean_dec(v_i_858_);
v_b_857_ = v___x_881_;
v_i_858_ = v___x_884_;
v___y_859_ = v_snd_883_;
goto _start;
}
v___jp_887_:
{
if (lean_obj_tag(v___y_889_) == 1)
{
lean_object* v_val_890_; lean_object* v_d_891_; lean_object* v___x_892_; lean_object* v___y_893_; uint8_t v___y_894_; lean_object* v_snd_895_; 
v_val_890_ = lean_ctor_get(v___y_889_, 0);
lean_inc(v_val_890_);
lean_dec_ref_known(v___y_889_, 1);
v_d_891_ = lean_ctor_get(v_val_890_, 0);
lean_inc(v_d_891_);
lean_dec(v_val_890_);
v___x_892_ = lean_nat_abs(v_d_891_);
lean_dec(v_d_891_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(v___x_892_, v_i_858_, v___y_888_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
v_snd_895_ = lean_ctor_get(v___y_893_, 1);
lean_inc(v_snd_895_);
lean_dec(v___y_893_);
v_snd_883_ = v_snd_895_;
goto v___jp_882_;
}
else
{
lean_dec(v___y_889_);
v_snd_883_ = v___y_888_;
goto v___jp_882_;
}
}
v___jp_897_:
{
lean_object* v___y_910_; uint8_t v___y_911_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v___y_909_, v___x_881_, v___y_899_, v___y_903_, v___y_901_, v___y_905_, v___y_908_, v___y_907_, v___y_900_, v___y_902_, v___y_906_, v___y_898_, v___y_904_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
lean_dec_ref(v___y_909_);
if (v___y_911_ == 0)
{
lean_object* v_snd_912_; lean_object* v_size_913_; uint8_t v___x_914_; 
v_snd_912_ = lean_ctor_get(v___y_910_, 1);
lean_inc(v_snd_912_);
lean_dec(v___y_910_);
v_size_913_ = lean_ctor_get(v_dvds_876_, 2);
v___x_914_ = lean_nat_dec_lt(v_i_858_, v_size_913_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; 
v___x_915_ = l_outOfBounds___redArg(v___x_896_);
v___y_888_ = v_snd_912_;
v___y_889_ = v___x_915_;
goto v___jp_887_;
}
else
{
lean_object* v___x_916_; 
v___x_916_ = l_Lean_PersistentArray_get_x21___redArg(v___x_896_, v_dvds_876_, v_i_858_);
v___y_888_ = v_snd_912_;
v___y_889_ = v___x_916_;
goto v___jp_887_;
}
}
else
{
lean_dec(v_i_858_);
struct lean_results_1 _res = {v___y_910_, v___y_911_};
return _res;
}
}
v___jp_918_:
{
lean_object* v___y_931_; uint8_t v___y_932_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v___y_930_, v___x_881_, v___y_920_, v___y_924_, v___y_922_, v___y_926_, v___y_929_, v___y_928_, v___y_921_, v___y_923_, v___y_927_, v___y_919_, v___y_925_);
v___y_931_ = _res.v0;
v___y_932_ = _res.v1;
}
lean_dec_ref(v___y_930_);
if (v___y_932_ == 0)
{
lean_object* v_snd_933_; uint8_t v___x_934_; 
v_snd_933_ = lean_ctor_get(v___y_931_, 1);
lean_inc(v_snd_933_);
lean_dec(v___y_931_);
v___x_934_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_uppers_878_, v_i_858_);
if (v___x_934_ == 0)
{
lean_object* v___x_935_; 
v___x_935_ = l_outOfBounds___redArg(v___x_917_);
v___y_898_ = v___y_919_;
v___y_899_ = v_snd_933_;
v___y_900_ = v___y_921_;
v___y_901_ = v___y_922_;
v___y_902_ = v___y_923_;
v___y_903_ = v___y_924_;
v___y_904_ = v___y_925_;
v___y_905_ = v___y_926_;
v___y_906_ = v___y_927_;
v___y_907_ = v___y_928_;
v___y_908_ = v___y_929_;
v___y_909_ = v___x_935_;
goto v___jp_897_;
}
else
{
lean_object* v___x_936_; 
v___x_936_ = l_Lean_PersistentArray_get_x21___redArg(v___x_917_, v_uppers_878_, v_i_858_);
v___y_898_ = v___y_919_;
v___y_899_ = v_snd_933_;
v___y_900_ = v___y_921_;
v___y_901_ = v___y_922_;
v___y_902_ = v___y_923_;
v___y_903_ = v___y_924_;
v___y_904_ = v___y_925_;
v___y_905_ = v___y_926_;
v___y_906_ = v___y_927_;
v___y_907_ = v___y_928_;
v___y_908_ = v___y_929_;
v___y_909_ = v___x_936_;
goto v___jp_897_;
}
}
else
{
lean_dec(v_i_858_);
struct lean_results_1 _res = {v___y_931_, v___y_932_};
return _res;
}
}
v___jp_937_:
{
lean_object* v___y_949_; uint8_t v___y_950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(v_i_858_, v___y_939_, v___y_947_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
uint8_t v___x_951_; 
v___x_951_ = lean_unbox(v___y_949_);
lean_dec(v___y_949_);
if (v___x_951_ == 0)
{
uint8_t v___x_952_; 
v___x_952_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_lowers_877_, v_i_858_);
if (v___x_952_ == 0)
{
lean_object* v___x_953_; 
v___x_953_ = l_outOfBounds___redArg(v___x_917_);
v___y_919_ = v___y_947_;
v___y_920_ = v___y_938_;
v___y_921_ = v___y_944_;
v___y_922_ = v___y_940_;
v___y_923_ = v___y_945_;
v___y_924_ = v___y_939_;
v___y_925_ = v___y_948_;
v___y_926_ = v___y_941_;
v___y_927_ = v___y_946_;
v___y_928_ = v___y_943_;
v___y_929_ = v___y_942_;
v___y_930_ = v___x_953_;
goto v___jp_918_;
}
else
{
lean_object* v___x_954_; 
v___x_954_ = l_Lean_PersistentArray_get_x21___redArg(v___x_917_, v_lowers_877_, v_i_858_);
v___y_919_ = v___y_947_;
v___y_920_ = v___y_938_;
v___y_921_ = v___y_944_;
v___y_922_ = v___y_940_;
v___y_923_ = v___y_945_;
v___y_924_ = v___y_939_;
v___y_925_ = v___y_948_;
v___y_926_ = v___y_941_;
v___y_927_ = v___y_946_;
v___y_928_ = v___y_943_;
v___y_929_ = v___y_942_;
v___y_930_ = v___x_954_;
goto v___jp_918_;
}
}
else
{
v_snd_883_ = v___y_938_;
goto v___jp_882_;
}
}
else
{
uint8_t v_tag_955_; 
lean_dec_ref(v___y_938_);
lean_dec(v_i_858_);
v_tag_955_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_955_};
return _res;
}
}
v___jp_956_:
{
lean_object* v___x_958_; 
v___x_958_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_penalties_879_, v___y_957_);
lean_dec_ref(v___y_957_);
if (lean_obj_tag(v___x_958_) == 1)
{
lean_object* v_val_959_; lean_object* v___x_960_; uint8_t v___x_961_; 
v_val_959_ = lean_ctor_get(v___x_958_, 0);
lean_inc(v_val_959_);
lean_dec_ref_known(v___x_958_, 1);
v___x_960_ = lean_array_get_size(v___y_859_);
v___x_961_ = lean_nat_dec_lt(v_i_858_, v___x_960_);
if (v___x_961_ == 0)
{
lean_dec(v_val_959_);
v___y_938_ = v___y_859_;
v___y_939_ = v___y_860_;
v___y_940_ = v___y_861_;
v___y_941_ = v___y_862_;
v___y_942_ = v___y_863_;
v___y_943_ = v___y_864_;
v___y_944_ = v___y_865_;
v___y_945_ = v___y_866_;
v___y_946_ = v___y_867_;
v___y_947_ = v___y_868_;
v___y_948_ = v___y_869_;
goto v___jp_937_;
}
else
{
lean_object* v_v_962_; lean_object* v_maxLowerCoeff_963_; lean_object* v_maxUpperCoeff_964_; lean_object* v_maxDvdCoeff_965_; lean_object* v_minCoeff_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_975_; 
v_v_962_ = lean_array_fget(v___y_859_, v_i_858_);
v_maxLowerCoeff_963_ = lean_ctor_get(v_v_962_, 0);
v_maxUpperCoeff_964_ = lean_ctor_get(v_v_962_, 1);
v_maxDvdCoeff_965_ = lean_ctor_get(v_v_962_, 2);
v_minCoeff_966_ = lean_ctor_get(v_v_962_, 3);
v_isSharedCheck_975_ = !lean_is_exclusive(v_v_962_);
if (v_isSharedCheck_975_ == 0)
{
lean_object* v_unused_976_; 
v_unused_976_ = lean_ctor_get(v_v_962_, 4);
lean_dec(v_unused_976_);
v___x_968_ = v_v_962_;
v_isShared_969_ = v_isSharedCheck_975_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_minCoeff_966_);
lean_inc(v_maxDvdCoeff_965_);
lean_inc(v_maxUpperCoeff_964_);
lean_inc(v_maxLowerCoeff_963_);
lean_dec(v_v_962_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_975_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
lean_object* v_xs_x27_970_; lean_object* v___x_972_; 
v_xs_x27_970_ = lean_array_fset(v___y_859_, v_i_858_, v___x_881_);
if (v_isShared_969_ == 0)
{
lean_ctor_set(v___x_968_, 4, v_val_959_);
v___x_972_ = v___x_968_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_maxLowerCoeff_963_);
lean_ctor_set(v_reuseFailAlloc_974_, 1, v_maxUpperCoeff_964_);
lean_ctor_set(v_reuseFailAlloc_974_, 2, v_maxDvdCoeff_965_);
lean_ctor_set(v_reuseFailAlloc_974_, 3, v_minCoeff_966_);
lean_ctor_set(v_reuseFailAlloc_974_, 4, v_val_959_);
v___x_972_ = v_reuseFailAlloc_974_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_object* v___x_973_; 
v___x_973_ = lean_array_fset(v_xs_x27_970_, v_i_858_, v___x_972_);
v___y_938_ = v___x_973_;
v___y_939_ = v___y_860_;
v___y_940_ = v___y_861_;
v___y_941_ = v___y_862_;
v___y_942_ = v___y_863_;
v___y_943_ = v___y_864_;
v___y_944_ = v___y_865_;
v___y_945_ = v___y_866_;
v___y_946_ = v___y_867_;
v___y_947_ = v___y_868_;
v___y_948_ = v___y_869_;
goto v___jp_937_;
}
}
}
}
else
{
lean_dec(v___x_958_);
v___y_938_ = v___y_859_;
v___y_939_ = v___y_860_;
v___y_940_ = v___y_861_;
v___y_941_ = v___y_862_;
v___y_942_ = v___y_863_;
v___y_943_ = v___y_864_;
v___y_944_ = v___y_865_;
v___y_945_ = v___y_866_;
v___y_946_ = v___y_867_;
v___y_947_ = v___y_868_;
v___y_948_ = v___y_869_;
goto v___jp_937_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_a_981_ = _args[0];
lean_object* v___x_982_ = _args[1];
lean_object* v_range_983_ = _args[2];
lean_object* v_b_984_ = _args[3];
lean_object* v_i_985_ = _args[4];
lean_object* v___y_986_ = _args[5];
lean_object* v___y_987_ = _args[6];
lean_object* v___y_988_ = _args[7];
lean_object* v___y_989_ = _args[8];
lean_object* v___y_990_ = _args[9];
lean_object* v___y_991_ = _args[10];
lean_object* v___y_992_ = _args[11];
lean_object* v___y_993_ = _args[12];
lean_object* v___y_994_ = _args[13];
lean_object* v___y_995_ = _args[14];
lean_object* v___y_996_ = _args[15];
lean_object* v___y_997_ = _args[16];
_start:
{
lean_object* v_res_998_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_981_, v___x_982_, v_range_983_, v_b_984_, v_i_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
v_res_998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_998_, 0, _res.v0);
}
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
lean_dec(v___y_988_);
lean_dec(v___y_987_);
lean_dec_ref(v_range_983_);
lean_dec_ref(v___x_982_);
lean_dec_ref(v_a_981_);
return v_res_998_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_){
_start:
{
lean_object* v___y_1011_; uint8_t v___y_1012_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1000_, v_a_1008_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
if (v___y_1012_ == 0)
{
lean_object* v_vars_1013_; lean_object* v_size_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___y_1019_; uint8_t v___y_1020_; 
v_vars_1013_ = lean_ctor_get(v___y_1011_, 0);
lean_inc_ref(v_vars_1013_);
v_size_1014_ = lean_ctor_get(v_vars_1013_, 2);
v___x_1015_ = lean_unsigned_to_nat(0u);
v___x_1016_ = lean_unsigned_to_nat(1u);
lean_inc(v_size_1014_);
v___x_1017_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1015_);
lean_ctor_set(v___x_1017_, 1, v_size_1014_);
lean_ctor_set(v___x_1017_, 2, v___x_1016_);
v___x_1018_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v___y_1011_, v_vars_1013_, v___x_1017_, v___x_1018_, v___x_1015_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_);
v___y_1019_ = _res.v0;
v___y_1020_ = _res.v1;
}
lean_dec_ref_known(v___x_1017_, 3);
lean_dec_ref(v_vars_1013_);
lean_dec(v___y_1011_);
if (v___y_1020_ == 0)
{
lean_object* v_snd_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1029_; 
v_snd_1021_ = lean_ctor_get(v___y_1019_, 1);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___y_1019_);
if (v_isSharedCheck_1029_ == 0)
{
lean_object* v_unused_1030_; 
v_unused_1030_ = lean_ctor_get(v___y_1019_, 0);
lean_dec(v_unused_1030_);
v___x_1023_ = v___y_1019_;
v_isShared_1024_ = v_isSharedCheck_1029_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_snd_1021_);
lean_dec(v___y_1019_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1029_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1026_; 
if (v_isShared_1024_ == 0)
{
lean_ctor_set(v___x_1023_, 0, v___x_1018_);
v___x_1026_ = v___x_1023_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v___x_1018_);
lean_ctor_set(v_reuseFailAlloc_1028_, 1, v_snd_1021_);
v___x_1026_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
uint8_t v_tag_1027_; 
v_tag_1027_ = 0;
struct lean_results_1 _res = {v___x_1026_, v_tag_1027_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_1019_, v___y_1020_};
return _res;
}
}
else
{
uint8_t v_tag_1031_; 
lean_dec_ref(v_a_999_);
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_1011_, v_tag_1031_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go___boxed(lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
lean_object* v_res_1044_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_);
v_res_1044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1044_, 0, _res.v0);
}
lean_dec(v_a_1042_);
lean_dec_ref(v_a_1041_);
lean_dec(v_a_1040_);
lean_dec_ref(v_a_1039_);
lean_dec(v_a_1038_);
lean_dec_ref(v_a_1037_);
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
lean_dec(v_a_1034_);
lean_dec(v_a_1033_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(lean_object* v_00_u03b2_1045_, lean_object* v_x_1046_, lean_object* v_x_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_x_1046_, v_x_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___boxed(lean_object* v_00_u03b2_1049_, lean_object* v_x_1050_, lean_object* v_x_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(v_00_u03b2_1049_, v_x_1050_, v_x_1051_);
lean_dec_ref(v_x_1051_);
lean_dec_ref(v_x_1050_);
return v_res_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(lean_object* v_a_1053_, lean_object* v___x_1054_, lean_object* v_range_1055_, lean_object* v_b_1056_, lean_object* v_i_1057_, lean_object* v_hs_1058_, lean_object* v_hl_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_1053_, v___x_1054_, v_range_1055_, v_b_1056_, v_i_1057_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___boxed(lean_object** _args){
lean_object* v_a_1074_ = _args[0];
lean_object* v___x_1075_ = _args[1];
lean_object* v_range_1076_ = _args[2];
lean_object* v_b_1077_ = _args[3];
lean_object* v_i_1078_ = _args[4];
lean_object* v_hs_1079_ = _args[5];
lean_object* v_hl_1080_ = _args[6];
lean_object* v___y_1081_ = _args[7];
lean_object* v___y_1082_ = _args[8];
lean_object* v___y_1083_ = _args[9];
lean_object* v___y_1084_ = _args[10];
lean_object* v___y_1085_ = _args[11];
lean_object* v___y_1086_ = _args[12];
lean_object* v___y_1087_ = _args[13];
lean_object* v___y_1088_ = _args[14];
lean_object* v___y_1089_ = _args[15];
lean_object* v___y_1090_ = _args[16];
lean_object* v___y_1091_ = _args[17];
lean_object* v___y_1092_ = _args[18];
_start:
{
lean_object* v_res_1093_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(v_a_1074_, v___x_1075_, v_range_1076_, v_b_1077_, v_i_1078_, v_hs_1079_, v_hl_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_);
v_res_1093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1093_, 0, _res.v0);
}
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec_ref(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec_ref(v___y_1086_);
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v_range_1076_);
lean_dec_ref(v___x_1075_);
lean_dec_ref(v_a_1074_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(lean_object* v_00_u03b2_1094_, lean_object* v_x_1095_, size_t v_x_1096_, lean_object* v_x_1097_){
_start:
{
lean_object* v___x_1098_; 
v___x_1098_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_1095_, v_x_1096_, v_x_1097_);
return v___x_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1099_, lean_object* v_x_1100_, lean_object* v_x_1101_, lean_object* v_x_1102_){
_start:
{
size_t v_x_32020__boxed_1103_; lean_object* v_res_1104_; 
v_x_32020__boxed_1103_ = lean_unbox_usize(v_x_1101_);
lean_dec(v_x_1101_);
v_res_1104_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(v_00_u03b2_1099_, v_x_1100_, v_x_32020__boxed_1103_, v_x_1102_);
lean_dec_ref(v_x_1102_);
lean_dec_ref(v_x_1100_);
return v_res_1104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(lean_object* v_as_1105_, size_t v_sz_1106_, size_t v_i_1107_, lean_object* v_b_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_1105_, v_sz_1106_, v_i_1107_, v_b_1108_, v___y_1109_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___boxed(lean_object* v_as_1123_, lean_object* v_sz_1124_, lean_object* v_i_1125_, lean_object* v_b_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
size_t v_sz_boxed_1139_; size_t v_i_boxed_1140_; lean_object* v_res_1141_; 
v_sz_boxed_1139_ = lean_unbox_usize(v_sz_1124_);
lean_dec(v_sz_1124_);
v_i_boxed_1140_ = lean_unbox_usize(v_i_1125_);
lean_dec(v_i_1125_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(v_as_1123_, v_sz_boxed_1139_, v_i_boxed_1140_, v_b_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_);
v_res_1141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1141_, 0, _res.v0);
}
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec(v___y_1131_);
lean_dec_ref(v___y_1130_);
lean_dec(v___y_1129_);
lean_dec(v___y_1128_);
lean_dec_ref(v_as_1123_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(lean_object* v_00_u03b2_1142_, lean_object* v_keys_1143_, lean_object* v_vals_1144_, lean_object* v_heq_1145_, lean_object* v_k_1146_, lean_object* v_miss_1147_, size_t v_i_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_keys_1143_, v_vals_1144_, v_k_1146_, v_miss_1147_, v_i_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___boxed(lean_object* v_00_u03b2_1150_, lean_object* v_keys_1151_, lean_object* v_vals_1152_, lean_object* v_heq_1153_, lean_object* v_k_1154_, lean_object* v_miss_1155_, lean_object* v_i_1156_){
_start:
{
size_t v_i_boxed_1157_; lean_object* v_res_1158_; 
v_i_boxed_1157_ = lean_unbox_usize(v_i_1156_);
lean_dec(v_i_1156_);
v_res_1158_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(v_00_u03b2_1150_, v_keys_1151_, v_vals_1152_, v_heq_1153_, v_k_1154_, v_miss_1155_, v_i_boxed_1157_);
lean_dec(v_miss_1155_);
lean_dec_ref(v_k_1154_);
lean_dec_ref(v_vals_1152_);
lean_dec_ref(v_keys_1151_);
return v_res_1158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(lean_object* v_as_1159_, size_t v_sz_1160_, size_t v_i_1161_, lean_object* v_b_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_1159_, v_sz_1160_, v_i_1161_, v_b_1162_, v___y_1163_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_as_1177_, lean_object* v_sz_1178_, lean_object* v_i_1179_, lean_object* v_b_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
size_t v_sz_boxed_1193_; size_t v_i_boxed_1194_; lean_object* v_res_1195_; 
v_sz_boxed_1193_ = lean_unbox_usize(v_sz_1178_);
lean_dec(v_sz_1178_);
v_i_boxed_1194_ = lean_unbox_usize(v_i_1179_);
lean_dec(v_i_1179_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(v_as_1177_, v_sz_boxed_1193_, v_i_boxed_1194_, v_b_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_);
v_res_1195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1195_, 0, _res.v0);
}
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec_ref(v_as_1177_);
return v_res_1195_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v___y_1207_; uint8_t v___y_1208_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1196_, v_a_1204_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
lean_object* v_vars_1209_; lean_object* v_size_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___y_1213_; uint8_t v___y_1214_; 
v_vars_1209_ = lean_ctor_get(v___y_1207_, 0);
lean_inc_ref(v_vars_1209_);
lean_dec(v___y_1207_);
v_size_1210_ = lean_ctor_get(v_vars_1209_, 2);
lean_inc(v_size_1210_);
lean_dec_ref(v_vars_1209_);
v___x_1211_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0));
v___x_1212_ = lean_mk_array(v_size_1210_, v___x_1211_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(v___x_1212_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
if (v___y_1214_ == 0)
{
lean_object* v_snd_1215_; uint8_t v_tag_1216_; 
v_snd_1215_ = lean_ctor_get(v___y_1213_, 1);
lean_inc(v_snd_1215_);
lean_dec(v___y_1213_);
v_tag_1216_ = 0;
struct lean_results_1 _res = {v_snd_1215_, v_tag_1216_};
return _res;
}
else
{
uint8_t v_tag_1217_; 
v_tag_1217_ = 1;
struct lean_results_1 _res = {v___y_1213_, v_tag_1217_};
return _res;
}
}
else
{
uint8_t v_tag_1218_; 
v_tag_1218_ = 1;
struct lean_results_1 _res = {v___y_1207_, v_tag_1218_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo___boxed(lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_){
_start:
{
lean_object* v_res_1230_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_);
v_res_1230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1230_, 0, _res.v0);
}
lean_dec(v_a_1228_);
lean_dec_ref(v_a_1227_);
lean_dec(v_a_1226_);
lean_dec_ref(v_a_1225_);
lean_dec(v_a_1224_);
lean_dec_ref(v_a_1223_);
lean_dec(v_a_1222_);
lean_dec_ref(v_a_1221_);
lean_dec(v_a_1220_);
lean_dec(v_a_1219_);
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(lean_object* v_info_1231_){
_start:
{
lean_object* v_maxLowerCoeff_1232_; lean_object* v_maxUpperCoeff_1233_; lean_object* v_maxDvdCoeff_1234_; lean_object* v___y_1236_; uint8_t v___x_1238_; 
v_maxLowerCoeff_1232_ = lean_ctor_get(v_info_1231_, 0);
v_maxUpperCoeff_1233_ = lean_ctor_get(v_info_1231_, 1);
v_maxDvdCoeff_1234_ = lean_ctor_get(v_info_1231_, 2);
v___x_1238_ = lean_nat_dec_le(v_maxLowerCoeff_1232_, v_maxUpperCoeff_1233_);
if (v___x_1238_ == 0)
{
v___y_1236_ = v_maxUpperCoeff_1233_;
goto v___jp_1235_;
}
else
{
v___y_1236_ = v_maxLowerCoeff_1232_;
goto v___jp_1235_;
}
v___jp_1235_:
{
uint8_t v___x_1237_; 
v___x_1237_ = lean_nat_dec_le(v_maxDvdCoeff_1234_, v___y_1236_);
if (v___x_1237_ == 0)
{
lean_inc(v_maxDvdCoeff_1234_);
return v_maxDvdCoeff_1234_;
}
else
{
lean_inc(v___y_1236_);
return v___y_1236_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081___boxed(lean_object* v_info_1239_){
_start:
{
lean_object* v_res_1240_; 
v_res_1240_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v_info_1239_);
lean_dec_ref(v_info_1239_);
return v_res_1240_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(lean_object* v_infos_1241_, lean_object* v_x_1242_, lean_object* v_y_1243_){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; uint8_t v___x_1249_; 
v___x_1244_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1245_ = lean_array_get_borrowed(v___x_1244_, v_infos_1241_, v_x_1242_);
v___x_1246_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_1245_);
v___x_1247_ = lean_array_get_borrowed(v___x_1244_, v_infos_1241_, v_y_1243_);
v___x_1248_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_1247_);
v___x_1249_ = lean_nat_dec_lt(v___x_1246_, v___x_1248_);
if (v___x_1249_ == 0)
{
uint8_t v___x_1250_; 
v___x_1250_ = lean_nat_dec_eq(v___x_1246_, v___x_1248_);
lean_dec(v___x_1248_);
lean_dec(v___x_1246_);
if (v___x_1250_ == 0)
{
uint8_t v___x_1251_; 
v___x_1251_ = 0;
return v___x_1251_;
}
else
{
uint8_t v___x_1252_; 
v___x_1252_ = 1;
return v___x_1252_;
}
}
else
{
uint8_t v___x_1253_; 
lean_dec(v___x_1248_);
lean_dec(v___x_1246_);
v___x_1253_ = 2;
return v___x_1253_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081___boxed(lean_object* v_infos_1254_, lean_object* v_x_1255_, lean_object* v_y_1256_){
_start:
{
uint8_t v_res_1257_; lean_object* v_r_1258_; 
v_res_1257_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(v_infos_1254_, v_x_1255_, v_y_1256_);
lean_dec(v_y_1256_);
lean_dec(v_x_1255_);
lean_dec_ref(v_infos_1254_);
v_r_1258_ = lean_box(v_res_1257_);
return v_r_1258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(lean_object* v_info_1259_){
_start:
{
lean_object* v_maxLowerCoeff_1260_; lean_object* v_maxUpperCoeff_1261_; lean_object* v_maxDvdCoeff_1262_; lean_object* v___y_1264_; uint8_t v___x_1266_; 
v_maxLowerCoeff_1260_ = lean_ctor_get(v_info_1259_, 0);
v_maxUpperCoeff_1261_ = lean_ctor_get(v_info_1259_, 1);
v_maxDvdCoeff_1262_ = lean_ctor_get(v_info_1259_, 2);
v___x_1266_ = lean_nat_dec_le(v_maxLowerCoeff_1260_, v_maxUpperCoeff_1261_);
if (v___x_1266_ == 0)
{
v___y_1264_ = v_maxLowerCoeff_1260_;
goto v___jp_1263_;
}
else
{
v___y_1264_ = v_maxUpperCoeff_1261_;
goto v___jp_1263_;
}
v___jp_1263_:
{
uint8_t v___x_1265_; 
v___x_1265_ = lean_nat_dec_le(v_maxDvdCoeff_1262_, v___y_1264_);
if (v___x_1265_ == 0)
{
lean_inc(v_maxDvdCoeff_1262_);
return v_maxDvdCoeff_1262_;
}
else
{
lean_inc(v___y_1264_);
return v___y_1264_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082___boxed(lean_object* v_info_1267_){
_start:
{
lean_object* v_res_1268_; 
v_res_1268_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v_info_1267_);
lean_dec_ref(v_info_1267_);
return v_res_1268_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(lean_object* v_infos_1269_, lean_object* v_x_1270_, lean_object* v_y_1271_){
_start:
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; uint8_t v___x_1277_; 
v___x_1272_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1273_ = lean_array_get_borrowed(v___x_1272_, v_infos_1269_, v_x_1270_);
v___x_1274_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v___x_1273_);
v___x_1275_ = lean_array_get_borrowed(v___x_1272_, v_infos_1269_, v_y_1271_);
v___x_1276_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v___x_1275_);
v___x_1277_ = lean_nat_dec_lt(v___x_1274_, v___x_1276_);
if (v___x_1277_ == 0)
{
uint8_t v___x_1278_; 
v___x_1278_ = lean_nat_dec_eq(v___x_1274_, v___x_1276_);
lean_dec(v___x_1276_);
lean_dec(v___x_1274_);
if (v___x_1278_ == 0)
{
uint8_t v___x_1279_; 
v___x_1279_ = 0;
return v___x_1279_;
}
else
{
uint8_t v___x_1280_; 
v___x_1280_ = 1;
return v___x_1280_;
}
}
else
{
uint8_t v___x_1281_; 
lean_dec(v___x_1276_);
lean_dec(v___x_1274_);
v___x_1281_ = 2;
return v___x_1281_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082___boxed(lean_object* v_infos_1282_, lean_object* v_x_1283_, lean_object* v_y_1284_){
_start:
{
uint8_t v_res_1285_; lean_object* v_r_1286_; 
v_res_1285_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(v_infos_1282_, v_x_1283_, v_y_1284_);
lean_dec(v_y_1284_);
lean_dec(v_x_1283_);
lean_dec_ref(v_infos_1282_);
v_r_1286_ = lean_box(v_res_1285_);
return v_r_1286_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(lean_object* v_infos_1287_, lean_object* v_x_1288_, lean_object* v_y_1289_){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v_minCoeff_1292_; lean_object* v___x_1293_; lean_object* v_minCoeff_1294_; uint8_t v___x_1295_; 
v___x_1290_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1291_ = lean_array_get_borrowed(v___x_1290_, v_infos_1287_, v_x_1288_);
v_minCoeff_1292_ = lean_ctor_get(v___x_1291_, 3);
v___x_1293_ = lean_array_get_borrowed(v___x_1290_, v_infos_1287_, v_y_1289_);
v_minCoeff_1294_ = lean_ctor_get(v___x_1293_, 3);
v___x_1295_ = lean_nat_dec_lt(v_minCoeff_1292_, v_minCoeff_1294_);
if (v___x_1295_ == 0)
{
uint8_t v___x_1296_; 
v___x_1296_ = lean_nat_dec_eq(v_minCoeff_1292_, v_minCoeff_1294_);
if (v___x_1296_ == 0)
{
uint8_t v___x_1297_; 
v___x_1297_ = 0;
return v___x_1297_;
}
else
{
uint8_t v___x_1298_; 
v___x_1298_ = 1;
return v___x_1298_;
}
}
else
{
uint8_t v___x_1299_; 
v___x_1299_ = 2;
return v___x_1299_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083___boxed(lean_object* v_infos_1300_, lean_object* v_x_1301_, lean_object* v_y_1302_){
_start:
{
uint8_t v_res_1303_; lean_object* v_r_1304_; 
v_res_1303_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(v_infos_1300_, v_x_1301_, v_y_1302_);
lean_dec(v_y_1302_);
lean_dec(v_x_1301_);
lean_dec_ref(v_infos_1300_);
v_r_1304_ = lean_box(v_res_1303_);
return v_r_1304_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(lean_object* v_infos_1305_, lean_object* v_x_1306_, lean_object* v_y_1307_){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v_penalty_1310_; lean_object* v___x_1311_; lean_object* v_penalty_1312_; uint8_t v___x_1313_; 
v___x_1308_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1309_ = lean_array_get_borrowed(v___x_1308_, v_infos_1305_, v_x_1306_);
v_penalty_1310_ = lean_ctor_get(v___x_1309_, 4);
v___x_1311_ = lean_array_get_borrowed(v___x_1308_, v_infos_1305_, v_y_1307_);
v_penalty_1312_ = lean_ctor_get(v___x_1311_, 4);
v___x_1313_ = lean_nat_dec_lt(v_penalty_1310_, v_penalty_1312_);
if (v___x_1313_ == 0)
{
uint8_t v___x_1314_; 
v___x_1314_ = lean_nat_dec_eq(v_penalty_1310_, v_penalty_1312_);
if (v___x_1314_ == 0)
{
uint8_t v___x_1315_; 
v___x_1315_ = 0;
return v___x_1315_;
}
else
{
uint8_t v___x_1316_; 
v___x_1316_ = 1;
return v___x_1316_;
}
}
else
{
uint8_t v___x_1317_; 
v___x_1317_ = 2;
return v___x_1317_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty___boxed(lean_object* v_infos_1318_, lean_object* v_x_1319_, lean_object* v_y_1320_){
_start:
{
uint8_t v_res_1321_; lean_object* v_r_1322_; 
v_res_1321_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(v_infos_1318_, v_x_1319_, v_y_1320_);
lean_dec(v_y_1320_);
lean_dec(v_x_1319_);
lean_dec_ref(v_infos_1318_);
v_r_1322_ = lean_box(v_res_1321_);
return v_r_1322_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(lean_object* v_infos_1323_, lean_object* v_x_1324_, lean_object* v_y_1325_){
_start:
{
uint8_t v___y_1327_; uint8_t v___y_1333_; uint8_t v___y_1336_; uint8_t v___x_1338_; 
v___x_1338_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(v_infos_1323_, v_x_1324_, v_y_1325_);
if (v___x_1338_ == 1)
{
uint8_t v___x_1339_; 
v___x_1339_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(v_infos_1323_, v_x_1324_, v_y_1325_);
v___y_1336_ = v___x_1339_;
goto v___jp_1335_;
}
else
{
v___y_1336_ = v___x_1338_;
goto v___jp_1335_;
}
v___jp_1326_:
{
if (v___y_1327_ == 1)
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_nat_dec_lt(v_x_1324_, v_y_1325_);
if (v___x_1328_ == 0)
{
uint8_t v___x_1329_; 
v___x_1329_ = lean_nat_dec_eq(v_x_1324_, v_y_1325_);
if (v___x_1329_ == 0)
{
uint8_t v___x_1330_; 
v___x_1330_ = 2;
return v___x_1330_;
}
else
{
return v___y_1327_;
}
}
else
{
uint8_t v___x_1331_; 
v___x_1331_ = 0;
return v___x_1331_;
}
}
else
{
return v___y_1327_;
}
}
v___jp_1332_:
{
if (v___y_1333_ == 1)
{
uint8_t v___x_1334_; 
v___x_1334_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(v_infos_1323_, v_x_1324_, v_y_1325_);
v___y_1327_ = v___x_1334_;
goto v___jp_1326_;
}
else
{
v___y_1327_ = v___y_1333_;
goto v___jp_1326_;
}
}
v___jp_1335_:
{
if (v___y_1336_ == 1)
{
uint8_t v___x_1337_; 
v___x_1337_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(v_infos_1323_, v_x_1324_, v_y_1325_);
v___y_1333_ = v___x_1337_;
goto v___jp_1332_;
}
else
{
v___y_1333_ = v___y_1336_;
goto v___jp_1332_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp___boxed(lean_object* v_infos_1340_, lean_object* v_x_1341_, lean_object* v_y_1342_){
_start:
{
uint8_t v_res_1343_; lean_object* v_r_1344_; 
v_res_1343_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(v_infos_1340_, v_x_1341_, v_y_1342_);
lean_dec(v_y_1342_);
lean_dec(v_x_1341_);
lean_dec_ref(v_infos_1340_);
v_r_1344_ = lean_box(v_res_1343_);
return v_r_1344_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(lean_object* v_infos_1345_, lean_object* v_x_1346_, lean_object* v_y_1347_){
_start:
{
uint8_t v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
v___x_1348_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(v_infos_1345_, v_x_1346_, v_y_1347_);
v___x_1349_ = lean_box(v___x_1348_);
v___x_1350_ = lean_obj_tag_nat(v___x_1349_);
lean_dec(v___x_1349_);
v___x_1351_ = lean_unsigned_to_nat(0u);
v___x_1352_ = lean_nat_dec_eq(v___x_1350_, v___x_1351_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0___boxed(lean_object* v_infos_1353_, lean_object* v_x_1354_, lean_object* v_y_1355_){
_start:
{
uint8_t v_res_1356_; lean_object* v_r_1357_; 
v_res_1356_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1353_, v_x_1354_, v_y_1355_);
lean_dec(v_y_1355_);
lean_dec(v_x_1354_);
lean_dec_ref(v_infos_1353_);
v_r_1357_ = lean_box(v_res_1356_);
return v_r_1357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(lean_object* v_infos_1358_, lean_object* v_as_1359_, size_t v_lo_1360_, size_t v_hi_1361_, size_t v_i_1362_, size_t v_k_1363_){
_start:
{
uint8_t v___x_1364_; 
v___x_1364_ = lean_usize_dec_lt(v_k_1363_, v_hi_1361_);
if (v___x_1364_ == 0)
{
uint8_t v___x_1365_; 
v___x_1365_ = lean_usize_dec_eq(v_lo_1360_, v_hi_1361_);
if (v___x_1365_ == 0)
{
lean_object* v_as_1366_; uint8_t v___x_1367_; 
v_as_1366_ = lean_array_uswap(v_as_1359_, v_i_1362_, v_hi_1361_);
v___x_1367_ = lean_usize_dec_le(v_hi_1361_, v_i_1362_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; size_t v___x_1369_; size_t v___x_1370_; 
v___x_1368_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1358_, v_as_1366_, v_lo_1360_, v_i_1362_, v_lo_1360_, v_lo_1360_);
v___x_1369_ = ((size_t)1ULL);
v___x_1370_ = lean_usize_add(v_i_1362_, v___x_1369_);
v_as_1359_ = v___x_1368_;
v_lo_1360_ = v___x_1370_;
v_i_1362_ = v___x_1370_;
v_k_1363_ = v___x_1370_;
goto _start;
}
else
{
return v_as_1366_;
}
}
else
{
return v_as_1359_;
}
}
else
{
lean_object* v___y_1373_; uint8_t v___x_1385_; 
v___x_1385_ = lean_usize_dec_eq(v_k_1363_, v_lo_1360_);
if (v___x_1385_ == 0)
{
v___y_1373_ = v_as_1359_;
goto v___jp_1372_;
}
else
{
size_t v___x_1386_; size_t v___x_1387_; size_t v___x_1388_; size_t v_mid_1389_; lean_object* v___y_1391_; lean_object* v___y_1397_; lean_object* v___x_1402_; lean_object* v___x_1403_; uint8_t v___x_1404_; 
v___x_1386_ = lean_usize_sub(v_hi_1361_, v_lo_1360_);
v___x_1387_ = ((size_t)1ULL);
v___x_1388_ = lean_usize_shift_right(v___x_1386_, v___x_1387_);
v_mid_1389_ = lean_usize_add(v_lo_1360_, v___x_1388_);
v___x_1402_ = lean_array_uget_borrowed(v_as_1359_, v_mid_1389_);
v___x_1403_ = lean_array_uget_borrowed(v_as_1359_, v_lo_1360_);
v___x_1404_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1358_, v___x_1402_, v___x_1403_);
if (v___x_1404_ == 0)
{
v___y_1397_ = v_as_1359_;
goto v___jp_1396_;
}
else
{
lean_object* v___x_1405_; 
v___x_1405_ = lean_array_uswap(v_as_1359_, v_lo_1360_, v_mid_1389_);
v___y_1397_ = v___x_1405_;
goto v___jp_1396_;
}
v___jp_1390_:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; uint8_t v___x_1394_; 
v___x_1392_ = lean_array_uget_borrowed(v___y_1391_, v_mid_1389_);
v___x_1393_ = lean_array_uget_borrowed(v___y_1391_, v_hi_1361_);
v___x_1394_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1358_, v___x_1392_, v___x_1393_);
if (v___x_1394_ == 0)
{
v___y_1373_ = v___y_1391_;
goto v___jp_1372_;
}
else
{
lean_object* v___x_1395_; 
v___x_1395_ = lean_array_uswap(v___y_1391_, v_mid_1389_, v_hi_1361_);
v___y_1373_ = v___x_1395_;
goto v___jp_1372_;
}
}
v___jp_1396_:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; uint8_t v___x_1400_; 
v___x_1398_ = lean_array_uget_borrowed(v___y_1397_, v_hi_1361_);
v___x_1399_ = lean_array_uget_borrowed(v___y_1397_, v_lo_1360_);
v___x_1400_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1358_, v___x_1398_, v___x_1399_);
if (v___x_1400_ == 0)
{
v___y_1391_ = v___y_1397_;
goto v___jp_1390_;
}
else
{
lean_object* v___x_1401_; 
v___x_1401_ = lean_array_uswap(v___y_1397_, v_lo_1360_, v_hi_1361_);
v___y_1391_ = v___x_1401_;
goto v___jp_1390_;
}
}
}
v___jp_1372_:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; uint8_t v___x_1376_; 
v___x_1374_ = lean_array_uget_borrowed(v___y_1373_, v_k_1363_);
v___x_1375_ = lean_array_uget_borrowed(v___y_1373_, v_hi_1361_);
v___x_1376_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1358_, v___x_1374_, v___x_1375_);
if (v___x_1376_ == 0)
{
size_t v___x_1377_; size_t v___x_1378_; 
v___x_1377_ = ((size_t)1ULL);
v___x_1378_ = lean_usize_add(v_k_1363_, v___x_1377_);
v_as_1359_ = v___y_1373_;
v_k_1363_ = v___x_1378_;
goto _start;
}
else
{
lean_object* v___x_1380_; size_t v___x_1381_; size_t v___x_1382_; size_t v___x_1383_; 
v___x_1380_ = lean_array_uswap(v___y_1373_, v_i_1362_, v_k_1363_);
v___x_1381_ = ((size_t)1ULL);
v___x_1382_ = lean_usize_add(v_i_1362_, v___x_1381_);
v___x_1383_ = lean_usize_add(v_k_1363_, v___x_1381_);
v_as_1359_ = v___x_1380_;
v_i_1362_ = v___x_1382_;
v_k_1363_ = v___x_1383_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___boxed(lean_object* v_infos_1406_, lean_object* v_as_1407_, lean_object* v_lo_1408_, lean_object* v_hi_1409_, lean_object* v_i_1410_, lean_object* v_k_1411_){
_start:
{
size_t v_lo_boxed_1412_; size_t v_hi_boxed_1413_; size_t v_i_boxed_1414_; size_t v_k_boxed_1415_; lean_object* v_res_1416_; 
v_lo_boxed_1412_ = lean_unbox_usize(v_lo_1408_);
lean_dec(v_lo_1408_);
v_hi_boxed_1413_ = lean_unbox_usize(v_hi_1409_);
lean_dec(v_hi_1409_);
v_i_boxed_1414_ = lean_unbox_usize(v_i_1410_);
lean_dec(v_i_1410_);
v_k_boxed_1415_ = lean_unbox_usize(v_k_1411_);
lean_dec(v_k_1411_);
v_res_1416_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1406_, v_as_1407_, v_lo_boxed_1412_, v_hi_boxed_1413_, v_i_boxed_1414_, v_k_boxed_1415_);
lean_dec_ref(v_infos_1406_);
return v_res_1416_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(lean_object* v_infos_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_){
_start:
{
lean_object* v___f_1421_; lean_object* v___y_1422_; uint8_t v___y_1423_; 
lean_inc_ref(v_infos_1417_);
v___f_1421_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1421_, 0, v_infos_1417_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1418_, v_a_1419_);
v___y_1422_ = _res.v0;
v___y_1423_ = _res.v1;
}
if (v___y_1423_ == 0)
{
lean_object* v_vars_1424_; lean_object* v_size_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v___x_1440_; uint8_t v___x_1441_; 
v_vars_1424_ = lean_ctor_get(v___y_1422_, 0);
lean_inc_ref(v_vars_1424_);
lean_dec(v___y_1422_);
v_size_1425_ = lean_ctor_get(v_vars_1424_, 2);
lean_inc(v_size_1425_);
lean_dec_ref(v_vars_1424_);
v___x_1426_ = l_Array_range(v_size_1425_);
v___x_1427_ = lean_array_get_size(v___x_1426_);
v___x_1440_ = lean_unsigned_to_nat(0u);
v___x_1441_ = lean_nat_dec_eq(v___x_1427_, v___x_1440_);
if (v___x_1441_ == 0)
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___y_1445_; uint8_t v___x_1447_; 
v___x_1442_ = lean_unsigned_to_nat(1u);
v___x_1443_ = lean_nat_sub(v___x_1427_, v___x_1442_);
v___x_1447_ = lean_nat_dec_le(v___x_1440_, v___x_1443_);
if (v___x_1447_ == 0)
{
lean_inc(v___x_1443_);
v___y_1445_ = v___x_1443_;
goto v___jp_1444_;
}
else
{
v___y_1445_ = v___x_1440_;
goto v___jp_1444_;
}
v___jp_1444_:
{
uint8_t v___x_1446_; 
v___x_1446_ = lean_nat_dec_le(v___y_1445_, v___x_1443_);
if (v___x_1446_ == 0)
{
lean_dec(v___x_1443_);
lean_inc(v___y_1445_);
v___y_1429_ = v___y_1445_;
v___y_1430_ = v___y_1445_;
goto v___jp_1428_;
}
else
{
v___y_1429_ = v___y_1445_;
v___y_1430_ = v___x_1443_;
goto v___jp_1428_;
}
}
}
else
{
uint8_t v_tag_1448_; 
lean_dec_ref(v___f_1421_);
lean_dec_ref(v_infos_1417_);
v_tag_1448_ = 0;
struct lean_results_1 _res = {v___x_1426_, v_tag_1448_};
return _res;
}
v___jp_1428_:
{
size_t v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1431_ = lean_usize_of_nat(v___x_1427_);
v___x_1432_ = lean_usize_to_nat(v___x_1431_);
v___x_1433_ = lean_nat_dec_eq(v___x_1432_, v___x_1427_);
lean_dec(v___x_1432_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; uint8_t v_tag_1435_; 
lean_dec_ref(v_infos_1417_);
v___x_1434_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1421_, v___x_1427_, v___x_1426_, v___y_1429_, v___y_1430_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1430_);
v_tag_1435_ = 0;
struct lean_results_1 _res = {v___x_1434_, v_tag_1435_};
return _res;
}
else
{
size_t v_lo_1436_; size_t v_hi_1437_; lean_object* v___x_1438_; uint8_t v_tag_1439_; 
lean_dec_ref(v___f_1421_);
v_lo_1436_ = lean_usize_of_nat(v___y_1429_);
lean_dec(v___y_1429_);
v_hi_1437_ = lean_usize_of_nat(v___y_1430_);
lean_dec(v___y_1430_);
v___x_1438_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1417_, v___x_1426_, v_lo_1436_, v_hi_1437_, v_lo_1436_, v_lo_1436_);
lean_dec_ref(v_infos_1417_);
v_tag_1439_ = 0;
struct lean_results_1 _res = {v___x_1438_, v_tag_1439_};
return _res;
}
}
}
else
{
uint8_t v_tag_1449_; 
lean_dec_ref(v___f_1421_);
lean_dec_ref(v_infos_1417_);
v_tag_1449_ = 1;
struct lean_results_1 _res = {v___y_1422_, v_tag_1449_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___boxed(lean_object* v_infos_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_){
_start:
{
lean_object* v_res_1454_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_infos_1450_, v_a_1451_, v_a_1452_);
v_res_1454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1454_, 0, _res.v0);
}
lean_dec_ref(v_a_1452_);
lean_dec(v_a_1451_);
return v_res_1454_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(lean_object* v_infos_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_infos_1455_, v_a_1456_, v_a_1464_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___boxed(lean_object* v_infos_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_){
_start:
{
lean_object* v_res_1481_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(v_infos_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_);
v_res_1481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1481_, 0, _res.v0);
}
lean_dec(v_a_1479_);
lean_dec_ref(v_a_1478_);
lean_dec(v_a_1477_);
lean_dec_ref(v_a_1476_);
lean_dec(v_a_1475_);
lean_dec_ref(v_a_1474_);
lean_dec(v_a_1473_);
lean_dec_ref(v_a_1472_);
lean_dec(v_a_1471_);
lean_dec(v_a_1470_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(lean_object* v_infos_1482_, lean_object* v_n_1483_, lean_object* v_as_1484_, size_t v_lo_1485_, size_t v_hi_1486_, size_t v_i_1487_, size_t v_k_1488_, lean_object* v_hli_1489_, lean_object* v_hik_1490_, lean_object* v_hkh_1491_, lean_object* v_hhn_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1482_, v_as_1484_, v_lo_1485_, v_hi_1486_, v_i_1487_, v_k_1488_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___boxed(lean_object* v_infos_1494_, lean_object* v_n_1495_, lean_object* v_as_1496_, lean_object* v_lo_1497_, lean_object* v_hi_1498_, lean_object* v_i_1499_, lean_object* v_k_1500_, lean_object* v_hli_1501_, lean_object* v_hik_1502_, lean_object* v_hkh_1503_, lean_object* v_hhn_1504_){
_start:
{
size_t v_lo_boxed_1505_; size_t v_hi_boxed_1506_; size_t v_i_boxed_1507_; size_t v_k_boxed_1508_; lean_object* v_res_1509_; 
v_lo_boxed_1505_ = lean_unbox_usize(v_lo_1497_);
lean_dec(v_lo_1497_);
v_hi_boxed_1506_ = lean_unbox_usize(v_hi_1498_);
lean_dec(v_hi_1498_);
v_i_boxed_1507_ = lean_unbox_usize(v_i_1499_);
lean_dec(v_i_1499_);
v_k_boxed_1508_ = lean_unbox_usize(v_k_1500_);
lean_dec(v_k_1500_);
v_res_1509_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(v_infos_1494_, v_n_1495_, v_as_1496_, v_lo_boxed_1505_, v_hi_boxed_1506_, v_i_boxed_1507_, v_k_boxed_1508_, v_hli_1501_, v_hik_1502_, v_hkh_1503_, v_hhn_1504_);
lean_dec(v_n_1495_);
lean_dec_ref(v_infos_1494_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(lean_object* v_perm_1510_, lean_object* v_range_1511_, lean_object* v_b_1512_, lean_object* v_i_1513_){
_start:
{
lean_object* v_stop_1514_; lean_object* v_step_1515_; uint8_t v___x_1516_; 
v_stop_1514_ = lean_ctor_get(v_range_1511_, 1);
v_step_1515_ = lean_ctor_get(v_range_1511_, 2);
v___x_1516_ = lean_nat_dec_lt(v_i_1513_, v_stop_1514_);
if (v___x_1516_ == 0)
{
lean_dec(v_i_1513_);
return v_b_1512_;
}
else
{
lean_object* v___x_1517_; lean_object* v_inv_1518_; lean_object* v___x_1519_; 
v___x_1517_ = lean_array_fget_borrowed(v_perm_1510_, v_i_1513_);
lean_inc(v_i_1513_);
v_inv_1518_ = lean_array_set(v_b_1512_, v___x_1517_, v_i_1513_);
v___x_1519_ = lean_nat_add(v_i_1513_, v_step_1515_);
lean_dec(v_i_1513_);
v_b_1512_ = v_inv_1518_;
v_i_1513_ = v___x_1519_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg___boxed(lean_object* v_perm_1521_, lean_object* v_range_1522_, lean_object* v_b_1523_, lean_object* v_i_1524_){
_start:
{
lean_object* v_res_1525_; 
v_res_1525_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1521_, v_range_1522_, v_b_1523_, v_i_1524_);
lean_dec_ref(v_range_1522_);
lean_dec_ref(v_perm_1521_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(lean_object* v_perm_1526_){
_start:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v_inv_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1527_ = lean_array_get_size(v_perm_1526_);
v___x_1528_ = lean_unsigned_to_nat(0u);
v_inv_1529_ = lean_mk_array(v___x_1527_, v___x_1528_);
v___x_1530_ = lean_unsigned_to_nat(1u);
v___x_1531_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1528_);
lean_ctor_set(v___x_1531_, 1, v___x_1527_);
lean_ctor_set(v___x_1531_, 2, v___x_1530_);
v___x_1532_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1526_, v___x_1531_, v_inv_1529_, v___x_1528_);
lean_dec_ref_known(v___x_1531_, 3);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv___boxed(lean_object* v_perm_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(v_perm_1533_);
lean_dec_ref(v_perm_1533_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0(lean_object* v_perm_1535_, lean_object* v_range_1536_, lean_object* v_b_1537_, lean_object* v_i_1538_, lean_object* v_hs_1539_, lean_object* v_hl_1540_){
_start:
{
lean_object* v___x_1541_; 
v___x_1541_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1535_, v_range_1536_, v_b_1537_, v_i_1538_);
return v___x_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___boxed(lean_object* v_perm_1542_, lean_object* v_range_1543_, lean_object* v_b_1544_, lean_object* v_i_1545_, lean_object* v_hs_1546_, lean_object* v_hl_1547_){
_start:
{
lean_object* v_res_1548_; 
v_res_1548_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0(v_perm_1542_, v_range_1543_, v_b_1544_, v_i_1545_, v_hs_1546_, v_hl_1547_);
lean_dec_ref(v_range_1543_);
lean_dec_ref(v_perm_1542_);
return v_res_1548_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder(lean_object* v_p_1549_, lean_object* v_old2new_1550_){
_start:
{
if (lean_ptr_tag(v_p_1549_) == 0)
{
return v_p_1549_;
}
else
{
lean_object* v_k_1551_; lean_object* v_v_1552_; lean_object* v_p_1553_; lean_object* v___x_1555_; uint8_t v_isShared_1556_; uint8_t v_isSharedCheck_1563_; 
v_k_1551_ = lean_ctor_get(v_p_1549_, 0);
v_v_1552_ = lean_ctor_get(v_p_1549_, 1);
v_p_1553_ = lean_ctor_get(v_p_1549_, 2);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_p_1549_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1555_ = v_p_1549_;
v_isShared_1556_ = v_isSharedCheck_1563_;
goto v_resetjp_1554_;
}
else
{
lean_inc(v_p_1553_);
lean_inc(v_v_1552_);
lean_inc(v_k_1551_);
lean_dec(v_p_1549_);
v___x_1555_ = lean_box(0);
v_isShared_1556_ = v_isSharedCheck_1563_;
goto v_resetjp_1554_;
}
v_resetjp_1554_:
{
lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1561_; 
v___x_1557_ = lean_unsigned_to_nat(0u);
v___x_1558_ = lean_array_get_borrowed(v___x_1557_, v_old2new_1550_, v_v_1552_);
lean_dec(v_v_1552_);
v___x_1559_ = l_Int_Internal_Linear_Poly_reorder(v_p_1553_, v_old2new_1550_);
lean_inc(v___x_1558_);
if (v_isShared_1556_ == 0)
{
lean_ctor_set(v___x_1555_, 2, v___x_1559_);
lean_ctor_set(v___x_1555_, 1, v___x_1558_);
v___x_1561_ = v___x_1555_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_k_1551_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v___x_1558_);
lean_ctor_set(v_reuseFailAlloc_1562_, 2, v___x_1559_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder___boxed(lean_object* v_p_1564_, lean_object* v_old2new_1565_){
_start:
{
lean_object* v_res_1566_; 
v_res_1566_ = l_Int_Internal_Linear_Poly_reorder(v_p_1564_, v_old2new_1565_);
lean_dec_ref(v_old2new_1565_);
return v_res_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(lean_object* v_c_1567_, lean_object* v_old2new_1568_){
_start:
{
lean_object* v_d_1569_; lean_object* v_p_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; 
v_d_1569_ = lean_ctor_get(v_c_1567_, 0);
lean_inc(v_d_1569_);
v_p_1570_ = lean_ctor_get(v_c_1567_, 1);
lean_inc_ref(v_p_1570_);
v___x_1571_ = l_Int_Internal_Linear_Poly_reorder(v_p_1570_, v_old2new_1568_);
v___x_1572_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1572_, 0, v_c_1567_);
v___x_1573_ = lean_box(0);
v___x_1574_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1574_, 0, v_d_1569_);
lean_ctor_set(v___x_1574_, 1, v___x_1571_);
lean_ctor_set(v___x_1574_, 2, v___x_1572_);
lean_ctor_set(v___x_1574_, 3, v___x_1573_);
v___x_1575_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(v___x_1574_);
return v___x_1575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder___boxed(lean_object* v_c_1576_, lean_object* v_old2new_1577_){
_start:
{
lean_object* v_res_1578_; 
v_res_1578_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(v_c_1576_, v_old2new_1577_);
lean_dec_ref(v_old2new_1577_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(lean_object* v_c_1579_, lean_object* v_old2new_1580_){
_start:
{
lean_object* v_p_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
v_p_1581_ = lean_ctor_get(v_c_1579_, 0);
lean_inc_ref(v_p_1581_);
v___x_1582_ = l_Int_Internal_Linear_Poly_reorder(v_p_1581_, v_old2new_1580_);
v___x_1583_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1583_, 0, v_c_1579_);
v___x_1584_ = lean_box(0);
v___x_1585_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1582_);
lean_ctor_set(v___x_1585_, 1, v___x_1583_);
lean_ctor_set(v___x_1585_, 2, v___x_1584_);
v___x_1586_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_norm(v___x_1585_);
return v___x_1586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder___boxed(lean_object* v_c_1587_, lean_object* v_old2new_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_c_1587_, v_old2new_1588_);
lean_dec_ref(v_old2new_1588_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(lean_object* v_c_1590_, lean_object* v_old2new_1591_){
_start:
{
lean_object* v_p_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; 
v_p_1592_ = lean_ctor_get(v_c_1590_, 0);
lean_inc_ref(v_p_1592_);
v___x_1593_ = l_Int_Internal_Linear_Poly_reorder(v_p_1592_, v_old2new_1591_);
v___x_1594_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1594_, 0, v_c_1590_);
v___x_1595_ = lean_box(0);
v___x_1596_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1593_);
lean_ctor_set(v___x_1596_, 1, v___x_1594_);
lean_ctor_set(v___x_1596_, 2, v___x_1595_);
v___x_1597_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm(v___x_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder___boxed(lean_object* v_c_1598_, lean_object* v_old2new_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(v_c_1598_, v_old2new_1599_);
lean_dec_ref(v_old2new_1599_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(lean_object* v_c_1601_, lean_object* v_old2new_1602_){
_start:
{
lean_object* v_p_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
v_p_1603_ = lean_ctor_get(v_c_1601_, 0);
lean_inc_ref(v_p_1603_);
v___x_1604_ = l_Int_Internal_Linear_Poly_reorder(v_p_1603_, v_old2new_1602_);
v___x_1605_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1605_, 0, v_c_1601_);
v___x_1606_ = lean_box(0);
v___x_1607_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1607_, 0, v___x_1604_);
lean_ctor_set(v___x_1607_, 1, v___x_1605_);
lean_ctor_set(v___x_1607_, 2, v___x_1606_);
v___x_1608_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_norm(v___x_1607_);
return v___x_1608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder___boxed(lean_object* v_c_1609_, lean_object* v_old2new_1610_){
_start:
{
lean_object* v_res_1611_; 
v_res_1611_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(v_c_1609_, v_old2new_1610_);
lean_dec_ref(v_old2new_1610_);
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0(lean_object* v_new2old_1612_, lean_object* v_inst_1613_, lean_object* v_m_1614_, lean_object* v_i_1615_, lean_object* v_h_1616_, lean_object* v_____s_1617_){
_start:
{
lean_object* v_j_1618_; lean_object* v___x_1619_; lean_object* v_r_1620_; lean_object* v___x_1621_; 
v_j_1618_ = lean_array_fget_borrowed(v_new2old_1612_, v_i_1615_);
v___x_1619_ = l_Lean_PersistentArray_get_x21___redArg(v_inst_1613_, v_m_1614_, v_j_1618_);
v_r_1620_ = l_Lean_PersistentArray_push___redArg(v_____s_1617_, v___x_1619_);
v___x_1621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1621_, 0, v_r_1620_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0___boxed(lean_object* v_new2old_1622_, lean_object* v_inst_1623_, lean_object* v_m_1624_, lean_object* v_i_1625_, lean_object* v_h_1626_, lean_object* v_____s_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0(v_new2old_1622_, v_inst_1623_, v_m_1624_, v_i_1625_, v_h_1626_, v_____s_1627_);
lean_dec(v_i_1625_);
lean_dec_ref(v_m_1624_);
lean_dec(v_inst_1623_);
lean_dec_ref(v_new2old_1622_);
return v_res_1628_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10(void){
_start:
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1648_ = lean_unsigned_to_nat(32u);
v___x_1649_ = lean_mk_empty_array_with_capacity(v___x_1648_);
v___x_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
return v___x_1650_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11(void){
_start:
{
size_t v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v_r_1656_; 
v___x_1651_ = ((size_t)5ULL);
v___x_1652_ = lean_unsigned_to_nat(0u);
v___x_1653_ = lean_unsigned_to_nat(32u);
v___x_1654_ = lean_mk_empty_array_with_capacity(v___x_1653_);
v___x_1655_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10);
v_r_1656_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_r_1656_, 0, v___x_1655_);
lean_ctor_set(v_r_1656_, 1, v___x_1654_);
lean_ctor_set(v_r_1656_, 2, v___x_1652_);
lean_ctor_set(v_r_1656_, 3, v___x_1652_);
lean_ctor_set_usize(v_r_1656_, 4, v___x_1651_);
return v_r_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(lean_object* v_inst_1657_, lean_object* v_m_1658_, lean_object* v_new2old_1659_){
_start:
{
lean_object* v___f_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v_r_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; 
lean_inc_ref(v_new2old_1659_);
v___f_1660_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1660_, 0, v_new2old_1659_);
lean_closure_set(v___f_1660_, 1, v_inst_1657_);
lean_closure_set(v___f_1660_, 2, v_m_1658_);
v___x_1661_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__9));
v___x_1662_ = lean_unsigned_to_nat(0u);
v_r_1663_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11);
v___x_1664_ = lean_array_get_size(v_new2old_1659_);
lean_dec_ref(v_new2old_1659_);
v___x_1665_ = lean_unsigned_to_nat(1u);
v___x_1666_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1662_);
lean_ctor_set(v___x_1666_, 1, v___x_1664_);
lean_ctor_set(v___x_1666_, 2, v___x_1665_);
v___x_1667_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v___x_1661_, v___x_1666_, v___f_1660_, v_r_1663_, v___x_1662_, lean_box(0), lean_box(0));
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap(lean_object* v_00_u03b1_1668_, lean_object* v_inst_1669_, lean_object* v_m_1670_, lean_object* v_new2old_1671_){
_start:
{
lean_object* v___x_1672_; 
v___x_1672_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v_inst_1669_, v_m_1670_, v_new2old_1671_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_1673_, lean_object* v_x_1674_, lean_object* v_x_1675_, lean_object* v_x_1676_){
_start:
{
lean_object* v_ks_1677_; lean_object* v_vs_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1702_; 
v_ks_1677_ = lean_ctor_get(v_x_1673_, 0);
v_vs_1678_ = lean_ctor_get(v_x_1673_, 1);
v_isSharedCheck_1702_ = !lean_is_exclusive(v_x_1673_);
if (v_isSharedCheck_1702_ == 0)
{
v___x_1680_ = v_x_1673_;
v_isShared_1681_ = v_isSharedCheck_1702_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_vs_1678_);
lean_inc(v_ks_1677_);
lean_dec(v_x_1673_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1702_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
lean_object* v___x_1682_; uint8_t v___x_1683_; 
v___x_1682_ = lean_array_get_size(v_ks_1677_);
v___x_1683_ = lean_nat_dec_lt(v_x_1674_, v___x_1682_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1687_; 
lean_dec(v_x_1674_);
v___x_1684_ = lean_array_push(v_ks_1677_, v_x_1675_);
v___x_1685_ = lean_array_push(v_vs_1678_, v_x_1676_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 1, v___x_1685_);
lean_ctor_set(v___x_1680_, 0, v___x_1684_);
v___x_1687_ = v___x_1680_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1688_; 
v_reuseFailAlloc_1688_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1688_, 0, v___x_1684_);
lean_ctor_set(v_reuseFailAlloc_1688_, 1, v___x_1685_);
v___x_1687_ = v_reuseFailAlloc_1688_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
return v___x_1687_;
}
}
else
{
lean_object* v_k_x27_1689_; uint8_t v___x_1690_; 
v_k_x27_1689_ = lean_array_fget_borrowed(v_ks_1677_, v_x_1674_);
v___x_1690_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_1675_, v_k_x27_1689_);
if (v___x_1690_ == 0)
{
lean_object* v___x_1692_; 
if (v_isShared_1681_ == 0)
{
v___x_1692_ = v___x_1680_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_ks_1677_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_vs_1678_);
v___x_1692_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = lean_unsigned_to_nat(1u);
v___x_1694_ = lean_nat_add(v_x_1674_, v___x_1693_);
lean_dec(v_x_1674_);
v_x_1673_ = v___x_1692_;
v_x_1674_ = v___x_1694_;
goto _start;
}
}
else
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1700_; 
v___x_1697_ = lean_array_fset(v_ks_1677_, v_x_1674_, v_x_1675_);
v___x_1698_ = lean_array_fset(v_vs_1678_, v_x_1674_, v_x_1676_);
lean_dec(v_x_1674_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 1, v___x_1698_);
lean_ctor_set(v___x_1680_, 0, v___x_1697_);
v___x_1700_ = v___x_1680_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v___x_1697_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v___x_1698_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(lean_object* v_n_1703_, lean_object* v_k_1704_, lean_object* v_v_1705_){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1706_ = lean_unsigned_to_nat(0u);
v___x_1707_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(v_n_1703_, v___x_1706_, v_k_1704_, v_v_1705_);
return v___x_1707_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(lean_object* v_x_1709_, size_t v_x_1710_, size_t v_x_1711_, lean_object* v_x_1712_, lean_object* v_x_1713_){
_start:
{
if (lean_ptr_tag(v_x_1709_) == 0)
{
lean_object* v_es_1714_; size_t v___x_1715_; size_t v___x_1716_; lean_object* v_j_1717_; lean_object* v___x_1718_; uint8_t v___x_1719_; 
v_es_1714_ = lean_ctor_get(v_x_1709_, 0);
v___x_1715_ = ((size_t)31ULL);
v___x_1716_ = lean_usize_land(v_x_1710_, v___x_1715_);
v_j_1717_ = lean_usize_to_nat(v___x_1716_);
v___x_1718_ = lean_array_get_size(v_es_1714_);
v___x_1719_ = lean_nat_dec_lt(v_j_1717_, v___x_1718_);
if (v___x_1719_ == 0)
{
lean_dec(v_j_1717_);
lean_dec(v_x_1713_);
lean_dec_ref(v_x_1712_);
return v_x_1709_;
}
else
{
lean_object* v___x_1721_; uint8_t v_isShared_1722_; uint8_t v_isSharedCheck_1759_; 
lean_inc_ref(v_es_1714_);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_x_1709_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; 
v_unused_1760_ = lean_ctor_get(v_x_1709_, 0);
lean_dec(v_unused_1760_);
v___x_1721_ = v_x_1709_;
v_isShared_1722_ = v_isSharedCheck_1759_;
goto v_resetjp_1720_;
}
else
{
lean_dec(v_x_1709_);
v___x_1721_ = lean_box(0);
v_isShared_1722_ = v_isSharedCheck_1759_;
goto v_resetjp_1720_;
}
v_resetjp_1720_:
{
lean_object* v_xs_1723_; lean_object* v_v_1724_; lean_object* v___x_1725_; lean_object* v_xs_x27_1726_; lean_object* v___y_1728_; 
v_xs_1723_ = lean_ensure_exclusive_array(v_es_1714_);
v_v_1724_ = lean_array_fget_borrowed(v_xs_1723_, v_j_1717_);
v___x_1725_ = lean_box(0);
v_xs_x27_1726_ = lean_array_fset_exclusive_no_dec(v_xs_1723_, v_j_1717_, v___x_1725_);
switch(lean_obj_tag(v_v_1724_))
{
case 0:
{
lean_object* v_key_1733_; lean_object* v_val_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1744_; 
v_key_1733_ = lean_ctor_get(v_v_1724_, 0);
v_val_1734_ = lean_ctor_get(v_v_1724_, 1);
v_isSharedCheck_1744_ = !lean_is_exclusive(v_v_1724_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1736_ = v_v_1724_;
v_isShared_1737_ = v_isSharedCheck_1744_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_val_1734_);
lean_inc(v_key_1733_);
lean_dec(v_v_1724_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1744_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
uint8_t v___x_1738_; 
v___x_1738_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_1712_, v_key_1733_);
if (v___x_1738_ == 0)
{
lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_del_object(v___x_1736_);
v___x_1739_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1733_, v_val_1734_, v_x_1712_, v_x_1713_);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
v___y_1728_ = v___x_1740_;
goto v___jp_1727_;
}
else
{
lean_object* v___x_1742_; 
lean_dec(v_val_1734_);
lean_dec(v_key_1733_);
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 1, v_x_1713_);
lean_ctor_set(v___x_1736_, 0, v_x_1712_);
v___x_1742_ = v___x_1736_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_x_1712_);
lean_ctor_set(v_reuseFailAlloc_1743_, 1, v_x_1713_);
v___x_1742_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
v___y_1728_ = v___x_1742_;
goto v___jp_1727_;
}
}
}
}
case 1:
{
lean_object* v_node_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1757_; 
v_node_1745_ = lean_ctor_get(v_v_1724_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v_v_1724_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1747_ = v_v_1724_;
v_isShared_1748_ = v_isSharedCheck_1757_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_node_1745_);
lean_dec(v_v_1724_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1757_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
size_t v___x_1749_; size_t v___x_1750_; size_t v___x_1751_; size_t v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1749_ = ((size_t)5ULL);
v___x_1750_ = lean_usize_shift_right(v_x_1710_, v___x_1749_);
v___x_1751_ = ((size_t)1ULL);
v___x_1752_ = lean_usize_add(v_x_1711_, v___x_1751_);
v___x_1753_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_node_1745_, v___x_1750_, v___x_1752_, v_x_1712_, v_x_1713_);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 0, v___x_1753_);
v___x_1755_ = v___x_1747_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1753_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
v___y_1728_ = v___x_1755_;
goto v___jp_1727_;
}
}
}
case 2:
{
lean_object* v___x_1758_; 
v___x_1758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1758_, 0, v_x_1712_);
lean_ctor_set(v___x_1758_, 1, v_x_1713_);
v___y_1728_ = v___x_1758_;
goto v___jp_1727_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1727_:
{
lean_object* v___x_1729_; lean_object* v___x_1731_; 
v___x_1729_ = lean_array_fset(v_xs_x27_1726_, v_j_1717_, v___y_1728_);
lean_dec(v_j_1717_);
if (v_isShared_1722_ == 0)
{
lean_ctor_set(v___x_1721_, 0, v___x_1729_);
v___x_1731_ = v___x_1721_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
return v___x_1731_;
}
}
}
}
}
else
{
lean_object* v_ks_1761_; lean_object* v_vs_1762_; lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1780_; 
v_ks_1761_ = lean_ctor_get(v_x_1709_, 0);
v_vs_1762_ = lean_ctor_get(v_x_1709_, 1);
v_isSharedCheck_1780_ = !lean_is_exclusive(v_x_1709_);
if (v_isSharedCheck_1780_ == 0)
{
v___x_1764_ = v_x_1709_;
v_isShared_1765_ = v_isSharedCheck_1780_;
goto v_resetjp_1763_;
}
else
{
lean_inc(v_vs_1762_);
lean_inc(v_ks_1761_);
lean_dec(v_x_1709_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1780_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v___x_1767_; 
if (v_isShared_1765_ == 0)
{
v___x_1767_ = v___x_1764_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_ks_1761_);
lean_ctor_set(v_reuseFailAlloc_1779_, 1, v_vs_1762_);
v___x_1767_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v_newNode_1768_; size_t v___x_1769_; uint8_t v___x_1770_; 
v_newNode_1768_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(v___x_1767_, v_x_1712_, v_x_1713_);
v___x_1769_ = ((size_t)7ULL);
v___x_1770_ = lean_usize_dec_le(v___x_1769_, v_x_1711_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; lean_object* v___x_1772_; uint8_t v___x_1773_; 
v___x_1771_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1768_);
v___x_1772_ = lean_unsigned_to_nat(4u);
v___x_1773_ = lean_nat_dec_lt(v___x_1771_, v___x_1772_);
lean_dec(v___x_1771_);
if (v___x_1773_ == 0)
{
lean_object* v_ks_1774_; lean_object* v_vs_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
v_ks_1774_ = lean_ctor_get(v_newNode_1768_, 0);
lean_inc_ref(v_ks_1774_);
v_vs_1775_ = lean_ctor_get(v_newNode_1768_, 1);
lean_inc_ref(v_vs_1775_);
lean_dec_ref(v_newNode_1768_);
v___x_1776_ = lean_unsigned_to_nat(0u);
v___x_1777_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0);
v___x_1778_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_x_1711_, v_ks_1774_, v_vs_1775_, v___x_1776_, v___x_1777_);
lean_dec_ref(v_vs_1775_);
lean_dec_ref(v_ks_1774_);
return v___x_1778_;
}
else
{
return v_newNode_1768_;
}
}
else
{
return v_newNode_1768_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(size_t v_depth_1781_, lean_object* v_keys_1782_, lean_object* v_vals_1783_, lean_object* v_i_1784_, lean_object* v_entries_1785_){
_start:
{
lean_object* v___x_1786_; uint8_t v___x_1787_; 
v___x_1786_ = lean_array_get_size(v_keys_1782_);
v___x_1787_ = lean_nat_dec_lt(v_i_1784_, v___x_1786_);
if (v___x_1787_ == 0)
{
lean_dec(v_i_1784_);
return v_entries_1785_;
}
else
{
lean_object* v_k_1788_; lean_object* v_v_1789_; uint64_t v___x_1790_; size_t v_h_1791_; size_t v___x_1792_; lean_object* v___x_1793_; size_t v___x_1794_; size_t v___x_1795_; size_t v___x_1796_; size_t v_h_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v_k_1788_ = lean_array_fget_borrowed(v_keys_1782_, v_i_1784_);
v_v_1789_ = lean_array_fget_borrowed(v_vals_1783_, v_i_1784_);
v___x_1790_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_k_1788_);
v_h_1791_ = lean_uint64_to_usize(v___x_1790_);
v___x_1792_ = ((size_t)5ULL);
v___x_1793_ = lean_unsigned_to_nat(1u);
v___x_1794_ = ((size_t)1ULL);
v___x_1795_ = lean_usize_sub(v_depth_1781_, v___x_1794_);
v___x_1796_ = lean_usize_mul(v___x_1792_, v___x_1795_);
v_h_1797_ = lean_usize_shift_right(v_h_1791_, v___x_1796_);
v___x_1798_ = lean_nat_add(v_i_1784_, v___x_1793_);
lean_dec(v_i_1784_);
lean_inc(v_v_1789_);
lean_inc(v_k_1788_);
v___x_1799_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_entries_1785_, v_h_1797_, v_depth_1781_, v_k_1788_, v_v_1789_);
v_i_1784_ = v___x_1798_;
v_entries_1785_ = v___x_1799_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_1801_, lean_object* v_keys_1802_, lean_object* v_vals_1803_, lean_object* v_i_1804_, lean_object* v_entries_1805_){
_start:
{
size_t v_depth_boxed_1806_; lean_object* v_res_1807_; 
v_depth_boxed_1806_ = lean_unbox_usize(v_depth_1801_);
lean_dec(v_depth_1801_);
v_res_1807_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_depth_boxed_1806_, v_keys_1802_, v_vals_1803_, v_i_1804_, v_entries_1805_);
lean_dec_ref(v_vals_1803_);
lean_dec_ref(v_keys_1802_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___boxed(lean_object* v_x_1808_, lean_object* v_x_1809_, lean_object* v_x_1810_, lean_object* v_x_1811_, lean_object* v_x_1812_){
_start:
{
size_t v_x_818__boxed_1813_; size_t v_x_819__boxed_1814_; lean_object* v_res_1815_; 
v_x_818__boxed_1813_ = lean_unbox_usize(v_x_1809_);
lean_dec(v_x_1809_);
v_x_819__boxed_1814_ = lean_unbox_usize(v_x_1810_);
lean_dec(v_x_1810_);
v_res_1815_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_1808_, v_x_818__boxed_1813_, v_x_819__boxed_1814_, v_x_1811_, v_x_1812_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(lean_object* v_x_1816_, lean_object* v_x_1817_, lean_object* v_x_1818_){
_start:
{
uint64_t v___x_1819_; size_t v___x_1820_; size_t v___x_1821_; lean_object* v___x_1822_; 
v___x_1819_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_1817_);
v___x_1820_ = lean_uint64_to_usize(v___x_1819_);
v___x_1821_ = ((size_t)1ULL);
v___x_1822_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_1816_, v___x_1820_, v___x_1821_, v_x_1817_, v_x_1818_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0(lean_object* v_old2new_1823_, lean_object* v_x_1824_, lean_object* v_____s_1825_){
_start:
{
lean_object* v_fst_1826_; lean_object* v_snd_1827_; lean_object* v___x_1828_; lean_object* v_m_x27_1829_; lean_object* v___x_1830_; 
v_fst_1826_ = lean_ctor_get(v_x_1824_, 0);
lean_inc(v_fst_1826_);
v_snd_1827_ = lean_ctor_get(v_x_1824_, 1);
lean_inc(v_snd_1827_);
lean_dec_ref(v_x_1824_);
v___x_1828_ = l_Int_Internal_Linear_Poly_reorder(v_fst_1826_, v_old2new_1823_);
v_m_x27_1829_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(v_____s_1825_, v___x_1828_, v_snd_1827_);
v___x_1830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1830_, 0, v_m_x27_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0___boxed(lean_object* v_old2new_1831_, lean_object* v_x_1832_, lean_object* v_____s_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0(v_old2new_1831_, v_x_1832_, v_____s_1833_);
lean_dec_ref(v_old2new_1831_);
return v_res_1834_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(lean_object* v_f_1835_, lean_object* v_keys_1836_, lean_object* v_vals_1837_, lean_object* v_i_1838_, lean_object* v_acc_1839_){
_start:
{
lean_object* v___x_1840_; uint8_t v___x_1841_; 
v___x_1840_ = lean_array_get_size(v_keys_1836_);
v___x_1841_ = lean_nat_dec_lt(v_i_1838_, v___x_1840_);
if (v___x_1841_ == 0)
{
uint8_t v_tag_1842_; 
lean_dec(v_i_1838_);
lean_dec_ref(v_f_1835_);
v_tag_1842_ = 1;
struct lean_results_1 _res = {v_acc_1839_, v_tag_1842_};
return _res;
}
else
{
lean_object* v_k_1843_; lean_object* v_v_1844_; lean_object* v___x_1845_; 
v_k_1843_ = lean_array_fget_borrowed(v_keys_1836_, v_i_1838_);
v_v_1844_ = lean_array_fget_borrowed(v_vals_1837_, v_i_1838_);
lean_inc_ref(v_f_1835_);
lean_inc(v_v_1844_);
lean_inc(v_k_1843_);
v___x_1845_ = lean_apply_3(v_f_1835_, v_acc_1839_, v_k_1843_, v_v_1844_);
if (lean_ptr_tag(v___x_1845_) == 0)
{
lean_dec(v_i_1838_);
lean_dec_ref(v_f_1835_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1845_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1845_);
lean_dec_ref(v___x_1845_);
return _res;
}
else
{
lean_object* v_a_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
v___x_1847_ = lean_unsigned_to_nat(1u);
v___x_1848_ = lean_nat_add(v_i_1838_, v___x_1847_);
lean_dec(v_i_1838_);
v_i_1838_ = v___x_1848_;
v_acc_1839_ = v_a_1846_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object* v_f_1851_, lean_object* v_keys_1852_, lean_object* v_vals_1853_, lean_object* v_i_1854_, lean_object* v_acc_1855_){
_start:
{
lean_object* v_res_1856_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_1851_, v_keys_1852_, v_vals_1853_, v_i_1854_, v_acc_1855_);
v_res_1856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1856_, 0, _res.v0);
}
lean_dec_ref(v_vals_1853_);
lean_dec_ref(v_keys_1852_);
return v_res_1856_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(lean_object* v_f_1857_, lean_object* v_as_1858_, size_t v_i_1859_, size_t v_stop_1860_, lean_object* v_b_1861_){
_start:
{
lean_object* v_a_1863_; lean_object* v___y_1869_; uint8_t v___x_1871_; 
v___x_1871_ = lean_usize_dec_eq(v_i_1859_, v_stop_1860_);
if (v___x_1871_ == 0)
{
lean_object* v___x_1872_; 
v___x_1872_ = lean_array_uget_borrowed(v_as_1858_, v_i_1859_);
switch(lean_obj_tag(v___x_1872_))
{
case 0:
{
lean_object* v_key_1873_; lean_object* v_val_1874_; lean_object* v___x_1875_; 
v_key_1873_ = lean_ctor_get(v___x_1872_, 0);
v_val_1874_ = lean_ctor_get(v___x_1872_, 1);
lean_inc_ref(v_f_1857_);
lean_inc(v_val_1874_);
lean_inc(v_key_1873_);
v___x_1875_ = lean_apply_3(v_f_1857_, v_b_1861_, v_key_1873_, v_val_1874_);
v___y_1869_ = v___x_1875_;
goto v___jp_1868_;
}
case 1:
{
lean_object* v_node_1876_; lean_object* v___x_1877_; 
v_node_1876_ = lean_ctor_get(v___x_1872_, 0);
lean_inc_ref(v_f_1857_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_1857_, v_node_1876_, v_b_1861_);
v___x_1877_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1877_, 0, _res.v0);
}
v___y_1869_ = v___x_1877_;
goto v___jp_1868_;
}
case 2:
{
v_a_1863_ = v_b_1861_;
goto v___jp_1862_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_1878_; 
lean_dec_ref(v_f_1857_);
v_tag_1878_ = 1;
struct lean_results_1 _res = {v_b_1861_, v_tag_1878_};
return _res;
}
v___jp_1862_:
{
size_t v___x_1864_; size_t v___x_1865_; 
v___x_1864_ = ((size_t)1ULL);
v___x_1865_ = lean_usize_add(v_i_1859_, v___x_1864_);
v_i_1859_ = v___x_1865_;
v_b_1861_ = v_a_1863_;
goto _start;
}
v___jp_1868_:
{
if (lean_ptr_tag(v___y_1869_) == 0)
{
lean_dec_ref(v_f_1857_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1869_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1869_);
lean_dec_ref(v___y_1869_);
return _res;
}
else
{
lean_object* v_a_1870_; 
v_a_1870_ = lean_ctor_get(v___y_1869_, 0);
lean_inc(v_a_1870_);
lean_dec_ref_known(v___y_1869_, 1);
v_a_1863_ = v_a_1870_;
goto v___jp_1862_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(lean_object* v_f_1879_, lean_object* v_x_1880_, lean_object* v_x_1881_){
_start:
{
if (lean_ptr_tag(v_x_1880_) == 0)
{
lean_object* v_es_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; uint8_t v___x_1885_; 
v_es_1882_ = lean_ctor_get(v_x_1880_, 0);
v___x_1883_ = lean_unsigned_to_nat(0u);
v___x_1884_ = lean_array_get_size(v_es_1882_);
v___x_1885_ = lean_nat_dec_lt(v___x_1883_, v___x_1884_);
if (v___x_1885_ == 0)
{
uint8_t v_tag_1886_; 
lean_dec_ref(v_f_1879_);
v_tag_1886_ = 1;
struct lean_results_1 _res = {v_x_1881_, v_tag_1886_};
return _res;
}
else
{
size_t v___x_1887_; size_t v___x_1888_; 
v___x_1887_ = ((size_t)0ULL);
v___x_1888_ = lean_usize_of_nat(v___x_1884_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_1879_, v_es_1882_, v___x_1887_, v___x_1888_, v_x_1881_);
}
}
else
{
lean_object* v_ks_1891_; lean_object* v_vs_1892_; lean_object* v___x_1893_; 
v_ks_1891_ = lean_ctor_get(v_x_1880_, 0);
v_vs_1892_ = lean_ctor_get(v_x_1880_, 1);
v___x_1893_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_1879_, v_ks_1891_, v_vs_1892_, v___x_1893_, v_x_1881_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_f_1896_, lean_object* v_x_1897_, lean_object* v_x_1898_){
_start:
{
lean_object* v_res_1899_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_1896_, v_x_1897_, v_x_1898_);
v_res_1899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1899_, 0, _res.v0);
}
lean_dec_ref(v_x_1897_);
return v_res_1899_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object* v_f_1900_, lean_object* v_as_1901_, lean_object* v_i_1902_, lean_object* v_stop_1903_, lean_object* v_b_1904_){
_start:
{
size_t v_i_boxed_1905_; size_t v_stop_boxed_1906_; lean_object* v_res_1907_; 
v_i_boxed_1905_ = lean_unbox_usize(v_i_1902_);
lean_dec(v_i_1902_);
v_stop_boxed_1906_ = lean_unbox_usize(v_stop_1903_);
lean_dec(v_stop_1903_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_1900_, v_as_1901_, v_i_boxed_1905_, v_stop_boxed_1906_, v_b_1904_);
v_res_1907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1907_, 0, _res.v0);
}
lean_dec_ref(v_as_1901_);
return v_res_1907_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0(lean_object* v_f_1908_, lean_object* v_s_1909_, lean_object* v_a_1910_, lean_object* v_b_1911_){
_start:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1912_, 0, v_a_1910_);
lean_ctor_set(v___x_1912_, 1, v_b_1911_);
v___x_1913_ = lean_apply_2(v_f_1908_, v___x_1912_, v_s_1909_);
if (lean_ptr_tag(v___x_1913_) == 0)
{
lean_object* v_a_1914_; uint8_t v_tag_1915_; 
v_a_1914_ = lean_ctor_get(v___x_1913_, 0);
lean_inc(v_a_1914_);
lean_dec_ref_known(v___x_1913_, 1);
v_tag_1915_ = 0;
struct lean_results_1 _res = {v_a_1914_, v_tag_1915_};
return _res;
}
else
{
lean_object* v_a_1916_; uint8_t v_tag_1917_; 
v_a_1916_ = lean_ctor_get(v___x_1913_, 0);
lean_inc(v_a_1916_);
lean_dec_ref_known(v___x_1913_, 1);
v_tag_1917_ = 1;
struct lean_results_1 _res = {v_a_1916_, v_tag_1917_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0___boxed(lean_object* v_f_1918_, lean_object* v_s_1919_, lean_object* v_a_1920_, lean_object* v_b_1921_){
_start:
{
lean_object* v_res_1922_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0(v_f_1918_, v_s_1919_, v_a_1920_, v_b_1921_);
v_res_1922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1922_, 0, _res.v0);
}
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(lean_object* v_map_1923_, lean_object* v_init_1924_, lean_object* v_f_1925_){
_start:
{
lean_object* v___f_1926_; lean_object* v___y_1927_; uint8_t v___y_1928_; 
v___f_1926_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1926_, 0, v_f_1925_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v___f_1926_, v_map_1923_, v_init_1924_);
v___y_1927_ = _res.v0;
v___y_1928_ = _res.v1;
}
return v___y_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___boxed(lean_object* v_map_1929_, lean_object* v_init_1930_, lean_object* v_f_1931_){
_start:
{
lean_object* v_res_1932_; 
v_res_1932_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_map_1929_, v_init_1930_, v_f_1931_);
lean_dec_ref(v_map_1929_);
return v_res_1932_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0(void){
_start:
{
lean_object* v___x_1933_; 
v___x_1933_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1933_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1(void){
_start:
{
lean_object* v___x_1934_; lean_object* v_m_x27_1935_; 
v___x_1934_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0);
v_m_x27_1935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_m_x27_1935_, 0, v___x_1934_);
return v_m_x27_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits(lean_object* v_m_1936_, lean_object* v_old2new_1937_){
_start:
{
lean_object* v___f_1938_; lean_object* v_m_x27_1939_; lean_object* v___x_1940_; 
v___f_1938_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1938_, 0, v_old2new_1937_);
v_m_x27_1939_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1);
v___x_1940_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_m_1936_, v_m_x27_1939_, v___f_1938_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___boxed(lean_object* v_m_1941_, lean_object* v_old2new_1942_){
_start:
{
lean_object* v_res_1943_; 
v_res_1943_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits(v_m_1941_, v_old2new_1942_);
lean_dec_ref(v_m_1941_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0(lean_object* v_00_u03b2_1944_, lean_object* v_x_1945_, lean_object* v_x_1946_, lean_object* v_x_1947_){
_start:
{
lean_object* v___x_1948_; 
v___x_1948_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(v_x_1945_, v_x_1946_, v_x_1947_);
return v___x_1948_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1(lean_object* v_00_u03c3_1949_, lean_object* v_00_u03b2_1950_, lean_object* v_map_1951_, lean_object* v_init_1952_, lean_object* v_f_1953_){
_start:
{
lean_object* v___x_1954_; 
v___x_1954_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_map_1951_, v_init_1952_, v_f_1953_);
return v___x_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___boxed(lean_object* v_00_u03c3_1955_, lean_object* v_00_u03b2_1956_, lean_object* v_map_1957_, lean_object* v_init_1958_, lean_object* v_f_1959_){
_start:
{
lean_object* v_res_1960_; 
v_res_1960_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1(v_00_u03c3_1955_, v_00_u03b2_1956_, v_map_1957_, v_init_1958_, v_f_1959_);
lean_dec_ref(v_map_1957_);
return v_res_1960_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0(lean_object* v_00_u03b2_1961_, lean_object* v_x_1962_, size_t v_x_1963_, size_t v_x_1964_, lean_object* v_x_1965_, lean_object* v_x_1966_){
_start:
{
lean_object* v___x_1967_; 
v___x_1967_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_1962_, v_x_1963_, v_x_1964_, v_x_1965_, v_x_1966_);
return v___x_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1968_, lean_object* v_x_1969_, lean_object* v_x_1970_, lean_object* v_x_1971_, lean_object* v_x_1972_, lean_object* v_x_1973_){
_start:
{
size_t v_x_1141__boxed_1974_; size_t v_x_1142__boxed_1975_; lean_object* v_res_1976_; 
v_x_1141__boxed_1974_ = lean_unbox_usize(v_x_1970_);
lean_dec(v_x_1970_);
v_x_1142__boxed_1975_ = lean_unbox_usize(v_x_1971_);
lean_dec(v_x_1971_);
v_res_1976_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0(v_00_u03b2_1968_, v_x_1969_, v_x_1141__boxed_1974_, v_x_1142__boxed_1975_, v_x_1972_, v_x_1973_);
return v_res_1976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg(lean_object* v_map_1977_, lean_object* v_f_1978_, lean_object* v_init_1979_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_1978_, v_map_1977_, v_init_1979_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg___boxed(lean_object* v_map_1982_, lean_object* v_f_1983_, lean_object* v_init_1984_){
_start:
{
lean_object* v_res_1985_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg(v_map_1982_, v_f_1983_, v_init_1984_);
v_res_1985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1985_, 0, _res.v0);
}
lean_dec_ref(v_map_1982_);
return v_res_1985_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2(lean_object* v_00_u03c3_1986_, lean_object* v_00_u03c3_1987_, lean_object* v_00_u03b2_1988_, lean_object* v_map_1989_, lean_object* v_f_1990_, lean_object* v_init_1991_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_1990_, v_map_1989_, v_init_1991_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___boxed(lean_object* v_00_u03c3_1994_, lean_object* v_00_u03c3_1995_, lean_object* v_00_u03b2_1996_, lean_object* v_map_1997_, lean_object* v_f_1998_, lean_object* v_init_1999_){
_start:
{
lean_object* v_res_2000_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2(v_00_u03c3_1994_, v_00_u03c3_1995_, v_00_u03b2_1996_, v_map_1997_, v_f_1998_, v_init_1999_);
v_res_2000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2000_, 0, _res.v0);
}
lean_dec_ref(v_map_1997_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2001_, lean_object* v_n_2002_, lean_object* v_k_2003_, lean_object* v_v_2004_){
_start:
{
lean_object* v___x_2005_; 
v___x_2005_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(v_n_2002_, v_k_2003_, v_v_2004_);
return v___x_2005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2006_, size_t v_depth_2007_, lean_object* v_keys_2008_, lean_object* v_vals_2009_, lean_object* v_heq_2010_, lean_object* v_i_2011_, lean_object* v_entries_2012_){
_start:
{
lean_object* v___x_2013_; 
v___x_2013_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_depth_2007_, v_keys_2008_, v_vals_2009_, v_i_2011_, v_entries_2012_);
return v___x_2013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2014_, lean_object* v_depth_2015_, lean_object* v_keys_2016_, lean_object* v_vals_2017_, lean_object* v_heq_2018_, lean_object* v_i_2019_, lean_object* v_entries_2020_){
_start:
{
size_t v_depth_boxed_2021_; lean_object* v_res_2022_; 
v_depth_boxed_2021_ = lean_unbox_usize(v_depth_2015_);
lean_dec(v_depth_2015_);
v_res_2022_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(v_00_u03b2_2014_, v_depth_boxed_2021_, v_keys_2016_, v_vals_2017_, v_heq_2018_, v_i_2019_, v_entries_2020_);
lean_dec_ref(v_vals_2017_);
lean_dec_ref(v_keys_2016_);
return v_res_2022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5(lean_object* v_00_u03c3_2023_, lean_object* v_00_u03c3_2024_, lean_object* v_00_u03b1_2025_, lean_object* v_00_u03b2_2026_, lean_object* v_f_2027_, lean_object* v_x_2028_, lean_object* v_x_2029_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2027_, v_x_2028_, v_x_2029_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03c3_2032_, lean_object* v_00_u03c3_2033_, lean_object* v_00_u03b1_2034_, lean_object* v_00_u03b2_2035_, lean_object* v_f_2036_, lean_object* v_x_2037_, lean_object* v_x_2038_){
_start:
{
lean_object* v_res_2039_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5(v_00_u03c3_2032_, v_00_u03c3_2033_, v_00_u03b1_2034_, v_00_u03b2_2035_, v_f_2036_, v_x_2037_, v_x_2038_);
v_res_2039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2039_, 0, _res.v0);
}
lean_dec_ref(v_x_2037_);
return v_res_2039_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2040_, lean_object* v_x_2041_, lean_object* v_x_2042_, lean_object* v_x_2043_, lean_object* v_x_2044_){
_start:
{
lean_object* v___x_2045_; 
v___x_2045_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(v_x_2041_, v_x_2042_, v_x_2043_, v_x_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(lean_object* v_00_u03b1_2046_, lean_object* v_00_u03b2_2047_, lean_object* v_00_u03c3_2048_, lean_object* v_00_u03c3_2049_, lean_object* v_f_2050_, lean_object* v_as_2051_, size_t v_i_2052_, size_t v_stop_2053_, lean_object* v_b_2054_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_2050_, v_as_2051_, v_i_2052_, v_stop_2053_, v_b_2054_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2057_, lean_object* v_00_u03b2_2058_, lean_object* v_00_u03c3_2059_, lean_object* v_00_u03c3_2060_, lean_object* v_f_2061_, lean_object* v_as_2062_, lean_object* v_i_2063_, lean_object* v_stop_2064_, lean_object* v_b_2065_){
_start:
{
size_t v_i_boxed_2066_; size_t v_stop_boxed_2067_; lean_object* v_res_2068_; 
v_i_boxed_2066_ = lean_unbox_usize(v_i_2063_);
lean_dec(v_i_2063_);
v_stop_boxed_2067_ = lean_unbox_usize(v_stop_2064_);
lean_dec(v_stop_2064_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(v_00_u03b1_2057_, v_00_u03b2_2058_, v_00_u03c3_2059_, v_00_u03c3_2060_, v_f_2061_, v_as_2062_, v_i_boxed_2066_, v_stop_boxed_2067_, v_b_2065_);
v_res_2068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2068_, 0, _res.v0);
}
lean_dec_ref(v_as_2062_);
return v_res_2068_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(lean_object* v_00_u03c3_2069_, lean_object* v_00_u03c3_2070_, lean_object* v_00_u03b1_2071_, lean_object* v_00_u03b2_2072_, lean_object* v_f_2073_, lean_object* v_keys_2074_, lean_object* v_vals_2075_, lean_object* v_heq_2076_, lean_object* v_i_2077_, lean_object* v_acc_2078_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_2073_, v_keys_2074_, v_vals_2075_, v_i_2077_, v_acc_2078_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___boxed(lean_object* v_00_u03c3_2081_, lean_object* v_00_u03c3_2082_, lean_object* v_00_u03b1_2083_, lean_object* v_00_u03b2_2084_, lean_object* v_f_2085_, lean_object* v_keys_2086_, lean_object* v_vals_2087_, lean_object* v_heq_2088_, lean_object* v_i_2089_, lean_object* v_acc_2090_){
_start:
{
lean_object* v_res_2091_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(v_00_u03c3_2081_, v_00_u03c3_2082_, v_00_u03b1_2083_, v_00_u03b2_2084_, v_f_2085_, v_keys_2086_, v_vals_2087_, v_heq_2088_, v_i_2089_, v_acc_2090_);
v_res_2091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2091_, 0, _res.v0);
}
lean_dec_ref(v_vals_2087_);
lean_dec_ref(v_keys_2086_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0(lean_object* v___x_2092_, lean_object* v___x_2093_, lean_object* v_x_2094_){
_start:
{
lean_object* v___x_2095_; 
v___x_2095_ = lean_array_get_borrowed(v___x_2092_, v___x_2093_, v_x_2094_);
lean_inc(v___x_2095_);
return v___x_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0___boxed(lean_object* v___x_2096_, lean_object* v___x_2097_, lean_object* v_x_2098_){
_start:
{
lean_object* v_res_2099_; 
v_res_2099_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0(v___x_2096_, v___x_2097_, v_x_2098_);
lean_dec(v_x_2098_);
lean_dec_ref(v___x_2097_);
lean_dec(v___x_2096_);
return v_res_2099_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0(void){
_start:
{
lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v___x_2100_ = lean_unsigned_to_nat(32u);
v___x_2101_ = lean_mk_empty_array_with_capacity(v___x_2100_);
v___x_2102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
return v___x_2102_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1(void){
_start:
{
size_t v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2103_ = ((size_t)5ULL);
v___x_2104_ = lean_unsigned_to_nat(0u);
v___x_2105_ = lean_unsigned_to_nat(32u);
v___x_2106_ = lean_mk_empty_array_with_capacity(v___x_2105_);
v___x_2107_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0);
v___x_2108_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2108_, 0, v___x_2107_);
lean_ctor_set(v___x_2108_, 1, v___x_2106_);
lean_ctor_set(v___x_2108_, 2, v___x_2104_);
lean_ctor_set(v___x_2108_, 3, v___x_2104_);
lean_ctor_set_usize(v___x_2108_, 4, v___x_2103_);
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(size_t v_sz_2109_, size_t v_i_2110_, lean_object* v_bs_2111_){
_start:
{
uint8_t v___x_2112_; 
v___x_2112_ = lean_usize_dec_lt(v_i_2110_, v_sz_2109_);
if (v___x_2112_ == 0)
{
return v_bs_2111_;
}
else
{
lean_object* v___x_2113_; lean_object* v_bs_x27_2114_; lean_object* v___x_2115_; size_t v___x_2116_; size_t v___x_2117_; lean_object* v___x_2118_; 
v___x_2113_ = lean_unsigned_to_nat(0u);
v_bs_x27_2114_ = lean_array_uset(v_bs_2111_, v_i_2110_, v___x_2113_);
v___x_2115_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1);
v___x_2116_ = ((size_t)1ULL);
v___x_2117_ = lean_usize_add(v_i_2110_, v___x_2116_);
v___x_2118_ = lean_array_uset(v_bs_x27_2114_, v_i_2110_, v___x_2115_);
v_i_2110_ = v___x_2117_;
v_bs_2111_ = v___x_2118_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___boxed(lean_object* v_sz_2120_, lean_object* v_i_2121_, lean_object* v_bs_2122_){
_start:
{
size_t v_sz_boxed_2123_; size_t v_i_boxed_2124_; lean_object* v_res_2125_; 
v_sz_boxed_2123_ = lean_unbox_usize(v_sz_2120_);
lean_dec(v_sz_2120_);
v_i_boxed_2124_ = lean_unbox_usize(v_i_2121_);
lean_dec(v_i_2121_);
v_res_2125_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_boxed_2123_, v_i_boxed_2124_, v_bs_2122_);
return v_res_2125_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(size_t v_sz_2126_, size_t v_i_2127_, lean_object* v_bs_2128_){
_start:
{
uint8_t v___x_2129_; 
v___x_2129_ = lean_usize_dec_lt(v_i_2127_, v_sz_2126_);
if (v___x_2129_ == 0)
{
return v_bs_2128_;
}
else
{
lean_object* v_v_2130_; lean_object* v___x_2131_; lean_object* v_bs_x27_2132_; lean_object* v___x_2133_; size_t v___x_2134_; size_t v___x_2135_; lean_object* v___x_2136_; 
v_v_2130_ = lean_array_uget(v_bs_2128_, v_i_2127_);
v___x_2131_ = lean_unsigned_to_nat(0u);
v_bs_x27_2132_ = lean_array_uset(v_bs_2128_, v_i_2127_, v___x_2131_);
v___x_2133_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__37(v_v_2130_);
v___x_2134_ = ((size_t)1ULL);
v___x_2135_ = lean_usize_add(v_i_2127_, v___x_2134_);
v___x_2136_ = lean_array_uset(v_bs_x27_2132_, v_i_2127_, v___x_2133_);
v_i_2127_ = v___x_2135_;
v_bs_2128_ = v___x_2136_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__37(lean_object* v_x_2138_){
_start:
{
if (lean_ptr_tag(v_x_2138_) == 0)
{
lean_object* v_cs_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2149_; 
v_cs_2139_ = lean_ctor_get(v_x_2138_, 0);
v_isSharedCheck_2149_ = !lean_is_exclusive(v_x_2138_);
if (v_isSharedCheck_2149_ == 0)
{
v___x_2141_ = v_x_2138_;
v_isShared_2142_ = v_isSharedCheck_2149_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_cs_2139_);
lean_dec(v_x_2138_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2149_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
size_t v_sz_2143_; size_t v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2147_; 
v_sz_2143_ = lean_array_size(v_cs_2139_);
v___x_2144_ = ((size_t)0ULL);
v___x_2145_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(v_sz_2143_, v___x_2144_, v_cs_2139_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 0, v___x_2145_);
v___x_2147_ = v___x_2141_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2148_; 
v_reuseFailAlloc_2148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2148_, 0, v___x_2145_);
v___x_2147_ = v_reuseFailAlloc_2148_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
return v___x_2147_;
}
}
}
else
{
lean_object* v_vs_2150_; lean_object* v___x_2152_; uint8_t v_isShared_2153_; uint8_t v_isSharedCheck_2160_; 
v_vs_2150_ = lean_ctor_get(v_x_2138_, 0);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_x_2138_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2152_ = v_x_2138_;
v_isShared_2153_ = v_isSharedCheck_2160_;
goto v_resetjp_2151_;
}
else
{
lean_inc(v_vs_2150_);
lean_dec(v_x_2138_);
v___x_2152_ = lean_box(0);
v_isShared_2153_ = v_isSharedCheck_2160_;
goto v_resetjp_2151_;
}
v_resetjp_2151_:
{
size_t v_sz_2154_; size_t v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2158_; 
v_sz_2154_ = lean_array_size(v_vs_2150_);
v___x_2155_ = ((size_t)0ULL);
v___x_2156_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_2154_, v___x_2155_, v_vs_2150_);
if (v_isShared_2153_ == 0)
{
lean_ctor_set(v___x_2152_, 0, v___x_2156_);
v___x_2158_ = v___x_2152_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38___boxed(lean_object* v_sz_2161_, lean_object* v_i_2162_, lean_object* v_bs_2163_){
_start:
{
size_t v_sz_boxed_2164_; size_t v_i_boxed_2165_; lean_object* v_res_2166_; 
v_sz_boxed_2164_ = lean_unbox_usize(v_sz_2161_);
lean_dec(v_sz_2161_);
v_i_boxed_2165_ = lean_unbox_usize(v_i_2162_);
lean_dec(v_i_2162_);
v_res_2166_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(v_sz_boxed_2164_, v_i_boxed_2165_, v_bs_2163_);
return v_res_2166_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(lean_object* v_x_2167_){
_start:
{
if (lean_ptr_tag(v_x_2167_) == 0)
{
lean_object* v_cs_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2178_; 
v_cs_2168_ = lean_ctor_get(v_x_2167_, 0);
v_isSharedCheck_2178_ = !lean_is_exclusive(v_x_2167_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2170_ = v_x_2167_;
v_isShared_2171_ = v_isSharedCheck_2178_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_cs_2168_);
lean_dec(v_x_2167_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2178_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
size_t v_sz_2172_; size_t v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2176_; 
v_sz_2172_ = lean_array_size(v_cs_2168_);
v___x_2173_ = ((size_t)0ULL);
v___x_2174_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(v_sz_2172_, v___x_2173_, v_cs_2168_);
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 0, v___x_2174_);
v___x_2176_ = v___x_2170_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v___x_2174_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
return v___x_2176_;
}
}
}
else
{
lean_object* v_vs_2179_; lean_object* v___x_2181_; uint8_t v_isShared_2182_; uint8_t v_isSharedCheck_2189_; 
v_vs_2179_ = lean_ctor_get(v_x_2167_, 0);
v_isSharedCheck_2189_ = !lean_is_exclusive(v_x_2167_);
if (v_isSharedCheck_2189_ == 0)
{
v___x_2181_ = v_x_2167_;
v_isShared_2182_ = v_isSharedCheck_2189_;
goto v_resetjp_2180_;
}
else
{
lean_inc(v_vs_2179_);
lean_dec(v_x_2167_);
v___x_2181_ = lean_box(0);
v_isShared_2182_ = v_isSharedCheck_2189_;
goto v_resetjp_2180_;
}
v_resetjp_2180_:
{
size_t v_sz_2183_; size_t v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2187_; 
v_sz_2183_ = lean_array_size(v_vs_2179_);
v___x_2184_ = ((size_t)0ULL);
v___x_2185_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_2183_, v___x_2184_, v_vs_2179_);
if (v_isShared_2182_ == 0)
{
lean_ctor_set(v___x_2181_, 0, v___x_2185_);
v___x_2187_ = v___x_2181_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2188_; 
v_reuseFailAlloc_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2188_, 0, v___x_2185_);
v___x_2187_ = v_reuseFailAlloc_2188_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
return v___x_2187_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(lean_object* v___x_2190_, lean_object* v_a_2191_, size_t v_sz_2192_, size_t v_i_2193_, lean_object* v_bs_2194_){
_start:
{
uint8_t v___x_2195_; 
v___x_2195_ = lean_usize_dec_lt(v_i_2193_, v_sz_2192_);
if (v___x_2195_ == 0)
{
lean_dec(v_a_2191_);
return v_bs_2194_;
}
else
{
lean_object* v_v_2196_; lean_object* v___x_2197_; lean_object* v_bs_x27_2198_; lean_object* v___y_2200_; 
v_v_2196_ = lean_array_uget(v_bs_2194_, v_i_2193_);
v___x_2197_ = lean_unsigned_to_nat(0u);
v_bs_x27_2198_ = lean_array_uset(v_bs_2194_, v_i_2193_, v___x_2197_);
if (!lean_is_scalar(v_v_2196_))
{
lean_object* v_val_2205_; lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2224_; 
v_val_2205_ = lean_ctor_get(v_v_2196_, 0);
v_isSharedCheck_2224_ = !lean_is_exclusive(v_v_2196_);
if (v_isSharedCheck_2224_ == 0)
{
v___x_2207_ = v_v_2196_;
v_isShared_2208_ = v_isSharedCheck_2224_;
goto v_resetjp_2206_;
}
else
{
lean_inc(v_val_2205_);
lean_dec(v_v_2196_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2224_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2209_; lean_object* v_p_2210_; lean_object* v_h_2211_; lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2222_; 
v___x_2209_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_val_2205_, v___x_2190_);
v_p_2210_ = lean_ctor_get(v___x_2209_, 0);
v_h_2211_ = lean_ctor_get(v___x_2209_, 1);
v_isSharedCheck_2222_ = !lean_is_exclusive(v___x_2209_);
if (v_isSharedCheck_2222_ == 0)
{
lean_object* v_unused_2223_; 
v_unused_2223_ = lean_ctor_get(v___x_2209_, 2);
lean_dec(v_unused_2223_);
v___x_2213_ = v___x_2209_;
v_isShared_2214_ = v_isSharedCheck_2222_;
goto v_resetjp_2212_;
}
else
{
lean_inc(v_h_2211_);
lean_inc(v_p_2210_);
lean_dec(v___x_2209_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2222_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
lean_object* v___x_2216_; 
lean_inc(v_a_2191_);
if (v_isShared_2208_ == 0)
{
lean_ctor_set(v___x_2207_, 0, v_a_2191_);
v___x_2216_ = v___x_2207_;
goto v_reusejp_2215_;
}
else
{
lean_object* v_reuseFailAlloc_2221_; 
v_reuseFailAlloc_2221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2221_, 0, v_a_2191_);
v___x_2216_ = v_reuseFailAlloc_2221_;
goto v_reusejp_2215_;
}
v_reusejp_2215_:
{
lean_object* v___x_2218_; 
if (v_isShared_2214_ == 0)
{
lean_ctor_set(v___x_2213_, 2, v___x_2216_);
v___x_2218_ = v___x_2213_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v_p_2210_);
lean_ctor_set(v_reuseFailAlloc_2220_, 1, v_h_2211_);
lean_ctor_set(v_reuseFailAlloc_2220_, 2, v___x_2216_);
v___x_2218_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
v___y_2200_ = v___x_2219_;
goto v___jp_2199_;
}
}
}
}
}
else
{
v___y_2200_ = v_v_2196_;
goto v___jp_2199_;
}
v___jp_2199_:
{
size_t v___x_2201_; size_t v___x_2202_; lean_object* v___x_2203_; 
v___x_2201_ = ((size_t)1ULL);
v___x_2202_ = lean_usize_add(v_i_2193_, v___x_2201_);
v___x_2203_ = lean_array_uset(v_bs_x27_2198_, v_i_2193_, v___y_2200_);
v_i_2193_ = v___x_2202_;
v_bs_2194_ = v___x_2203_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23___boxed(lean_object* v___x_2225_, lean_object* v_a_2226_, lean_object* v_sz_2227_, lean_object* v_i_2228_, lean_object* v_bs_2229_){
_start:
{
size_t v_sz_boxed_2230_; size_t v_i_boxed_2231_; lean_object* v_res_2232_; 
v_sz_boxed_2230_ = lean_unbox_usize(v_sz_2227_);
lean_dec(v_sz_2227_);
v_i_boxed_2231_ = lean_unbox_usize(v_i_2228_);
lean_dec(v_i_2228_);
v_res_2232_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2225_, v_a_2226_, v_sz_boxed_2230_, v_i_boxed_2231_, v_bs_2229_);
lean_dec_ref(v___x_2225_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(lean_object* v___x_2233_, lean_object* v_a_2234_, size_t v_sz_2235_, size_t v_i_2236_, lean_object* v_bs_2237_){
_start:
{
uint8_t v___x_2238_; 
v___x_2238_ = lean_usize_dec_lt(v_i_2236_, v_sz_2235_);
if (v___x_2238_ == 0)
{
lean_dec(v_a_2234_);
return v_bs_2237_;
}
else
{
lean_object* v_v_2239_; lean_object* v___x_2240_; lean_object* v_bs_x27_2241_; lean_object* v___y_2243_; 
v_v_2239_ = lean_array_uget(v_bs_2237_, v_i_2236_);
v___x_2240_ = lean_unsigned_to_nat(0u);
v_bs_x27_2241_ = lean_array_uset(v_bs_2237_, v_i_2236_, v___x_2240_);
if (!lean_is_scalar(v_v_2239_))
{
lean_object* v_val_2248_; lean_object* v___x_2250_; uint8_t v_isShared_2251_; uint8_t v_isSharedCheck_2267_; 
v_val_2248_ = lean_ctor_get(v_v_2239_, 0);
v_isSharedCheck_2267_ = !lean_is_exclusive(v_v_2239_);
if (v_isSharedCheck_2267_ == 0)
{
v___x_2250_ = v_v_2239_;
v_isShared_2251_ = v_isSharedCheck_2267_;
goto v_resetjp_2249_;
}
else
{
lean_inc(v_val_2248_);
lean_dec(v_v_2239_);
v___x_2250_ = lean_box(0);
v_isShared_2251_ = v_isSharedCheck_2267_;
goto v_resetjp_2249_;
}
v_resetjp_2249_:
{
lean_object* v___x_2252_; lean_object* v_p_2253_; lean_object* v_h_2254_; lean_object* v___x_2256_; uint8_t v_isShared_2257_; uint8_t v_isSharedCheck_2265_; 
v___x_2252_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_val_2248_, v___x_2233_);
v_p_2253_ = lean_ctor_get(v___x_2252_, 0);
v_h_2254_ = lean_ctor_get(v___x_2252_, 1);
v_isSharedCheck_2265_ = !lean_is_exclusive(v___x_2252_);
if (v_isSharedCheck_2265_ == 0)
{
lean_object* v_unused_2266_; 
v_unused_2266_ = lean_ctor_get(v___x_2252_, 2);
lean_dec(v_unused_2266_);
v___x_2256_ = v___x_2252_;
v_isShared_2257_ = v_isSharedCheck_2265_;
goto v_resetjp_2255_;
}
else
{
lean_inc(v_h_2254_);
lean_inc(v_p_2253_);
lean_dec(v___x_2252_);
v___x_2256_ = lean_box(0);
v_isShared_2257_ = v_isSharedCheck_2265_;
goto v_resetjp_2255_;
}
v_resetjp_2255_:
{
lean_object* v___x_2259_; 
lean_inc(v_a_2234_);
if (v_isShared_2251_ == 0)
{
lean_ctor_set(v___x_2250_, 0, v_a_2234_);
v___x_2259_ = v___x_2250_;
goto v_reusejp_2258_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v_a_2234_);
v___x_2259_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2258_;
}
v_reusejp_2258_:
{
lean_object* v___x_2261_; 
if (v_isShared_2257_ == 0)
{
lean_ctor_set(v___x_2256_, 2, v___x_2259_);
v___x_2261_ = v___x_2256_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v_p_2253_);
lean_ctor_set(v_reuseFailAlloc_2263_, 1, v_h_2254_);
lean_ctor_set(v_reuseFailAlloc_2263_, 2, v___x_2259_);
v___x_2261_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___x_2262_; 
v___x_2262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2262_, 0, v___x_2261_);
v___y_2243_ = v___x_2262_;
goto v___jp_2242_;
}
}
}
}
}
else
{
v___y_2243_ = v_v_2239_;
goto v___jp_2242_;
}
v___jp_2242_:
{
size_t v___x_2244_; size_t v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; 
v___x_2244_ = ((size_t)1ULL);
v___x_2245_ = lean_usize_add(v_i_2236_, v___x_2244_);
v___x_2246_ = lean_array_uset(v_bs_x27_2241_, v_i_2236_, v___y_2243_);
v___x_2247_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2233_, v_a_2234_, v_sz_2235_, v___x_2245_, v___x_2246_);
return v___x_2247_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11___boxed(lean_object* v___x_2268_, lean_object* v_a_2269_, lean_object* v_sz_2270_, lean_object* v_i_2271_, lean_object* v_bs_2272_){
_start:
{
size_t v_sz_boxed_2273_; size_t v_i_boxed_2274_; lean_object* v_res_2275_; 
v_sz_boxed_2273_ = lean_unbox_usize(v_sz_2270_);
lean_dec(v_sz_2270_);
v_i_boxed_2274_ = lean_unbox_usize(v_i_2271_);
lean_dec(v_i_2271_);
v_res_2275_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(v___x_2268_, v_a_2269_, v_sz_boxed_2273_, v_i_boxed_2274_, v_bs_2272_);
lean_dec_ref(v___x_2268_);
return v_res_2275_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(size_t v_sz_2276_, size_t v_i_2277_, lean_object* v_bs_2278_){
_start:
{
uint8_t v___x_2279_; 
v___x_2279_ = lean_usize_dec_lt(v_i_2277_, v_sz_2276_);
if (v___x_2279_ == 0)
{
return v_bs_2278_;
}
else
{
lean_object* v___x_2280_; lean_object* v_bs_x27_2281_; lean_object* v___x_2282_; size_t v___x_2283_; size_t v___x_2284_; lean_object* v___x_2285_; 
v___x_2280_ = lean_unsigned_to_nat(0u);
v_bs_x27_2281_ = lean_array_uset(v_bs_2278_, v_i_2277_, v___x_2280_);
v___x_2282_ = lean_box(1);
v___x_2283_ = ((size_t)1ULL);
v___x_2284_ = lean_usize_add(v_i_2277_, v___x_2283_);
v___x_2285_ = lean_array_uset(v_bs_x27_2281_, v_i_2277_, v___x_2282_);
v_i_2277_ = v___x_2284_;
v_bs_2278_ = v___x_2285_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26___boxed(lean_object* v_sz_2287_, lean_object* v_i_2288_, lean_object* v_bs_2289_){
_start:
{
size_t v_sz_boxed_2290_; size_t v_i_boxed_2291_; lean_object* v_res_2292_; 
v_sz_boxed_2290_ = lean_unbox_usize(v_sz_2287_);
lean_dec(v_sz_2287_);
v_i_boxed_2291_ = lean_unbox_usize(v_i_2288_);
lean_dec(v_i_2288_);
v_res_2292_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_boxed_2290_, v_i_boxed_2291_, v_bs_2289_);
return v_res_2292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(size_t v_sz_2293_, size_t v_i_2294_, lean_object* v_bs_2295_){
_start:
{
uint8_t v___x_2296_; 
v___x_2296_ = lean_usize_dec_lt(v_i_2294_, v_sz_2293_);
if (v___x_2296_ == 0)
{
return v_bs_2295_;
}
else
{
lean_object* v___x_2297_; lean_object* v_bs_x27_2298_; lean_object* v___x_2299_; size_t v___x_2300_; size_t v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2297_ = lean_unsigned_to_nat(0u);
v_bs_x27_2298_ = lean_array_uset(v_bs_2295_, v_i_2294_, v___x_2297_);
v___x_2299_ = lean_box(1);
v___x_2300_ = ((size_t)1ULL);
v___x_2301_ = lean_usize_add(v_i_2294_, v___x_2300_);
v___x_2302_ = lean_array_uset(v_bs_x27_2298_, v_i_2294_, v___x_2299_);
v___x_2303_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_2293_, v___x_2301_, v___x_2302_);
return v___x_2303_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13___boxed(lean_object* v_sz_2304_, lean_object* v_i_2305_, lean_object* v_bs_2306_){
_start:
{
size_t v_sz_boxed_2307_; size_t v_i_boxed_2308_; lean_object* v_res_2309_; 
v_sz_boxed_2307_ = lean_unbox_usize(v_sz_2304_);
lean_dec(v_sz_2304_);
v_i_boxed_2308_ = lean_unbox_usize(v_i_2305_);
lean_dec(v_i_2305_);
v_res_2309_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(v_sz_boxed_2307_, v_i_boxed_2308_, v_bs_2306_);
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(size_t v_sz_2310_, size_t v_i_2311_, lean_object* v_bs_2312_){
_start:
{
uint8_t v___x_2313_; 
v___x_2313_ = lean_usize_dec_lt(v_i_2311_, v_sz_2310_);
if (v___x_2313_ == 0)
{
return v_bs_2312_;
}
else
{
lean_object* v___x_2314_; lean_object* v_bs_x27_2315_; lean_object* v___x_2316_; size_t v___x_2317_; size_t v___x_2318_; lean_object* v___x_2319_; 
v___x_2314_ = lean_unsigned_to_nat(0u);
v_bs_x27_2315_ = lean_array_uset(v_bs_2312_, v_i_2311_, v___x_2314_);
v___x_2316_ = lean_box(0);
v___x_2317_ = ((size_t)1ULL);
v___x_2318_ = lean_usize_add(v_i_2311_, v___x_2317_);
v___x_2319_ = lean_array_uset(v_bs_x27_2315_, v_i_2311_, v___x_2316_);
v_i_2311_ = v___x_2318_;
v_bs_2312_ = v___x_2319_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8___boxed(lean_object* v_sz_2321_, lean_object* v_i_2322_, lean_object* v_bs_2323_){
_start:
{
size_t v_sz_boxed_2324_; size_t v_i_boxed_2325_; lean_object* v_res_2326_; 
v_sz_boxed_2324_ = lean_unbox_usize(v_sz_2321_);
lean_dec(v_sz_2321_);
v_i_boxed_2325_ = lean_unbox_usize(v_i_2322_);
lean_dec(v_i_2322_);
v_res_2326_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(v_sz_boxed_2324_, v_i_boxed_2325_, v_bs_2323_);
return v_res_2326_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(lean_object* v___x_2327_, lean_object* v_a_2328_, size_t v_sz_2329_, size_t v_i_2330_, lean_object* v_bs_2331_){
_start:
{
uint8_t v___x_2332_; 
v___x_2332_ = lean_usize_dec_lt(v_i_2330_, v_sz_2329_);
if (v___x_2332_ == 0)
{
lean_dec(v_a_2328_);
return v_bs_2331_;
}
else
{
lean_object* v_v_2333_; lean_object* v___x_2334_; lean_object* v_bs_x27_2335_; lean_object* v___x_2336_; size_t v___x_2337_; size_t v___x_2338_; lean_object* v___x_2339_; 
v_v_2333_ = lean_array_uget(v_bs_2331_, v_i_2330_);
v___x_2334_ = lean_unsigned_to_nat(0u);
v_bs_x27_2335_ = lean_array_uset(v_bs_2331_, v_i_2330_, v___x_2334_);
lean_inc(v_a_2328_);
v___x_2336_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31(v___x_2327_, v_a_2328_, v_v_2333_);
v___x_2337_ = ((size_t)1ULL);
v___x_2338_ = lean_usize_add(v_i_2330_, v___x_2337_);
v___x_2339_ = lean_array_uset(v_bs_x27_2335_, v_i_2330_, v___x_2336_);
v_i_2330_ = v___x_2338_;
v_bs_2331_ = v___x_2339_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31(lean_object* v___x_2341_, lean_object* v_a_2342_, lean_object* v_x_2343_){
_start:
{
if (lean_ptr_tag(v_x_2343_) == 0)
{
lean_object* v_cs_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2354_; 
v_cs_2344_ = lean_ctor_get(v_x_2343_, 0);
v_isSharedCheck_2354_ = !lean_is_exclusive(v_x_2343_);
if (v_isSharedCheck_2354_ == 0)
{
v___x_2346_ = v_x_2343_;
v_isShared_2347_ = v_isSharedCheck_2354_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_cs_2344_);
lean_dec(v_x_2343_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2354_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
size_t v_sz_2348_; size_t v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2352_; 
v_sz_2348_ = lean_array_size(v_cs_2344_);
v___x_2349_ = ((size_t)0ULL);
v___x_2350_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(v___x_2341_, v_a_2342_, v_sz_2348_, v___x_2349_, v_cs_2344_);
if (v_isShared_2347_ == 0)
{
lean_ctor_set(v___x_2346_, 0, v___x_2350_);
v___x_2352_ = v___x_2346_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v___x_2350_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
else
{
lean_object* v_vs_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2365_; 
v_vs_2355_ = lean_ctor_get(v_x_2343_, 0);
v_isSharedCheck_2365_ = !lean_is_exclusive(v_x_2343_);
if (v_isSharedCheck_2365_ == 0)
{
v___x_2357_ = v_x_2343_;
v_isShared_2358_ = v_isSharedCheck_2365_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_vs_2355_);
lean_dec(v_x_2343_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2365_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
size_t v_sz_2359_; size_t v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2363_; 
v_sz_2359_ = lean_array_size(v_vs_2355_);
v___x_2360_ = ((size_t)0ULL);
v___x_2361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2341_, v_a_2342_, v_sz_2359_, v___x_2360_, v_vs_2355_);
if (v_isShared_2358_ == 0)
{
lean_ctor_set(v___x_2357_, 0, v___x_2361_);
v___x_2363_ = v___x_2357_;
goto v_reusejp_2362_;
}
else
{
lean_object* v_reuseFailAlloc_2364_; 
v_reuseFailAlloc_2364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2364_, 0, v___x_2361_);
v___x_2363_ = v_reuseFailAlloc_2364_;
goto v_reusejp_2362_;
}
v_reusejp_2362_:
{
return v___x_2363_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31___boxed(lean_object* v___x_2366_, lean_object* v_a_2367_, lean_object* v_x_2368_){
_start:
{
lean_object* v_res_2369_; 
v_res_2369_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31(v___x_2366_, v_a_2367_, v_x_2368_);
lean_dec_ref(v___x_2366_);
return v_res_2369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32___boxed(lean_object* v___x_2370_, lean_object* v_a_2371_, lean_object* v_sz_2372_, lean_object* v_i_2373_, lean_object* v_bs_2374_){
_start:
{
size_t v_sz_boxed_2375_; size_t v_i_boxed_2376_; lean_object* v_res_2377_; 
v_sz_boxed_2375_ = lean_unbox_usize(v_sz_2372_);
lean_dec(v_sz_2372_);
v_i_boxed_2376_ = lean_unbox_usize(v_i_2373_);
lean_dec(v_i_2373_);
v_res_2377_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(v___x_2370_, v_a_2371_, v_sz_boxed_2375_, v_i_boxed_2376_, v_bs_2374_);
lean_dec_ref(v___x_2370_);
return v_res_2377_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(lean_object* v___x_2378_, lean_object* v_a_2379_, lean_object* v_x_2380_){
_start:
{
if (lean_ptr_tag(v_x_2380_) == 0)
{
lean_object* v_cs_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2391_; 
v_cs_2381_ = lean_ctor_get(v_x_2380_, 0);
v_isSharedCheck_2391_ = !lean_is_exclusive(v_x_2380_);
if (v_isSharedCheck_2391_ == 0)
{
v___x_2383_ = v_x_2380_;
v_isShared_2384_ = v_isSharedCheck_2391_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_cs_2381_);
lean_dec(v_x_2380_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2391_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
size_t v_sz_2385_; size_t v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2389_; 
v_sz_2385_ = lean_array_size(v_cs_2381_);
v___x_2386_ = ((size_t)0ULL);
v___x_2387_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(v___x_2378_, v_a_2379_, v_sz_2385_, v___x_2386_, v_cs_2381_);
if (v_isShared_2384_ == 0)
{
lean_ctor_set(v___x_2383_, 0, v___x_2387_);
v___x_2389_ = v___x_2383_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2390_; 
v_reuseFailAlloc_2390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2390_, 0, v___x_2387_);
v___x_2389_ = v_reuseFailAlloc_2390_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
return v___x_2389_;
}
}
}
else
{
lean_object* v_vs_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2402_; 
v_vs_2392_ = lean_ctor_get(v_x_2380_, 0);
v_isSharedCheck_2402_ = !lean_is_exclusive(v_x_2380_);
if (v_isSharedCheck_2402_ == 0)
{
v___x_2394_ = v_x_2380_;
v_isShared_2395_ = v_isSharedCheck_2402_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_vs_2392_);
lean_dec(v_x_2380_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2402_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
size_t v_sz_2396_; size_t v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2400_; 
v_sz_2396_ = lean_array_size(v_vs_2392_);
v___x_2397_ = ((size_t)0ULL);
v___x_2398_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2378_, v_a_2379_, v_sz_2396_, v___x_2397_, v_vs_2392_);
if (v_isShared_2395_ == 0)
{
lean_ctor_set(v___x_2394_, 0, v___x_2398_);
v___x_2400_ = v___x_2394_;
goto v_reusejp_2399_;
}
else
{
lean_object* v_reuseFailAlloc_2401_; 
v_reuseFailAlloc_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2401_, 0, v___x_2398_);
v___x_2400_ = v_reuseFailAlloc_2401_;
goto v_reusejp_2399_;
}
v_reusejp_2399_:
{
return v___x_2400_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15___boxed(lean_object* v___x_2403_, lean_object* v_a_2404_, lean_object* v_x_2405_){
_start:
{
lean_object* v_res_2406_; 
v_res_2406_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(v___x_2403_, v_a_2404_, v_x_2405_);
lean_dec_ref(v___x_2403_);
return v_res_2406_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0(void){
_start:
{
lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___x_2407_ = lean_unsigned_to_nat(32u);
v___x_2408_ = lean_mk_empty_array_with_capacity(v___x_2407_);
v___x_2409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2409_, 0, v___x_2408_);
return v___x_2409_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1(void){
_start:
{
size_t v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; 
v___x_2410_ = ((size_t)5ULL);
v___x_2411_ = lean_unsigned_to_nat(0u);
v___x_2412_ = lean_unsigned_to_nat(32u);
v___x_2413_ = lean_mk_empty_array_with_capacity(v___x_2412_);
v___x_2414_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0);
v___x_2415_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2415_, 0, v___x_2414_);
lean_ctor_set(v___x_2415_, 1, v___x_2413_);
lean_ctor_set(v___x_2415_, 2, v___x_2411_);
lean_ctor_set(v___x_2415_, 3, v___x_2411_);
lean_ctor_set_usize(v___x_2415_, 4, v___x_2410_);
return v___x_2415_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(size_t v_sz_2416_, size_t v_i_2417_, lean_object* v_bs_2418_){
_start:
{
uint8_t v___x_2419_; 
v___x_2419_ = lean_usize_dec_lt(v_i_2417_, v_sz_2416_);
if (v___x_2419_ == 0)
{
return v_bs_2418_;
}
else
{
lean_object* v___x_2420_; lean_object* v_bs_x27_2421_; lean_object* v___x_2422_; size_t v___x_2423_; size_t v___x_2424_; lean_object* v___x_2425_; 
v___x_2420_ = lean_unsigned_to_nat(0u);
v_bs_x27_2421_ = lean_array_uset(v_bs_2418_, v_i_2417_, v___x_2420_);
v___x_2422_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1);
v___x_2423_ = ((size_t)1ULL);
v___x_2424_ = lean_usize_add(v_i_2417_, v___x_2423_);
v___x_2425_ = lean_array_uset(v_bs_x27_2421_, v_i_2417_, v___x_2422_);
v_i_2417_ = v___x_2424_;
v_bs_2418_ = v___x_2425_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___boxed(lean_object* v_sz_2427_, lean_object* v_i_2428_, lean_object* v_bs_2429_){
_start:
{
size_t v_sz_boxed_2430_; size_t v_i_boxed_2431_; lean_object* v_res_2432_; 
v_sz_boxed_2430_ = lean_unbox_usize(v_sz_2427_);
lean_dec(v_sz_2427_);
v_i_boxed_2431_ = lean_unbox_usize(v_i_2428_);
lean_dec(v_i_2428_);
v_res_2432_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_boxed_2430_, v_i_boxed_2431_, v_bs_2429_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(size_t v_sz_2433_, size_t v_i_2434_, lean_object* v_bs_2435_){
_start:
{
uint8_t v___x_2436_; 
v___x_2436_ = lean_usize_dec_lt(v_i_2434_, v_sz_2433_);
if (v___x_2436_ == 0)
{
return v_bs_2435_;
}
else
{
lean_object* v___x_2437_; lean_object* v_bs_x27_2438_; lean_object* v___x_2439_; lean_object* v___x_2440_; lean_object* v___x_2441_; size_t v___x_2442_; size_t v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; 
v___x_2437_ = lean_unsigned_to_nat(0u);
v_bs_x27_2438_ = lean_array_uset(v_bs_2435_, v_i_2434_, v___x_2437_);
v___x_2439_ = lean_unsigned_to_nat(32u);
v___x_2440_ = lean_mk_empty_array_with_capacity(v___x_2439_);
lean_dec_ref(v___x_2440_);
v___x_2441_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1);
v___x_2442_ = ((size_t)1ULL);
v___x_2443_ = lean_usize_add(v_i_2434_, v___x_2442_);
v___x_2444_ = lean_array_uset(v_bs_x27_2438_, v_i_2434_, v___x_2441_);
v___x_2445_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_2433_, v___x_2443_, v___x_2444_);
return v___x_2445_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10___boxed(lean_object* v_sz_2446_, lean_object* v_i_2447_, lean_object* v_bs_2448_){
_start:
{
size_t v_sz_boxed_2449_; size_t v_i_boxed_2450_; lean_object* v_res_2451_; 
v_sz_boxed_2449_ = lean_unbox_usize(v_sz_2446_);
lean_dec(v_sz_2446_);
v_i_boxed_2450_ = lean_unbox_usize(v_i_2447_);
lean_dec(v_i_2447_);
v_res_2451_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(v_sz_boxed_2449_, v_i_boxed_2450_, v_bs_2448_);
return v_res_2451_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(size_t v_sz_2452_, size_t v_i_2453_, lean_object* v_bs_2454_){
_start:
{
uint8_t v___x_2455_; 
v___x_2455_ = lean_usize_dec_lt(v_i_2453_, v_sz_2452_);
if (v___x_2455_ == 0)
{
return v_bs_2454_;
}
else
{
lean_object* v_v_2456_; lean_object* v___x_2457_; lean_object* v_bs_x27_2458_; lean_object* v___x_2459_; size_t v___x_2460_; size_t v___x_2461_; lean_object* v___x_2462_; 
v_v_2456_ = lean_array_uget(v_bs_2454_, v_i_2453_);
v___x_2457_ = lean_unsigned_to_nat(0u);
v_bs_x27_2458_ = lean_array_uset(v_bs_2454_, v_i_2453_, v___x_2457_);
v___x_2459_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__28(v_v_2456_);
v___x_2460_ = ((size_t)1ULL);
v___x_2461_ = lean_usize_add(v_i_2453_, v___x_2460_);
v___x_2462_ = lean_array_uset(v_bs_x27_2458_, v_i_2453_, v___x_2459_);
v_i_2453_ = v___x_2461_;
v_bs_2454_ = v___x_2462_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__28(lean_object* v_x_2464_){
_start:
{
if (lean_ptr_tag(v_x_2464_) == 0)
{
lean_object* v_cs_2465_; lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2475_; 
v_cs_2465_ = lean_ctor_get(v_x_2464_, 0);
v_isSharedCheck_2475_ = !lean_is_exclusive(v_x_2464_);
if (v_isSharedCheck_2475_ == 0)
{
v___x_2467_ = v_x_2464_;
v_isShared_2468_ = v_isSharedCheck_2475_;
goto v_resetjp_2466_;
}
else
{
lean_inc(v_cs_2465_);
lean_dec(v_x_2464_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2475_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
size_t v_sz_2469_; size_t v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2473_; 
v_sz_2469_ = lean_array_size(v_cs_2465_);
v___x_2470_ = ((size_t)0ULL);
v___x_2471_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(v_sz_2469_, v___x_2470_, v_cs_2465_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 0, v___x_2471_);
v___x_2473_ = v___x_2467_;
goto v_reusejp_2472_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___x_2471_);
v___x_2473_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2472_;
}
v_reusejp_2472_:
{
return v___x_2473_;
}
}
}
else
{
lean_object* v_vs_2476_; lean_object* v___x_2478_; uint8_t v_isShared_2479_; uint8_t v_isSharedCheck_2486_; 
v_vs_2476_ = lean_ctor_get(v_x_2464_, 0);
v_isSharedCheck_2486_ = !lean_is_exclusive(v_x_2464_);
if (v_isSharedCheck_2486_ == 0)
{
v___x_2478_ = v_x_2464_;
v_isShared_2479_ = v_isSharedCheck_2486_;
goto v_resetjp_2477_;
}
else
{
lean_inc(v_vs_2476_);
lean_dec(v_x_2464_);
v___x_2478_ = lean_box(0);
v_isShared_2479_ = v_isSharedCheck_2486_;
goto v_resetjp_2477_;
}
v_resetjp_2477_:
{
size_t v_sz_2480_; size_t v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2484_; 
v_sz_2480_ = lean_array_size(v_vs_2476_);
v___x_2481_ = ((size_t)0ULL);
v___x_2482_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_2480_, v___x_2481_, v_vs_2476_);
if (v_isShared_2479_ == 0)
{
lean_ctor_set(v___x_2478_, 0, v___x_2482_);
v___x_2484_ = v___x_2478_;
goto v_reusejp_2483_;
}
else
{
lean_object* v_reuseFailAlloc_2485_; 
v_reuseFailAlloc_2485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2485_, 0, v___x_2482_);
v___x_2484_ = v_reuseFailAlloc_2485_;
goto v_reusejp_2483_;
}
v_reusejp_2483_:
{
return v___x_2484_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29___boxed(lean_object* v_sz_2487_, lean_object* v_i_2488_, lean_object* v_bs_2489_){
_start:
{
size_t v_sz_boxed_2490_; size_t v_i_boxed_2491_; lean_object* v_res_2492_; 
v_sz_boxed_2490_ = lean_unbox_usize(v_sz_2487_);
lean_dec(v_sz_2487_);
v_i_boxed_2491_ = lean_unbox_usize(v_i_2488_);
lean_dec(v_i_2488_);
v_res_2492_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(v_sz_boxed_2490_, v_i_boxed_2491_, v_bs_2489_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(lean_object* v_x_2493_){
_start:
{
if (lean_ptr_tag(v_x_2493_) == 0)
{
lean_object* v_cs_2494_; lean_object* v___x_2496_; uint8_t v_isShared_2497_; uint8_t v_isSharedCheck_2504_; 
v_cs_2494_ = lean_ctor_get(v_x_2493_, 0);
v_isSharedCheck_2504_ = !lean_is_exclusive(v_x_2493_);
if (v_isSharedCheck_2504_ == 0)
{
v___x_2496_ = v_x_2493_;
v_isShared_2497_ = v_isSharedCheck_2504_;
goto v_resetjp_2495_;
}
else
{
lean_inc(v_cs_2494_);
lean_dec(v_x_2493_);
v___x_2496_ = lean_box(0);
v_isShared_2497_ = v_isSharedCheck_2504_;
goto v_resetjp_2495_;
}
v_resetjp_2495_:
{
size_t v_sz_2498_; size_t v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2502_; 
v_sz_2498_ = lean_array_size(v_cs_2494_);
v___x_2499_ = ((size_t)0ULL);
v___x_2500_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(v_sz_2498_, v___x_2499_, v_cs_2494_);
if (v_isShared_2497_ == 0)
{
lean_ctor_set(v___x_2496_, 0, v___x_2500_);
v___x_2502_ = v___x_2496_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v___x_2500_);
v___x_2502_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
return v___x_2502_;
}
}
}
else
{
lean_object* v_vs_2505_; lean_object* v___x_2507_; uint8_t v_isShared_2508_; uint8_t v_isSharedCheck_2515_; 
v_vs_2505_ = lean_ctor_get(v_x_2493_, 0);
v_isSharedCheck_2515_ = !lean_is_exclusive(v_x_2493_);
if (v_isSharedCheck_2515_ == 0)
{
v___x_2507_ = v_x_2493_;
v_isShared_2508_ = v_isSharedCheck_2515_;
goto v_resetjp_2506_;
}
else
{
lean_inc(v_vs_2505_);
lean_dec(v_x_2493_);
v___x_2507_ = lean_box(0);
v_isShared_2508_ = v_isSharedCheck_2515_;
goto v_resetjp_2506_;
}
v_resetjp_2506_:
{
size_t v_sz_2509_; size_t v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2513_; 
v_sz_2509_ = lean_array_size(v_vs_2505_);
v___x_2510_ = ((size_t)0ULL);
v___x_2511_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_2509_, v___x_2510_, v_vs_2505_);
if (v_isShared_2508_ == 0)
{
lean_ctor_set(v___x_2507_, 0, v___x_2511_);
v___x_2513_ = v___x_2507_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v___x_2511_);
v___x_2513_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
return v___x_2513_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(lean_object* v___x_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_){
_start:
{
if (!lean_is_scalar(v_a_2517_))
{
lean_object* v_head_2520_; lean_object* v_tail_2521_; lean_object* v___x_2523_; uint8_t v_isShared_2524_; uint8_t v_isSharedCheck_2531_; 
v_head_2520_ = lean_ctor_get(v_a_2517_, 0);
v_tail_2521_ = lean_ctor_get(v_a_2517_, 1);
v_isSharedCheck_2531_ = !lean_is_exclusive(v_a_2517_);
if (v_isSharedCheck_2531_ == 0)
{
v___x_2523_ = v_a_2517_;
v_isShared_2524_ = v_isSharedCheck_2531_;
goto v_resetjp_2522_;
}
else
{
lean_inc(v_tail_2521_);
lean_inc(v_head_2520_);
lean_dec(v_a_2517_);
v___x_2523_ = lean_box(0);
v_isShared_2524_ = v_isSharedCheck_2531_;
goto v_resetjp_2522_;
}
v_resetjp_2522_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2528_; 
v___x_2525_ = lean_unsigned_to_nat(0u);
v___x_2526_ = lean_array_get_borrowed(v___x_2525_, v___x_2516_, v_head_2520_);
lean_dec(v_head_2520_);
lean_inc(v___x_2526_);
if (v_isShared_2524_ == 0)
{
lean_ctor_set(v___x_2523_, 1, v_a_2518_);
lean_ctor_set(v___x_2523_, 0, v___x_2526_);
v___x_2528_ = v___x_2523_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v___x_2526_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v_a_2518_);
v___x_2528_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
v_a_2517_ = v_tail_2521_;
v_a_2518_ = v___x_2528_;
goto _start;
}
}
}
else
{
lean_object* v___x_2519_; 
v___x_2519_ = l_List_reverse___redArg(v_a_2518_);
return v___x_2519_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12___boxed(lean_object* v___x_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_){
_start:
{
lean_object* v_res_2535_; 
v_res_2535_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(v___x_2532_, v_a_2533_, v_a_2534_);
lean_dec_ref(v___x_2532_);
return v_res_2535_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40(size_t v_sz_2536_, size_t v_i_2537_, lean_object* v_bs_2538_){
_start:
{
uint8_t v___x_2539_; 
v___x_2539_ = lean_usize_dec_lt(v_i_2537_, v_sz_2536_);
if (v___x_2539_ == 0)
{
return v_bs_2538_;
}
else
{
lean_object* v_v_2540_; lean_object* v___x_2541_; lean_object* v_bs_x27_2542_; lean_object* v___x_2543_; size_t v___x_2544_; size_t v___x_2545_; lean_object* v___x_2546_; 
v_v_2540_ = lean_array_uget(v_bs_2538_, v_i_2537_);
v___x_2541_ = lean_unsigned_to_nat(0u);
v_bs_x27_2542_ = lean_array_uset(v_bs_2538_, v_i_2537_, v___x_2541_);
v___x_2543_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(v_v_2540_);
v___x_2544_ = ((size_t)1ULL);
v___x_2545_ = lean_usize_add(v_i_2537_, v___x_2544_);
v___x_2546_ = lean_array_uset(v_bs_x27_2542_, v_i_2537_, v___x_2543_);
v_i_2537_ = v___x_2545_;
v_bs_2538_ = v___x_2546_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(lean_object* v_x_2548_){
_start:
{
if (lean_ptr_tag(v_x_2548_) == 0)
{
lean_object* v_cs_2549_; lean_object* v___x_2551_; uint8_t v_isShared_2552_; uint8_t v_isSharedCheck_2559_; 
v_cs_2549_ = lean_ctor_get(v_x_2548_, 0);
v_isSharedCheck_2559_ = !lean_is_exclusive(v_x_2548_);
if (v_isSharedCheck_2559_ == 0)
{
v___x_2551_ = v_x_2548_;
v_isShared_2552_ = v_isSharedCheck_2559_;
goto v_resetjp_2550_;
}
else
{
lean_inc(v_cs_2549_);
lean_dec(v_x_2548_);
v___x_2551_ = lean_box(0);
v_isShared_2552_ = v_isSharedCheck_2559_;
goto v_resetjp_2550_;
}
v_resetjp_2550_:
{
size_t v_sz_2553_; size_t v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2557_; 
v_sz_2553_ = lean_array_size(v_cs_2549_);
v___x_2554_ = ((size_t)0ULL);
v___x_2555_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40(v_sz_2553_, v___x_2554_, v_cs_2549_);
if (v_isShared_2552_ == 0)
{
lean_ctor_set(v___x_2551_, 0, v___x_2555_);
v___x_2557_ = v___x_2551_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2558_; 
v_reuseFailAlloc_2558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2558_, 0, v___x_2555_);
v___x_2557_ = v_reuseFailAlloc_2558_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
return v___x_2557_;
}
}
}
else
{
lean_object* v_vs_2560_; lean_object* v___x_2562_; uint8_t v_isShared_2563_; uint8_t v_isSharedCheck_2570_; 
v_vs_2560_ = lean_ctor_get(v_x_2548_, 0);
v_isSharedCheck_2570_ = !lean_is_exclusive(v_x_2548_);
if (v_isSharedCheck_2570_ == 0)
{
v___x_2562_ = v_x_2548_;
v_isShared_2563_ = v_isSharedCheck_2570_;
goto v_resetjp_2561_;
}
else
{
lean_inc(v_vs_2560_);
lean_dec(v_x_2548_);
v___x_2562_ = lean_box(0);
v_isShared_2563_ = v_isSharedCheck_2570_;
goto v_resetjp_2561_;
}
v_resetjp_2561_:
{
size_t v_sz_2564_; size_t v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2568_; 
v_sz_2564_ = lean_array_size(v_vs_2560_);
v___x_2565_ = ((size_t)0ULL);
v___x_2566_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(v_sz_2564_, v___x_2565_, v_vs_2560_);
if (v_isShared_2563_ == 0)
{
lean_ctor_set(v___x_2562_, 0, v___x_2566_);
v___x_2568_ = v___x_2562_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v___x_2566_);
v___x_2568_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
return v___x_2568_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40___boxed(lean_object* v_sz_2571_, lean_object* v_i_2572_, lean_object* v_bs_2573_){
_start:
{
size_t v_sz_boxed_2574_; size_t v_i_boxed_2575_; lean_object* v_res_2576_; 
v_sz_boxed_2574_ = lean_unbox_usize(v_sz_2571_);
lean_dec(v_sz_2571_);
v_i_boxed_2575_ = lean_unbox_usize(v_i_2572_);
lean_dec(v_i_2572_);
v_res_2576_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40(v_sz_boxed_2574_, v_i_boxed_2575_, v_bs_2573_);
return v_res_2576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(size_t v_sz_2577_, size_t v_i_2578_, lean_object* v_bs_2579_){
_start:
{
uint8_t v___x_2580_; 
v___x_2580_ = lean_usize_dec_lt(v_i_2578_, v_sz_2577_);
if (v___x_2580_ == 0)
{
return v_bs_2579_;
}
else
{
lean_object* v___x_2581_; lean_object* v_bs_x27_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; size_t v___x_2586_; size_t v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; 
v___x_2581_ = lean_unsigned_to_nat(0u);
v_bs_x27_2582_ = lean_array_uset(v_bs_2579_, v_i_2578_, v___x_2581_);
v___x_2583_ = lean_unsigned_to_nat(32u);
v___x_2584_ = lean_mk_empty_array_with_capacity(v___x_2583_);
lean_dec_ref(v___x_2584_);
v___x_2585_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1);
v___x_2586_ = ((size_t)1ULL);
v___x_2587_ = lean_usize_add(v_i_2578_, v___x_2586_);
v___x_2588_ = lean_array_uset(v_bs_x27_2582_, v_i_2578_, v___x_2585_);
v___x_2589_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_2577_, v___x_2587_, v___x_2588_);
return v___x_2589_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9___boxed(lean_object* v_sz_2590_, lean_object* v_i_2591_, lean_object* v_bs_2592_){
_start:
{
size_t v_sz_boxed_2593_; size_t v_i_boxed_2594_; lean_object* v_res_2595_; 
v_sz_boxed_2593_ = lean_unbox_usize(v_sz_2590_);
lean_dec(v_sz_2590_);
v_i_boxed_2594_ = lean_unbox_usize(v_i_2591_);
lean_dec(v_i_2591_);
v_res_2595_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_sz_boxed_2593_, v_i_boxed_2594_, v_bs_2592_);
return v_res_2595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(size_t v_sz_2596_, size_t v_i_2597_, lean_object* v_bs_2598_){
_start:
{
uint8_t v___x_2599_; 
v___x_2599_ = lean_usize_dec_lt(v_i_2597_, v_sz_2596_);
if (v___x_2599_ == 0)
{
return v_bs_2598_;
}
else
{
lean_object* v_v_2600_; lean_object* v___x_2601_; lean_object* v_bs_x27_2602_; lean_object* v___x_2603_; size_t v___x_2604_; size_t v___x_2605_; lean_object* v___x_2606_; 
v_v_2600_ = lean_array_uget(v_bs_2598_, v_i_2597_);
v___x_2601_ = lean_unsigned_to_nat(0u);
v_bs_x27_2602_ = lean_array_uset(v_bs_2598_, v_i_2597_, v___x_2601_);
v___x_2603_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__34(v_v_2600_);
v___x_2604_ = ((size_t)1ULL);
v___x_2605_ = lean_usize_add(v_i_2597_, v___x_2604_);
v___x_2606_ = lean_array_uset(v_bs_x27_2602_, v_i_2597_, v___x_2603_);
v_i_2597_ = v___x_2605_;
v_bs_2598_ = v___x_2606_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__34(lean_object* v_x_2608_){
_start:
{
if (lean_ptr_tag(v_x_2608_) == 0)
{
lean_object* v_cs_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2619_; 
v_cs_2609_ = lean_ctor_get(v_x_2608_, 0);
v_isSharedCheck_2619_ = !lean_is_exclusive(v_x_2608_);
if (v_isSharedCheck_2619_ == 0)
{
v___x_2611_ = v_x_2608_;
v_isShared_2612_ = v_isSharedCheck_2619_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_cs_2609_);
lean_dec(v_x_2608_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2619_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
size_t v_sz_2613_; size_t v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2617_; 
v_sz_2613_ = lean_array_size(v_cs_2609_);
v___x_2614_ = ((size_t)0ULL);
v___x_2615_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(v_sz_2613_, v___x_2614_, v_cs_2609_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 0, v___x_2615_);
v___x_2617_ = v___x_2611_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v___x_2615_);
v___x_2617_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
return v___x_2617_;
}
}
}
else
{
lean_object* v_vs_2620_; lean_object* v___x_2622_; uint8_t v_isShared_2623_; uint8_t v_isSharedCheck_2630_; 
v_vs_2620_ = lean_ctor_get(v_x_2608_, 0);
v_isSharedCheck_2630_ = !lean_is_exclusive(v_x_2608_);
if (v_isSharedCheck_2630_ == 0)
{
v___x_2622_ = v_x_2608_;
v_isShared_2623_ = v_isSharedCheck_2630_;
goto v_resetjp_2621_;
}
else
{
lean_inc(v_vs_2620_);
lean_dec(v_x_2608_);
v___x_2622_ = lean_box(0);
v_isShared_2623_ = v_isSharedCheck_2630_;
goto v_resetjp_2621_;
}
v_resetjp_2621_:
{
size_t v_sz_2624_; size_t v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2628_; 
v_sz_2624_ = lean_array_size(v_vs_2620_);
v___x_2625_ = ((size_t)0ULL);
v___x_2626_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_2624_, v___x_2625_, v_vs_2620_);
if (v_isShared_2623_ == 0)
{
lean_ctor_set(v___x_2622_, 0, v___x_2626_);
v___x_2628_ = v___x_2622_;
goto v_reusejp_2627_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v___x_2626_);
v___x_2628_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2627_;
}
v_reusejp_2627_:
{
return v___x_2628_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35___boxed(lean_object* v_sz_2631_, lean_object* v_i_2632_, lean_object* v_bs_2633_){
_start:
{
size_t v_sz_boxed_2634_; size_t v_i_boxed_2635_; lean_object* v_res_2636_; 
v_sz_boxed_2634_ = lean_unbox_usize(v_sz_2631_);
lean_dec(v_sz_2631_);
v_i_boxed_2635_ = lean_unbox_usize(v_i_2632_);
lean_dec(v_i_2632_);
v_res_2636_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(v_sz_boxed_2634_, v_i_boxed_2635_, v_bs_2633_);
return v_res_2636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(lean_object* v_x_2637_){
_start:
{
if (lean_ptr_tag(v_x_2637_) == 0)
{
lean_object* v_cs_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2648_; 
v_cs_2638_ = lean_ctor_get(v_x_2637_, 0);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_x_2637_);
if (v_isSharedCheck_2648_ == 0)
{
v___x_2640_ = v_x_2637_;
v_isShared_2641_ = v_isSharedCheck_2648_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_cs_2638_);
lean_dec(v_x_2637_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2648_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
size_t v_sz_2642_; size_t v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2646_; 
v_sz_2642_ = lean_array_size(v_cs_2638_);
v___x_2643_ = ((size_t)0ULL);
v___x_2644_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(v_sz_2642_, v___x_2643_, v_cs_2638_);
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 0, v___x_2644_);
v___x_2646_ = v___x_2640_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2644_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
}
else
{
lean_object* v_vs_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2659_; 
v_vs_2649_ = lean_ctor_get(v_x_2637_, 0);
v_isSharedCheck_2659_ = !lean_is_exclusive(v_x_2637_);
if (v_isSharedCheck_2659_ == 0)
{
v___x_2651_ = v_x_2637_;
v_isShared_2652_ = v_isSharedCheck_2659_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_vs_2649_);
lean_dec(v_x_2637_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2659_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
size_t v_sz_2653_; size_t v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2657_; 
v_sz_2653_ = lean_array_size(v_vs_2649_);
v___x_2654_ = ((size_t)0ULL);
v___x_2655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_2653_, v___x_2654_, v_vs_2649_);
if (v_isShared_2652_ == 0)
{
lean_ctor_set(v___x_2651_, 0, v___x_2655_);
v___x_2657_ = v___x_2651_;
goto v_reusejp_2656_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v___x_2655_);
v___x_2657_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2656_;
}
v_reusejp_2656_:
{
return v___x_2657_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(lean_object* v_f_2660_, lean_object* v_as_2661_, lean_object* v_i_2662_, lean_object* v_acc_2663_){
_start:
{
lean_object* v___x_2664_; uint8_t v___x_2665_; 
v___x_2664_ = lean_array_get_size(v_as_2661_);
v___x_2665_ = lean_nat_dec_eq(v_i_2662_, v___x_2664_);
if (v___x_2665_ == 0)
{
lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___x_2669_; lean_object* v___x_2670_; 
v___x_2666_ = lean_array_fget_borrowed(v_as_2661_, v_i_2662_);
lean_inc(v_f_2660_);
lean_inc(v___x_2666_);
v___x_2667_ = lean_apply_1(v_f_2660_, v___x_2666_);
v___x_2668_ = lean_unsigned_to_nat(1u);
v___x_2669_ = lean_nat_add(v_i_2662_, v___x_2668_);
lean_dec(v_i_2662_);
v___x_2670_ = lean_array_push(v_acc_2663_, v___x_2667_);
v_i_2662_ = v___x_2669_;
v_acc_2663_ = v___x_2670_;
goto _start;
}
else
{
lean_dec(v_i_2662_);
lean_dec(v_f_2660_);
return v_acc_2663_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg___boxed(lean_object* v_f_2672_, lean_object* v_as_2673_, lean_object* v_i_2674_, lean_object* v_acc_2675_){
_start:
{
lean_object* v_res_2676_; 
v_res_2676_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(v_f_2672_, v_as_2673_, v_i_2674_, v_acc_2675_);
lean_dec_ref(v_as_2673_);
return v_res_2676_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(lean_object* v_f_2677_, lean_object* v_as_2678_){
_start:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; 
v___x_2679_ = lean_unsigned_to_nat(0u);
v___x_2680_ = lean_array_get_size(v_as_2678_);
v___x_2681_ = lean_mk_empty_array_with_capacity(v___x_2680_);
v___x_2682_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(v_f_2677_, v_as_2678_, v___x_2679_, v___x_2681_);
return v___x_2682_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg___boxed(lean_object* v_f_2683_, lean_object* v_as_2684_){
_start:
{
lean_object* v_res_2685_; 
v_res_2685_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(v_f_2683_, v_as_2684_);
lean_dec_ref(v_as_2684_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(lean_object* v_f_2686_, size_t v_sz_2687_, size_t v_i_2688_, lean_object* v_bs_2689_){
_start:
{
uint8_t v___x_2690_; 
v___x_2690_ = lean_usize_dec_lt(v_i_2688_, v_sz_2687_);
if (v___x_2690_ == 0)
{
lean_dec(v_f_2686_);
return v_bs_2689_;
}
else
{
lean_object* v_v_2691_; lean_object* v___x_2692_; lean_object* v_bs_x27_2693_; lean_object* v___y_2695_; 
v_v_2691_ = lean_array_uget(v_bs_2689_, v_i_2688_);
v___x_2692_ = lean_unsigned_to_nat(0u);
v_bs_x27_2693_ = lean_array_uset(v_bs_2689_, v_i_2688_, v___x_2692_);
switch(lean_obj_tag(v_v_2691_))
{
case 0:
{
lean_object* v_key_2700_; lean_object* v_val_2701_; lean_object* v___x_2703_; uint8_t v_isShared_2704_; uint8_t v_isSharedCheck_2709_; 
v_key_2700_ = lean_ctor_get(v_v_2691_, 0);
v_val_2701_ = lean_ctor_get(v_v_2691_, 1);
v_isSharedCheck_2709_ = !lean_is_exclusive(v_v_2691_);
if (v_isSharedCheck_2709_ == 0)
{
v___x_2703_ = v_v_2691_;
v_isShared_2704_ = v_isSharedCheck_2709_;
goto v_resetjp_2702_;
}
else
{
lean_inc(v_val_2701_);
lean_inc(v_key_2700_);
lean_dec(v_v_2691_);
v___x_2703_ = lean_box(0);
v_isShared_2704_ = v_isSharedCheck_2709_;
goto v_resetjp_2702_;
}
v_resetjp_2702_:
{
lean_object* v___x_2705_; lean_object* v___x_2707_; 
lean_inc(v_f_2686_);
v___x_2705_ = lean_apply_1(v_f_2686_, v_val_2701_);
if (v_isShared_2704_ == 0)
{
lean_ctor_set(v___x_2703_, 1, v___x_2705_);
v___x_2707_ = v___x_2703_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v_key_2700_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v___x_2705_);
v___x_2707_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
v___y_2695_ = v___x_2707_;
goto v___jp_2694_;
}
}
}
case 1:
{
lean_object* v_node_2710_; lean_object* v___x_2712_; uint8_t v_isShared_2713_; uint8_t v_isSharedCheck_2718_; 
v_node_2710_ = lean_ctor_get(v_v_2691_, 0);
v_isSharedCheck_2718_ = !lean_is_exclusive(v_v_2691_);
if (v_isSharedCheck_2718_ == 0)
{
v___x_2712_ = v_v_2691_;
v_isShared_2713_ = v_isSharedCheck_2718_;
goto v_resetjp_2711_;
}
else
{
lean_inc(v_node_2710_);
lean_dec(v_v_2691_);
v___x_2712_ = lean_box(0);
v_isShared_2713_ = v_isSharedCheck_2718_;
goto v_resetjp_2711_;
}
v_resetjp_2711_:
{
lean_object* v___x_2714_; lean_object* v___x_2716_; 
lean_inc(v_f_2686_);
v___x_2714_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_2686_, v_node_2710_);
if (v_isShared_2713_ == 0)
{
lean_ctor_set(v___x_2712_, 0, v___x_2714_);
v___x_2716_ = v___x_2712_;
goto v_reusejp_2715_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v___x_2714_);
v___x_2716_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2715_;
}
v_reusejp_2715_:
{
v___y_2695_ = v___x_2716_;
goto v___jp_2694_;
}
}
}
case 2:
{
lean_object* v___x_2719_; 
v___x_2719_ = lean_box(2);
v___y_2695_ = v___x_2719_;
goto v___jp_2694_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2694_:
{
size_t v___x_2696_; size_t v___x_2697_; lean_object* v___x_2698_; 
v___x_2696_ = ((size_t)1ULL);
v___x_2697_ = lean_usize_add(v_i_2688_, v___x_2696_);
v___x_2698_ = lean_array_uset(v_bs_x27_2693_, v_i_2688_, v___y_2695_);
v_i_2688_ = v___x_2697_;
v_bs_2689_ = v___x_2698_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(lean_object* v_f_2720_, lean_object* v_n_2721_){
_start:
{
if (lean_ptr_tag(v_n_2721_) == 0)
{
lean_object* v_es_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2732_; 
v_es_2722_ = lean_ctor_get(v_n_2721_, 0);
v_isSharedCheck_2732_ = !lean_is_exclusive(v_n_2721_);
if (v_isSharedCheck_2732_ == 0)
{
v___x_2724_ = v_n_2721_;
v_isShared_2725_ = v_isSharedCheck_2732_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_es_2722_);
lean_dec(v_n_2721_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2732_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
size_t v_sz_2726_; size_t v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2730_; 
v_sz_2726_ = lean_array_size(v_es_2722_);
v___x_2727_ = ((size_t)0ULL);
v___x_2728_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(v_f_2720_, v_sz_2726_, v___x_2727_, v_es_2722_);
if (v_isShared_2725_ == 0)
{
lean_ctor_set(v___x_2724_, 0, v___x_2728_);
v___x_2730_ = v___x_2724_;
goto v_reusejp_2729_;
}
else
{
lean_object* v_reuseFailAlloc_2731_; 
v_reuseFailAlloc_2731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2731_, 0, v___x_2728_);
v___x_2730_ = v_reuseFailAlloc_2731_;
goto v_reusejp_2729_;
}
v_reusejp_2729_:
{
return v___x_2730_;
}
}
}
else
{
lean_object* v_ks_2733_; lean_object* v_vs_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2742_; 
v_ks_2733_ = lean_ctor_get(v_n_2721_, 0);
v_vs_2734_ = lean_ctor_get(v_n_2721_, 1);
v_isSharedCheck_2742_ = !lean_is_exclusive(v_n_2721_);
if (v_isSharedCheck_2742_ == 0)
{
v___x_2736_ = v_n_2721_;
v_isShared_2737_ = v_isSharedCheck_2742_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_vs_2734_);
lean_inc(v_ks_2733_);
lean_dec(v_n_2721_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2742_;
goto v_resetjp_2735_;
}
v_resetjp_2735_:
{
lean_object* v_val_2738_; lean_object* v___x_2740_; 
v_val_2738_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(v_f_2720_, v_vs_2734_);
lean_dec_ref(v_vs_2734_);
if (v_isShared_2737_ == 0)
{
lean_ctor_set(v___x_2736_, 1, v_val_2738_);
v___x_2740_ = v___x_2736_;
goto v_reusejp_2739_;
}
else
{
lean_object* v_reuseFailAlloc_2741_; 
v_reuseFailAlloc_2741_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2741_, 0, v_ks_2733_);
lean_ctor_set(v_reuseFailAlloc_2741_, 1, v_val_2738_);
v___x_2740_ = v_reuseFailAlloc_2741_;
goto v_reusejp_2739_;
}
v_reusejp_2739_:
{
return v___x_2740_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg___boxed(lean_object* v_f_2743_, lean_object* v_sz_2744_, lean_object* v_i_2745_, lean_object* v_bs_2746_){
_start:
{
size_t v_sz_boxed_2747_; size_t v_i_boxed_2748_; lean_object* v_res_2749_; 
v_sz_boxed_2747_ = lean_unbox_usize(v_sz_2744_);
lean_dec(v_sz_2744_);
v_i_boxed_2748_ = lean_unbox_usize(v_i_2745_);
lean_dec(v_i_2745_);
v_res_2749_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(v_f_2743_, v_sz_boxed_2747_, v_i_boxed_2748_, v_bs_2746_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0(lean_object* v_f_2750_, lean_object* v_x_2751_){
_start:
{
lean_object* v___x_2752_; 
v___x_2752_ = lean_apply_1(v_f_2750_, v_x_2751_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(lean_object* v_pm_2753_, lean_object* v_f_2754_){
_start:
{
lean_object* v___f_2755_; lean_object* v___x_2756_; 
v___f_2755_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2755_, 0, v_f_2754_);
v___x_2756_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v___f_2755_, v_pm_2753_);
return v___x_2756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(lean_object* v___x_2757_, lean_object* v_a_2758_, lean_object* v___f_2759_, size_t v___x_2760_, lean_object* v___x_2761_, lean_object* v_a_2762_, uint8_t v___x_2763_, lean_object* v___x_2764_, lean_object* v___x_2765_, lean_object* v_s_2766_){
_start:
{
lean_object* v_vars_2767_; lean_object* v_varMap_2768_; lean_object* v_varsHistory_2769_; lean_object* v_natToIntMap_2770_; lean_object* v_natDef_2771_; lean_object* v_dvds_2772_; lean_object* v_lowers_2773_; lean_object* v_uppers_2774_; lean_object* v_diseqs_2775_; lean_object* v_elimEqs_2776_; lean_object* v_active_2777_; lean_object* v_elimStack_2778_; lean_object* v_occurs_2779_; lean_object* v_assignment_2780_; lean_object* v_nextCnstrId_2781_; uint8_t v_caseSplits_2782_; lean_object* v_steps_2783_; lean_object* v_penalties_2784_; lean_object* v_numReorderRequests_2785_; lean_object* v_conflict_x3f_2786_; lean_object* v_divMod_2787_; uint8_t v_usedCommRing_2788_; lean_object* v_nonlinearOccs_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2951_; 
v_vars_2767_ = lean_ctor_get(v_s_2766_, 0);
v_varMap_2768_ = lean_ctor_get(v_s_2766_, 1);
v_varsHistory_2769_ = lean_ctor_get(v_s_2766_, 2);
v_natToIntMap_2770_ = lean_ctor_get(v_s_2766_, 3);
v_natDef_2771_ = lean_ctor_get(v_s_2766_, 4);
v_dvds_2772_ = lean_ctor_get(v_s_2766_, 5);
v_lowers_2773_ = lean_ctor_get(v_s_2766_, 6);
v_uppers_2774_ = lean_ctor_get(v_s_2766_, 7);
v_diseqs_2775_ = lean_ctor_get(v_s_2766_, 8);
v_elimEqs_2776_ = lean_ctor_get(v_s_2766_, 9);
v_active_2777_ = lean_ctor_get(v_s_2766_, 10);
v_elimStack_2778_ = lean_ctor_get(v_s_2766_, 11);
v_occurs_2779_ = lean_ctor_get(v_s_2766_, 12);
v_assignment_2780_ = lean_ctor_get(v_s_2766_, 13);
v_nextCnstrId_2781_ = lean_ctor_get(v_s_2766_, 14);
v_caseSplits_2782_ = lean_ctor_get_uint8(v_s_2766_, sizeof(void*)*22);
v_steps_2783_ = lean_ctor_get(v_s_2766_, 15);
v_penalties_2784_ = lean_ctor_get(v_s_2766_, 16);
v_numReorderRequests_2785_ = lean_ctor_get(v_s_2766_, 17);
v_conflict_x3f_2786_ = lean_ctor_get(v_s_2766_, 18);
v_divMod_2787_ = lean_ctor_get(v_s_2766_, 20);
v_usedCommRing_2788_ = lean_ctor_get_uint8(v_s_2766_, sizeof(void*)*22 + 1);
v_nonlinearOccs_2789_ = lean_ctor_get(v_s_2766_, 21);
v_isSharedCheck_2951_ = !lean_is_exclusive(v_s_2766_);
if (v_isSharedCheck_2951_ == 0)
{
lean_object* v_unused_2952_; 
v_unused_2952_ = lean_ctor_get(v_s_2766_, 19);
lean_dec(v_unused_2952_);
v___x_2791_ = v_s_2766_;
v_isShared_2792_ = v_isSharedCheck_2951_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_nonlinearOccs_2789_);
lean_inc(v_divMod_2787_);
lean_inc(v_conflict_x3f_2786_);
lean_inc(v_numReorderRequests_2785_);
lean_inc(v_penalties_2784_);
lean_inc(v_steps_2783_);
lean_inc(v_nextCnstrId_2781_);
lean_inc(v_assignment_2780_);
lean_inc(v_occurs_2779_);
lean_inc(v_elimStack_2778_);
lean_inc(v_active_2777_);
lean_inc(v_elimEqs_2776_);
lean_inc(v_diseqs_2775_);
lean_inc(v_uppers_2774_);
lean_inc(v_lowers_2773_);
lean_inc(v_dvds_2772_);
lean_inc(v_natDef_2771_);
lean_inc(v_natToIntMap_2770_);
lean_inc(v_varsHistory_2769_);
lean_inc(v_varMap_2768_);
lean_inc(v_vars_2767_);
lean_dec(v_s_2766_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2951_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___y_2799_; lean_object* v___y_2800_; lean_object* v___y_2801_; lean_object* v___y_2802_; lean_object* v___y_2803_; lean_object* v___y_2804_; lean_object* v___y_2805_; lean_object* v___y_2806_; lean_object* v___y_2826_; lean_object* v___y_2827_; lean_object* v___y_2828_; lean_object* v_tail_2829_; lean_object* v_size_2830_; size_t v_shift_2831_; lean_object* v_tailOff_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2904_; lean_object* v___y_2905_; lean_object* v___y_2926_; uint8_t v___x_2946_; 
lean_inc_ref(v_a_2758_);
lean_inc_ref(v_vars_2767_);
v___x_2793_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2757_, v_vars_2767_, v_a_2758_);
lean_inc_ref(v___f_2759_);
lean_inc_ref(v_varMap_2768_);
v___x_2794_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_varMap_2768_, v___f_2759_);
v___x_2795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2795_, 0, v_vars_2767_);
lean_ctor_set(v___x_2795_, 1, v_varMap_2768_);
v___x_2796_ = l_Lean_PersistentArray_push___redArg(v_varsHistory_2769_, v___x_2795_);
v___x_2797_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_natDef_2771_, v___f_2759_);
v___x_2946_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_dvds_2772_);
if (v___x_2946_ == 0)
{
lean_object* v_root_2947_; lean_object* v___x_2948_; 
v_root_2947_ = lean_ctor_get(v_dvds_2772_, 0);
lean_inc_ref(v_root_2947_);
v___x_2948_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(v_root_2947_);
v___y_2926_ = v___x_2948_;
goto v___jp_2925_;
}
else
{
lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2949_ = lean_mk_empty_array_with_capacity(v___x_2764_);
v___x_2950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2949_);
v___y_2926_ = v___x_2950_;
goto v___jp_2925_;
}
v___jp_2798_:
{
lean_object* v_tail_2807_; lean_object* v_size_2808_; size_t v_shift_2809_; lean_object* v_tailOff_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2823_; 
v_tail_2807_ = lean_ctor_get(v_occurs_2779_, 1);
v_size_2808_ = lean_ctor_get(v_occurs_2779_, 2);
v_shift_2809_ = lean_ctor_get_usize(v_occurs_2779_, 4);
v_tailOff_2810_ = lean_ctor_get(v_occurs_2779_, 3);
v_isSharedCheck_2823_ = !lean_is_exclusive(v_occurs_2779_);
if (v_isSharedCheck_2823_ == 0)
{
lean_object* v_unused_2824_; 
v_unused_2824_ = lean_ctor_get(v_occurs_2779_, 0);
lean_dec(v_unused_2824_);
v___x_2812_ = v_occurs_2779_;
v_isShared_2813_ = v_isSharedCheck_2823_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_tailOff_2810_);
lean_inc(v_size_2808_);
lean_inc(v_tail_2807_);
lean_dec(v_occurs_2779_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2823_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
size_t v_sz_2814_; lean_object* v___x_2815_; lean_object* v___x_2817_; 
v_sz_2814_ = lean_array_size(v_tail_2807_);
v___x_2815_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(v_sz_2814_, v___x_2760_, v_tail_2807_);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 1, v___x_2815_);
lean_ctor_set(v___x_2812_, 0, v___y_2806_);
v___x_2817_ = v___x_2812_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v___y_2806_);
lean_ctor_set(v_reuseFailAlloc_2822_, 1, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2822_, 2, v_size_2808_);
lean_ctor_set(v_reuseFailAlloc_2822_, 3, v_tailOff_2810_);
lean_ctor_set_usize(v_reuseFailAlloc_2822_, 4, v_shift_2809_);
v___x_2817_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
lean_object* v___x_2818_; lean_object* v___x_2820_; 
v___x_2818_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1);
if (v_isShared_2792_ == 0)
{
lean_ctor_set(v___x_2791_, 19, v___x_2818_);
lean_ctor_set(v___x_2791_, 12, v___x_2817_);
lean_ctor_set(v___x_2791_, 11, v___y_2799_);
lean_ctor_set(v___x_2791_, 10, v___y_2802_);
lean_ctor_set(v___x_2791_, 9, v___y_2800_);
lean_ctor_set(v___x_2791_, 8, v___y_2804_);
lean_ctor_set(v___x_2791_, 7, v___y_2803_);
lean_ctor_set(v___x_2791_, 6, v___y_2801_);
lean_ctor_set(v___x_2791_, 5, v___y_2805_);
lean_ctor_set(v___x_2791_, 4, v___x_2797_);
lean_ctor_set(v___x_2791_, 2, v___x_2796_);
lean_ctor_set(v___x_2791_, 1, v___x_2794_);
lean_ctor_set(v___x_2791_, 0, v___x_2793_);
v___x_2820_ = v___x_2791_;
goto v_reusejp_2819_;
}
else
{
lean_object* v_reuseFailAlloc_2821_; 
v_reuseFailAlloc_2821_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_2821_, 0, v___x_2793_);
lean_ctor_set(v_reuseFailAlloc_2821_, 1, v___x_2794_);
lean_ctor_set(v_reuseFailAlloc_2821_, 2, v___x_2796_);
lean_ctor_set(v_reuseFailAlloc_2821_, 3, v_natToIntMap_2770_);
lean_ctor_set(v_reuseFailAlloc_2821_, 4, v___x_2797_);
lean_ctor_set(v_reuseFailAlloc_2821_, 5, v___y_2805_);
lean_ctor_set(v_reuseFailAlloc_2821_, 6, v___y_2801_);
lean_ctor_set(v_reuseFailAlloc_2821_, 7, v___y_2803_);
lean_ctor_set(v_reuseFailAlloc_2821_, 8, v___y_2804_);
lean_ctor_set(v_reuseFailAlloc_2821_, 9, v___y_2800_);
lean_ctor_set(v_reuseFailAlloc_2821_, 10, v___y_2802_);
lean_ctor_set(v_reuseFailAlloc_2821_, 11, v___y_2799_);
lean_ctor_set(v_reuseFailAlloc_2821_, 12, v___x_2817_);
lean_ctor_set(v_reuseFailAlloc_2821_, 13, v_assignment_2780_);
lean_ctor_set(v_reuseFailAlloc_2821_, 14, v_nextCnstrId_2781_);
lean_ctor_set(v_reuseFailAlloc_2821_, 15, v_steps_2783_);
lean_ctor_set(v_reuseFailAlloc_2821_, 16, v_penalties_2784_);
lean_ctor_set(v_reuseFailAlloc_2821_, 17, v_numReorderRequests_2785_);
lean_ctor_set(v_reuseFailAlloc_2821_, 18, v_conflict_x3f_2786_);
lean_ctor_set(v_reuseFailAlloc_2821_, 19, v___x_2818_);
lean_ctor_set(v_reuseFailAlloc_2821_, 20, v_divMod_2787_);
lean_ctor_set(v_reuseFailAlloc_2821_, 21, v_nonlinearOccs_2789_);
lean_ctor_set_uint8(v_reuseFailAlloc_2821_, sizeof(void*)*22, v_caseSplits_2782_);
lean_ctor_set_uint8(v_reuseFailAlloc_2821_, sizeof(void*)*22 + 1, v_usedCommRing_2788_);
v___x_2820_ = v_reuseFailAlloc_2821_;
goto v_reusejp_2819_;
}
v_reusejp_2819_:
{
return v___x_2820_;
}
}
}
}
v___jp_2825_:
{
size_t v_sz_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; uint8_t v___x_2842_; 
v_sz_2835_ = lean_array_size(v_tail_2829_);
v___x_2836_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(v___x_2761_, v_a_2762_, v_sz_2835_, v___x_2760_, v_tail_2829_);
v___x_2837_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2837_, 0, v___y_2834_);
lean_ctor_set(v___x_2837_, 1, v___x_2836_);
lean_ctor_set(v___x_2837_, 2, v_size_2830_);
lean_ctor_set(v___x_2837_, 3, v_tailOff_2832_);
lean_ctor_set_usize(v___x_2837_, 4, v_shift_2831_);
v___x_2838_ = lean_box(v___x_2763_);
v___x_2839_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2838_, v_active_2777_, v_a_2758_);
v___x_2840_ = lean_box(0);
v___x_2841_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(v___x_2761_, v_elimStack_2778_, v___x_2840_);
v___x_2842_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_occurs_2779_);
if (v___x_2842_ == 0)
{
lean_object* v_root_2843_; lean_object* v___x_2844_; 
v_root_2843_ = lean_ctor_get(v_occurs_2779_, 0);
lean_inc_ref(v_root_2843_);
v___x_2844_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(v_root_2843_);
v___y_2799_ = v___x_2841_;
v___y_2800_ = v___x_2837_;
v___y_2801_ = v___y_2826_;
v___y_2802_ = v___x_2839_;
v___y_2803_ = v___y_2827_;
v___y_2804_ = v___y_2828_;
v___y_2805_ = v___y_2833_;
v___y_2806_ = v___x_2844_;
goto v___jp_2798_;
}
else
{
lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2845_ = lean_mk_empty_array_with_capacity(v___x_2764_);
v___x_2846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2846_, 0, v___x_2845_);
v___y_2799_ = v___x_2841_;
v___y_2800_ = v___x_2837_;
v___y_2801_ = v___y_2826_;
v___y_2802_ = v___x_2839_;
v___y_2803_ = v___y_2827_;
v___y_2804_ = v___y_2828_;
v___y_2805_ = v___y_2833_;
v___y_2806_ = v___x_2846_;
goto v___jp_2798_;
}
}
v___jp_2847_:
{
lean_object* v_tail_2852_; lean_object* v_size_2853_; size_t v_shift_2854_; lean_object* v_tailOff_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2878_; 
v_tail_2852_ = lean_ctor_get(v_diseqs_2775_, 1);
v_size_2853_ = lean_ctor_get(v_diseqs_2775_, 2);
v_shift_2854_ = lean_ctor_get_usize(v_diseqs_2775_, 4);
v_tailOff_2855_ = lean_ctor_get(v_diseqs_2775_, 3);
v_isSharedCheck_2878_ = !lean_is_exclusive(v_diseqs_2775_);
if (v_isSharedCheck_2878_ == 0)
{
lean_object* v_unused_2879_; 
v_unused_2879_ = lean_ctor_get(v_diseqs_2775_, 0);
lean_dec(v_unused_2879_);
v___x_2857_ = v_diseqs_2775_;
v_isShared_2858_ = v_isSharedCheck_2878_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_tailOff_2855_);
lean_inc(v_size_2853_);
lean_inc(v_tail_2852_);
lean_dec(v_diseqs_2775_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2878_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
size_t v_sz_2859_; lean_object* v___x_2860_; lean_object* v___x_2862_; 
v_sz_2859_ = lean_array_size(v_tail_2852_);
v___x_2860_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(v_sz_2859_, v___x_2760_, v_tail_2852_);
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 1, v___x_2860_);
lean_ctor_set(v___x_2857_, 0, v___y_2851_);
v___x_2862_ = v___x_2857_;
goto v_reusejp_2861_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v___y_2851_);
lean_ctor_set(v_reuseFailAlloc_2877_, 1, v___x_2860_);
lean_ctor_set(v_reuseFailAlloc_2877_, 2, v_size_2853_);
lean_ctor_set(v_reuseFailAlloc_2877_, 3, v_tailOff_2855_);
lean_ctor_set_usize(v_reuseFailAlloc_2877_, 4, v_shift_2854_);
v___x_2862_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2861_;
}
v_reusejp_2861_:
{
lean_object* v___x_2863_; uint8_t v___x_2864_; 
lean_inc_ref(v_a_2758_);
v___x_2863_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2765_, v_elimEqs_2776_, v_a_2758_);
v___x_2864_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v___x_2863_);
if (v___x_2864_ == 0)
{
lean_object* v_root_2865_; lean_object* v_tail_2866_; lean_object* v_size_2867_; size_t v_shift_2868_; lean_object* v_tailOff_2869_; lean_object* v___x_2870_; 
v_root_2865_ = lean_ctor_get(v___x_2863_, 0);
lean_inc_ref(v_root_2865_);
v_tail_2866_ = lean_ctor_get(v___x_2863_, 1);
lean_inc_ref(v_tail_2866_);
v_size_2867_ = lean_ctor_get(v___x_2863_, 2);
lean_inc(v_size_2867_);
v_shift_2868_ = lean_ctor_get_usize(v___x_2863_, 4);
v_tailOff_2869_ = lean_ctor_get(v___x_2863_, 3);
lean_inc(v_tailOff_2869_);
lean_dec_ref(v___x_2863_);
lean_inc(v_a_2762_);
v___x_2870_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(v___x_2761_, v_a_2762_, v_root_2865_);
v___y_2826_ = v___y_2848_;
v___y_2827_ = v___y_2849_;
v___y_2828_ = v___x_2862_;
v_tail_2829_ = v_tail_2866_;
v_size_2830_ = v_size_2867_;
v_shift_2831_ = v_shift_2868_;
v_tailOff_2832_ = v_tailOff_2869_;
v___y_2833_ = v___y_2850_;
v___y_2834_ = v___x_2870_;
goto v___jp_2825_;
}
else
{
lean_object* v_tail_2871_; lean_object* v_size_2872_; size_t v_shift_2873_; lean_object* v_tailOff_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; 
v_tail_2871_ = lean_ctor_get(v___x_2863_, 1);
lean_inc_ref(v_tail_2871_);
v_size_2872_ = lean_ctor_get(v___x_2863_, 2);
lean_inc(v_size_2872_);
v_shift_2873_ = lean_ctor_get_usize(v___x_2863_, 4);
v_tailOff_2874_ = lean_ctor_get(v___x_2863_, 3);
lean_inc(v_tailOff_2874_);
lean_dec_ref(v___x_2863_);
v___x_2875_ = lean_mk_empty_array_with_capacity(v___x_2764_);
v___x_2876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2876_, 0, v___x_2875_);
v___y_2826_ = v___y_2848_;
v___y_2827_ = v___y_2849_;
v___y_2828_ = v___x_2862_;
v_tail_2829_ = v_tail_2871_;
v_size_2830_ = v_size_2872_;
v_shift_2831_ = v_shift_2873_;
v_tailOff_2832_ = v_tailOff_2874_;
v___y_2833_ = v___y_2850_;
v___y_2834_ = v___x_2876_;
goto v___jp_2825_;
}
}
}
}
v___jp_2880_:
{
lean_object* v_tail_2884_; lean_object* v_size_2885_; size_t v_shift_2886_; lean_object* v_tailOff_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2901_; 
v_tail_2884_ = lean_ctor_get(v_uppers_2774_, 1);
v_size_2885_ = lean_ctor_get(v_uppers_2774_, 2);
v_shift_2886_ = lean_ctor_get_usize(v_uppers_2774_, 4);
v_tailOff_2887_ = lean_ctor_get(v_uppers_2774_, 3);
v_isSharedCheck_2901_ = !lean_is_exclusive(v_uppers_2774_);
if (v_isSharedCheck_2901_ == 0)
{
lean_object* v_unused_2902_; 
v_unused_2902_ = lean_ctor_get(v_uppers_2774_, 0);
lean_dec(v_unused_2902_);
v___x_2889_ = v_uppers_2774_;
v_isShared_2890_ = v_isSharedCheck_2901_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_tailOff_2887_);
lean_inc(v_size_2885_);
lean_inc(v_tail_2884_);
lean_dec(v_uppers_2774_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2901_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
size_t v_sz_2891_; lean_object* v___x_2892_; lean_object* v___x_2894_; 
v_sz_2891_ = lean_array_size(v_tail_2884_);
v___x_2892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_sz_2891_, v___x_2760_, v_tail_2884_);
if (v_isShared_2890_ == 0)
{
lean_ctor_set(v___x_2889_, 1, v___x_2892_);
lean_ctor_set(v___x_2889_, 0, v___y_2883_);
v___x_2894_ = v___x_2889_;
goto v_reusejp_2893_;
}
else
{
lean_object* v_reuseFailAlloc_2900_; 
v_reuseFailAlloc_2900_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2900_, 0, v___y_2883_);
lean_ctor_set(v_reuseFailAlloc_2900_, 1, v___x_2892_);
lean_ctor_set(v_reuseFailAlloc_2900_, 2, v_size_2885_);
lean_ctor_set(v_reuseFailAlloc_2900_, 3, v_tailOff_2887_);
lean_ctor_set_usize(v_reuseFailAlloc_2900_, 4, v_shift_2886_);
v___x_2894_ = v_reuseFailAlloc_2900_;
goto v_reusejp_2893_;
}
v_reusejp_2893_:
{
uint8_t v___x_2895_; 
v___x_2895_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_diseqs_2775_);
if (v___x_2895_ == 0)
{
lean_object* v_root_2896_; lean_object* v___x_2897_; 
v_root_2896_ = lean_ctor_get(v_diseqs_2775_, 0);
lean_inc_ref(v_root_2896_);
v___x_2897_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(v_root_2896_);
v___y_2848_ = v___y_2881_;
v___y_2849_ = v___x_2894_;
v___y_2850_ = v___y_2882_;
v___y_2851_ = v___x_2897_;
goto v___jp_2847_;
}
else
{
lean_object* v___x_2898_; lean_object* v___x_2899_; 
v___x_2898_ = lean_mk_empty_array_with_capacity(v___x_2764_);
v___x_2899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2899_, 0, v___x_2898_);
v___y_2848_ = v___y_2881_;
v___y_2849_ = v___x_2894_;
v___y_2850_ = v___y_2882_;
v___y_2851_ = v___x_2899_;
goto v___jp_2847_;
}
}
}
}
v___jp_2903_:
{
lean_object* v_tail_2906_; lean_object* v_size_2907_; size_t v_shift_2908_; lean_object* v_tailOff_2909_; lean_object* v___x_2911_; uint8_t v_isShared_2912_; uint8_t v_isSharedCheck_2923_; 
v_tail_2906_ = lean_ctor_get(v_lowers_2773_, 1);
v_size_2907_ = lean_ctor_get(v_lowers_2773_, 2);
v_shift_2908_ = lean_ctor_get_usize(v_lowers_2773_, 4);
v_tailOff_2909_ = lean_ctor_get(v_lowers_2773_, 3);
v_isSharedCheck_2923_ = !lean_is_exclusive(v_lowers_2773_);
if (v_isSharedCheck_2923_ == 0)
{
lean_object* v_unused_2924_; 
v_unused_2924_ = lean_ctor_get(v_lowers_2773_, 0);
lean_dec(v_unused_2924_);
v___x_2911_ = v_lowers_2773_;
v_isShared_2912_ = v_isSharedCheck_2923_;
goto v_resetjp_2910_;
}
else
{
lean_inc(v_tailOff_2909_);
lean_inc(v_size_2907_);
lean_inc(v_tail_2906_);
lean_dec(v_lowers_2773_);
v___x_2911_ = lean_box(0);
v_isShared_2912_ = v_isSharedCheck_2923_;
goto v_resetjp_2910_;
}
v_resetjp_2910_:
{
size_t v_sz_2913_; lean_object* v___x_2914_; lean_object* v___x_2916_; 
v_sz_2913_ = lean_array_size(v_tail_2906_);
v___x_2914_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_sz_2913_, v___x_2760_, v_tail_2906_);
if (v_isShared_2912_ == 0)
{
lean_ctor_set(v___x_2911_, 1, v___x_2914_);
lean_ctor_set(v___x_2911_, 0, v___y_2905_);
v___x_2916_ = v___x_2911_;
goto v_reusejp_2915_;
}
else
{
lean_object* v_reuseFailAlloc_2922_; 
v_reuseFailAlloc_2922_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2922_, 0, v___y_2905_);
lean_ctor_set(v_reuseFailAlloc_2922_, 1, v___x_2914_);
lean_ctor_set(v_reuseFailAlloc_2922_, 2, v_size_2907_);
lean_ctor_set(v_reuseFailAlloc_2922_, 3, v_tailOff_2909_);
lean_ctor_set_usize(v_reuseFailAlloc_2922_, 4, v_shift_2908_);
v___x_2916_ = v_reuseFailAlloc_2922_;
goto v_reusejp_2915_;
}
v_reusejp_2915_:
{
uint8_t v___x_2917_; 
v___x_2917_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_uppers_2774_);
if (v___x_2917_ == 0)
{
lean_object* v_root_2918_; lean_object* v___x_2919_; 
v_root_2918_ = lean_ctor_get(v_uppers_2774_, 0);
lean_inc_ref(v_root_2918_);
v___x_2919_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(v_root_2918_);
v___y_2881_ = v___x_2916_;
v___y_2882_ = v___y_2904_;
v___y_2883_ = v___x_2919_;
goto v___jp_2880_;
}
else
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2920_ = lean_mk_empty_array_with_capacity(v___x_2764_);
v___x_2921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2921_, 0, v___x_2920_);
v___y_2881_ = v___x_2916_;
v___y_2882_ = v___y_2904_;
v___y_2883_ = v___x_2921_;
goto v___jp_2880_;
}
}
}
}
v___jp_2925_:
{
lean_object* v_tail_2927_; lean_object* v_size_2928_; size_t v_shift_2929_; lean_object* v_tailOff_2930_; lean_object* v___x_2932_; uint8_t v_isShared_2933_; uint8_t v_isSharedCheck_2944_; 
v_tail_2927_ = lean_ctor_get(v_dvds_2772_, 1);
v_size_2928_ = lean_ctor_get(v_dvds_2772_, 2);
v_shift_2929_ = lean_ctor_get_usize(v_dvds_2772_, 4);
v_tailOff_2930_ = lean_ctor_get(v_dvds_2772_, 3);
v_isSharedCheck_2944_ = !lean_is_exclusive(v_dvds_2772_);
if (v_isSharedCheck_2944_ == 0)
{
lean_object* v_unused_2945_; 
v_unused_2945_ = lean_ctor_get(v_dvds_2772_, 0);
lean_dec(v_unused_2945_);
v___x_2932_ = v_dvds_2772_;
v_isShared_2933_ = v_isSharedCheck_2944_;
goto v_resetjp_2931_;
}
else
{
lean_inc(v_tailOff_2930_);
lean_inc(v_size_2928_);
lean_inc(v_tail_2927_);
lean_dec(v_dvds_2772_);
v___x_2932_ = lean_box(0);
v_isShared_2933_ = v_isSharedCheck_2944_;
goto v_resetjp_2931_;
}
v_resetjp_2931_:
{
size_t v_sz_2934_; lean_object* v___x_2935_; lean_object* v___x_2937_; 
v_sz_2934_ = lean_array_size(v_tail_2927_);
v___x_2935_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(v_sz_2934_, v___x_2760_, v_tail_2927_);
if (v_isShared_2933_ == 0)
{
lean_ctor_set(v___x_2932_, 1, v___x_2935_);
lean_ctor_set(v___x_2932_, 0, v___y_2926_);
v___x_2937_ = v___x_2932_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2943_; 
v_reuseFailAlloc_2943_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2943_, 0, v___y_2926_);
lean_ctor_set(v_reuseFailAlloc_2943_, 1, v___x_2935_);
lean_ctor_set(v_reuseFailAlloc_2943_, 2, v_size_2928_);
lean_ctor_set(v_reuseFailAlloc_2943_, 3, v_tailOff_2930_);
lean_ctor_set_usize(v_reuseFailAlloc_2943_, 4, v_shift_2929_);
v___x_2937_ = v_reuseFailAlloc_2943_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
uint8_t v___x_2938_; 
v___x_2938_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_lowers_2773_);
if (v___x_2938_ == 0)
{
lean_object* v_root_2939_; lean_object* v___x_2940_; 
v_root_2939_ = lean_ctor_get(v_lowers_2773_, 0);
lean_inc_ref(v_root_2939_);
v___x_2940_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(v_root_2939_);
v___y_2904_ = v___x_2937_;
v___y_2905_ = v___x_2940_;
goto v___jp_2903_;
}
else
{
lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2941_ = lean_mk_empty_array_with_capacity(v___x_2764_);
v___x_2942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2941_);
v___y_2904_ = v___x_2937_;
v___y_2905_ = v___x_2942_;
goto v___jp_2903_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed(lean_object* v___x_2953_, lean_object* v_a_2954_, lean_object* v___f_2955_, lean_object* v___x_2956_, lean_object* v___x_2957_, lean_object* v_a_2958_, lean_object* v___x_2959_, lean_object* v___x_2960_, lean_object* v___x_2961_, lean_object* v_s_2962_){
_start:
{
size_t v___x_117164__boxed_2963_; uint8_t v___x_117167__boxed_2964_; lean_object* v_res_2965_; 
v___x_117164__boxed_2963_ = lean_unbox_usize(v___x_2956_);
lean_dec(v___x_2956_);
v___x_117167__boxed_2964_ = lean_unbox(v___x_2959_);
v_res_2965_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(v___x_2953_, v_a_2954_, v___f_2955_, v___x_117164__boxed_2963_, v___x_2957_, v_a_2958_, v___x_117167__boxed_2964_, v___x_2960_, v___x_2961_, v_s_2962_);
lean_dec(v___x_2960_);
lean_dec_ref(v___x_2957_);
return v_res_2965_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(lean_object* v___x_2966_, size_t v_sz_2967_, size_t v_i_2968_, lean_object* v_bs_2969_){
_start:
{
uint8_t v___x_2970_; 
v___x_2970_ = lean_usize_dec_lt(v_i_2968_, v_sz_2967_);
if (v___x_2970_ == 0)
{
return v_bs_2969_;
}
else
{
lean_object* v_v_2971_; lean_object* v___x_2972_; lean_object* v_bs_x27_2973_; lean_object* v___x_2974_; size_t v___x_2975_; size_t v___x_2976_; lean_object* v___x_2977_; 
v_v_2971_ = lean_array_uget(v_bs_2969_, v_i_2968_);
v___x_2972_ = lean_unsigned_to_nat(0u);
v_bs_x27_2973_ = lean_array_uset(v_bs_2969_, v_i_2968_, v___x_2972_);
v___x_2974_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(v_v_2971_, v___x_2966_);
v___x_2975_ = ((size_t)1ULL);
v___x_2976_ = lean_usize_add(v_i_2968_, v___x_2975_);
v___x_2977_ = lean_array_uset(v_bs_x27_2973_, v_i_2968_, v___x_2974_);
v_i_2968_ = v___x_2976_;
v_bs_2969_ = v___x_2977_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4___boxed(lean_object* v___x_2979_, lean_object* v_sz_2980_, lean_object* v_i_2981_, lean_object* v_bs_2982_){
_start:
{
size_t v_sz_boxed_2983_; size_t v_i_boxed_2984_; lean_object* v_res_2985_; 
v_sz_boxed_2983_ = lean_unbox_usize(v_sz_2980_);
lean_dec(v_sz_2980_);
v_i_boxed_2984_ = lean_unbox_usize(v_i_2981_);
lean_dec(v_i_2981_);
v_res_2985_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(v___x_2979_, v_sz_boxed_2983_, v_i_boxed_2984_, v_bs_2982_);
lean_dec_ref(v___x_2979_);
return v_res_2985_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(lean_object* v___x_2986_, size_t v_sz_2987_, size_t v_i_2988_, lean_object* v_bs_2989_){
_start:
{
uint8_t v___x_2990_; 
v___x_2990_ = lean_usize_dec_lt(v_i_2988_, v_sz_2987_);
if (v___x_2990_ == 0)
{
return v_bs_2989_;
}
else
{
lean_object* v_v_2991_; lean_object* v___x_2992_; lean_object* v_bs_x27_2993_; lean_object* v___x_2994_; size_t v___x_2995_; size_t v___x_2996_; lean_object* v___x_2997_; 
v_v_2991_ = lean_array_uget(v_bs_2989_, v_i_2988_);
v___x_2992_ = lean_unsigned_to_nat(0u);
v_bs_x27_2993_ = lean_array_uset(v_bs_2989_, v_i_2988_, v___x_2992_);
v___x_2994_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(v_v_2991_, v___x_2986_);
v___x_2995_ = ((size_t)1ULL);
v___x_2996_ = lean_usize_add(v_i_2988_, v___x_2995_);
v___x_2997_ = lean_array_uset(v_bs_x27_2993_, v_i_2988_, v___x_2994_);
v_i_2988_ = v___x_2996_;
v_bs_2989_ = v___x_2997_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2___boxed(lean_object* v___x_2999_, lean_object* v_sz_3000_, lean_object* v_i_3001_, lean_object* v_bs_3002_){
_start:
{
size_t v_sz_boxed_3003_; size_t v_i_boxed_3004_; lean_object* v_res_3005_; 
v_sz_boxed_3003_ = lean_unbox_usize(v_sz_3000_);
lean_dec(v_sz_3000_);
v_i_boxed_3004_ = lean_unbox_usize(v_i_3001_);
lean_dec(v_i_3001_);
v_res_3005_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(v___x_2999_, v_sz_boxed_3003_, v_i_boxed_3004_, v_bs_3002_);
lean_dec_ref(v___x_2999_);
return v_res_3005_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(lean_object* v_as_3006_, size_t v_sz_3007_, size_t v_i_3008_, lean_object* v_b_3009_, lean_object* v___y_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_){
_start:
{
uint8_t v___x_3021_; 
v___x_3021_ = lean_usize_dec_lt(v_i_3008_, v_sz_3007_);
if (v___x_3021_ == 0)
{
uint8_t v_tag_3022_; 
v_tag_3022_ = 0;
struct lean_results_1 _res = {v_b_3009_, v_tag_3022_};
return _res;
}
else
{
lean_object* v___x_3023_; lean_object* v_a_3024_; lean_object* v___x_3025_; 
v___x_3023_ = lean_box(0);
v_a_3024_ = lean_array_uget_borrowed(v_as_3006_, v_i_3008_);
lean_inc(v_a_3024_);
v___x_3025_ = lean_grind_cutsat_assert_le(v_a_3024_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_, v___y_3017_, v___y_3018_, v___y_3019_);
if (lean_ptr_tag(v___x_3025_) == 0)
{
size_t v___x_3026_; size_t v___x_3027_; 
lean_dec_ref_known(v___x_3025_, 1);
v___x_3026_ = ((size_t)1ULL);
v___x_3027_ = lean_usize_add(v_i_3008_, v___x_3026_);
v_i_3008_ = v___x_3027_;
v_b_3009_ = v___x_3023_;
goto _start;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3025_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3025_);
lean_dec_ref(v___x_3025_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20___boxed(lean_object* v_as_3030_, lean_object* v_sz_3031_, lean_object* v_i_3032_, lean_object* v_b_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_){
_start:
{
size_t v_sz_boxed_3045_; size_t v_i_boxed_3046_; lean_object* v_res_3047_; 
v_sz_boxed_3045_ = lean_unbox_usize(v_sz_3031_);
lean_dec(v_sz_3031_);
v_i_boxed_3046_ = lean_unbox_usize(v_i_3032_);
lean_dec(v_i_3032_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(v_as_3030_, v_sz_boxed_3045_, v_i_boxed_3046_, v_b_3033_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
v_res_3047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3047_, 0, _res.v0);
}
lean_dec(v___y_3043_);
lean_dec_ref(v___y_3042_);
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
lean_dec(v___y_3039_);
lean_dec_ref(v___y_3038_);
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
lean_dec(v___y_3035_);
lean_dec(v___y_3034_);
lean_dec_ref(v_as_3030_);
return v_res_3047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(lean_object* v___x_3048_, size_t v_sz_3049_, size_t v_i_3050_, lean_object* v_bs_3051_){
_start:
{
uint8_t v___x_3052_; 
v___x_3052_ = lean_usize_dec_lt(v_i_3050_, v_sz_3049_);
if (v___x_3052_ == 0)
{
return v_bs_3051_;
}
else
{
lean_object* v_v_3053_; lean_object* v___x_3054_; lean_object* v_bs_x27_3055_; lean_object* v___x_3056_; size_t v___x_3057_; size_t v___x_3058_; lean_object* v___x_3059_; 
v_v_3053_ = lean_array_uget(v_bs_3051_, v_i_3050_);
v___x_3054_ = lean_unsigned_to_nat(0u);
v_bs_x27_3055_ = lean_array_uset(v_bs_3051_, v_i_3050_, v___x_3054_);
v___x_3056_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(v_v_3053_, v___x_3048_);
v___x_3057_ = ((size_t)1ULL);
v___x_3058_ = lean_usize_add(v_i_3050_, v___x_3057_);
v___x_3059_ = lean_array_uset(v_bs_x27_3055_, v_i_3050_, v___x_3056_);
v_i_3050_ = v___x_3058_;
v_bs_3051_ = v___x_3059_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6___boxed(lean_object* v___x_3061_, lean_object* v_sz_3062_, lean_object* v_i_3063_, lean_object* v_bs_3064_){
_start:
{
size_t v_sz_boxed_3065_; size_t v_i_boxed_3066_; lean_object* v_res_3067_; 
v_sz_boxed_3065_ = lean_unbox_usize(v_sz_3062_);
lean_dec(v_sz_3062_);
v_i_boxed_3066_ = lean_unbox_usize(v_i_3063_);
lean_dec(v_i_3063_);
v_res_3067_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(v___x_3061_, v_sz_boxed_3065_, v_i_boxed_3066_, v_bs_3064_);
lean_dec_ref(v___x_3061_);
return v_res_3067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(lean_object* v_msgData_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_){
_start:
{
lean_object* v___x_3074_; lean_object* v_env_3075_; uint8_t v___x_3076_; lean_object* v_env_3077_; lean_object* v___x_3078_; lean_object* v_toCold_3079_; lean_object* v_mctx_3080_; lean_object* v_lctx_3081_; lean_object* v_options_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; uint8_t v_tag_3085_; 
v___x_3074_ = lean_st_ref_get(v___y_3072_);
v_env_3075_ = lean_ctor_get(v___x_3074_, 0);
lean_inc_ref(v_env_3075_);
lean_dec(v___x_3074_);
v___x_3076_ = 0;
v_env_3077_ = l_Lean_Environment_setRecordingDeps(v_env_3075_, v___x_3076_);
v___x_3078_ = lean_st_ref_get(v___y_3070_);
v_toCold_3079_ = lean_ctor_get(v___y_3071_, 0);
v_mctx_3080_ = lean_ctor_get(v___x_3078_, 0);
lean_inc_ref(v_mctx_3080_);
lean_dec(v___x_3078_);
v_lctx_3081_ = lean_ctor_get(v___y_3069_, 2);
v_options_3082_ = lean_ctor_get(v_toCold_3079_, 2);
lean_inc_ref(v_options_3082_);
lean_inc_ref(v_lctx_3081_);
v___x_3083_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3083_, 0, v_env_3077_);
lean_ctor_set(v___x_3083_, 1, v_mctx_3080_);
lean_ctor_set(v___x_3083_, 2, v_lctx_3081_);
lean_ctor_set(v___x_3083_, 3, v_options_3082_);
v___x_3084_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3084_, 0, v___x_3083_);
lean_ctor_set(v___x_3084_, 1, v_msgData_3068_);
v_tag_3085_ = 0;
struct lean_results_1 _res = {v___x_3084_, v_tag_3085_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46___boxed(lean_object* v_msgData_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_){
_start:
{
lean_object* v_res_3092_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(v_msgData_3086_, v___y_3087_, v___y_3088_, v___y_3089_, v___y_3090_);
v_res_3092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3092_, 0, _res.v0);
}
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec(v___y_3088_);
lean_dec_ref(v___y_3087_);
return v_res_3092_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(lean_object* v_cls_3096_, lean_object* v_msg_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_){
_start:
{
lean_object* v_ref_3103_; lean_object* v___y_3104_; uint8_t v___y_3105_; lean_object* v___x_3106_; lean_object* v_traceState_3107_; lean_object* v_env_3108_; lean_object* v_nextMacroScope_3109_; lean_object* v_ngen_3110_; lean_object* v_auxDeclNGen_3111_; lean_object* v_cache_3112_; lean_object* v_recordedDeps_3113_; lean_object* v_messages_3114_; lean_object* v_infoState_3115_; lean_object* v_snapshotTasks_3116_; lean_object* v___x_3118_; uint8_t v_isShared_3119_; uint8_t v_isSharedCheck_3144_; 
v_ref_3103_ = lean_ctor_get(v___y_3100_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(v_msg_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
v___y_3104_ = _res.v0;
v___y_3105_ = _res.v1;
}
v___x_3106_ = lean_st_ref_take(v___y_3101_);
v_traceState_3107_ = lean_ctor_get(v___x_3106_, 4);
v_env_3108_ = lean_ctor_get(v___x_3106_, 0);
v_nextMacroScope_3109_ = lean_ctor_get(v___x_3106_, 1);
v_ngen_3110_ = lean_ctor_get(v___x_3106_, 2);
v_auxDeclNGen_3111_ = lean_ctor_get(v___x_3106_, 3);
v_cache_3112_ = lean_ctor_get(v___x_3106_, 5);
v_recordedDeps_3113_ = lean_ctor_get(v___x_3106_, 6);
v_messages_3114_ = lean_ctor_get(v___x_3106_, 7);
v_infoState_3115_ = lean_ctor_get(v___x_3106_, 8);
v_snapshotTasks_3116_ = lean_ctor_get(v___x_3106_, 9);
v_isSharedCheck_3144_ = !lean_is_exclusive(v___x_3106_);
if (v_isSharedCheck_3144_ == 0)
{
v___x_3118_ = v___x_3106_;
v_isShared_3119_ = v_isSharedCheck_3144_;
goto v_resetjp_3117_;
}
else
{
lean_inc(v_snapshotTasks_3116_);
lean_inc(v_infoState_3115_);
lean_inc(v_messages_3114_);
lean_inc(v_recordedDeps_3113_);
lean_inc(v_cache_3112_);
lean_inc(v_traceState_3107_);
lean_inc(v_auxDeclNGen_3111_);
lean_inc(v_ngen_3110_);
lean_inc(v_nextMacroScope_3109_);
lean_inc(v_env_3108_);
lean_dec(v___x_3106_);
v___x_3118_ = lean_box(0);
v_isShared_3119_ = v_isSharedCheck_3144_;
goto v_resetjp_3117_;
}
v_resetjp_3117_:
{
uint64_t v_tid_3120_; lean_object* v_traces_3121_; lean_object* v___x_3123_; uint8_t v_isShared_3124_; uint8_t v_isSharedCheck_3143_; 
v_tid_3120_ = lean_ctor_get_uint64(v_traceState_3107_, sizeof(void*)*1);
v_traces_3121_ = lean_ctor_get(v_traceState_3107_, 0);
v_isSharedCheck_3143_ = !lean_is_exclusive(v_traceState_3107_);
if (v_isSharedCheck_3143_ == 0)
{
v___x_3123_ = v_traceState_3107_;
v_isShared_3124_ = v_isSharedCheck_3143_;
goto v_resetjp_3122_;
}
else
{
lean_inc(v_traces_3121_);
lean_dec(v_traceState_3107_);
v___x_3123_ = lean_box(0);
v_isShared_3124_ = v_isSharedCheck_3143_;
goto v_resetjp_3122_;
}
v_resetjp_3122_:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; double v___x_3127_; uint8_t v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3136_; 
v___x_3125_ = lean_box(0);
v___x_3126_ = lean_box(0);
v___x_3127_ = lean_float_of_bits(0ULL);
v___x_3128_ = 0;
v___x_3129_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0));
v___x_3130_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3130_, 0, v_cls_3096_);
lean_ctor_set(v___x_3130_, 1, v___x_3126_);
lean_ctor_set(v___x_3130_, 2, v___x_3129_);
lean_ctor_set_float(v___x_3130_, sizeof(void*)*3, v___x_3127_);
lean_ctor_set_float(v___x_3130_, sizeof(void*)*3 + 8, v___x_3127_);
lean_ctor_set_uint8(v___x_3130_, sizeof(void*)*3 + 16, v___x_3128_);
v___x_3131_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1));
v___x_3132_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3132_, 0, v___x_3130_);
lean_ctor_set(v___x_3132_, 1, v___y_3104_);
lean_ctor_set(v___x_3132_, 2, v___x_3131_);
lean_inc(v_ref_3103_);
v___x_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3133_, 0, v_ref_3103_);
lean_ctor_set(v___x_3133_, 1, v___x_3132_);
v___x_3134_ = l_Lean_PersistentArray_push___redArg(v_traces_3121_, v___x_3133_);
if (v_isShared_3124_ == 0)
{
lean_ctor_set(v___x_3123_, 0, v___x_3134_);
v___x_3136_ = v___x_3123_;
goto v_reusejp_3135_;
}
else
{
lean_object* v_reuseFailAlloc_3142_; 
v_reuseFailAlloc_3142_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3142_, 0, v___x_3134_);
lean_ctor_set_uint64(v_reuseFailAlloc_3142_, sizeof(void*)*1, v_tid_3120_);
v___x_3136_ = v_reuseFailAlloc_3142_;
goto v_reusejp_3135_;
}
v_reusejp_3135_:
{
lean_object* v___x_3138_; 
if (v_isShared_3119_ == 0)
{
lean_ctor_set(v___x_3118_, 4, v___x_3136_);
v___x_3138_ = v___x_3118_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v_env_3108_);
lean_ctor_set(v_reuseFailAlloc_3141_, 1, v_nextMacroScope_3109_);
lean_ctor_set(v_reuseFailAlloc_3141_, 2, v_ngen_3110_);
lean_ctor_set(v_reuseFailAlloc_3141_, 3, v_auxDeclNGen_3111_);
lean_ctor_set(v_reuseFailAlloc_3141_, 4, v___x_3136_);
lean_ctor_set(v_reuseFailAlloc_3141_, 5, v_cache_3112_);
lean_ctor_set(v_reuseFailAlloc_3141_, 6, v_recordedDeps_3113_);
lean_ctor_set(v_reuseFailAlloc_3141_, 7, v_messages_3114_);
lean_ctor_set(v_reuseFailAlloc_3141_, 8, v_infoState_3115_);
lean_ctor_set(v_reuseFailAlloc_3141_, 9, v_snapshotTasks_3116_);
v___x_3138_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3139_; uint8_t v_tag_3140_; 
v___x_3139_ = lean_st_ref_put(v___y_3101_, v___x_3138_);
v_tag_3140_ = 0;
struct lean_results_1 _res = {v___x_3125_, v_tag_3140_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___boxed(lean_object* v_cls_3145_, lean_object* v_msg_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_){
_start:
{
lean_object* v_res_3152_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v_cls_3145_, v_msg_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_);
v_res_3152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3152_, 0, _res.v0);
}
lean_dec(v___y_3150_);
lean_dec_ref(v___y_3149_);
lean_dec(v___y_3148_);
lean_dec_ref(v___y_3147_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(lean_object* v_as_3153_, size_t v_i_3154_, size_t v_stop_3155_, lean_object* v_b_3156_){
_start:
{
lean_object* v___y_3158_; uint8_t v___x_3162_; 
v___x_3162_ = lean_usize_dec_eq(v_i_3154_, v_stop_3155_);
if (v___x_3162_ == 0)
{
lean_object* v___x_3163_; 
v___x_3163_ = lean_array_uget_borrowed(v_as_3153_, v_i_3154_);
if (!lean_is_scalar(v___x_3163_))
{
lean_object* v_val_3164_; lean_object* v___x_3165_; 
v_val_3164_ = lean_ctor_get(v___x_3163_, 0);
lean_inc(v_val_3164_);
v___x_3165_ = lean_array_push(v_b_3156_, v_val_3164_);
v___y_3158_ = v___x_3165_;
goto v___jp_3157_;
}
else
{
v___y_3158_ = v_b_3156_;
goto v___jp_3157_;
}
}
else
{
return v_b_3156_;
}
v___jp_3157_:
{
size_t v___x_3159_; size_t v___x_3160_; 
v___x_3159_ = ((size_t)1ULL);
v___x_3160_ = lean_usize_add(v_i_3154_, v___x_3159_);
v_i_3154_ = v___x_3160_;
v_b_3156_ = v___y_3158_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2___boxed(lean_object* v_as_3166_, lean_object* v_i_3167_, lean_object* v_stop_3168_, lean_object* v_b_3169_){
_start:
{
size_t v_i_boxed_3170_; size_t v_stop_boxed_3171_; lean_object* v_res_3172_; 
v_i_boxed_3170_ = lean_unbox_usize(v_i_3167_);
lean_dec(v_i_3167_);
v_stop_boxed_3171_ = lean_unbox_usize(v_stop_3168_);
lean_dec(v_stop_3168_);
v_res_3172_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_as_3166_, v_i_boxed_3170_, v_stop_boxed_3171_, v_b_3169_);
lean_dec_ref(v_as_3166_);
return v_res_3172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(lean_object* v_x_3173_, lean_object* v_x_3174_){
_start:
{
if (lean_ptr_tag(v_x_3173_) == 0)
{
lean_object* v_cs_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; uint8_t v___x_3178_; 
v_cs_3175_ = lean_ctor_get(v_x_3173_, 0);
v___x_3176_ = lean_unsigned_to_nat(0u);
v___x_3177_ = lean_array_get_size(v_cs_3175_);
v___x_3178_ = lean_nat_dec_lt(v___x_3176_, v___x_3177_);
if (v___x_3178_ == 0)
{
return v_x_3174_;
}
else
{
size_t v___x_3179_; size_t v___x_3180_; lean_object* v___x_3181_; 
v___x_3179_ = ((size_t)0ULL);
v___x_3180_ = lean_usize_of_nat(v___x_3177_);
v___x_3181_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_cs_3175_, v___x_3179_, v___x_3180_, v_x_3174_);
return v___x_3181_;
}
}
else
{
lean_object* v_vs_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; uint8_t v___x_3185_; 
v_vs_3182_ = lean_ctor_get(v_x_3173_, 0);
v___x_3183_ = lean_unsigned_to_nat(0u);
v___x_3184_ = lean_array_get_size(v_vs_3182_);
v___x_3185_ = lean_nat_dec_lt(v___x_3183_, v___x_3184_);
if (v___x_3185_ == 0)
{
return v_x_3174_;
}
else
{
size_t v___x_3186_; size_t v___x_3187_; lean_object* v___x_3188_; 
v___x_3186_ = ((size_t)0ULL);
v___x_3187_ = lean_usize_of_nat(v___x_3184_);
v___x_3188_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_vs_3182_, v___x_3186_, v___x_3187_, v_x_3174_);
return v___x_3188_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(lean_object* v_as_3189_, size_t v_i_3190_, size_t v_stop_3191_, lean_object* v_b_3192_){
_start:
{
uint8_t v___x_3193_; 
v___x_3193_ = lean_usize_dec_eq(v_i_3190_, v_stop_3191_);
if (v___x_3193_ == 0)
{
lean_object* v___x_3194_; lean_object* v___x_3195_; size_t v___x_3196_; size_t v___x_3197_; 
v___x_3194_ = lean_array_uget_borrowed(v_as_3189_, v_i_3190_);
v___x_3195_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v___x_3194_, v_b_3192_);
v___x_3196_ = ((size_t)1ULL);
v___x_3197_ = lean_usize_add(v_i_3190_, v___x_3196_);
v_i_3190_ = v___x_3197_;
v_b_3192_ = v___x_3195_;
goto _start;
}
else
{
return v_b_3192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2___boxed(lean_object* v_as_3199_, lean_object* v_i_3200_, lean_object* v_stop_3201_, lean_object* v_b_3202_){
_start:
{
size_t v_i_boxed_3203_; size_t v_stop_boxed_3204_; lean_object* v_res_3205_; 
v_i_boxed_3203_ = lean_unbox_usize(v_i_3200_);
lean_dec(v_i_3200_);
v_stop_boxed_3204_ = lean_unbox_usize(v_stop_3201_);
lean_dec(v_stop_3201_);
v_res_3205_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_as_3199_, v_i_boxed_3203_, v_stop_boxed_3204_, v_b_3202_);
lean_dec_ref(v_as_3199_);
return v_res_3205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3___boxed(lean_object* v_x_3206_, lean_object* v_x_3207_){
_start:
{
lean_object* v_res_3208_; 
v_res_3208_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v_x_3206_, v_x_3207_);
lean_dec_ref(v_x_3206_);
return v_res_3208_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3209_; 
v___x_3209_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_3209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(lean_object* v_x_3210_, size_t v_x_3211_, size_t v_x_3212_, lean_object* v_x_3213_){
_start:
{
if (lean_ptr_tag(v_x_3210_) == 0)
{
lean_object* v_cs_3214_; lean_object* v___x_3215_; size_t v___x_3216_; lean_object* v_j_3217_; lean_object* v___x_3218_; size_t v___x_3219_; size_t v___x_3220_; size_t v___x_3221_; size_t v___x_3222_; size_t v___x_3223_; size_t v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; uint8_t v___x_3229_; 
v_cs_3214_ = lean_ctor_get(v_x_3210_, 0);
v___x_3215_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3216_ = lean_usize_shift_right(v_x_3211_, v_x_3212_);
v_j_3217_ = lean_usize_to_nat(v___x_3216_);
v___x_3218_ = lean_array_get_borrowed(v___x_3215_, v_cs_3214_, v_j_3217_);
v___x_3219_ = ((size_t)1ULL);
v___x_3220_ = lean_usize_shift_left(v___x_3219_, v_x_3212_);
v___x_3221_ = lean_usize_sub(v___x_3220_, v___x_3219_);
v___x_3222_ = lean_usize_land(v_x_3211_, v___x_3221_);
v___x_3223_ = ((size_t)5ULL);
v___x_3224_ = lean_usize_sub(v_x_3212_, v___x_3223_);
v___x_3225_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v___x_3218_, v___x_3222_, v___x_3224_, v_x_3213_);
v___x_3226_ = lean_unsigned_to_nat(1u);
v___x_3227_ = lean_nat_add(v_j_3217_, v___x_3226_);
lean_dec(v_j_3217_);
v___x_3228_ = lean_array_get_size(v_cs_3214_);
v___x_3229_ = lean_nat_dec_lt(v___x_3227_, v___x_3228_);
if (v___x_3229_ == 0)
{
lean_dec(v___x_3227_);
return v___x_3225_;
}
else
{
size_t v___x_3230_; size_t v___x_3231_; lean_object* v___x_3232_; 
v___x_3230_ = lean_usize_of_nat(v___x_3227_);
lean_dec(v___x_3227_);
v___x_3231_ = lean_usize_of_nat(v___x_3228_);
v___x_3232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_cs_3214_, v___x_3230_, v___x_3231_, v___x_3225_);
return v___x_3232_;
}
}
else
{
lean_object* v_vs_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; uint8_t v___x_3236_; 
v_vs_3233_ = lean_ctor_get(v_x_3210_, 0);
v___x_3234_ = lean_usize_to_nat(v_x_3211_);
v___x_3235_ = lean_array_get_size(v_vs_3233_);
v___x_3236_ = lean_nat_dec_lt(v___x_3234_, v___x_3235_);
if (v___x_3236_ == 0)
{
lean_dec(v___x_3234_);
return v_x_3213_;
}
else
{
size_t v___x_3237_; size_t v___x_3238_; lean_object* v___x_3239_; 
v___x_3237_ = lean_usize_of_nat(v___x_3234_);
lean_dec(v___x_3234_);
v___x_3238_ = lean_usize_of_nat(v___x_3235_);
v___x_3239_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_vs_3233_, v___x_3237_, v___x_3238_, v_x_3213_);
return v___x_3239_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___boxed(lean_object* v_x_3240_, lean_object* v_x_3241_, lean_object* v_x_3242_, lean_object* v_x_3243_){
_start:
{
size_t v_x_117712__boxed_3244_; size_t v_x_117713__boxed_3245_; lean_object* v_res_3246_; 
v_x_117712__boxed_3244_ = lean_unbox_usize(v_x_3241_);
lean_dec(v_x_3241_);
v_x_117713__boxed_3245_ = lean_unbox_usize(v_x_3242_);
lean_dec(v_x_3242_);
v_res_3246_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v_x_3240_, v_x_117712__boxed_3244_, v_x_117713__boxed_3245_, v_x_3243_);
lean_dec_ref(v_x_3240_);
return v_res_3246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(lean_object* v_t_3247_, lean_object* v_init_3248_, lean_object* v_start_3249_){
_start:
{
lean_object* v___x_3250_; uint8_t v___x_3251_; 
v___x_3250_ = lean_unsigned_to_nat(0u);
v___x_3251_ = lean_nat_dec_eq(v_start_3249_, v___x_3250_);
if (v___x_3251_ == 0)
{
lean_object* v_root_3252_; lean_object* v_tail_3253_; size_t v_shift_3254_; lean_object* v_tailOff_3255_; uint8_t v___x_3256_; 
v_root_3252_ = lean_ctor_get(v_t_3247_, 0);
v_tail_3253_ = lean_ctor_get(v_t_3247_, 1);
v_shift_3254_ = lean_ctor_get_usize(v_t_3247_, 4);
v_tailOff_3255_ = lean_ctor_get(v_t_3247_, 3);
v___x_3256_ = lean_nat_dec_le(v_tailOff_3255_, v_start_3249_);
if (v___x_3256_ == 0)
{
size_t v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; uint8_t v___x_3260_; 
v___x_3257_ = lean_usize_of_nat(v_start_3249_);
v___x_3258_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v_root_3252_, v___x_3257_, v_shift_3254_, v_init_3248_);
v___x_3259_ = lean_array_get_size(v_tail_3253_);
v___x_3260_ = lean_nat_dec_lt(v___x_3250_, v___x_3259_);
if (v___x_3260_ == 0)
{
return v___x_3258_;
}
else
{
size_t v___x_3261_; size_t v___x_3262_; lean_object* v___x_3263_; 
v___x_3261_ = ((size_t)0ULL);
v___x_3262_ = lean_usize_of_nat(v___x_3259_);
v___x_3263_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3253_, v___x_3261_, v___x_3262_, v___x_3258_);
return v___x_3263_;
}
}
else
{
lean_object* v___x_3264_; lean_object* v___x_3265_; uint8_t v___x_3266_; 
v___x_3264_ = lean_nat_sub(v_start_3249_, v_tailOff_3255_);
v___x_3265_ = lean_array_get_size(v_tail_3253_);
v___x_3266_ = lean_nat_dec_lt(v___x_3264_, v___x_3265_);
if (v___x_3266_ == 0)
{
lean_dec(v___x_3264_);
return v_init_3248_;
}
else
{
size_t v___x_3267_; size_t v___x_3268_; lean_object* v___x_3269_; 
v___x_3267_ = lean_usize_of_nat(v___x_3264_);
lean_dec(v___x_3264_);
v___x_3268_ = lean_usize_of_nat(v___x_3265_);
v___x_3269_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3253_, v___x_3267_, v___x_3268_, v_init_3248_);
return v___x_3269_;
}
}
}
else
{
lean_object* v_root_3270_; lean_object* v_tail_3271_; lean_object* v___x_3272_; lean_object* v___x_3273_; uint8_t v___x_3274_; 
v_root_3270_ = lean_ctor_get(v_t_3247_, 0);
v_tail_3271_ = lean_ctor_get(v_t_3247_, 1);
v___x_3272_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v_root_3270_, v_init_3248_);
v___x_3273_ = lean_array_get_size(v_tail_3271_);
v___x_3274_ = lean_nat_dec_lt(v___x_3250_, v___x_3273_);
if (v___x_3274_ == 0)
{
return v___x_3272_;
}
else
{
size_t v___x_3275_; size_t v___x_3276_; lean_object* v___x_3277_; 
v___x_3275_ = ((size_t)0ULL);
v___x_3276_ = lean_usize_of_nat(v___x_3273_);
v___x_3277_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3271_, v___x_3275_, v___x_3276_, v___x_3272_);
return v___x_3277_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1___boxed(lean_object* v_t_3278_, lean_object* v_init_3279_, lean_object* v_start_3280_){
_start:
{
lean_object* v_res_3281_; 
v_res_3281_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(v_t_3278_, v_init_3279_, v_start_3280_);
lean_dec(v_start_3280_);
lean_dec_ref(v_t_3278_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(lean_object* v_as_3282_, size_t v_i_3283_, size_t v_stop_3284_, lean_object* v_b_3285_){
_start:
{
uint8_t v___x_3286_; 
v___x_3286_ = lean_usize_dec_eq(v_i_3283_, v_stop_3284_);
if (v___x_3286_ == 0)
{
lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; size_t v___x_3290_; size_t v___x_3291_; 
v___x_3287_ = lean_array_uget_borrowed(v_as_3282_, v_i_3283_);
v___x_3288_ = l_Lean_PersistentArray_toArray___redArg(v___x_3287_);
v___x_3289_ = l_Array_append___redArg(v_b_3285_, v___x_3288_);
lean_dec_ref(v___x_3288_);
v___x_3290_ = ((size_t)1ULL);
v___x_3291_ = lean_usize_add(v_i_3283_, v___x_3290_);
v_i_3283_ = v___x_3291_;
v_b_3285_ = v___x_3289_;
goto _start;
}
else
{
return v_b_3285_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12___boxed(lean_object* v_as_3293_, lean_object* v_i_3294_, lean_object* v_stop_3295_, lean_object* v_b_3296_){
_start:
{
size_t v_i_boxed_3297_; size_t v_stop_boxed_3298_; lean_object* v_res_3299_; 
v_i_boxed_3297_ = lean_unbox_usize(v_i_3294_);
lean_dec(v_i_3294_);
v_stop_boxed_3298_ = lean_unbox_usize(v_stop_3295_);
lean_dec(v_stop_3295_);
v_res_3299_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_as_3293_, v_i_boxed_3297_, v_stop_boxed_3298_, v_b_3296_);
lean_dec_ref(v_as_3293_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(lean_object* v_x_3300_, lean_object* v_x_3301_){
_start:
{
if (lean_ptr_tag(v_x_3300_) == 0)
{
lean_object* v_cs_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; uint8_t v___x_3305_; 
v_cs_3302_ = lean_ctor_get(v_x_3300_, 0);
v___x_3303_ = lean_unsigned_to_nat(0u);
v___x_3304_ = lean_array_get_size(v_cs_3302_);
v___x_3305_ = lean_nat_dec_lt(v___x_3303_, v___x_3304_);
if (v___x_3305_ == 0)
{
return v_x_3301_;
}
else
{
size_t v___x_3306_; size_t v___x_3307_; lean_object* v___x_3308_; 
v___x_3306_ = ((size_t)0ULL);
v___x_3307_ = lean_usize_of_nat(v___x_3304_);
v___x_3308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_cs_3302_, v___x_3306_, v___x_3307_, v_x_3301_);
return v___x_3308_;
}
}
else
{
lean_object* v_vs_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; uint8_t v___x_3312_; 
v_vs_3309_ = lean_ctor_get(v_x_3300_, 0);
v___x_3310_ = lean_unsigned_to_nat(0u);
v___x_3311_ = lean_array_get_size(v_vs_3309_);
v___x_3312_ = lean_nat_dec_lt(v___x_3310_, v___x_3311_);
if (v___x_3312_ == 0)
{
return v_x_3301_;
}
else
{
size_t v___x_3313_; size_t v___x_3314_; lean_object* v___x_3315_; 
v___x_3313_ = ((size_t)0ULL);
v___x_3314_ = lean_usize_of_nat(v___x_3311_);
v___x_3315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_vs_3309_, v___x_3313_, v___x_3314_, v_x_3301_);
return v___x_3315_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(lean_object* v_as_3316_, size_t v_i_3317_, size_t v_stop_3318_, lean_object* v_b_3319_){
_start:
{
uint8_t v___x_3320_; 
v___x_3320_ = lean_usize_dec_eq(v_i_3317_, v_stop_3318_);
if (v___x_3320_ == 0)
{
lean_object* v___x_3321_; lean_object* v___x_3322_; size_t v___x_3323_; size_t v___x_3324_; 
v___x_3321_ = lean_array_uget_borrowed(v_as_3316_, v_i_3317_);
v___x_3322_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v___x_3321_, v_b_3319_);
v___x_3323_ = ((size_t)1ULL);
v___x_3324_ = lean_usize_add(v_i_3317_, v___x_3323_);
v_i_3317_ = v___x_3324_;
v_b_3319_ = v___x_3322_;
goto _start;
}
else
{
return v_b_3319_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14___boxed(lean_object* v_as_3326_, lean_object* v_i_3327_, lean_object* v_stop_3328_, lean_object* v_b_3329_){
_start:
{
size_t v_i_boxed_3330_; size_t v_stop_boxed_3331_; lean_object* v_res_3332_; 
v_i_boxed_3330_ = lean_unbox_usize(v_i_3327_);
lean_dec(v_i_3327_);
v_stop_boxed_3331_ = lean_unbox_usize(v_stop_3328_);
lean_dec(v_stop_3328_);
v_res_3332_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_as_3326_, v_i_boxed_3330_, v_stop_boxed_3331_, v_b_3329_);
lean_dec_ref(v_as_3326_);
return v_res_3332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13___boxed(lean_object* v_x_3333_, lean_object* v_x_3334_){
_start:
{
lean_object* v_res_3335_; 
v_res_3335_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v_x_3333_, v_x_3334_);
lean_dec_ref(v_x_3333_);
return v_res_3335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(lean_object* v_x_3336_, size_t v_x_3337_, size_t v_x_3338_, lean_object* v_x_3339_){
_start:
{
if (lean_ptr_tag(v_x_3336_) == 0)
{
lean_object* v_cs_3340_; lean_object* v___x_3341_; size_t v___x_3342_; lean_object* v_j_3343_; lean_object* v___x_3344_; size_t v___x_3345_; size_t v___x_3346_; size_t v___x_3347_; size_t v___x_3348_; size_t v___x_3349_; size_t v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; uint8_t v___x_3355_; 
v_cs_3340_ = lean_ctor_get(v_x_3336_, 0);
v___x_3341_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3342_ = lean_usize_shift_right(v_x_3337_, v_x_3338_);
v_j_3343_ = lean_usize_to_nat(v___x_3342_);
v___x_3344_ = lean_array_get_borrowed(v___x_3341_, v_cs_3340_, v_j_3343_);
v___x_3345_ = ((size_t)1ULL);
v___x_3346_ = lean_usize_shift_left(v___x_3345_, v_x_3338_);
v___x_3347_ = lean_usize_sub(v___x_3346_, v___x_3345_);
v___x_3348_ = lean_usize_land(v_x_3337_, v___x_3347_);
v___x_3349_ = ((size_t)5ULL);
v___x_3350_ = lean_usize_sub(v_x_3338_, v___x_3349_);
v___x_3351_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v___x_3344_, v___x_3348_, v___x_3350_, v_x_3339_);
v___x_3352_ = lean_unsigned_to_nat(1u);
v___x_3353_ = lean_nat_add(v_j_3343_, v___x_3352_);
lean_dec(v_j_3343_);
v___x_3354_ = lean_array_get_size(v_cs_3340_);
v___x_3355_ = lean_nat_dec_lt(v___x_3353_, v___x_3354_);
if (v___x_3355_ == 0)
{
lean_dec(v___x_3353_);
return v___x_3351_;
}
else
{
size_t v___x_3356_; size_t v___x_3357_; lean_object* v___x_3358_; 
v___x_3356_ = lean_usize_of_nat(v___x_3353_);
lean_dec(v___x_3353_);
v___x_3357_ = lean_usize_of_nat(v___x_3354_);
v___x_3358_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_cs_3340_, v___x_3356_, v___x_3357_, v___x_3351_);
return v___x_3358_;
}
}
else
{
lean_object* v_vs_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; uint8_t v___x_3362_; 
v_vs_3359_ = lean_ctor_get(v_x_3336_, 0);
v___x_3360_ = lean_usize_to_nat(v_x_3337_);
v___x_3361_ = lean_array_get_size(v_vs_3359_);
v___x_3362_ = lean_nat_dec_lt(v___x_3360_, v___x_3361_);
if (v___x_3362_ == 0)
{
lean_dec(v___x_3360_);
return v_x_3339_;
}
else
{
size_t v___x_3363_; size_t v___x_3364_; lean_object* v___x_3365_; 
v___x_3363_ = lean_usize_of_nat(v___x_3360_);
lean_dec(v___x_3360_);
v___x_3364_ = lean_usize_of_nat(v___x_3361_);
v___x_3365_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_vs_3359_, v___x_3363_, v___x_3364_, v_x_3339_);
return v___x_3365_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11___boxed(lean_object* v_x_3366_, lean_object* v_x_3367_, lean_object* v_x_3368_, lean_object* v_x_3369_){
_start:
{
size_t v_x_117880__boxed_3370_; size_t v_x_117881__boxed_3371_; lean_object* v_res_3372_; 
v_x_117880__boxed_3370_ = lean_unbox_usize(v_x_3367_);
lean_dec(v_x_3367_);
v_x_117881__boxed_3371_ = lean_unbox_usize(v_x_3368_);
lean_dec(v_x_3368_);
v_res_3372_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v_x_3366_, v_x_117880__boxed_3370_, v_x_117881__boxed_3371_, v_x_3369_);
lean_dec_ref(v_x_3366_);
return v_res_3372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(lean_object* v_t_3373_, lean_object* v_init_3374_, lean_object* v_start_3375_){
_start:
{
lean_object* v___x_3376_; uint8_t v___x_3377_; 
v___x_3376_ = lean_unsigned_to_nat(0u);
v___x_3377_ = lean_nat_dec_eq(v_start_3375_, v___x_3376_);
if (v___x_3377_ == 0)
{
lean_object* v_root_3378_; lean_object* v_tail_3379_; size_t v_shift_3380_; lean_object* v_tailOff_3381_; uint8_t v___x_3382_; 
v_root_3378_ = lean_ctor_get(v_t_3373_, 0);
v_tail_3379_ = lean_ctor_get(v_t_3373_, 1);
v_shift_3380_ = lean_ctor_get_usize(v_t_3373_, 4);
v_tailOff_3381_ = lean_ctor_get(v_t_3373_, 3);
v___x_3382_ = lean_nat_dec_le(v_tailOff_3381_, v_start_3375_);
if (v___x_3382_ == 0)
{
size_t v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; uint8_t v___x_3386_; 
v___x_3383_ = lean_usize_of_nat(v_start_3375_);
v___x_3384_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v_root_3378_, v___x_3383_, v_shift_3380_, v_init_3374_);
v___x_3385_ = lean_array_get_size(v_tail_3379_);
v___x_3386_ = lean_nat_dec_lt(v___x_3376_, v___x_3385_);
if (v___x_3386_ == 0)
{
return v___x_3384_;
}
else
{
size_t v___x_3387_; size_t v___x_3388_; lean_object* v___x_3389_; 
v___x_3387_ = ((size_t)0ULL);
v___x_3388_ = lean_usize_of_nat(v___x_3385_);
v___x_3389_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3379_, v___x_3387_, v___x_3388_, v___x_3384_);
return v___x_3389_;
}
}
else
{
lean_object* v___x_3390_; lean_object* v___x_3391_; uint8_t v___x_3392_; 
v___x_3390_ = lean_nat_sub(v_start_3375_, v_tailOff_3381_);
v___x_3391_ = lean_array_get_size(v_tail_3379_);
v___x_3392_ = lean_nat_dec_lt(v___x_3390_, v___x_3391_);
if (v___x_3392_ == 0)
{
lean_dec(v___x_3390_);
return v_init_3374_;
}
else
{
size_t v___x_3393_; size_t v___x_3394_; lean_object* v___x_3395_; 
v___x_3393_ = lean_usize_of_nat(v___x_3390_);
lean_dec(v___x_3390_);
v___x_3394_ = lean_usize_of_nat(v___x_3391_);
v___x_3395_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3379_, v___x_3393_, v___x_3394_, v_init_3374_);
return v___x_3395_;
}
}
}
else
{
lean_object* v_root_3396_; lean_object* v_tail_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; uint8_t v___x_3400_; 
v_root_3396_ = lean_ctor_get(v_t_3373_, 0);
v_tail_3397_ = lean_ctor_get(v_t_3373_, 1);
v___x_3398_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v_root_3396_, v_init_3374_);
v___x_3399_ = lean_array_get_size(v_tail_3397_);
v___x_3400_ = lean_nat_dec_lt(v___x_3376_, v___x_3399_);
if (v___x_3400_ == 0)
{
return v___x_3398_;
}
else
{
size_t v___x_3401_; size_t v___x_3402_; lean_object* v___x_3403_; 
v___x_3401_ = ((size_t)0ULL);
v___x_3402_ = lean_usize_of_nat(v___x_3399_);
v___x_3403_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3397_, v___x_3401_, v___x_3402_, v___x_3398_);
return v___x_3403_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5___boxed(lean_object* v_t_3404_, lean_object* v_init_3405_, lean_object* v_start_3406_){
_start:
{
lean_object* v_res_3407_; 
v_res_3407_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(v_t_3404_, v_init_3405_, v_start_3406_);
lean_dec(v_start_3406_);
lean_dec_ref(v_t_3404_);
return v_res_3407_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__22(lean_object* v_a_3408_, lean_object* v_a_3409_){
_start:
{
if (!lean_is_scalar(v_a_3408_))
{
lean_object* v_head_3411_; lean_object* v_tail_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3423_; 
v_head_3411_ = lean_ctor_get(v_a_3408_, 0);
v_tail_3412_ = lean_ctor_get(v_a_3408_, 1);
v_isSharedCheck_3423_ = !lean_is_exclusive(v_a_3408_);
if (v_isSharedCheck_3423_ == 0)
{
v___x_3414_ = v_a_3408_;
v_isShared_3415_ = v_isSharedCheck_3423_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_tail_3412_);
lean_inc(v_head_3411_);
lean_dec(v_a_3408_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3423_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3420_; 
v___x_3416_ = l_Nat_reprFast(v_head_3411_);
lean_dec(v_head_3411_);
v___x_3417_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3417_, 0, v___x_3416_);
v___x_3418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3417_);
if (v_isShared_3415_ == 0)
{
lean_ctor_set(v___x_3414_, 1, v_a_3409_);
lean_ctor_set(v___x_3414_, 0, v___x_3418_);
v___x_3420_ = v___x_3414_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3422_; 
v_reuseFailAlloc_3422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3422_, 0, v___x_3418_);
lean_ctor_set(v_reuseFailAlloc_3422_, 1, v_a_3409_);
v___x_3420_ = v_reuseFailAlloc_3422_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
v_a_3408_ = v_tail_3412_;
v_a_3409_ = v___x_3420_;
goto _start;
}
}
}
else
{
lean_object* v___x_3410_; 
v___x_3410_ = l_List_reverse___redArg(v_a_3409_);
return v___x_3410_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(lean_object* v___x_3424_, uint8_t v_force_3425_, uint8_t v___x_3426_, lean_object* v_a_3427_, uint8_t v___x_3428_, lean_object* v_x_3429_){
_start:
{
if (!lean_is_scalar(v_x_3429_))
{
lean_object* v_head_3431_; lean_object* v_tail_3432_; uint8_t v___y_3434_; lean_object* v___x_3436_; lean_object* v___x_3437_; uint8_t v___x_3438_; 
v_head_3431_ = lean_ctor_get(v_x_3429_, 0);
v_tail_3432_ = lean_ctor_get(v_x_3429_, 1);
v___x_3436_ = lean_unsigned_to_nat(0u);
v___x_3437_ = lean_array_get_borrowed(v___x_3436_, v___x_3424_, v_head_3431_);
v___x_3438_ = lean_nat_dec_eq(v___x_3437_, v_head_3431_);
if (v___x_3438_ == 0)
{
uint8_t v___x_3439_; 
v___x_3439_ = 1;
if (v_force_3425_ == 0)
{
if (v___x_3426_ == 0)
{
lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; uint8_t v___x_3444_; 
v___x_3440_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_3441_ = lean_unsigned_to_nat(1u);
v___x_3442_ = lean_array_get_borrowed(v___x_3440_, v_a_3427_, v_head_3431_);
v___x_3443_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_3442_);
v___x_3444_ = lean_nat_dec_lt(v___x_3441_, v___x_3443_);
lean_dec(v___x_3443_);
v___y_3434_ = v___x_3444_;
goto v___jp_3433_;
}
else
{
return v___x_3439_;
}
}
else
{
return v___x_3439_;
}
}
else
{
v___y_3434_ = v___x_3428_;
goto v___jp_3433_;
}
v___jp_3433_:
{
if (v___y_3434_ == 0)
{
v_x_3429_ = v_tail_3432_;
goto _start;
}
else
{
return v___y_3434_;
}
}
}
else
{
uint8_t v___x_3430_; 
v___x_3430_ = 0;
return v___x_3430_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0___boxed(lean_object* v___x_3445_, lean_object* v_force_3446_, lean_object* v___x_3447_, lean_object* v_a_3448_, lean_object* v___x_3449_, lean_object* v_x_3450_){
_start:
{
uint8_t v_force_boxed_3451_; uint8_t v___x_118018__boxed_3452_; uint8_t v___x_118020__boxed_3453_; uint8_t v_res_3454_; lean_object* v_r_3455_; 
v_force_boxed_3451_ = lean_unbox(v_force_3446_);
v___x_118018__boxed_3452_ = lean_unbox(v___x_3447_);
v___x_118020__boxed_3453_ = lean_unbox(v___x_3449_);
v_res_3454_ = l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(v___x_3445_, v_force_boxed_3451_, v___x_118018__boxed_3452_, v_a_3448_, v___x_118020__boxed_3453_, v_x_3450_);
lean_dec(v_x_3450_);
lean_dec_ref(v_a_3448_);
lean_dec_ref(v___x_3445_);
v_r_3455_ = lean_box(v_res_3454_);
return v_r_3455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(lean_object* v_as_3456_, size_t v_sz_3457_, size_t v_i_3458_, lean_object* v_b_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_){
_start:
{
uint8_t v___x_3471_; 
v___x_3471_ = lean_usize_dec_lt(v_i_3458_, v_sz_3457_);
if (v___x_3471_ == 0)
{
uint8_t v_tag_3472_; 
v_tag_3472_ = 0;
struct lean_results_1 _res = {v_b_3459_, v_tag_3472_};
return _res;
}
else
{
lean_object* v___x_3473_; lean_object* v_a_3474_; lean_object* v___y_3475_; uint8_t v___y_3476_; 
v___x_3473_ = lean_box(0);
v_a_3474_ = lean_array_uget_borrowed(v_as_3456_, v_i_3458_);
lean_inc_ref(v___y_3468_);
lean_inc(v_a_3474_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(v_a_3474_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_);
v___y_3475_ = _res.v0;
v___y_3476_ = _res.v1;
}
if (v___y_3476_ == 0)
{
size_t v___x_3477_; size_t v___x_3478_; 
lean_dec(v___y_3475_);
v___x_3477_ = ((size_t)1ULL);
v___x_3478_ = lean_usize_add(v_i_3458_, v___x_3477_);
v_i_3458_ = v___x_3478_;
v_b_3459_ = v___x_3473_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3475_, v___y_3476_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19___boxed(lean_object* v_as_3481_, lean_object* v_sz_3482_, lean_object* v_i_3483_, lean_object* v_b_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_){
_start:
{
size_t v_sz_boxed_3496_; size_t v_i_boxed_3497_; lean_object* v_res_3498_; 
v_sz_boxed_3496_ = lean_unbox_usize(v_sz_3482_);
lean_dec(v_sz_3482_);
v_i_boxed_3497_ = lean_unbox_usize(v_i_3483_);
lean_dec(v_i_3483_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(v_as_3481_, v_sz_boxed_3496_, v_i_boxed_3497_, v_b_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_);
v_res_3498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3498_, 0, _res.v0);
}
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec_ref(v___y_3489_);
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec(v___y_3486_);
lean_dec(v___y_3485_);
lean_dec_ref(v_as_3481_);
return v_res_3498_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(lean_object* v_as_3499_, size_t v_sz_3500_, size_t v_i_3501_, lean_object* v_b_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_){
_start:
{
uint8_t v___x_3514_; 
v___x_3514_ = lean_usize_dec_lt(v_i_3501_, v_sz_3500_);
if (v___x_3514_ == 0)
{
uint8_t v_tag_3515_; 
v_tag_3515_ = 0;
struct lean_results_1 _res = {v_b_3502_, v_tag_3515_};
return _res;
}
else
{
lean_object* v___x_3516_; lean_object* v_a_3517_; lean_object* v___y_3518_; uint8_t v___y_3519_; 
v___x_3516_ = lean_box(0);
v_a_3517_ = lean_array_uget_borrowed(v_as_3499_, v_i_3501_);
lean_inc(v_a_3517_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_assert(v_a_3517_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_);
v___y_3518_ = _res.v0;
v___y_3519_ = _res.v1;
}
if (v___y_3519_ == 0)
{
size_t v___x_3520_; size_t v___x_3521_; 
lean_dec(v___y_3518_);
v___x_3520_ = ((size_t)1ULL);
v___x_3521_ = lean_usize_add(v_i_3501_, v___x_3520_);
v_i_3501_ = v___x_3521_;
v_b_3502_ = v___x_3516_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3518_, v___y_3519_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21___boxed(lean_object* v_as_3524_, lean_object* v_sz_3525_, lean_object* v_i_3526_, lean_object* v_b_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_){
_start:
{
size_t v_sz_boxed_3539_; size_t v_i_boxed_3540_; lean_object* v_res_3541_; 
v_sz_boxed_3539_ = lean_unbox_usize(v_sz_3525_);
lean_dec(v_sz_3525_);
v_i_boxed_3540_ = lean_unbox_usize(v_i_3526_);
lean_dec(v_i_3526_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(v_as_3524_, v_sz_boxed_3539_, v_i_boxed_3540_, v_b_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_, v___y_3536_, v___y_3537_);
v_res_3541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3541_, 0, _res.v0);
}
lean_dec(v___y_3537_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3534_);
lean_dec(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec(v___y_3531_);
lean_dec_ref(v___y_3530_);
lean_dec(v___y_3529_);
lean_dec(v___y_3528_);
lean_dec_ref(v_as_3524_);
return v_res_3541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(lean_object* v_as_3542_, size_t v_i_3543_, size_t v_stop_3544_, lean_object* v_b_3545_){
_start:
{
uint8_t v___x_3546_; 
v___x_3546_ = lean_usize_dec_eq(v_i_3543_, v_stop_3544_);
if (v___x_3546_ == 0)
{
lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; size_t v___x_3550_; size_t v___x_3551_; 
v___x_3547_ = lean_array_uget_borrowed(v_as_3542_, v_i_3543_);
v___x_3548_ = l_Lean_PersistentArray_toArray___redArg(v___x_3547_);
v___x_3549_ = l_Array_append___redArg(v_b_3545_, v___x_3548_);
lean_dec_ref(v___x_3548_);
v___x_3550_ = ((size_t)1ULL);
v___x_3551_ = lean_usize_add(v_i_3543_, v___x_3550_);
v_i_3543_ = v___x_3551_;
v_b_3545_ = v___x_3549_;
goto _start;
}
else
{
return v_b_3545_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7___boxed(lean_object* v_as_3553_, lean_object* v_i_3554_, lean_object* v_stop_3555_, lean_object* v_b_3556_){
_start:
{
size_t v_i_boxed_3557_; size_t v_stop_boxed_3558_; lean_object* v_res_3559_; 
v_i_boxed_3557_ = lean_unbox_usize(v_i_3554_);
lean_dec(v_i_3554_);
v_stop_boxed_3558_ = lean_unbox_usize(v_stop_3555_);
lean_dec(v_stop_3555_);
v_res_3559_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_as_3553_, v_i_boxed_3557_, v_stop_boxed_3558_, v_b_3556_);
lean_dec_ref(v_as_3553_);
return v_res_3559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(lean_object* v_x_3560_, lean_object* v_x_3561_){
_start:
{
if (lean_ptr_tag(v_x_3560_) == 0)
{
lean_object* v_cs_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; uint8_t v___x_3565_; 
v_cs_3562_ = lean_ctor_get(v_x_3560_, 0);
v___x_3563_ = lean_unsigned_to_nat(0u);
v___x_3564_ = lean_array_get_size(v_cs_3562_);
v___x_3565_ = lean_nat_dec_lt(v___x_3563_, v___x_3564_);
if (v___x_3565_ == 0)
{
return v_x_3561_;
}
else
{
size_t v___x_3566_; size_t v___x_3567_; lean_object* v___x_3568_; 
v___x_3566_ = ((size_t)0ULL);
v___x_3567_ = lean_usize_of_nat(v___x_3564_);
v___x_3568_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_cs_3562_, v___x_3566_, v___x_3567_, v_x_3561_);
return v___x_3568_;
}
}
else
{
lean_object* v_vs_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; uint8_t v___x_3572_; 
v_vs_3569_ = lean_ctor_get(v_x_3560_, 0);
v___x_3570_ = lean_unsigned_to_nat(0u);
v___x_3571_ = lean_array_get_size(v_vs_3569_);
v___x_3572_ = lean_nat_dec_lt(v___x_3570_, v___x_3571_);
if (v___x_3572_ == 0)
{
return v_x_3561_;
}
else
{
size_t v___x_3573_; size_t v___x_3574_; lean_object* v___x_3575_; 
v___x_3573_ = ((size_t)0ULL);
v___x_3574_ = lean_usize_of_nat(v___x_3571_);
v___x_3575_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_vs_3569_, v___x_3573_, v___x_3574_, v_x_3561_);
return v___x_3575_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(lean_object* v_as_3576_, size_t v_i_3577_, size_t v_stop_3578_, lean_object* v_b_3579_){
_start:
{
uint8_t v___x_3580_; 
v___x_3580_ = lean_usize_dec_eq(v_i_3577_, v_stop_3578_);
if (v___x_3580_ == 0)
{
lean_object* v___x_3581_; lean_object* v___x_3582_; size_t v___x_3583_; size_t v___x_3584_; 
v___x_3581_ = lean_array_uget_borrowed(v_as_3576_, v_i_3577_);
v___x_3582_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v___x_3581_, v_b_3579_);
v___x_3583_ = ((size_t)1ULL);
v___x_3584_ = lean_usize_add(v_i_3577_, v___x_3583_);
v_i_3577_ = v___x_3584_;
v_b_3579_ = v___x_3582_;
goto _start;
}
else
{
return v_b_3579_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8___boxed(lean_object* v_as_3586_, lean_object* v_i_3587_, lean_object* v_stop_3588_, lean_object* v_b_3589_){
_start:
{
size_t v_i_boxed_3590_; size_t v_stop_boxed_3591_; lean_object* v_res_3592_; 
v_i_boxed_3590_ = lean_unbox_usize(v_i_3587_);
lean_dec(v_i_3587_);
v_stop_boxed_3591_ = lean_unbox_usize(v_stop_3588_);
lean_dec(v_stop_3588_);
v_res_3592_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_as_3586_, v_i_boxed_3590_, v_stop_boxed_3591_, v_b_3589_);
lean_dec_ref(v_as_3586_);
return v_res_3592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8___boxed(lean_object* v_x_3593_, lean_object* v_x_3594_){
_start:
{
lean_object* v_res_3595_; 
v_res_3595_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v_x_3593_, v_x_3594_);
lean_dec_ref(v_x_3593_);
return v_res_3595_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(lean_object* v_x_3596_, size_t v_x_3597_, size_t v_x_3598_, lean_object* v_x_3599_){
_start:
{
if (lean_ptr_tag(v_x_3596_) == 0)
{
lean_object* v_cs_3600_; lean_object* v___x_3601_; size_t v___x_3602_; lean_object* v_j_3603_; lean_object* v___x_3604_; size_t v___x_3605_; size_t v___x_3606_; size_t v___x_3607_; size_t v___x_3608_; size_t v___x_3609_; size_t v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; uint8_t v___x_3615_; 
v_cs_3600_ = lean_ctor_get(v_x_3596_, 0);
v___x_3601_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3602_ = lean_usize_shift_right(v_x_3597_, v_x_3598_);
v_j_3603_ = lean_usize_to_nat(v___x_3602_);
v___x_3604_ = lean_array_get_borrowed(v___x_3601_, v_cs_3600_, v_j_3603_);
v___x_3605_ = ((size_t)1ULL);
v___x_3606_ = lean_usize_shift_left(v___x_3605_, v_x_3598_);
v___x_3607_ = lean_usize_sub(v___x_3606_, v___x_3605_);
v___x_3608_ = lean_usize_land(v_x_3597_, v___x_3607_);
v___x_3609_ = ((size_t)5ULL);
v___x_3610_ = lean_usize_sub(v_x_3598_, v___x_3609_);
v___x_3611_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v___x_3604_, v___x_3608_, v___x_3610_, v_x_3599_);
v___x_3612_ = lean_unsigned_to_nat(1u);
v___x_3613_ = lean_nat_add(v_j_3603_, v___x_3612_);
lean_dec(v_j_3603_);
v___x_3614_ = lean_array_get_size(v_cs_3600_);
v___x_3615_ = lean_nat_dec_lt(v___x_3613_, v___x_3614_);
if (v___x_3615_ == 0)
{
lean_dec(v___x_3613_);
return v___x_3611_;
}
else
{
size_t v___x_3616_; size_t v___x_3617_; lean_object* v___x_3618_; 
v___x_3616_ = lean_usize_of_nat(v___x_3613_);
lean_dec(v___x_3613_);
v___x_3617_ = lean_usize_of_nat(v___x_3614_);
v___x_3618_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_cs_3600_, v___x_3616_, v___x_3617_, v___x_3611_);
return v___x_3618_;
}
}
else
{
lean_object* v_vs_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; uint8_t v___x_3622_; 
v_vs_3619_ = lean_ctor_get(v_x_3596_, 0);
v___x_3620_ = lean_usize_to_nat(v_x_3597_);
v___x_3621_ = lean_array_get_size(v_vs_3619_);
v___x_3622_ = lean_nat_dec_lt(v___x_3620_, v___x_3621_);
if (v___x_3622_ == 0)
{
lean_dec(v___x_3620_);
return v_x_3599_;
}
else
{
size_t v___x_3623_; size_t v___x_3624_; lean_object* v___x_3625_; 
v___x_3623_ = lean_usize_of_nat(v___x_3620_);
lean_dec(v___x_3620_);
v___x_3624_ = lean_usize_of_nat(v___x_3621_);
v___x_3625_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_vs_3619_, v___x_3623_, v___x_3624_, v_x_3599_);
return v___x_3625_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6___boxed(lean_object* v_x_3626_, lean_object* v_x_3627_, lean_object* v_x_3628_, lean_object* v_x_3629_){
_start:
{
size_t v_x_118236__boxed_3630_; size_t v_x_118237__boxed_3631_; lean_object* v_res_3632_; 
v_x_118236__boxed_3630_ = lean_unbox_usize(v_x_3627_);
lean_dec(v_x_3627_);
v_x_118237__boxed_3631_ = lean_unbox_usize(v_x_3628_);
lean_dec(v_x_3628_);
v_res_3632_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v_x_3626_, v_x_118236__boxed_3630_, v_x_118237__boxed_3631_, v_x_3629_);
lean_dec_ref(v_x_3626_);
return v_res_3632_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(lean_object* v_t_3633_, lean_object* v_init_3634_, lean_object* v_start_3635_){
_start:
{
lean_object* v___x_3636_; uint8_t v___x_3637_; 
v___x_3636_ = lean_unsigned_to_nat(0u);
v___x_3637_ = lean_nat_dec_eq(v_start_3635_, v___x_3636_);
if (v___x_3637_ == 0)
{
lean_object* v_root_3638_; lean_object* v_tail_3639_; size_t v_shift_3640_; lean_object* v_tailOff_3641_; uint8_t v___x_3642_; 
v_root_3638_ = lean_ctor_get(v_t_3633_, 0);
v_tail_3639_ = lean_ctor_get(v_t_3633_, 1);
v_shift_3640_ = lean_ctor_get_usize(v_t_3633_, 4);
v_tailOff_3641_ = lean_ctor_get(v_t_3633_, 3);
v___x_3642_ = lean_nat_dec_le(v_tailOff_3641_, v_start_3635_);
if (v___x_3642_ == 0)
{
size_t v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; uint8_t v___x_3646_; 
v___x_3643_ = lean_usize_of_nat(v_start_3635_);
v___x_3644_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v_root_3638_, v___x_3643_, v_shift_3640_, v_init_3634_);
v___x_3645_ = lean_array_get_size(v_tail_3639_);
v___x_3646_ = lean_nat_dec_lt(v___x_3636_, v___x_3645_);
if (v___x_3646_ == 0)
{
return v___x_3644_;
}
else
{
size_t v___x_3647_; size_t v___x_3648_; lean_object* v___x_3649_; 
v___x_3647_ = ((size_t)0ULL);
v___x_3648_ = lean_usize_of_nat(v___x_3645_);
v___x_3649_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3639_, v___x_3647_, v___x_3648_, v___x_3644_);
return v___x_3649_;
}
}
else
{
lean_object* v___x_3650_; lean_object* v___x_3651_; uint8_t v___x_3652_; 
v___x_3650_ = lean_nat_sub(v_start_3635_, v_tailOff_3641_);
v___x_3651_ = lean_array_get_size(v_tail_3639_);
v___x_3652_ = lean_nat_dec_lt(v___x_3650_, v___x_3651_);
if (v___x_3652_ == 0)
{
lean_dec(v___x_3650_);
return v_init_3634_;
}
else
{
size_t v___x_3653_; size_t v___x_3654_; lean_object* v___x_3655_; 
v___x_3653_ = lean_usize_of_nat(v___x_3650_);
lean_dec(v___x_3650_);
v___x_3654_ = lean_usize_of_nat(v___x_3651_);
v___x_3655_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3639_, v___x_3653_, v___x_3654_, v_init_3634_);
return v___x_3655_;
}
}
}
else
{
lean_object* v_root_3656_; lean_object* v_tail_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; uint8_t v___x_3660_; 
v_root_3656_ = lean_ctor_get(v_t_3633_, 0);
v_tail_3657_ = lean_ctor_get(v_t_3633_, 1);
v___x_3658_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v_root_3656_, v_init_3634_);
v___x_3659_ = lean_array_get_size(v_tail_3657_);
v___x_3660_ = lean_nat_dec_lt(v___x_3636_, v___x_3659_);
if (v___x_3660_ == 0)
{
return v___x_3658_;
}
else
{
size_t v___x_3661_; size_t v___x_3662_; lean_object* v___x_3663_; 
v___x_3661_ = ((size_t)0ULL);
v___x_3662_ = lean_usize_of_nat(v___x_3659_);
v___x_3663_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3657_, v___x_3661_, v___x_3662_, v___x_3658_);
return v___x_3663_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3___boxed(lean_object* v_t_3664_, lean_object* v_init_3665_, lean_object* v_start_3666_){
_start:
{
lean_object* v_res_3667_; 
v_res_3667_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_t_3664_, v_init_3665_, v_start_3666_);
lean_dec(v_start_3666_);
lean_dec_ref(v_t_3664_);
return v_res_3667_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3(void){
_start:
{
lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3672_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__2));
v___x_3673_ = l_Lean_stringToMessageData(v___x_3672_);
return v___x_3673_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11(void){
_start:
{
lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; 
v___x_3687_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10));
v___x_3688_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
v___x_3689_ = l_Lean_Name_append(v___x_3688_, v___x_3687_);
return v___x_3689_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13(void){
_start:
{
lean_object* v___x_3691_; lean_object* v___x_3692_; 
v___x_3691_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__12));
v___x_3692_ = l_Lean_stringToMessageData(v___x_3691_);
return v___x_3692_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15(void){
_start:
{
lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; 
v___x_3697_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14));
v___x_3698_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
v___x_3699_ = l_Lean_Name_append(v___x_3698_, v___x_3697_);
return v___x_3699_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17(void){
_start:
{
lean_object* v___x_3701_; lean_object* v___x_3702_; 
v___x_3701_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__16));
v___x_3702_ = l_Lean_stringToMessageData(v___x_3701_);
return v___x_3702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(uint8_t v_force_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_){
_start:
{
lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; uint8_t v___x_3720_; lean_object* v___y_3721_; uint8_t v___y_3722_; 
v___x_3717_ = lean_unsigned_to_nat(0u);
v___x_3718_ = l_Lean_instInhabitedExpr;
v___x_3719_ = lean_box(0);
v___x_3720_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_3706_, v_a_3714_);
v___y_3721_ = _res.v0;
v___y_3722_ = _res.v1;
}
if (v___y_3722_ == 0)
{
lean_object* v_vars_3723_; lean_object* v_varsHistory_3724_; lean_object* v_dvds_3725_; lean_object* v_lowers_3726_; lean_object* v_uppers_3727_; lean_object* v_diseqs_3728_; uint8_t v___x_3729_; 
v_vars_3723_ = lean_ctor_get(v___y_3721_, 0);
lean_inc_ref(v_vars_3723_);
v_varsHistory_3724_ = lean_ctor_get(v___y_3721_, 2);
lean_inc_ref(v_varsHistory_3724_);
v_dvds_3725_ = lean_ctor_get(v___y_3721_, 5);
lean_inc_ref(v_dvds_3725_);
v_lowers_3726_ = lean_ctor_get(v___y_3721_, 6);
lean_inc_ref(v_lowers_3726_);
v_uppers_3727_ = lean_ctor_get(v___y_3721_, 7);
lean_inc_ref(v_uppers_3727_);
v_diseqs_3728_ = lean_ctor_get(v___y_3721_, 8);
lean_inc_ref(v_diseqs_3728_);
lean_dec(v___y_3721_);
v___x_3729_ = l_Lean_PersistentArray_isEmpty___redArg(v_vars_3723_);
if (v___x_3729_ == 0)
{
lean_object* v___y_3730_; uint8_t v___y_3731_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_, v_a_3714_, v_a_3715_);
v___y_3730_ = _res.v0;
v___y_3731_ = _res.v1;
}
if (v___y_3731_ == 0)
{
lean_object* v___y_3732_; uint8_t v___y_3733_; 
lean_inc(v___y_3730_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v___y_3730_, v_a_3706_, v_a_3714_);
v___y_3732_ = _res.v0;
v___y_3733_ = _res.v1;
}
if (v___y_3733_ == 0)
{
lean_object* v_size_3734_; lean_object* v___x_3735_; lean_object* v___y_3737_; lean_object* v___y_3738_; lean_object* v___y_3739_; lean_object* v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3746_; lean_object* v_options_3747_; lean_object* v_inheritedTraceOptions_3748_; lean_object* v___y_3749_; uint8_t v___x_3765_; lean_object* v___x_3766_; uint8_t v___x_3767_; 
v_size_3734_ = lean_ctor_get(v_vars_3723_, 2);
lean_inc(v_size_3734_);
lean_dec_ref(v_vars_3723_);
v___x_3735_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(v___y_3732_);
v___x_3765_ = l_Lean_PersistentArray_isEmpty___redArg(v_varsHistory_3724_);
v___x_3766_ = l_List_range(v_size_3734_);
v___x_3767_ = l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(v___x_3735_, v_force_3705_, v___x_3765_, v___y_3730_, v___x_3729_, v___x_3766_);
lean_dec(v___x_3766_);
lean_dec(v___y_3730_);
if (v___x_3767_ == 0)
{
lean_object* v___x_3768_; uint8_t v_tag_3769_; 
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
lean_dec_ref(v_diseqs_3728_);
lean_dec_ref(v_uppers_3727_);
lean_dec_ref(v_lowers_3726_);
lean_dec_ref(v_dvds_3725_);
lean_dec_ref(v_varsHistory_3724_);
v___x_3768_ = lean_box(0);
v_tag_3769_ = 0;
struct lean_results_1 _res = {v___x_3768_, v_tag_3769_};
return _res;
}
else
{
lean_object* v_toCold_3770_; lean_object* v_options_3771_; lean_object* v_inheritedTraceOptions_3772_; uint8_t v_hasTrace_3773_; lean_object* v___f_3774_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___y_3779_; lean_object* v___y_3780_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3784_; lean_object* v___y_3785_; 
v_toCold_3770_ = lean_ctor_get(v_a_3714_, 0);
v_options_3771_ = lean_ctor_get(v_toCold_3770_, 2);
v_inheritedTraceOptions_3772_ = lean_ctor_get(v_toCold_3770_, 11);
v_hasTrace_3773_ = lean_ctor_get_uint8(v_options_3771_, sizeof(void*)*1);
lean_inc_ref(v___x_3735_);
v___f_3774_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3774_, 0, v___x_3717_);
lean_closure_set(v___f_3774_, 1, v___x_3735_);
if (v_hasTrace_3773_ == 0)
{
lean_dec_ref(v_varsHistory_3724_);
v___y_3776_ = v_a_3706_;
v___y_3777_ = v_a_3707_;
v___y_3778_ = v_a_3708_;
v___y_3779_ = v_a_3709_;
v___y_3780_ = v_a_3710_;
v___y_3781_ = v_a_3711_;
v___y_3782_ = v_a_3712_;
v___y_3783_ = v_a_3713_;
v___y_3784_ = v_a_3714_;
v___y_3785_ = v_a_3715_;
goto v___jp_3775_;
}
else
{
lean_object* v___x_3836_; lean_object* v___x_3837_; uint8_t v___x_3838_; 
v___x_3836_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14));
v___x_3837_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15);
v___x_3838_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3772_, v_options_3771_, v___x_3837_);
if (v___x_3838_ == 0)
{
lean_dec_ref(v_varsHistory_3724_);
v___y_3776_ = v_a_3706_;
v___y_3777_ = v_a_3707_;
v___y_3778_ = v_a_3708_;
v___y_3779_ = v_a_3709_;
v___y_3780_ = v_a_3710_;
v___y_3781_ = v_a_3711_;
v___y_3782_ = v_a_3712_;
v___y_3783_ = v_a_3713_;
v___y_3784_ = v_a_3714_;
v___y_3785_ = v_a_3715_;
goto v___jp_3775_;
}
else
{
lean_object* v_size_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___y_3847_; uint8_t v___y_3848_; 
v_size_3839_ = lean_ctor_get(v_varsHistory_3724_, 2);
lean_inc(v_size_3839_);
lean_dec_ref(v_varsHistory_3724_);
v___x_3840_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17);
v___x_3841_ = lean_unsigned_to_nat(1u);
v___x_3842_ = lean_nat_add(v_size_3839_, v___x_3841_);
lean_dec(v_size_3839_);
v___x_3843_ = l_Nat_reprFast(v___x_3842_);
lean_dec(v___x_3842_);
v___x_3844_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3844_, 0, v___x_3843_);
v___x_3845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3845_, 0, v___x_3844_);
v___x_3846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3846_, 0, v___x_3840_);
lean_ctor_set(v___x_3846_, 1, v___x_3845_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v___x_3836_, v___x_3846_, v_a_3712_, v_a_3713_, v_a_3714_, v_a_3715_);
v___y_3847_ = _res.v0;
v___y_3848_ = _res.v1;
}
if (v___y_3848_ == 0)
{
lean_dec(v___y_3847_);
v___y_3776_ = v_a_3706_;
v___y_3777_ = v_a_3707_;
v___y_3778_ = v_a_3708_;
v___y_3779_ = v_a_3709_;
v___y_3780_ = v_a_3710_;
v___y_3781_ = v_a_3711_;
v___y_3782_ = v_a_3712_;
v___y_3783_ = v_a_3713_;
v___y_3784_ = v_a_3714_;
v___y_3785_ = v_a_3715_;
goto v___jp_3775_;
}
else
{
lean_dec_ref(v___f_3774_);
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
lean_dec_ref(v_diseqs_3728_);
lean_dec_ref(v_uppers_3727_);
lean_dec_ref(v_lowers_3726_);
lean_dec_ref(v_dvds_3725_);
struct lean_results_1 _res = {v___y_3847_, v___y_3848_};
return _res;
}
}
}
v___jp_3775_:
{
lean_object* v___y_3786_; uint8_t v___y_3787_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
v___y_3786_ = _res.v0;
v___y_3787_ = _res.v1;
}
if (v___y_3787_ == 0)
{
lean_object* v___x_3788_; lean_object* v___x_3789_; size_t v_sz_3790_; size_t v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; size_t v_sz_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; size_t v_sz_3798_; lean_object* v___x_3799_; lean_object* v___y_3800_; uint8_t v___y_3801_; 
lean_dec(v___y_3786_);
v___x_3788_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__7));
v___x_3789_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(v_dvds_3725_, v___x_3788_, v___x_3717_);
lean_dec_ref(v_dvds_3725_);
v_sz_3790_ = lean_array_size(v___x_3789_);
v___x_3791_ = ((size_t)0ULL);
v___x_3792_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(v___x_3735_, v_sz_3790_, v___x_3791_, v___x_3789_);
v___x_3793_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_lowers_3726_, v___x_3788_, v___x_3717_);
lean_dec_ref(v_lowers_3726_);
v___x_3794_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_uppers_3727_, v___x_3793_, v___x_3717_);
lean_dec_ref(v_uppers_3727_);
v_sz_3795_ = lean_array_size(v___x_3794_);
v___x_3796_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(v___x_3735_, v_sz_3795_, v___x_3791_, v___x_3794_);
v___x_3797_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(v_diseqs_3728_, v___x_3788_, v___x_3717_);
lean_dec_ref(v_diseqs_3728_);
v_sz_3798_ = lean_array_size(v___x_3797_);
v___x_3799_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(v___x_3735_, v_sz_3798_, v___x_3791_, v___x_3797_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGoalStackDepth___redArg(v___y_3776_);
v___y_3800_ = _res.v0;
v___y_3801_ = _res.v1;
}
if (v___y_3801_ == 0)
{
lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___f_3804_; lean_object* v___x_3805_; lean_object* v___y_3806_; uint8_t v___y_3807_; 
v___x_3802_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed__const__1));
v___x_3803_ = lean_box(v___x_3720_);
lean_inc_ref(v___x_3735_);
lean_inc(v___y_3732_);
v___f_3804_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed), 10, 9);
lean_closure_set(v___f_3804_, 0, v___x_3718_);
lean_closure_set(v___f_3804_, 1, v___y_3732_);
lean_closure_set(v___f_3804_, 2, v___f_3774_);
lean_closure_set(v___f_3804_, 3, v___x_3802_);
lean_closure_set(v___f_3804_, 4, v___x_3735_);
lean_closure_set(v___f_3804_, 5, v___y_3800_);
lean_closure_set(v___f_3804_, 6, v___x_3803_);
lean_closure_set(v___f_3804_, 7, v___x_3717_);
lean_closure_set(v___f_3804_, 8, v___x_3719_);
v___x_3805_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3805_, v___f_3804_, v___y_3776_);
v___y_3806_ = _res.v0;
v___y_3807_ = _res.v1;
}
if (v___y_3807_ == 0)
{
lean_object* v___x_3808_; size_t v_sz_3809_; lean_object* v___y_3810_; uint8_t v___y_3811_; 
lean_dec(v___y_3806_);
v___x_3808_ = lean_box(0);
v_sz_3809_ = lean_array_size(v___x_3792_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(v___x_3792_, v_sz_3809_, v___x_3791_, v___x_3808_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
v___y_3810_ = _res.v0;
v___y_3811_ = _res.v1;
}
lean_dec_ref(v___x_3792_);
if (v___y_3811_ == 0)
{
size_t v_sz_3812_; lean_object* v___y_3813_; uint8_t v___y_3814_; 
lean_dec(v___y_3810_);
v_sz_3812_ = lean_array_size(v___x_3796_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(v___x_3796_, v_sz_3812_, v___x_3791_, v___x_3808_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
v___y_3813_ = _res.v0;
v___y_3814_ = _res.v1;
}
lean_dec_ref(v___x_3796_);
if (v___y_3814_ == 0)
{
size_t v_sz_3815_; lean_object* v___y_3816_; uint8_t v___y_3817_; 
lean_dec(v___y_3813_);
v_sz_3815_ = lean_array_size(v___x_3799_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(v___x_3799_, v_sz_3815_, v___x_3791_, v___x_3808_, v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
v___y_3816_ = _res.v0;
v___y_3817_ = _res.v1;
}
lean_dec_ref(v___x_3799_);
if (v___y_3817_ == 0)
{
lean_object* v_toCold_3818_; lean_object* v_options_3819_; uint8_t v_hasTrace_3820_; 
lean_dec(v___y_3816_);
v_toCold_3818_ = lean_ctor_get(v___y_3784_, 0);
v_options_3819_ = lean_ctor_get(v_toCold_3818_, 2);
v_hasTrace_3820_ = lean_ctor_get_uint8(v_options_3819_, sizeof(void*)*1);
if (v_hasTrace_3820_ == 0)
{
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
return l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3776_, v___y_3777_, v___y_3778_, v___y_3779_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
}
else
{
lean_object* v_inheritedTraceOptions_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; uint8_t v___x_3826_; 
v_inheritedTraceOptions_3823_ = lean_ctor_get(v_toCold_3818_, 11);
v___x_3824_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10));
v___x_3825_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11);
v___x_3826_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3823_, v_options_3819_, v___x_3825_);
if (v___x_3826_ == 0)
{
lean_dec(v___y_3732_);
v___y_3737_ = v___x_3824_;
v___y_3738_ = v___y_3776_;
v___y_3739_ = v___y_3777_;
v___y_3740_ = v___y_3778_;
v___y_3741_ = v___y_3779_;
v___y_3742_ = v___y_3780_;
v___y_3743_ = v___y_3781_;
v___y_3744_ = v___y_3782_;
v___y_3745_ = v___y_3783_;
v___y_3746_ = v___y_3784_;
v_options_3747_ = v_options_3819_;
v_inheritedTraceOptions_3748_ = v_inheritedTraceOptions_3823_;
v___y_3749_ = v___y_3785_;
goto v___jp_3736_;
}
else
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___y_3833_; uint8_t v___y_3834_; 
v___x_3827_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13);
v___x_3828_ = lean_array_to_list(v___y_3732_);
v___x_3829_ = lean_box(0);
v___x_3830_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__22(v___x_3828_, v___x_3829_);
v___x_3831_ = l_Lean_MessageData_ofList(v___x_3830_);
v___x_3832_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3827_);
lean_ctor_set(v___x_3832_, 1, v___x_3831_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v___x_3824_, v___x_3832_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
v___y_3833_ = _res.v0;
v___y_3834_ = _res.v1;
}
if (v___y_3834_ == 0)
{
lean_dec(v___y_3833_);
v___y_3737_ = v___x_3824_;
v___y_3738_ = v___y_3776_;
v___y_3739_ = v___y_3777_;
v___y_3740_ = v___y_3778_;
v___y_3741_ = v___y_3779_;
v___y_3742_ = v___y_3780_;
v___y_3743_ = v___y_3781_;
v___y_3744_ = v___y_3782_;
v___y_3745_ = v___y_3783_;
v___y_3746_ = v___y_3784_;
v_options_3747_ = v_options_3819_;
v_inheritedTraceOptions_3748_ = v_inheritedTraceOptions_3823_;
v___y_3749_ = v___y_3785_;
goto v___jp_3736_;
}
else
{
lean_dec_ref(v___x_3735_);
struct lean_results_1 _res = {v___y_3833_, v___y_3834_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
struct lean_results_1 _res = {v___y_3816_, v___y_3817_};
return _res;
}
}
else
{
lean_dec_ref(v___x_3799_);
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
struct lean_results_1 _res = {v___y_3813_, v___y_3814_};
return _res;
}
}
else
{
lean_dec_ref(v___x_3799_);
lean_dec_ref(v___x_3796_);
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
struct lean_results_1 _res = {v___y_3810_, v___y_3811_};
return _res;
}
}
else
{
lean_dec_ref(v___x_3799_);
lean_dec_ref(v___x_3796_);
lean_dec_ref(v___x_3792_);
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
struct lean_results_1 _res = {v___y_3806_, v___y_3807_};
return _res;
}
}
else
{
uint8_t v_tag_3835_; 
lean_dec_ref(v___x_3799_);
lean_dec_ref(v___x_3796_);
lean_dec_ref(v___x_3792_);
lean_dec_ref(v___f_3774_);
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
v_tag_3835_ = 1;
struct lean_results_1 _res = {v___y_3800_, v_tag_3835_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3774_);
lean_dec_ref(v___x_3735_);
lean_dec(v___y_3732_);
lean_dec_ref(v_diseqs_3728_);
lean_dec_ref(v_uppers_3727_);
lean_dec_ref(v_lowers_3726_);
lean_dec_ref(v_dvds_3725_);
struct lean_results_1 _res = {v___y_3786_, v___y_3787_};
return _res;
}
}
}
v___jp_3736_:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; uint8_t v___x_3752_; 
v___x_3750_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
lean_inc(v___y_3737_);
v___x_3751_ = l_Lean_Name_append(v___x_3750_, v___y_3737_);
v___x_3752_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3748_, v_options_3747_, v___x_3751_);
lean_dec(v___x_3751_);
if (v___x_3752_ == 0)
{
lean_dec(v___y_3737_);
lean_dec_ref(v___x_3735_);
return l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3749_);
}
else
{
lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___y_3761_; uint8_t v___y_3762_; 
v___x_3755_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3);
v___x_3756_ = lean_array_to_list(v___x_3735_);
v___x_3757_ = lean_box(0);
v___x_3758_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__22(v___x_3756_, v___x_3757_);
v___x_3759_ = l_Lean_MessageData_ofList(v___x_3758_);
v___x_3760_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3760_, 0, v___x_3755_);
lean_ctor_set(v___x_3760_, 1, v___x_3759_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v___y_3737_, v___x_3760_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3749_);
v___y_3761_ = _res.v0;
v___y_3762_ = _res.v1;
}
if (v___y_3762_ == 0)
{
lean_dec(v___y_3761_);
return l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3749_);
}
else
{
struct lean_results_1 _res = {v___y_3761_, v___y_3762_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3849_; 
lean_dec(v___y_3730_);
lean_dec_ref(v_diseqs_3728_);
lean_dec_ref(v_uppers_3727_);
lean_dec_ref(v_lowers_3726_);
lean_dec_ref(v_dvds_3725_);
lean_dec_ref(v_varsHistory_3724_);
lean_dec_ref(v_vars_3723_);
v_tag_3849_ = 1;
struct lean_results_1 _res = {v___y_3732_, v_tag_3849_};
return _res;
}
}
else
{
uint8_t v_tag_3850_; 
lean_dec_ref(v_diseqs_3728_);
lean_dec_ref(v_uppers_3727_);
lean_dec_ref(v_lowers_3726_);
lean_dec_ref(v_dvds_3725_);
lean_dec_ref(v_varsHistory_3724_);
lean_dec_ref(v_vars_3723_);
v_tag_3850_ = 1;
struct lean_results_1 _res = {v___y_3730_, v_tag_3850_};
return _res;
}
}
else
{
lean_object* v___x_3851_; uint8_t v_tag_3852_; 
lean_dec_ref(v_diseqs_3728_);
lean_dec_ref(v_uppers_3727_);
lean_dec_ref(v_lowers_3726_);
lean_dec_ref(v_dvds_3725_);
lean_dec_ref(v_varsHistory_3724_);
lean_dec_ref(v_vars_3723_);
v___x_3851_ = lean_box(0);
v_tag_3852_ = 0;
struct lean_results_1 _res = {v___x_3851_, v_tag_3852_};
return _res;
}
}
else
{
uint8_t v_tag_3853_; 
v_tag_3853_ = 1;
struct lean_results_1 _res = {v___y_3721_, v_tag_3853_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed(lean_object* v_force_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_, lean_object* v_a_3857_, lean_object* v_a_3858_, lean_object* v_a_3859_, lean_object* v_a_3860_, lean_object* v_a_3861_, lean_object* v_a_3862_, lean_object* v_a_3863_, lean_object* v_a_3864_, lean_object* v_a_3865_){
_start:
{
uint8_t v_force_boxed_3866_; lean_object* v_res_3867_; 
v_force_boxed_3866_ = lean_unbox(v_force_3854_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(v_force_boxed_3866_, v_a_3855_, v_a_3856_, v_a_3857_, v_a_3858_, v_a_3859_, v_a_3860_, v_a_3861_, v_a_3862_, v_a_3863_, v_a_3864_);
v_res_3867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3867_, 0, _res.v0);
}
lean_dec(v_a_3864_);
lean_dec_ref(v_a_3863_);
lean_dec(v_a_3862_);
lean_dec_ref(v_a_3861_);
lean_dec(v_a_3860_);
lean_dec_ref(v_a_3859_);
lean_dec(v_a_3858_);
lean_dec_ref(v_a_3857_);
lean_dec(v_a_3856_);
lean_dec(v_a_3855_);
return v_res_3867_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7(lean_object* v_00_u03b2_3868_, lean_object* v_00_u03c3_3869_, lean_object* v_pm_3870_, lean_object* v_f_3871_){
_start:
{
lean_object* v___x_3872_; 
v___x_3872_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_pm_3870_, v_f_3871_);
return v___x_3872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23(lean_object* v_cls_3873_, lean_object* v_msg_3874_, lean_object* v___y_3875_, lean_object* v___y_3876_, lean_object* v___y_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_, lean_object* v___y_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v_cls_3873_, v_msg_3874_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___boxed(lean_object* v_cls_3888_, lean_object* v_msg_3889_, lean_object* v___y_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_){
_start:
{
lean_object* v_res_3901_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23(v_cls_3888_, v_msg_3889_, v___y_3890_, v___y_3891_, v___y_3892_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_);
v_res_3901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3901_, 0, _res.v0);
}
lean_dec(v___y_3899_);
lean_dec_ref(v___y_3898_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
lean_dec(v___y_3895_);
lean_dec_ref(v___y_3894_);
lean_dec(v___y_3893_);
lean_dec_ref(v___y_3892_);
lean_dec(v___y_3891_);
lean_dec(v___y_3890_);
return v_res_3901_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16___redArg(lean_object* v_pm_3902_, lean_object* v_f_3903_){
_start:
{
lean_object* v___x_3904_; 
v___x_3904_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_3903_, v_pm_3902_);
return v___x_3904_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16(lean_object* v_00_u03b2_3905_, lean_object* v_00_u03c3_3906_, lean_object* v_pm_3907_, lean_object* v_f_3908_){
_start:
{
lean_object* v___x_3909_; 
v___x_3909_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_3908_, v_pm_3907_);
return v___x_3909_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20(lean_object* v_00_u03b1_3910_, lean_object* v_00_u03b2_3911_, lean_object* v_00_u03c3_3912_, lean_object* v_f_3913_, lean_object* v_n_3914_){
_start:
{
lean_object* v___x_3915_; 
v___x_3915_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_3913_, v_n_3914_);
return v___x_3915_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38(lean_object* v_00_u03b1_3916_, lean_object* v_00_u03b2_3917_, lean_object* v_00_u03c3_3918_, lean_object* v_f_3919_, size_t v_sz_3920_, size_t v_i_3921_, lean_object* v_bs_3922_){
_start:
{
lean_object* v___x_3923_; 
v___x_3923_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(v_f_3919_, v_sz_3920_, v_i_3921_, v_bs_3922_);
return v___x_3923_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___boxed(lean_object* v_00_u03b1_3924_, lean_object* v_00_u03b2_3925_, lean_object* v_00_u03c3_3926_, lean_object* v_f_3927_, lean_object* v_sz_3928_, lean_object* v_i_3929_, lean_object* v_bs_3930_){
_start:
{
size_t v_sz_boxed_3931_; size_t v_i_boxed_3932_; lean_object* v_res_3933_; 
v_sz_boxed_3931_ = lean_unbox_usize(v_sz_3928_);
lean_dec(v_sz_3928_);
v_i_boxed_3932_ = lean_unbox_usize(v_i_3929_);
lean_dec(v_i_3929_);
v_res_3933_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38(v_00_u03b1_3924_, v_00_u03b2_3925_, v_00_u03c3_3926_, v_f_3927_, v_sz_boxed_3931_, v_i_boxed_3932_, v_bs_3930_);
return v_res_3933_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39(lean_object* v_00_u03b1_3934_, lean_object* v_00_u03b2_3935_, lean_object* v_f_3936_, lean_object* v_as_3937_){
_start:
{
lean_object* v___x_3938_; 
v___x_3938_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(v_f_3936_, v_as_3937_);
return v___x_3938_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___boxed(lean_object* v_00_u03b1_3939_, lean_object* v_00_u03b2_3940_, lean_object* v_f_3941_, lean_object* v_as_3942_){
_start:
{
lean_object* v_res_3943_; 
v_res_3943_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39(v_00_u03b1_3939_, v_00_u03b2_3940_, v_f_3941_, v_as_3942_);
lean_dec_ref(v_as_3942_);
return v_res_3943_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53(lean_object* v_00_u03b1_3944_, lean_object* v_00_u03b2_3945_, lean_object* v_f_3946_, lean_object* v_as_3947_, lean_object* v_i_3948_, lean_object* v_acc_3949_, lean_object* v_hle_3950_){
_start:
{
lean_object* v___x_3951_; 
v___x_3951_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(v_f_3946_, v_as_3947_, v_i_3948_, v_acc_3949_);
return v___x_3951_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___boxed(lean_object* v_00_u03b1_3952_, lean_object* v_00_u03b2_3953_, lean_object* v_f_3954_, lean_object* v_as_3955_, lean_object* v_i_3956_, lean_object* v_acc_3957_, lean_object* v_hle_3958_){
_start:
{
lean_object* v_res_3959_; 
v_res_3959_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53(v_00_u03b1_3952_, v_00_u03b2_3953_, v_f_3954_, v_as_3955_, v_i_3956_, v_acc_3957_, v_hle_3958_);
lean_dec_ref(v_as_3955_);
return v_res_3959_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_EqCnstr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_EqCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_EqCnstr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_EqCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_DvdCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_LeCnstr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars(builtin);
}
#ifdef __cplusplus
}
#endif
