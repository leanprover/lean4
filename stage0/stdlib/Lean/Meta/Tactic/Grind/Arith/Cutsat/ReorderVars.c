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
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_getGoalStackDepth___redArg(lean_object*);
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
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_le(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(lean_object* v_a_5_, lean_object* v_x_6_, lean_object* v_a_7_){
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
lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v___x_9_);
lean_ctor_set(v___x_12_, 1, v___y_11_);
v___x_13_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_13_, 0, v___x_12_);
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg___boxed(lean_object* v_a_34_, lean_object* v_x_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(v_a_34_, v_x_35_, v_a_36_);
lean_dec(v_x_35_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower(lean_object* v_a_39_, lean_object* v_x_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(v_a_39_, v_x_40_, v_a_41_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___boxed(lean_object* v_a_54_, lean_object* v_x_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower(v_a_54_, v_x_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
lean_dec(v_a_58_);
lean_dec(v_a_57_);
lean_dec(v_x_55_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(lean_object* v_a_69_, lean_object* v_x_70_, lean_object* v_a_71_){
_start:
{
lean_object* v___x_73_; lean_object* v___y_75_; lean_object* v___x_78_; uint8_t v___x_79_; 
v___x_73_ = lean_box(0);
v___x_78_ = lean_array_get_size(v_a_71_);
v___x_79_ = lean_nat_dec_lt(v_x_70_, v___x_78_);
if (v___x_79_ == 0)
{
lean_dec(v_a_69_);
v___y_75_ = v_a_71_;
goto v___jp_74_;
}
else
{
lean_object* v_v_80_; lean_object* v_maxLowerCoeff_81_; lean_object* v_maxUpperCoeff_82_; lean_object* v_maxDvdCoeff_83_; lean_object* v_minCoeff_84_; lean_object* v_penalty_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_97_; 
v_v_80_ = lean_array_fget(v_a_71_, v_x_70_);
v_maxLowerCoeff_81_ = lean_ctor_get(v_v_80_, 0);
v_maxUpperCoeff_82_ = lean_ctor_get(v_v_80_, 1);
v_maxDvdCoeff_83_ = lean_ctor_get(v_v_80_, 2);
v_minCoeff_84_ = lean_ctor_get(v_v_80_, 3);
v_penalty_85_ = lean_ctor_get(v_v_80_, 4);
v_isSharedCheck_97_ = !lean_is_exclusive(v_v_80_);
if (v_isSharedCheck_97_ == 0)
{
v___x_87_ = v_v_80_;
v_isShared_88_ = v_isSharedCheck_97_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_penalty_85_);
lean_inc(v_minCoeff_84_);
lean_inc(v_maxDvdCoeff_83_);
lean_inc(v_maxUpperCoeff_82_);
lean_inc(v_maxLowerCoeff_81_);
lean_dec(v_v_80_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_97_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v_xs_x27_89_; lean_object* v___y_91_; uint8_t v___x_96_; 
v_xs_x27_89_ = lean_array_fset(v_a_71_, v_x_70_, v___x_73_);
v___x_96_ = lean_nat_dec_le(v_a_69_, v_maxUpperCoeff_82_);
if (v___x_96_ == 0)
{
lean_dec(v_maxUpperCoeff_82_);
v___y_91_ = v_a_69_;
goto v___jp_90_;
}
else
{
lean_dec(v_a_69_);
v___y_91_ = v_maxUpperCoeff_82_;
goto v___jp_90_;
}
v___jp_90_:
{
lean_object* v___x_93_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 1, v___y_91_);
v___x_93_ = v___x_87_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v_maxLowerCoeff_81_);
lean_ctor_set(v_reuseFailAlloc_95_, 1, v___y_91_);
lean_ctor_set(v_reuseFailAlloc_95_, 2, v_maxDvdCoeff_83_);
lean_ctor_set(v_reuseFailAlloc_95_, 3, v_minCoeff_84_);
lean_ctor_set(v_reuseFailAlloc_95_, 4, v_penalty_85_);
v___x_93_ = v_reuseFailAlloc_95_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
lean_object* v___x_94_; 
v___x_94_ = lean_array_fset(v_xs_x27_89_, v_x_70_, v___x_93_);
v___y_75_ = v___x_94_;
goto v___jp_74_;
}
}
}
}
v___jp_74_:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_73_);
lean_ctor_set(v___x_76_, 1, v___y_75_);
v___x_77_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
return v___x_77_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg___boxed(lean_object* v_a_98_, lean_object* v_x_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(v_a_98_, v_x_99_, v_a_100_);
lean_dec(v_x_99_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper(lean_object* v_a_103_, lean_object* v_x_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
lean_object* v___x_117_; 
v___x_117_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(v_a_103_, v_x_104_, v_a_105_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___boxed(lean_object* v_a_118_, lean_object* v_x_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper(v_a_118_, v_x_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
lean_dec(v_a_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
lean_dec(v_a_124_);
lean_dec_ref(v_a_123_);
lean_dec(v_a_122_);
lean_dec(v_a_121_);
lean_dec(v_x_119_);
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(lean_object* v_a_133_, lean_object* v_x_134_, lean_object* v_a_135_){
_start:
{
lean_object* v___x_137_; lean_object* v___y_139_; lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_137_ = lean_box(0);
v___x_142_ = lean_array_get_size(v_a_135_);
v___x_143_ = lean_nat_dec_lt(v_x_134_, v___x_142_);
if (v___x_143_ == 0)
{
lean_dec(v_a_133_);
v___y_139_ = v_a_135_;
goto v___jp_138_;
}
else
{
lean_object* v_v_144_; lean_object* v_maxLowerCoeff_145_; lean_object* v_maxUpperCoeff_146_; lean_object* v_maxDvdCoeff_147_; lean_object* v_minCoeff_148_; lean_object* v_penalty_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_163_; 
v_v_144_ = lean_array_fget(v_a_135_, v_x_134_);
v_maxLowerCoeff_145_ = lean_ctor_get(v_v_144_, 0);
v_maxUpperCoeff_146_ = lean_ctor_get(v_v_144_, 1);
v_maxDvdCoeff_147_ = lean_ctor_get(v_v_144_, 2);
v_minCoeff_148_ = lean_ctor_get(v_v_144_, 3);
v_penalty_149_ = lean_ctor_get(v_v_144_, 4);
v_isSharedCheck_163_ = !lean_is_exclusive(v_v_144_);
if (v_isSharedCheck_163_ == 0)
{
v___x_151_ = v_v_144_;
v_isShared_152_ = v_isSharedCheck_163_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_penalty_149_);
lean_inc(v_minCoeff_148_);
lean_inc(v_maxDvdCoeff_147_);
lean_inc(v_maxUpperCoeff_146_);
lean_inc(v_maxLowerCoeff_145_);
lean_dec(v_v_144_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_163_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v_xs_x27_153_; lean_object* v___y_155_; lean_object* v___x_160_; uint8_t v___x_161_; 
v_xs_x27_153_ = lean_array_fset(v_a_135_, v_x_134_, v___x_137_);
v___x_160_ = lean_unsigned_to_nat(0u);
v___x_161_ = lean_nat_dec_eq(v_minCoeff_148_, v___x_160_);
if (v___x_161_ == 0)
{
uint8_t v___x_162_; 
v___x_162_ = lean_nat_dec_le(v_a_133_, v_minCoeff_148_);
if (v___x_162_ == 0)
{
lean_dec(v_a_133_);
v___y_155_ = v_minCoeff_148_;
goto v___jp_154_;
}
else
{
lean_dec(v_minCoeff_148_);
v___y_155_ = v_a_133_;
goto v___jp_154_;
}
}
else
{
lean_dec(v_minCoeff_148_);
v___y_155_ = v_a_133_;
goto v___jp_154_;
}
v___jp_154_:
{
lean_object* v___x_157_; 
if (v_isShared_152_ == 0)
{
lean_ctor_set(v___x_151_, 3, v___y_155_);
v___x_157_ = v___x_151_;
goto v_reusejp_156_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_maxLowerCoeff_145_);
lean_ctor_set(v_reuseFailAlloc_159_, 1, v_maxUpperCoeff_146_);
lean_ctor_set(v_reuseFailAlloc_159_, 2, v_maxDvdCoeff_147_);
lean_ctor_set(v_reuseFailAlloc_159_, 3, v___y_155_);
lean_ctor_set(v_reuseFailAlloc_159_, 4, v_penalty_149_);
v___x_157_ = v_reuseFailAlloc_159_;
goto v_reusejp_156_;
}
v_reusejp_156_:
{
lean_object* v___x_158_; 
v___x_158_ = lean_array_fset(v_xs_x27_153_, v_x_134_, v___x_157_);
v___y_139_ = v___x_158_;
goto v___jp_138_;
}
}
}
}
v___jp_138_:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_137_);
lean_ctor_set(v___x_140_, 1, v___y_139_);
v___x_141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
return v___x_141_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg___boxed(lean_object* v_a_164_, lean_object* v_x_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(v_a_164_, v_x_165_, v_a_166_);
lean_dec(v_x_165_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin(lean_object* v_a_169_, lean_object* v_x_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(v_a_169_, v_x_170_, v_a_171_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___boxed(lean_object* v_a_184_, lean_object* v_x_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin(v_a_184_, v_x_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
lean_dec(v_a_194_);
lean_dec_ref(v_a_193_);
lean_dec(v_a_192_);
lean_dec_ref(v_a_191_);
lean_dec(v_a_190_);
lean_dec_ref(v_a_189_);
lean_dec(v_a_188_);
lean_dec(v_a_187_);
lean_dec(v_x_185_);
return v_res_198_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_unsigned_to_nat(0u);
v___x_200_ = lean_nat_to_int(v___x_199_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(lean_object* v_a_201_, lean_object* v_x_202_, lean_object* v_a_203_){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v_a_207_; lean_object* v_snd_208_; lean_object* v___x_209_; uint8_t v___x_210_; 
v___x_205_ = lean_nat_abs(v_a_201_);
lean_inc(v___x_205_);
v___x_206_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateMin___redArg(v___x_205_, v_x_202_, v_a_203_);
v_a_207_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_a_207_);
lean_dec_ref(v___x_206_);
v_snd_208_ = lean_ctor_get(v_a_207_, 1);
lean_inc(v_snd_208_);
lean_dec(v_a_207_);
v___x_209_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___closed__0);
v___x_210_ = lean_int_dec_lt(v_a_201_, v___x_209_);
if (v___x_210_ == 0)
{
lean_object* v___x_211_; 
v___x_211_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateUpper___redArg(v___x_205_, v_x_202_, v_snd_208_);
return v___x_211_;
}
else
{
lean_object* v___x_212_; 
v___x_212_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateLower___redArg(v___x_205_, v_x_202_, v_snd_208_);
return v___x_212_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg___boxed(lean_object* v_a_213_, lean_object* v_x_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(v_a_213_, v_x_214_, v_a_215_);
lean_dec(v_x_214_);
lean_dec(v_a_213_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff(lean_object* v_a_218_, lean_object* v_x_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(v_a_218_, v_x_219_, v_a_220_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___boxed(lean_object* v_a_233_, lean_object* v_x_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff(v_a_233_, v_x_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_);
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec(v_a_243_);
lean_dec_ref(v_a_242_);
lean_dec(v_a_241_);
lean_dec_ref(v_a_240_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec(v_a_236_);
lean_dec(v_x_234_);
lean_dec(v_a_233_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(lean_object* v_a_248_, lean_object* v_x_249_, lean_object* v_a_250_){
_start:
{
lean_object* v___x_252_; lean_object* v___y_254_; lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_252_ = lean_box(0);
v___x_257_ = lean_array_get_size(v_a_250_);
v___x_258_ = lean_nat_dec_lt(v_x_249_, v___x_257_);
if (v___x_258_ == 0)
{
lean_dec(v_a_248_);
v___y_254_ = v_a_250_;
goto v___jp_253_;
}
else
{
lean_object* v_v_259_; lean_object* v_maxLowerCoeff_260_; lean_object* v_maxUpperCoeff_261_; lean_object* v_maxDvdCoeff_262_; lean_object* v_minCoeff_263_; lean_object* v_penalty_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_276_; 
v_v_259_ = lean_array_fget(v_a_250_, v_x_249_);
v_maxLowerCoeff_260_ = lean_ctor_get(v_v_259_, 0);
v_maxUpperCoeff_261_ = lean_ctor_get(v_v_259_, 1);
v_maxDvdCoeff_262_ = lean_ctor_get(v_v_259_, 2);
v_minCoeff_263_ = lean_ctor_get(v_v_259_, 3);
v_penalty_264_ = lean_ctor_get(v_v_259_, 4);
v_isSharedCheck_276_ = !lean_is_exclusive(v_v_259_);
if (v_isSharedCheck_276_ == 0)
{
v___x_266_ = v_v_259_;
v_isShared_267_ = v_isSharedCheck_276_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_penalty_264_);
lean_inc(v_minCoeff_263_);
lean_inc(v_maxDvdCoeff_262_);
lean_inc(v_maxUpperCoeff_261_);
lean_inc(v_maxLowerCoeff_260_);
lean_dec(v_v_259_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_276_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
lean_object* v_xs_x27_268_; lean_object* v___y_270_; uint8_t v___x_275_; 
v_xs_x27_268_ = lean_array_fset(v_a_250_, v_x_249_, v___x_252_);
v___x_275_ = lean_nat_dec_le(v_a_248_, v_maxDvdCoeff_262_);
if (v___x_275_ == 0)
{
lean_dec(v_maxDvdCoeff_262_);
v___y_270_ = v_a_248_;
goto v___jp_269_;
}
else
{
lean_dec(v_a_248_);
v___y_270_ = v_maxDvdCoeff_262_;
goto v___jp_269_;
}
v___jp_269_:
{
lean_object* v___x_272_; 
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 2, v___y_270_);
v___x_272_ = v___x_266_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v_maxLowerCoeff_260_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_maxUpperCoeff_261_);
lean_ctor_set(v_reuseFailAlloc_274_, 2, v___y_270_);
lean_ctor_set(v_reuseFailAlloc_274_, 3, v_minCoeff_263_);
lean_ctor_set(v_reuseFailAlloc_274_, 4, v_penalty_264_);
v___x_272_ = v_reuseFailAlloc_274_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
lean_object* v___x_273_; 
v___x_273_ = lean_array_fset(v_xs_x27_268_, v_x_249_, v___x_272_);
v___y_254_ = v___x_273_;
goto v___jp_253_;
}
}
}
}
v___jp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_255_, 0, v___x_252_);
lean_ctor_set(v___x_255_, 1, v___y_254_);
v___x_256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_256_, 0, v___x_255_);
return v___x_256_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg___boxed(lean_object* v_a_277_, lean_object* v_x_278_, lean_object* v_a_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(v_a_277_, v_x_278_, v_a_279_);
lean_dec(v_x_278_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd(lean_object* v_a_282_, lean_object* v_x_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(v_a_282_, v_x_283_, v_a_284_);
return v___x_296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___boxed(lean_object* v_a_297_, lean_object* v_x_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd(v_a_297_, v_x_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_);
lean_dec(v_a_309_);
lean_dec_ref(v_a_308_);
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
lean_dec(v_a_305_);
lean_dec_ref(v_a_304_);
lean_dec(v_a_303_);
lean_dec_ref(v_a_302_);
lean_dec(v_a_301_);
lean_dec(v_a_300_);
lean_dec(v_x_298_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
if (lean_ptr_tag(v_a_312_) == 0)
{
lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_323_; 
v_isSharedCheck_323_ = !lean_is_exclusive(v_a_312_);
if (v_isSharedCheck_323_ == 0)
{
lean_object* v_unused_324_; 
v_unused_324_ = lean_ctor_get(v_a_312_, 0);
lean_dec(v_unused_324_);
v___x_316_ = v_a_312_;
v_isShared_317_ = v_isSharedCheck_323_;
goto v_resetjp_315_;
}
else
{
lean_dec(v_a_312_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_323_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_321_; 
v___x_318_ = lean_box(0);
v___x_319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
lean_ctor_set(v___x_319_, 1, v_a_313_);
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 0, v___x_319_);
v___x_321_ = v___x_316_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_319_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
else
{
lean_object* v_k_325_; lean_object* v_v_326_; lean_object* v_p_327_; lean_object* v___x_328_; lean_object* v_a_329_; lean_object* v_snd_330_; 
v_k_325_ = lean_ctor_get(v_a_312_, 0);
lean_inc(v_k_325_);
v_v_326_ = lean_ctor_get(v_a_312_, 1);
lean_inc(v_v_326_);
v_p_327_ = lean_ctor_get(v_a_312_, 2);
lean_inc_ref(v_p_327_);
lean_dec_ref_known(v_a_312_, 3);
v___x_328_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateVarCoeff___redArg(v_k_325_, v_v_326_, v_a_313_);
lean_dec(v_v_326_);
lean_dec(v_k_325_);
v_a_329_ = lean_ctor_get(v___x_328_, 0);
lean_inc(v_a_329_);
lean_dec_ref(v___x_328_);
v_snd_330_ = lean_ctor_get(v_a_329_, 1);
lean_inc(v_snd_330_);
lean_dec(v_a_329_);
v_a_312_ = v_p_327_;
v_a_313_ = v_snd_330_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg___boxed(lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_a_332_, v_a_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly(lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_a_336_, v_a_337_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___boxed(lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly(v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_);
lean_dec(v_a_361_);
lean_dec_ref(v_a_360_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec(v_a_355_);
lean_dec_ref(v_a_354_);
lean_dec(v_a_353_);
lean_dec(v_a_352_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(lean_object* v_keys_364_, lean_object* v_vals_365_, lean_object* v_k_366_, lean_object* v_miss_367_, size_t v_i_368_){
_start:
{
size_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = lean_array_size(v_keys_364_);
v___x_370_ = lean_usize_dec_lt(v_i_368_, v___x_369_);
if (v___x_370_ == 0)
{
lean_inc(v_miss_367_);
return v_miss_367_;
}
else
{
lean_object* v_key_371_; size_t v___x_372_; size_t v___x_373_; uint8_t v___x_374_; 
v_key_371_ = lean_array_uget_borrowed(v_keys_364_, v_i_368_);
v___x_372_ = lean_ptr_addr(v_k_366_);
v___x_373_ = lean_ptr_addr(v_key_371_);
v___x_374_ = lean_usize_dec_eq(v___x_372_, v___x_373_);
if (v___x_374_ == 0)
{
size_t v___x_375_; size_t v___x_376_; 
v___x_375_ = ((size_t)1ULL);
v___x_376_ = lean_usize_add(v_i_368_, v___x_375_);
v_i_368_ = v___x_376_;
goto _start;
}
else
{
lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_378_ = lean_array_uget_borrowed(v_vals_365_, v_i_368_);
lean_inc(v___x_378_);
v___x_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
return v___x_379_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg___boxed(lean_object* v_keys_380_, lean_object* v_vals_381_, lean_object* v_k_382_, lean_object* v_miss_383_, lean_object* v_i_384_){
_start:
{
size_t v_i_boxed_385_; lean_object* v_res_386_; 
v_i_boxed_385_ = lean_unbox_usize(v_i_384_);
lean_dec(v_i_384_);
v_res_386_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_keys_380_, v_vals_381_, v_k_382_, v_miss_383_, v_i_boxed_385_);
lean_dec(v_miss_383_);
lean_dec_ref(v_k_382_);
lean_dec_ref(v_vals_381_);
lean_dec_ref(v_keys_380_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(lean_object* v_x_387_, size_t v_x_388_, lean_object* v_x_389_){
_start:
{
if (lean_ptr_tag(v_x_387_) == 0)
{
lean_object* v_es_390_; lean_object* v___x_391_; size_t v___x_392_; size_t v___x_393_; lean_object* v_j_394_; lean_object* v___x_395_; 
v_es_390_ = lean_ctor_get(v_x_387_, 0);
v___x_391_ = lean_box(2);
v___x_392_ = ((size_t)31ULL);
v___x_393_ = lean_usize_land(v_x_388_, v___x_392_);
v_j_394_ = lean_usize_to_nat(v___x_393_);
v___x_395_ = lean_array_get_borrowed(v___x_391_, v_es_390_, v_j_394_);
lean_dec(v_j_394_);
switch(lean_obj_tag(v___x_395_))
{
case 0:
{
lean_object* v_key_396_; lean_object* v_val_397_; size_t v___x_398_; size_t v___x_399_; uint8_t v___x_400_; 
v_key_396_ = lean_ctor_get(v___x_395_, 0);
v_val_397_ = lean_ctor_get(v___x_395_, 1);
v___x_398_ = lean_ptr_addr(v_x_389_);
v___x_399_ = lean_ptr_addr(v_key_396_);
v___x_400_ = lean_usize_dec_eq(v___x_398_, v___x_399_);
if (v___x_400_ == 0)
{
lean_object* v___x_401_; 
v___x_401_ = lean_box(0);
return v___x_401_;
}
else
{
lean_object* v___x_402_; 
lean_inc(v_val_397_);
v___x_402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_402_, 0, v_val_397_);
return v___x_402_;
}
}
case 1:
{
lean_object* v_node_403_; size_t v___x_404_; size_t v___x_405_; 
v_node_403_ = lean_ctor_get(v___x_395_, 0);
v___x_404_ = ((size_t)5ULL);
v___x_405_ = lean_usize_shift_right(v_x_388_, v___x_404_);
v_x_387_ = v_node_403_;
v_x_388_ = v___x_405_;
goto _start;
}
case 2:
{
lean_object* v___x_407_; 
v___x_407_ = lean_box(0);
return v___x_407_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_408_; lean_object* v_vs_409_; lean_object* v___x_410_; size_t v_i_411_; lean_object* v___x_412_; 
v_ks_408_ = lean_ctor_get(v_x_387_, 0);
v_vs_409_ = lean_ctor_get(v_x_387_, 1);
v___x_410_ = lean_box(0);
v_i_411_ = ((size_t)0ULL);
v___x_412_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_ks_408_, v_vs_409_, v_x_389_, v___x_410_, v_i_411_);
return v___x_412_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg___boxed(lean_object* v_x_413_, lean_object* v_x_414_, lean_object* v_x_415_){
_start:
{
size_t v_x_30941__boxed_416_; lean_object* v_res_417_; 
v_x_30941__boxed_416_ = lean_unbox_usize(v_x_414_);
lean_dec(v_x_414_);
v_res_417_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_413_, v_x_30941__boxed_416_, v_x_415_);
lean_dec_ref(v_x_415_);
lean_dec_ref(v_x_413_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(lean_object* v_x_418_, lean_object* v_x_419_){
_start:
{
size_t v___x_420_; size_t v___x_421_; size_t v___x_422_; uint64_t v___x_423_; size_t v___x_424_; lean_object* v___x_425_; 
v___x_420_ = lean_ptr_addr(v_x_419_);
v___x_421_ = ((size_t)3ULL);
v___x_422_ = lean_usize_shift_right(v___x_420_, v___x_421_);
v___x_423_ = lean_usize_to_uint64(v___x_422_);
v___x_424_ = lean_uint64_to_usize(v___x_423_);
v___x_425_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_418_, v___x_424_, v_x_419_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg___boxed(lean_object* v_x_426_, lean_object* v_x_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_x_426_, v_x_427_);
lean_dec_ref(v_x_427_);
lean_dec_ref(v_x_426_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(lean_object* v_as_432_, size_t v_sz_433_, size_t v_i_434_, lean_object* v_b_435_, lean_object* v___y_436_){
_start:
{
uint8_t v___x_438_; 
v___x_438_ = lean_usize_dec_lt(v_i_434_, v_sz_433_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_439_, 0, v_b_435_);
lean_ctor_set(v___x_439_, 1, v___y_436_);
v___x_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
return v___x_440_;
}
else
{
lean_object* v_a_441_; lean_object* v_p_442_; lean_object* v___x_443_; 
lean_dec_ref(v_b_435_);
v_a_441_ = lean_array_uget_borrowed(v_as_432_, v_i_434_);
v_p_442_ = lean_ctor_get(v_a_441_, 0);
lean_inc_ref(v_p_442_);
v___x_443_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_442_, v___y_436_);
if (lean_ptr_tag(v___x_443_) == 0)
{
lean_object* v_a_444_; lean_object* v_snd_445_; lean_object* v___x_446_; size_t v___x_447_; size_t v___x_448_; 
v_a_444_ = lean_ctor_get(v___x_443_, 0);
lean_inc(v_a_444_);
lean_dec_ref_known(v___x_443_, 1);
v_snd_445_ = lean_ctor_get(v_a_444_, 1);
lean_inc(v_snd_445_);
lean_dec(v_a_444_);
v___x_446_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_447_ = ((size_t)1ULL);
v___x_448_ = lean_usize_add(v_i_434_, v___x_447_);
v_i_434_ = v___x_448_;
v_b_435_ = v___x_446_;
v___y_436_ = v_snd_445_;
goto _start;
}
else
{
lean_object* v_a_450_; lean_object* v___x_452_; uint8_t v_isShared_453_; uint8_t v_isSharedCheck_457_; 
v_a_450_ = lean_ctor_get(v___x_443_, 0);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_443_);
if (v_isSharedCheck_457_ == 0)
{
v___x_452_ = v___x_443_;
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
else
{
lean_inc(v_a_450_);
lean_dec(v___x_443_);
v___x_452_ = lean_box(0);
v_isShared_453_ = v_isSharedCheck_457_;
goto v_resetjp_451_;
}
v_resetjp_451_:
{
lean_object* v___x_455_; 
if (v_isShared_453_ == 0)
{
v___x_455_ = v___x_452_;
goto v_reusejp_454_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_a_450_);
v___x_455_ = v_reuseFailAlloc_456_;
goto v_reusejp_454_;
}
v_reusejp_454_:
{
return v___x_455_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_as_458_, lean_object* v_sz_459_, lean_object* v_i_460_, lean_object* v_b_461_, lean_object* v___y_462_, lean_object* v___y_463_){
_start:
{
size_t v_sz_boxed_464_; size_t v_i_boxed_465_; lean_object* v_res_466_; 
v_sz_boxed_464_ = lean_unbox_usize(v_sz_459_);
lean_dec(v_sz_459_);
v_i_boxed_465_ = lean_unbox_usize(v_i_460_);
lean_dec(v_i_460_);
v_res_466_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_458_, v_sz_boxed_464_, v_i_boxed_465_, v_b_461_, v___y_462_);
lean_dec_ref(v_as_458_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(lean_object* v_as_467_, size_t v_sz_468_, size_t v_i_469_, lean_object* v_b_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
uint8_t v___x_483_; 
v___x_483_ = lean_usize_dec_lt(v_i_469_, v_sz_468_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_484_, 0, v_b_470_);
lean_ctor_set(v___x_484_, 1, v___y_471_);
v___x_485_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_485_, 0, v___x_484_);
return v___x_485_;
}
else
{
lean_object* v_a_486_; lean_object* v_p_487_; lean_object* v___x_488_; 
lean_dec_ref(v_b_470_);
v_a_486_ = lean_array_uget_borrowed(v_as_467_, v_i_469_);
v_p_487_ = lean_ctor_get(v_a_486_, 0);
lean_inc_ref(v_p_487_);
v___x_488_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_487_, v___y_471_);
if (lean_ptr_tag(v___x_488_) == 0)
{
lean_object* v_a_489_; lean_object* v_snd_490_; lean_object* v___x_491_; size_t v___x_492_; size_t v___x_493_; lean_object* v___x_494_; 
v_a_489_ = lean_ctor_get(v___x_488_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_488_, 1);
v_snd_490_ = lean_ctor_get(v_a_489_, 1);
lean_inc(v_snd_490_);
lean_dec(v_a_489_);
v___x_491_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_492_ = ((size_t)1ULL);
v___x_493_ = lean_usize_add(v_i_469_, v___x_492_);
v___x_494_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_467_, v_sz_468_, v___x_493_, v___x_491_, v_snd_490_);
return v___x_494_;
}
else
{
lean_object* v_a_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_502_; 
v_a_495_ = lean_ctor_get(v___x_488_, 0);
v_isSharedCheck_502_ = !lean_is_exclusive(v___x_488_);
if (v_isSharedCheck_502_ == 0)
{
v___x_497_ = v___x_488_;
v_isShared_498_ = v_isSharedCheck_502_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_a_495_);
lean_dec(v___x_488_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_502_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_500_; 
if (v_isShared_498_ == 0)
{
v___x_500_ = v___x_497_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_a_495_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
return v___x_500_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1___boxed(lean_object* v_as_503_, lean_object* v_sz_504_, lean_object* v_i_505_, lean_object* v_b_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
size_t v_sz_boxed_519_; size_t v_i_boxed_520_; lean_object* v_res_521_; 
v_sz_boxed_519_ = lean_unbox_usize(v_sz_504_);
lean_dec(v_sz_504_);
v_i_boxed_520_ = lean_unbox_usize(v_i_505_);
lean_dec(v_i_505_);
v_res_521_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(v_as_503_, v_sz_boxed_519_, v_i_boxed_520_, v_b_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec(v___y_508_);
lean_dec_ref(v_as_503_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(lean_object* v_as_525_, size_t v_sz_526_, size_t v_i_527_, lean_object* v_b_528_, lean_object* v___y_529_){
_start:
{
uint8_t v___x_531_; 
v___x_531_ = lean_usize_dec_lt(v_i_527_, v_sz_526_);
if (v___x_531_ == 0)
{
lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_532_, 0, v_b_528_);
lean_ctor_set(v___x_532_, 1, v___y_529_);
v___x_533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_533_, 0, v___x_532_);
return v___x_533_;
}
else
{
lean_object* v_a_534_; lean_object* v_p_535_; lean_object* v___x_536_; 
lean_dec_ref(v_b_528_);
v_a_534_ = lean_array_uget_borrowed(v_as_525_, v_i_527_);
v_p_535_ = lean_ctor_get(v_a_534_, 0);
lean_inc_ref(v_p_535_);
v___x_536_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_535_, v___y_529_);
if (lean_ptr_tag(v___x_536_) == 0)
{
lean_object* v_a_537_; lean_object* v_snd_538_; lean_object* v___x_539_; size_t v___x_540_; size_t v___x_541_; 
v_a_537_ = lean_ctor_get(v___x_536_, 0);
lean_inc(v_a_537_);
lean_dec_ref_known(v___x_536_, 1);
v_snd_538_ = lean_ctor_get(v_a_537_, 1);
lean_inc(v_snd_538_);
lean_dec(v_a_537_);
v___x_539_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0));
v___x_540_ = ((size_t)1ULL);
v___x_541_ = lean_usize_add(v_i_527_, v___x_540_);
v_i_527_ = v___x_541_;
v_b_528_ = v___x_539_;
v___y_529_ = v_snd_538_;
goto _start;
}
else
{
lean_object* v_a_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_550_; 
v_a_543_ = lean_ctor_get(v___x_536_, 0);
v_isSharedCheck_550_ = !lean_is_exclusive(v___x_536_);
if (v_isSharedCheck_550_ == 0)
{
v___x_545_ = v___x_536_;
v_isShared_546_ = v_isSharedCheck_550_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_a_543_);
lean_dec(v___x_536_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_550_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v___x_548_; 
if (v_isShared_546_ == 0)
{
v___x_548_ = v___x_545_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_a_543_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
return v___x_548_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_551_, lean_object* v_sz_552_, lean_object* v_i_553_, lean_object* v_b_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
size_t v_sz_boxed_557_; size_t v_i_boxed_558_; lean_object* v_res_559_; 
v_sz_boxed_557_ = lean_unbox_usize(v_sz_552_);
lean_dec(v_sz_552_);
v_i_boxed_558_ = lean_unbox_usize(v_i_553_);
lean_dec(v_i_553_);
v_res_559_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_551_, v_sz_boxed_557_, v_i_boxed_558_, v_b_554_, v___y_555_);
lean_dec_ref(v_as_551_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(lean_object* v_as_560_, size_t v_sz_561_, size_t v_i_562_, lean_object* v_b_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
uint8_t v___x_576_; 
v___x_576_ = lean_usize_dec_lt(v_i_562_, v_sz_561_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_577_, 0, v_b_563_);
lean_ctor_set(v___x_577_, 1, v___y_564_);
v___x_578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
return v___x_578_;
}
else
{
lean_object* v_a_579_; lean_object* v_p_580_; lean_object* v___x_581_; 
lean_dec_ref(v_b_563_);
v_a_579_ = lean_array_uget_borrowed(v_as_560_, v_i_562_);
v_p_580_ = lean_ctor_get(v_a_579_, 0);
lean_inc_ref(v_p_580_);
v___x_581_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_580_, v___y_564_);
if (lean_ptr_tag(v___x_581_) == 0)
{
lean_object* v_a_582_; lean_object* v_snd_583_; lean_object* v___x_584_; size_t v___x_585_; size_t v___x_586_; lean_object* v___x_587_; 
v_a_582_ = lean_ctor_get(v___x_581_, 0);
lean_inc(v_a_582_);
lean_dec_ref_known(v___x_581_, 1);
v_snd_583_ = lean_ctor_get(v_a_582_, 1);
lean_inc(v_snd_583_);
lean_dec(v_a_582_);
v___x_584_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0));
v___x_585_ = ((size_t)1ULL);
v___x_586_ = lean_usize_add(v_i_562_, v___x_585_);
v___x_587_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_560_, v_sz_561_, v___x_586_, v___x_584_, v_snd_583_);
return v___x_587_;
}
else
{
lean_object* v_a_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_595_; 
v_a_588_ = lean_ctor_get(v___x_581_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_581_);
if (v_isSharedCheck_595_ == 0)
{
v___x_590_ = v___x_581_;
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_a_588_);
lean_dec(v___x_581_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_593_; 
if (v_isShared_591_ == 0)
{
v___x_593_ = v___x_590_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_a_588_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2___boxed(lean_object* v_as_596_, lean_object* v_sz_597_, lean_object* v_i_598_, lean_object* v_b_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
size_t v_sz_boxed_612_; size_t v_i_boxed_613_; lean_object* v_res_614_; 
v_sz_boxed_612_ = lean_unbox_usize(v_sz_597_);
lean_dec(v_sz_597_);
v_i_boxed_613_ = lean_unbox_usize(v_i_598_);
lean_dec(v_i_598_);
v_res_614_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(v_as_596_, v_sz_boxed_612_, v_i_boxed_613_, v_b_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
lean_dec(v___y_606_);
lean_dec_ref(v___y_605_);
lean_dec(v___y_604_);
lean_dec_ref(v___y_603_);
lean_dec(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v_as_596_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(lean_object* v_init_615_, lean_object* v_n_616_, lean_object* v_b_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
if (lean_ptr_tag(v_n_616_) == 0)
{
lean_object* v_cs_630_; lean_object* v___x_631_; lean_object* v___x_632_; size_t v_sz_633_; size_t v___x_634_; lean_object* v___x_635_; 
v_cs_630_ = lean_ctor_get(v_n_616_, 0);
v___x_631_ = lean_box(0);
v___x_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v_b_617_);
v_sz_633_ = lean_array_size(v_cs_630_);
v___x_634_ = ((size_t)0ULL);
v___x_635_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(v_init_615_, v_cs_630_, v_sz_633_, v___x_634_, v___x_632_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
if (lean_ptr_tag(v___x_635_) == 0)
{
lean_object* v_a_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_670_; 
v_a_636_ = lean_ctor_get(v___x_635_, 0);
v_isSharedCheck_670_ = !lean_is_exclusive(v___x_635_);
if (v_isSharedCheck_670_ == 0)
{
v___x_638_ = v___x_635_;
v_isShared_639_ = v_isSharedCheck_670_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_a_636_);
lean_dec(v___x_635_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_670_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v_fst_640_; lean_object* v_fst_641_; 
v_fst_640_ = lean_ctor_get(v_a_636_, 0);
lean_inc(v_fst_640_);
v_fst_641_ = lean_ctor_get(v_fst_640_, 0);
if (!lean_is_scalar(v_fst_641_))
{
lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_667_; 
lean_inc_ref(v_fst_641_);
v_isSharedCheck_667_ = !lean_is_exclusive(v_fst_640_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; lean_object* v_unused_669_; 
v_unused_668_ = lean_ctor_get(v_fst_640_, 1);
lean_dec(v_unused_668_);
v_unused_669_ = lean_ctor_get(v_fst_640_, 0);
lean_dec(v_unused_669_);
v___x_657_ = v_fst_640_;
v_isShared_658_ = v_isSharedCheck_667_;
goto v_resetjp_656_;
}
else
{
lean_dec(v_fst_640_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_667_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v_snd_659_; lean_object* v_val_660_; lean_object* v___x_662_; 
v_snd_659_ = lean_ctor_get(v_a_636_, 1);
lean_inc(v_snd_659_);
lean_dec(v_a_636_);
v_val_660_ = lean_ctor_get(v_fst_641_, 0);
lean_inc(v_val_660_);
lean_dec_ref_known(v_fst_641_, 1);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 1, v_snd_659_);
lean_ctor_set(v___x_657_, 0, v_val_660_);
v___x_662_ = v___x_657_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_val_660_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v_snd_659_);
v___x_662_ = v_reuseFailAlloc_666_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_664_; 
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 0, v___x_662_);
v___x_664_ = v___x_638_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_662_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
else
{
lean_object* v_snd_642_; lean_object* v_snd_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_654_; 
v_snd_642_ = lean_ctor_get(v_a_636_, 1);
lean_inc(v_snd_642_);
lean_dec(v_a_636_);
v_snd_643_ = lean_ctor_get(v_fst_640_, 1);
v_isSharedCheck_654_ = !lean_is_exclusive(v_fst_640_);
if (v_isSharedCheck_654_ == 0)
{
lean_object* v_unused_655_; 
v_unused_655_ = lean_ctor_get(v_fst_640_, 0);
lean_dec(v_unused_655_);
v___x_645_ = v_fst_640_;
v_isShared_646_ = v_isSharedCheck_654_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_snd_643_);
lean_dec(v_fst_640_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_654_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___x_647_; lean_object* v___x_649_; 
v___x_647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_647_, 0, v_snd_643_);
if (v_isShared_646_ == 0)
{
lean_ctor_set(v___x_645_, 1, v_snd_642_);
lean_ctor_set(v___x_645_, 0, v___x_647_);
v___x_649_ = v___x_645_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_647_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_snd_642_);
v___x_649_ = v_reuseFailAlloc_653_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
lean_object* v___x_651_; 
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 0, v___x_649_);
v___x_651_ = v___x_638_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
}
}
}
}
else
{
lean_object* v_a_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_678_; 
v_a_671_ = lean_ctor_get(v___x_635_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v___x_635_);
if (v_isSharedCheck_678_ == 0)
{
v___x_673_ = v___x_635_;
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_a_671_);
lean_dec(v___x_635_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v___x_676_; 
if (v_isShared_674_ == 0)
{
v___x_676_ = v___x_673_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_a_671_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
}
else
{
lean_object* v_vs_679_; lean_object* v___x_680_; lean_object* v___x_681_; size_t v_sz_682_; size_t v___x_683_; lean_object* v___x_684_; 
v_vs_679_ = lean_ctor_get(v_n_616_, 0);
v___x_680_ = lean_box(0);
v___x_681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
lean_ctor_set(v___x_681_, 1, v_b_617_);
v_sz_682_ = lean_array_size(v_vs_679_);
v___x_683_ = ((size_t)0ULL);
v___x_684_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(v_vs_679_, v_sz_682_, v___x_683_, v___x_681_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
if (lean_ptr_tag(v___x_684_) == 0)
{
lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_719_; 
v_a_685_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_719_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_719_ == 0)
{
v___x_687_ = v___x_684_;
v_isShared_688_ = v_isSharedCheck_719_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_dec(v___x_684_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_719_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v_fst_689_; lean_object* v_fst_690_; 
v_fst_689_ = lean_ctor_get(v_a_685_, 0);
lean_inc(v_fst_689_);
v_fst_690_ = lean_ctor_get(v_fst_689_, 0);
if (!lean_is_scalar(v_fst_690_))
{
lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_716_; 
lean_inc_ref(v_fst_690_);
v_isSharedCheck_716_ = !lean_is_exclusive(v_fst_689_);
if (v_isSharedCheck_716_ == 0)
{
lean_object* v_unused_717_; lean_object* v_unused_718_; 
v_unused_717_ = lean_ctor_get(v_fst_689_, 1);
lean_dec(v_unused_717_);
v_unused_718_ = lean_ctor_get(v_fst_689_, 0);
lean_dec(v_unused_718_);
v___x_706_ = v_fst_689_;
v_isShared_707_ = v_isSharedCheck_716_;
goto v_resetjp_705_;
}
else
{
lean_dec(v_fst_689_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_716_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v_snd_708_; lean_object* v_val_709_; lean_object* v___x_711_; 
v_snd_708_ = lean_ctor_get(v_a_685_, 1);
lean_inc(v_snd_708_);
lean_dec(v_a_685_);
v_val_709_ = lean_ctor_get(v_fst_690_, 0);
lean_inc(v_val_709_);
lean_dec_ref_known(v_fst_690_, 1);
if (v_isShared_707_ == 0)
{
lean_ctor_set(v___x_706_, 1, v_snd_708_);
lean_ctor_set(v___x_706_, 0, v_val_709_);
v___x_711_ = v___x_706_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_val_709_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_snd_708_);
v___x_711_ = v_reuseFailAlloc_715_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
lean_object* v___x_713_; 
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_711_);
v___x_713_ = v___x_687_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v___x_711_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
}
else
{
lean_object* v_snd_691_; lean_object* v_snd_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_703_; 
v_snd_691_ = lean_ctor_get(v_a_685_, 1);
lean_inc(v_snd_691_);
lean_dec(v_a_685_);
v_snd_692_ = lean_ctor_get(v_fst_689_, 1);
v_isSharedCheck_703_ = !lean_is_exclusive(v_fst_689_);
if (v_isSharedCheck_703_ == 0)
{
lean_object* v_unused_704_; 
v_unused_704_ = lean_ctor_get(v_fst_689_, 0);
lean_dec(v_unused_704_);
v___x_694_ = v_fst_689_;
v_isShared_695_ = v_isSharedCheck_703_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_snd_692_);
lean_dec(v_fst_689_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_703_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_696_; lean_object* v___x_698_; 
v___x_696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_696_, 0, v_snd_692_);
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 1, v_snd_691_);
lean_ctor_set(v___x_694_, 0, v___x_696_);
v___x_698_ = v___x_694_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_snd_691_);
v___x_698_ = v_reuseFailAlloc_702_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_700_; 
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_698_);
v___x_700_ = v___x_687_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v___x_698_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
}
}
}
else
{
lean_object* v_a_720_; lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_727_; 
v_a_720_ = lean_ctor_get(v___x_684_, 0);
v_isSharedCheck_727_ = !lean_is_exclusive(v___x_684_);
if (v_isSharedCheck_727_ == 0)
{
v___x_722_ = v___x_684_;
v_isShared_723_ = v_isSharedCheck_727_;
goto v_resetjp_721_;
}
else
{
lean_inc(v_a_720_);
lean_dec(v___x_684_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_727_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
lean_object* v___x_725_; 
if (v_isShared_723_ == 0)
{
v___x_725_ = v___x_722_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v_a_720_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return v___x_725_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(lean_object* v_init_728_, lean_object* v_as_729_, size_t v_sz_730_, size_t v_i_731_, lean_object* v_b_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
uint8_t v___x_745_; 
v___x_745_ = lean_usize_dec_lt(v_i_731_, v_sz_730_);
if (v___x_745_ == 0)
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v_b_732_);
lean_ctor_set(v___x_746_, 1, v___y_733_);
v___x_747_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_747_, 0, v___x_746_);
return v___x_747_;
}
else
{
lean_object* v_snd_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_798_; 
v_snd_748_ = lean_ctor_get(v_b_732_, 1);
v_isSharedCheck_798_ = !lean_is_exclusive(v_b_732_);
if (v_isSharedCheck_798_ == 0)
{
lean_object* v_unused_799_; 
v_unused_799_ = lean_ctor_get(v_b_732_, 0);
lean_dec(v_unused_799_);
v___x_750_ = v_b_732_;
v_isShared_751_ = v_isSharedCheck_798_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_snd_748_);
lean_dec(v_b_732_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_798_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_752_; lean_object* v_a_753_; lean_object* v___x_754_; 
v___x_752_ = lean_box(0);
v_a_753_ = lean_array_uget_borrowed(v_as_729_, v_i_731_);
lean_inc(v_snd_748_);
v___x_754_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_728_, v_a_753_, v_snd_748_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_);
if (lean_ptr_tag(v___x_754_) == 0)
{
lean_object* v_a_755_; lean_object* v___x_757_; uint8_t v_isShared_758_; uint8_t v_isSharedCheck_789_; 
v_a_755_ = lean_ctor_get(v___x_754_, 0);
v_isSharedCheck_789_ = !lean_is_exclusive(v___x_754_);
if (v_isSharedCheck_789_ == 0)
{
v___x_757_ = v___x_754_;
v_isShared_758_ = v_isSharedCheck_789_;
goto v_resetjp_756_;
}
else
{
lean_inc(v_a_755_);
lean_dec(v___x_754_);
v___x_757_ = lean_box(0);
v_isShared_758_ = v_isSharedCheck_789_;
goto v_resetjp_756_;
}
v_resetjp_756_:
{
lean_object* v_fst_759_; 
v_fst_759_ = lean_ctor_get(v_a_755_, 0);
lean_inc(v_fst_759_);
if (lean_obj_tag(v_fst_759_) == 0)
{
lean_object* v_snd_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_774_; 
v_snd_760_ = lean_ctor_get(v_a_755_, 1);
v_isSharedCheck_774_ = !lean_is_exclusive(v_a_755_);
if (v_isSharedCheck_774_ == 0)
{
lean_object* v_unused_775_; 
v_unused_775_ = lean_ctor_get(v_a_755_, 0);
lean_dec(v_unused_775_);
v___x_762_ = v_a_755_;
v_isShared_763_ = v_isSharedCheck_774_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_snd_760_);
lean_dec(v_a_755_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_774_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_764_; lean_object* v___x_766_; 
v___x_764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_764_, 0, v_fst_759_);
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 1, v_snd_748_);
lean_ctor_set(v___x_762_, 0, v___x_764_);
v___x_766_ = v___x_762_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v___x_764_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_snd_748_);
v___x_766_ = v_reuseFailAlloc_773_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
lean_object* v___x_768_; 
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 1, v_snd_760_);
lean_ctor_set(v___x_750_, 0, v___x_766_);
v___x_768_ = v___x_750_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_766_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v_snd_760_);
v___x_768_ = v_reuseFailAlloc_772_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
lean_object* v___x_770_; 
if (v_isShared_758_ == 0)
{
lean_ctor_set(v___x_757_, 0, v___x_768_);
v___x_770_ = v___x_757_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_768_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
}
else
{
lean_object* v_snd_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_787_; 
lean_del_object(v___x_757_);
lean_del_object(v___x_750_);
lean_dec(v_snd_748_);
v_snd_776_ = lean_ctor_get(v_a_755_, 1);
v_isSharedCheck_787_ = !lean_is_exclusive(v_a_755_);
if (v_isSharedCheck_787_ == 0)
{
lean_object* v_unused_788_; 
v_unused_788_ = lean_ctor_get(v_a_755_, 0);
lean_dec(v_unused_788_);
v___x_778_ = v_a_755_;
v_isShared_779_ = v_isSharedCheck_787_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_snd_776_);
lean_dec(v_a_755_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_787_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v_a_780_; lean_object* v___x_782_; 
v_a_780_ = lean_ctor_get(v_fst_759_, 0);
lean_inc(v_a_780_);
lean_dec_ref_known(v_fst_759_, 1);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 1, v_a_780_);
lean_ctor_set(v___x_778_, 0, v___x_752_);
v___x_782_ = v___x_778_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_786_, 1, v_a_780_);
v___x_782_ = v_reuseFailAlloc_786_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
size_t v___x_783_; size_t v___x_784_; 
v___x_783_ = ((size_t)1ULL);
v___x_784_ = lean_usize_add(v_i_731_, v___x_783_);
v_i_731_ = v___x_784_;
v_b_732_ = v___x_782_;
v___y_733_ = v_snd_776_;
goto _start;
}
}
}
}
}
else
{
lean_object* v_a_790_; lean_object* v___x_792_; uint8_t v_isShared_793_; uint8_t v_isSharedCheck_797_; 
lean_del_object(v___x_750_);
lean_dec(v_snd_748_);
v_a_790_ = lean_ctor_get(v___x_754_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v___x_754_);
if (v_isSharedCheck_797_ == 0)
{
v___x_792_ = v___x_754_;
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
else
{
lean_inc(v_a_790_);
lean_dec(v___x_754_);
v___x_792_ = lean_box(0);
v_isShared_793_ = v_isSharedCheck_797_;
goto v_resetjp_791_;
}
v_resetjp_791_:
{
lean_object* v___x_795_; 
if (v_isShared_793_ == 0)
{
v___x_795_ = v___x_792_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_a_790_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
return v___x_795_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_init_800_ = _args[0];
lean_object* v_as_801_ = _args[1];
lean_object* v_sz_802_ = _args[2];
lean_object* v_i_803_ = _args[3];
lean_object* v_b_804_ = _args[4];
lean_object* v___y_805_ = _args[5];
lean_object* v___y_806_ = _args[6];
lean_object* v___y_807_ = _args[7];
lean_object* v___y_808_ = _args[8];
lean_object* v___y_809_ = _args[9];
lean_object* v___y_810_ = _args[10];
lean_object* v___y_811_ = _args[11];
lean_object* v___y_812_ = _args[12];
lean_object* v___y_813_ = _args[13];
lean_object* v___y_814_ = _args[14];
lean_object* v___y_815_ = _args[15];
lean_object* v___y_816_ = _args[16];
_start:
{
size_t v_sz_boxed_817_; size_t v_i_boxed_818_; lean_object* v_res_819_; 
v_sz_boxed_817_ = lean_unbox_usize(v_sz_802_);
lean_dec(v_sz_802_);
v_i_boxed_818_ = lean_unbox_usize(v_i_803_);
lean_dec(v_i_803_);
v_res_819_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(v_init_800_, v_as_801_, v_sz_boxed_817_, v_i_boxed_818_, v_b_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_);
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec(v___y_806_);
lean_dec_ref(v_as_801_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0___boxed(lean_object* v_init_820_, lean_object* v_n_821_, lean_object* v_b_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
lean_object* v_res_835_; 
v_res_835_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_820_, v_n_821_, v_b_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_, v___y_833_);
lean_dec(v___y_833_);
lean_dec_ref(v___y_832_);
lean_dec(v___y_831_);
lean_dec_ref(v___y_830_);
lean_dec(v___y_829_);
lean_dec_ref(v___y_828_);
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec(v___y_824_);
lean_dec_ref(v_n_821_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(lean_object* v_t_836_, lean_object* v_init_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_){
_start:
{
lean_object* v_b_851_; lean_object* v___y_852_; lean_object* v_root_855_; lean_object* v_tail_856_; lean_object* v___x_857_; 
v_root_855_ = lean_ctor_get(v_t_836_, 0);
v_tail_856_ = lean_ctor_get(v_t_836_, 1);
v___x_857_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_837_, v_root_855_, v_init_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
if (lean_ptr_tag(v___x_857_) == 0)
{
lean_object* v_a_858_; lean_object* v_fst_859_; 
v_a_858_ = lean_ctor_get(v___x_857_, 0);
lean_inc(v_a_858_);
lean_dec_ref_known(v___x_857_, 1);
v_fst_859_ = lean_ctor_get(v_a_858_, 0);
lean_inc(v_fst_859_);
if (lean_obj_tag(v_fst_859_) == 0)
{
lean_object* v_snd_860_; lean_object* v_a_861_; 
v_snd_860_ = lean_ctor_get(v_a_858_, 1);
lean_inc(v_snd_860_);
lean_dec(v_a_858_);
v_a_861_ = lean_ctor_get(v_fst_859_, 0);
lean_inc(v_a_861_);
lean_dec_ref_known(v_fst_859_, 1);
v_b_851_ = v_a_861_;
v___y_852_ = v_snd_860_;
goto v___jp_850_;
}
else
{
lean_object* v_snd_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_904_; 
v_snd_862_ = lean_ctor_get(v_a_858_, 1);
v_isSharedCheck_904_ = !lean_is_exclusive(v_a_858_);
if (v_isSharedCheck_904_ == 0)
{
lean_object* v_unused_905_; 
v_unused_905_ = lean_ctor_get(v_a_858_, 0);
lean_dec(v_unused_905_);
v___x_864_ = v_a_858_;
v_isShared_865_ = v_isSharedCheck_904_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_snd_862_);
lean_dec(v_a_858_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_904_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v_a_866_; lean_object* v___x_867_; lean_object* v___x_869_; 
v_a_866_ = lean_ctor_get(v_fst_859_, 0);
lean_inc(v_a_866_);
lean_dec_ref_known(v_fst_859_, 1);
v___x_867_ = lean_box(0);
if (v_isShared_865_ == 0)
{
lean_ctor_set(v___x_864_, 1, v_a_866_);
lean_ctor_set(v___x_864_, 0, v___x_867_);
v___x_869_ = v___x_864_;
goto v_reusejp_868_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v_a_866_);
v___x_869_ = v_reuseFailAlloc_903_;
goto v_reusejp_868_;
}
v_reusejp_868_:
{
size_t v_sz_870_; size_t v___x_871_; lean_object* v___x_872_; 
v_sz_870_ = lean_array_size(v_tail_856_);
v___x_871_ = ((size_t)0ULL);
v___x_872_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(v_tail_856_, v_sz_870_, v___x_871_, v___x_869_, v_snd_862_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_, v___y_848_);
if (lean_ptr_tag(v___x_872_) == 0)
{
lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_894_; 
v_a_873_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_894_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_894_ == 0)
{
v___x_875_ = v___x_872_;
v_isShared_876_ = v_isSharedCheck_894_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_dec(v___x_872_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_894_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v_fst_877_; lean_object* v_fst_878_; 
v_fst_877_ = lean_ctor_get(v_a_873_, 0);
lean_inc(v_fst_877_);
v_fst_878_ = lean_ctor_get(v_fst_877_, 0);
if (!lean_is_scalar(v_fst_878_))
{
lean_object* v_snd_892_; lean_object* v_val_893_; 
lean_inc_ref(v_fst_878_);
lean_dec(v_fst_877_);
lean_del_object(v___x_875_);
v_snd_892_ = lean_ctor_get(v_a_873_, 1);
lean_inc(v_snd_892_);
lean_dec(v_a_873_);
v_val_893_ = lean_ctor_get(v_fst_878_, 0);
lean_inc(v_val_893_);
lean_dec_ref_known(v_fst_878_, 1);
v_b_851_ = v_val_893_;
v___y_852_ = v_snd_892_;
goto v___jp_850_;
}
else
{
lean_object* v_snd_879_; lean_object* v_snd_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_890_; 
v_snd_879_ = lean_ctor_get(v_a_873_, 1);
lean_inc(v_snd_879_);
lean_dec(v_a_873_);
v_snd_880_ = lean_ctor_get(v_fst_877_, 1);
v_isSharedCheck_890_ = !lean_is_exclusive(v_fst_877_);
if (v_isSharedCheck_890_ == 0)
{
lean_object* v_unused_891_; 
v_unused_891_ = lean_ctor_get(v_fst_877_, 0);
lean_dec(v_unused_891_);
v___x_882_ = v_fst_877_;
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_snd_880_);
lean_dec(v_fst_877_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_885_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v_snd_879_);
lean_ctor_set(v___x_882_, 0, v_snd_880_);
v___x_885_ = v___x_882_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v_snd_880_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v_snd_879_);
v___x_885_ = v_reuseFailAlloc_889_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_887_; 
if (v_isShared_876_ == 0)
{
lean_ctor_set(v___x_875_, 0, v___x_885_);
v___x_887_ = v___x_875_;
goto v_reusejp_886_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_885_);
v___x_887_ = v_reuseFailAlloc_888_;
goto v_reusejp_886_;
}
v_reusejp_886_:
{
return v___x_887_;
}
}
}
}
}
}
else
{
lean_object* v_a_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_902_; 
v_a_895_ = lean_ctor_get(v___x_872_, 0);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_902_ == 0)
{
v___x_897_ = v___x_872_;
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_a_895_);
lean_dec(v___x_872_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_900_; 
if (v_isShared_898_ == 0)
{
v___x_900_ = v___x_897_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_a_895_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_906_; lean_object* v___x_908_; uint8_t v_isShared_909_; uint8_t v_isSharedCheck_913_; 
v_a_906_ = lean_ctor_get(v___x_857_, 0);
v_isSharedCheck_913_ = !lean_is_exclusive(v___x_857_);
if (v_isSharedCheck_913_ == 0)
{
v___x_908_ = v___x_857_;
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
else
{
lean_inc(v_a_906_);
lean_dec(v___x_857_);
v___x_908_ = lean_box(0);
v_isShared_909_ = v_isSharedCheck_913_;
goto v_resetjp_907_;
}
v_resetjp_907_:
{
lean_object* v___x_911_; 
if (v_isShared_909_ == 0)
{
v___x_911_ = v___x_908_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_a_906_);
v___x_911_ = v_reuseFailAlloc_912_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
return v___x_911_;
}
}
}
v___jp_850_:
{
lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_853_, 0, v_b_851_);
lean_ctor_set(v___x_853_, 1, v___y_852_);
v___x_854_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_854_, 0, v___x_853_);
return v___x_854_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0___boxed(lean_object* v_t_914_, lean_object* v_init_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_){
_start:
{
lean_object* v_res_928_; 
v_res_928_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v_t_914_, v_init_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
lean_dec(v___y_918_);
lean_dec(v___y_917_);
lean_dec_ref(v_t_914_);
return v_res_928_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(lean_object* v_xs_929_, lean_object* v_i_930_){
_start:
{
lean_object* v_size_931_; uint8_t v___x_932_; 
v_size_931_ = lean_ctor_get(v_xs_929_, 2);
v___x_932_ = lean_nat_dec_lt(v_i_930_, v_size_931_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0___boxed(lean_object* v_xs_933_, lean_object* v_i_934_){
_start:
{
uint8_t v_res_935_; lean_object* v_r_936_; 
v_res_935_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_xs_933_, v_i_934_);
lean_dec(v_i_934_);
lean_dec_ref(v_xs_933_);
v_r_936_ = lean_box(v_res_935_);
return v_r_936_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(lean_object* v_a_938_, lean_object* v___x_939_, lean_object* v_range_940_, lean_object* v_b_941_, lean_object* v_i_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
lean_object* v_stop_955_; lean_object* v_step_956_; uint8_t v___x_957_; 
v_stop_955_ = lean_ctor_get(v_range_940_, 1);
v_step_956_ = lean_ctor_get(v_range_940_, 2);
v___x_957_ = lean_nat_dec_lt(v_i_942_, v_stop_955_);
if (v___x_957_ == 0)
{
lean_object* v___x_958_; lean_object* v___x_959_; 
lean_dec(v_i_942_);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v_b_941_);
lean_ctor_set(v___x_958_, 1, v___y_943_);
v___x_959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
return v___x_959_;
}
else
{
lean_object* v_dvds_960_; lean_object* v_lowers_961_; lean_object* v_uppers_962_; lean_object* v_penalties_963_; lean_object* v_size_964_; lean_object* v___x_965_; lean_object* v_snd_967_; lean_object* v___y_971_; lean_object* v___y_972_; lean_object* v___x_979_; lean_object* v___y_981_; lean_object* v___y_982_; lean_object* v___y_983_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___y_990_; lean_object* v___y_991_; lean_object* v___y_992_; lean_object* v___x_1000_; lean_object* v___y_1002_; lean_object* v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1047_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v_dvds_960_ = lean_ctor_get(v_a_938_, 5);
v_lowers_961_ = lean_ctor_get(v_a_938_, 6);
v_uppers_962_ = lean_ctor_get(v_a_938_, 7);
v_penalties_963_ = lean_ctor_get(v_a_938_, 16);
v_size_964_ = lean_ctor_get(v___x_939_, 2);
v___x_965_ = lean_box(0);
v___x_979_ = lean_box(0);
v___x_1000_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0);
v___x_1067_ = l_Lean_instInhabitedExpr;
v___x_1068_ = lean_nat_dec_lt(v_i_942_, v_size_964_);
if (v___x_1068_ == 0)
{
lean_object* v___x_1069_; 
v___x_1069_ = l_outOfBounds___redArg(v___x_1067_);
v___y_1047_ = v___x_1069_;
goto v___jp_1046_;
}
else
{
lean_object* v___x_1070_; 
v___x_1070_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1067_, v___x_939_, v_i_942_);
v___y_1047_ = v___x_1070_;
goto v___jp_1046_;
}
v___jp_966_:
{
lean_object* v___x_968_; 
v___x_968_ = lean_nat_add(v_i_942_, v_step_956_);
lean_dec(v_i_942_);
v_b_941_ = v___x_965_;
v_i_942_ = v___x_968_;
v___y_943_ = v_snd_967_;
goto _start;
}
v___jp_970_:
{
if (lean_obj_tag(v___y_972_) == 1)
{
lean_object* v_val_973_; lean_object* v_d_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v_a_977_; lean_object* v_snd_978_; 
v_val_973_ = lean_ctor_get(v___y_972_, 0);
lean_inc(v_val_973_);
lean_dec_ref_known(v___y_972_, 1);
v_d_974_ = lean_ctor_get(v_val_973_, 0);
lean_inc(v_d_974_);
lean_dec(v_val_973_);
v___x_975_ = lean_nat_abs(v_d_974_);
lean_dec(v_d_974_);
v___x_976_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(v___x_975_, v_i_942_, v___y_971_);
v_a_977_ = lean_ctor_get(v___x_976_, 0);
lean_inc(v_a_977_);
lean_dec_ref(v___x_976_);
v_snd_978_ = lean_ctor_get(v_a_977_, 1);
lean_inc(v_snd_978_);
lean_dec(v_a_977_);
v_snd_967_ = v_snd_978_;
goto v___jp_966_;
}
else
{
lean_dec(v___y_972_);
v_snd_967_ = v___y_971_;
goto v___jp_966_;
}
}
v___jp_980_:
{
lean_object* v___x_993_; 
v___x_993_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v___y_992_, v___x_965_, v___y_982_, v___y_986_, v___y_984_, v___y_988_, v___y_991_, v___y_990_, v___y_983_, v___y_985_, v___y_989_, v___y_981_, v___y_987_);
lean_dec_ref(v___y_992_);
if (lean_ptr_tag(v___x_993_) == 0)
{
lean_object* v_a_994_; lean_object* v_snd_995_; lean_object* v_size_996_; uint8_t v___x_997_; 
v_a_994_ = lean_ctor_get(v___x_993_, 0);
lean_inc(v_a_994_);
lean_dec_ref_known(v___x_993_, 1);
v_snd_995_ = lean_ctor_get(v_a_994_, 1);
lean_inc(v_snd_995_);
lean_dec(v_a_994_);
v_size_996_ = lean_ctor_get(v_dvds_960_, 2);
v___x_997_ = lean_nat_dec_lt(v_i_942_, v_size_996_);
if (v___x_997_ == 0)
{
lean_object* v___x_998_; 
v___x_998_ = l_outOfBounds___redArg(v___x_979_);
v___y_971_ = v_snd_995_;
v___y_972_ = v___x_998_;
goto v___jp_970_;
}
else
{
lean_object* v___x_999_; 
v___x_999_ = l_Lean_PersistentArray_get_x21___redArg(v___x_979_, v_dvds_960_, v_i_942_);
v___y_971_ = v_snd_995_;
v___y_972_ = v___x_999_;
goto v___jp_970_;
}
}
else
{
lean_dec(v_i_942_);
return v___x_993_;
}
}
v___jp_1001_:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v___y_1013_, v___x_965_, v___y_1003_, v___y_1007_, v___y_1005_, v___y_1009_, v___y_1012_, v___y_1011_, v___y_1004_, v___y_1006_, v___y_1010_, v___y_1002_, v___y_1008_);
lean_dec_ref(v___y_1013_);
if (lean_ptr_tag(v___x_1014_) == 0)
{
lean_object* v_a_1015_; lean_object* v_snd_1016_; uint8_t v___x_1017_; 
v_a_1015_ = lean_ctor_get(v___x_1014_, 0);
lean_inc(v_a_1015_);
lean_dec_ref_known(v___x_1014_, 1);
v_snd_1016_ = lean_ctor_get(v_a_1015_, 1);
lean_inc(v_snd_1016_);
lean_dec(v_a_1015_);
v___x_1017_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_uppers_962_, v_i_942_);
if (v___x_1017_ == 0)
{
lean_object* v___x_1018_; 
v___x_1018_ = l_outOfBounds___redArg(v___x_1000_);
v___y_981_ = v___y_1002_;
v___y_982_ = v_snd_1016_;
v___y_983_ = v___y_1004_;
v___y_984_ = v___y_1005_;
v___y_985_ = v___y_1006_;
v___y_986_ = v___y_1007_;
v___y_987_ = v___y_1008_;
v___y_988_ = v___y_1009_;
v___y_989_ = v___y_1010_;
v___y_990_ = v___y_1011_;
v___y_991_ = v___y_1012_;
v___y_992_ = v___x_1018_;
goto v___jp_980_;
}
else
{
lean_object* v___x_1019_; 
v___x_1019_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1000_, v_uppers_962_, v_i_942_);
v___y_981_ = v___y_1002_;
v___y_982_ = v_snd_1016_;
v___y_983_ = v___y_1004_;
v___y_984_ = v___y_1005_;
v___y_985_ = v___y_1006_;
v___y_986_ = v___y_1007_;
v___y_987_ = v___y_1008_;
v___y_988_ = v___y_1009_;
v___y_989_ = v___y_1010_;
v___y_990_ = v___y_1011_;
v___y_991_ = v___y_1012_;
v___y_992_ = v___x_1019_;
goto v___jp_980_;
}
}
else
{
lean_dec(v_i_942_);
return v___x_1014_;
}
}
v___jp_1020_:
{
lean_object* v___x_1032_; 
v___x_1032_ = l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(v_i_942_, v___y_1022_, v___y_1030_);
if (lean_ptr_tag(v___x_1032_) == 0)
{
lean_object* v_a_1033_; uint8_t v___x_1034_; 
v_a_1033_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1033_);
lean_dec_ref_known(v___x_1032_, 1);
v___x_1034_ = lean_unbox(v_a_1033_);
lean_dec(v_a_1033_);
if (v___x_1034_ == 0)
{
uint8_t v___x_1035_; 
v___x_1035_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_lowers_961_, v_i_942_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
v___x_1036_ = l_outOfBounds___redArg(v___x_1000_);
v___y_1002_ = v___y_1030_;
v___y_1003_ = v___y_1021_;
v___y_1004_ = v___y_1027_;
v___y_1005_ = v___y_1023_;
v___y_1006_ = v___y_1028_;
v___y_1007_ = v___y_1022_;
v___y_1008_ = v___y_1031_;
v___y_1009_ = v___y_1024_;
v___y_1010_ = v___y_1029_;
v___y_1011_ = v___y_1026_;
v___y_1012_ = v___y_1025_;
v___y_1013_ = v___x_1036_;
goto v___jp_1001_;
}
else
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1000_, v_lowers_961_, v_i_942_);
v___y_1002_ = v___y_1030_;
v___y_1003_ = v___y_1021_;
v___y_1004_ = v___y_1027_;
v___y_1005_ = v___y_1023_;
v___y_1006_ = v___y_1028_;
v___y_1007_ = v___y_1022_;
v___y_1008_ = v___y_1031_;
v___y_1009_ = v___y_1024_;
v___y_1010_ = v___y_1029_;
v___y_1011_ = v___y_1026_;
v___y_1012_ = v___y_1025_;
v___y_1013_ = v___x_1037_;
goto v___jp_1001_;
}
}
else
{
v_snd_967_ = v___y_1021_;
goto v___jp_966_;
}
}
else
{
lean_object* v_a_1038_; lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1045_; 
lean_dec_ref(v___y_1021_);
lean_dec(v_i_942_);
v_a_1038_ = lean_ctor_get(v___x_1032_, 0);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1032_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1040_ = v___x_1032_;
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
else
{
lean_inc(v_a_1038_);
lean_dec(v___x_1032_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v___x_1043_; 
if (v_isShared_1041_ == 0)
{
v___x_1043_ = v___x_1040_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_a_1038_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
}
v___jp_1046_:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_penalties_963_, v___y_1047_);
lean_dec_ref(v___y_1047_);
if (lean_obj_tag(v___x_1048_) == 1)
{
lean_object* v_val_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; 
v_val_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc(v_val_1049_);
lean_dec_ref_known(v___x_1048_, 1);
v___x_1050_ = lean_array_get_size(v___y_943_);
v___x_1051_ = lean_nat_dec_lt(v_i_942_, v___x_1050_);
if (v___x_1051_ == 0)
{
lean_dec(v_val_1049_);
v___y_1021_ = v___y_943_;
v___y_1022_ = v___y_944_;
v___y_1023_ = v___y_945_;
v___y_1024_ = v___y_946_;
v___y_1025_ = v___y_947_;
v___y_1026_ = v___y_948_;
v___y_1027_ = v___y_949_;
v___y_1028_ = v___y_950_;
v___y_1029_ = v___y_951_;
v___y_1030_ = v___y_952_;
v___y_1031_ = v___y_953_;
goto v___jp_1020_;
}
else
{
lean_object* v_v_1052_; lean_object* v_maxLowerCoeff_1053_; lean_object* v_maxUpperCoeff_1054_; lean_object* v_maxDvdCoeff_1055_; lean_object* v_minCoeff_1056_; lean_object* v___x_1058_; uint8_t v_isShared_1059_; uint8_t v_isSharedCheck_1065_; 
v_v_1052_ = lean_array_fget(v___y_943_, v_i_942_);
v_maxLowerCoeff_1053_ = lean_ctor_get(v_v_1052_, 0);
v_maxUpperCoeff_1054_ = lean_ctor_get(v_v_1052_, 1);
v_maxDvdCoeff_1055_ = lean_ctor_get(v_v_1052_, 2);
v_minCoeff_1056_ = lean_ctor_get(v_v_1052_, 3);
v_isSharedCheck_1065_ = !lean_is_exclusive(v_v_1052_);
if (v_isSharedCheck_1065_ == 0)
{
lean_object* v_unused_1066_; 
v_unused_1066_ = lean_ctor_get(v_v_1052_, 4);
lean_dec(v_unused_1066_);
v___x_1058_ = v_v_1052_;
v_isShared_1059_ = v_isSharedCheck_1065_;
goto v_resetjp_1057_;
}
else
{
lean_inc(v_minCoeff_1056_);
lean_inc(v_maxDvdCoeff_1055_);
lean_inc(v_maxUpperCoeff_1054_);
lean_inc(v_maxLowerCoeff_1053_);
lean_dec(v_v_1052_);
v___x_1058_ = lean_box(0);
v_isShared_1059_ = v_isSharedCheck_1065_;
goto v_resetjp_1057_;
}
v_resetjp_1057_:
{
lean_object* v_xs_x27_1060_; lean_object* v___x_1062_; 
v_xs_x27_1060_ = lean_array_fset(v___y_943_, v_i_942_, v___x_965_);
if (v_isShared_1059_ == 0)
{
lean_ctor_set(v___x_1058_, 4, v_val_1049_);
v___x_1062_ = v___x_1058_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_maxLowerCoeff_1053_);
lean_ctor_set(v_reuseFailAlloc_1064_, 1, v_maxUpperCoeff_1054_);
lean_ctor_set(v_reuseFailAlloc_1064_, 2, v_maxDvdCoeff_1055_);
lean_ctor_set(v_reuseFailAlloc_1064_, 3, v_minCoeff_1056_);
lean_ctor_set(v_reuseFailAlloc_1064_, 4, v_val_1049_);
v___x_1062_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
lean_object* v___x_1063_; 
v___x_1063_ = lean_array_fset(v_xs_x27_1060_, v_i_942_, v___x_1062_);
v___y_1021_ = v___x_1063_;
v___y_1022_ = v___y_944_;
v___y_1023_ = v___y_945_;
v___y_1024_ = v___y_946_;
v___y_1025_ = v___y_947_;
v___y_1026_ = v___y_948_;
v___y_1027_ = v___y_949_;
v___y_1028_ = v___y_950_;
v___y_1029_ = v___y_951_;
v___y_1030_ = v___y_952_;
v___y_1031_ = v___y_953_;
goto v___jp_1020_;
}
}
}
}
else
{
lean_dec(v___x_1048_);
v___y_1021_ = v___y_943_;
v___y_1022_ = v___y_944_;
v___y_1023_ = v___y_945_;
v___y_1024_ = v___y_946_;
v___y_1025_ = v___y_947_;
v___y_1026_ = v___y_948_;
v___y_1027_ = v___y_949_;
v___y_1028_ = v___y_950_;
v___y_1029_ = v___y_951_;
v___y_1030_ = v___y_952_;
v___y_1031_ = v___y_953_;
goto v___jp_1020_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_a_1071_ = _args[0];
lean_object* v___x_1072_ = _args[1];
lean_object* v_range_1073_ = _args[2];
lean_object* v_b_1074_ = _args[3];
lean_object* v_i_1075_ = _args[4];
lean_object* v___y_1076_ = _args[5];
lean_object* v___y_1077_ = _args[6];
lean_object* v___y_1078_ = _args[7];
lean_object* v___y_1079_ = _args[8];
lean_object* v___y_1080_ = _args[9];
lean_object* v___y_1081_ = _args[10];
lean_object* v___y_1082_ = _args[11];
lean_object* v___y_1083_ = _args[12];
lean_object* v___y_1084_ = _args[13];
lean_object* v___y_1085_ = _args[14];
lean_object* v___y_1086_ = _args[15];
lean_object* v___y_1087_ = _args[16];
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_1071_, v___x_1072_, v_range_1073_, v_b_1074_, v_i_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
lean_dec(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v_range_1073_);
lean_dec_ref(v___x_1072_);
lean_dec_ref(v_a_1071_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_){
_start:
{
lean_object* v___x_1101_; 
v___x_1101_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1090_, v_a_1098_);
if (lean_ptr_tag(v___x_1101_) == 0)
{
lean_object* v_a_1102_; lean_object* v_vars_1103_; lean_object* v_size_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v_a_1102_ = lean_ctor_get(v___x_1101_, 0);
lean_inc(v_a_1102_);
lean_dec_ref_known(v___x_1101_, 1);
v_vars_1103_ = lean_ctor_get(v_a_1102_, 0);
lean_inc_ref(v_vars_1103_);
v_size_1104_ = lean_ctor_get(v_vars_1103_, 2);
v___x_1105_ = lean_unsigned_to_nat(0u);
v___x_1106_ = lean_unsigned_to_nat(1u);
lean_inc(v_size_1104_);
v___x_1107_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1107_, 0, v___x_1105_);
lean_ctor_set(v___x_1107_, 1, v_size_1104_);
lean_ctor_set(v___x_1107_, 2, v___x_1106_);
v___x_1108_ = lean_box(0);
v___x_1109_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_1102_, v_vars_1103_, v___x_1107_, v___x_1108_, v___x_1105_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_);
lean_dec_ref_known(v___x_1107_, 3);
lean_dec_ref(v_vars_1103_);
lean_dec(v_a_1102_);
if (lean_ptr_tag(v___x_1109_) == 0)
{
lean_object* v_a_1110_; lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1126_; 
v_a_1110_ = lean_ctor_get(v___x_1109_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1109_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1112_ = v___x_1109_;
v_isShared_1113_ = v_isSharedCheck_1126_;
goto v_resetjp_1111_;
}
else
{
lean_inc(v_a_1110_);
lean_dec(v___x_1109_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1126_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
lean_object* v_snd_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1124_; 
v_snd_1114_ = lean_ctor_get(v_a_1110_, 1);
v_isSharedCheck_1124_ = !lean_is_exclusive(v_a_1110_);
if (v_isSharedCheck_1124_ == 0)
{
lean_object* v_unused_1125_; 
v_unused_1125_ = lean_ctor_get(v_a_1110_, 0);
lean_dec(v_unused_1125_);
v___x_1116_ = v_a_1110_;
v_isShared_1117_ = v_isSharedCheck_1124_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_snd_1114_);
lean_dec(v_a_1110_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1124_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1119_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 0, v___x_1108_);
v___x_1119_ = v___x_1116_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v___x_1108_);
lean_ctor_set(v_reuseFailAlloc_1123_, 1, v_snd_1114_);
v___x_1119_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
lean_object* v___x_1121_; 
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 0, v___x_1119_);
v___x_1121_ = v___x_1112_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v___x_1119_);
v___x_1121_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
return v___x_1121_;
}
}
}
}
}
else
{
return v___x_1109_;
}
}
else
{
lean_object* v_a_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1134_; 
lean_dec_ref(v_a_1089_);
v_a_1127_ = lean_ctor_get(v___x_1101_, 0);
v_isSharedCheck_1134_ = !lean_is_exclusive(v___x_1101_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1129_ = v___x_1101_;
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_a_1127_);
lean_dec(v___x_1101_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1134_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1132_; 
if (v_isShared_1130_ == 0)
{
v___x_1132_ = v___x_1129_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_a_1127_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go___boxed(lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_){
_start:
{
lean_object* v_res_1147_; 
v_res_1147_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_);
lean_dec(v_a_1145_);
lean_dec_ref(v_a_1144_);
lean_dec(v_a_1143_);
lean_dec_ref(v_a_1142_);
lean_dec(v_a_1141_);
lean_dec_ref(v_a_1140_);
lean_dec(v_a_1139_);
lean_dec_ref(v_a_1138_);
lean_dec(v_a_1137_);
lean_dec(v_a_1136_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(lean_object* v_00_u03b2_1148_, lean_object* v_x_1149_, lean_object* v_x_1150_){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_x_1149_, v_x_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___boxed(lean_object* v_00_u03b2_1152_, lean_object* v_x_1153_, lean_object* v_x_1154_){
_start:
{
lean_object* v_res_1155_; 
v_res_1155_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(v_00_u03b2_1152_, v_x_1153_, v_x_1154_);
lean_dec_ref(v_x_1154_);
lean_dec_ref(v_x_1153_);
return v_res_1155_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(lean_object* v_a_1156_, lean_object* v___x_1157_, lean_object* v_range_1158_, lean_object* v_b_1159_, lean_object* v_i_1160_, lean_object* v_hs_1161_, lean_object* v_hl_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_1156_, v___x_1157_, v_range_1158_, v_b_1159_, v_i_1160_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___boxed(lean_object** _args){
lean_object* v_a_1176_ = _args[0];
lean_object* v___x_1177_ = _args[1];
lean_object* v_range_1178_ = _args[2];
lean_object* v_b_1179_ = _args[3];
lean_object* v_i_1180_ = _args[4];
lean_object* v_hs_1181_ = _args[5];
lean_object* v_hl_1182_ = _args[6];
lean_object* v___y_1183_ = _args[7];
lean_object* v___y_1184_ = _args[8];
lean_object* v___y_1185_ = _args[9];
lean_object* v___y_1186_ = _args[10];
lean_object* v___y_1187_ = _args[11];
lean_object* v___y_1188_ = _args[12];
lean_object* v___y_1189_ = _args[13];
lean_object* v___y_1190_ = _args[14];
lean_object* v___y_1191_ = _args[15];
lean_object* v___y_1192_ = _args[16];
lean_object* v___y_1193_ = _args[17];
lean_object* v___y_1194_ = _args[18];
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(v_a_1176_, v___x_1177_, v_range_1178_, v_b_1179_, v_i_1180_, v_hs_1181_, v_hl_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec_ref(v_range_1178_);
lean_dec_ref(v___x_1177_);
lean_dec_ref(v_a_1176_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(lean_object* v_00_u03b2_1196_, lean_object* v_x_1197_, size_t v_x_1198_, lean_object* v_x_1199_){
_start:
{
lean_object* v___x_1200_; 
v___x_1200_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_1197_, v_x_1198_, v_x_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1201_, lean_object* v_x_1202_, lean_object* v_x_1203_, lean_object* v_x_1204_){
_start:
{
size_t v_x_32163__boxed_1205_; lean_object* v_res_1206_; 
v_x_32163__boxed_1205_ = lean_unbox_usize(v_x_1203_);
lean_dec(v_x_1203_);
v_res_1206_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(v_00_u03b2_1201_, v_x_1202_, v_x_32163__boxed_1205_, v_x_1204_);
lean_dec_ref(v_x_1204_);
lean_dec_ref(v_x_1202_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(lean_object* v_as_1207_, size_t v_sz_1208_, size_t v_i_1209_, lean_object* v_b_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
lean_object* v___x_1223_; 
v___x_1223_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_1207_, v_sz_1208_, v_i_1209_, v_b_1210_, v___y_1211_);
return v___x_1223_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___boxed(lean_object* v_as_1224_, lean_object* v_sz_1225_, lean_object* v_i_1226_, lean_object* v_b_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
size_t v_sz_boxed_1240_; size_t v_i_boxed_1241_; lean_object* v_res_1242_; 
v_sz_boxed_1240_ = lean_unbox_usize(v_sz_1225_);
lean_dec(v_sz_1225_);
v_i_boxed_1241_ = lean_unbox_usize(v_i_1226_);
lean_dec(v_i_1226_);
v_res_1242_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(v_as_1224_, v_sz_boxed_1240_, v_i_boxed_1241_, v_b_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_);
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec_ref(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v_as_1224_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(lean_object* v_00_u03b2_1243_, lean_object* v_keys_1244_, lean_object* v_vals_1245_, lean_object* v_heq_1246_, lean_object* v_k_1247_, lean_object* v_miss_1248_, size_t v_i_1249_){
_start:
{
lean_object* v___x_1250_; 
v___x_1250_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_keys_1244_, v_vals_1245_, v_k_1247_, v_miss_1248_, v_i_1249_);
return v___x_1250_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___boxed(lean_object* v_00_u03b2_1251_, lean_object* v_keys_1252_, lean_object* v_vals_1253_, lean_object* v_heq_1254_, lean_object* v_k_1255_, lean_object* v_miss_1256_, lean_object* v_i_1257_){
_start:
{
size_t v_i_boxed_1258_; lean_object* v_res_1259_; 
v_i_boxed_1258_ = lean_unbox_usize(v_i_1257_);
lean_dec(v_i_1257_);
v_res_1259_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(v_00_u03b2_1251_, v_keys_1252_, v_vals_1253_, v_heq_1254_, v_k_1255_, v_miss_1256_, v_i_boxed_1258_);
lean_dec(v_miss_1256_);
lean_dec_ref(v_k_1255_);
lean_dec_ref(v_vals_1253_);
lean_dec_ref(v_keys_1252_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(lean_object* v_as_1260_, size_t v_sz_1261_, size_t v_i_1262_, lean_object* v_b_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v___x_1276_; 
v___x_1276_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_1260_, v_sz_1261_, v_i_1262_, v_b_1263_, v___y_1264_);
return v___x_1276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_as_1277_, lean_object* v_sz_1278_, lean_object* v_i_1279_, lean_object* v_b_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
size_t v_sz_boxed_1293_; size_t v_i_boxed_1294_; lean_object* v_res_1295_; 
v_sz_boxed_1293_ = lean_unbox_usize(v_sz_1278_);
lean_dec(v_sz_1278_);
v_i_boxed_1294_ = lean_unbox_usize(v_i_1279_);
lean_dec(v_i_1279_);
v_res_1295_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(v_as_1277_, v_sz_boxed_1293_, v_i_boxed_1294_, v_b_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v___y_1283_);
lean_dec(v___y_1282_);
lean_dec_ref(v_as_1277_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_){
_start:
{
lean_object* v___x_1307_; 
v___x_1307_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1296_, v_a_1304_);
if (lean_ptr_tag(v___x_1307_) == 0)
{
lean_object* v_a_1308_; lean_object* v_vars_1309_; lean_object* v_size_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
v_a_1308_ = lean_ctor_get(v___x_1307_, 0);
lean_inc(v_a_1308_);
lean_dec_ref_known(v___x_1307_, 1);
v_vars_1309_ = lean_ctor_get(v_a_1308_, 0);
lean_inc_ref(v_vars_1309_);
lean_dec(v_a_1308_);
v_size_1310_ = lean_ctor_get(v_vars_1309_, 2);
lean_inc(v_size_1310_);
lean_dec_ref(v_vars_1309_);
v___x_1311_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0));
v___x_1312_ = lean_mk_array(v_size_1310_, v___x_1311_);
v___x_1313_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(v___x_1312_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_);
if (lean_ptr_tag(v___x_1313_) == 0)
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1322_; 
v_a_1314_ = lean_ctor_get(v___x_1313_, 0);
v_isSharedCheck_1322_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1316_ = v___x_1313_;
v_isShared_1317_ = v_isSharedCheck_1322_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v___x_1313_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1322_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v_snd_1318_; lean_object* v___x_1320_; 
v_snd_1318_ = lean_ctor_get(v_a_1314_, 1);
lean_inc(v_snd_1318_);
lean_dec(v_a_1314_);
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 0, v_snd_1318_);
v___x_1320_ = v___x_1316_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v_snd_1318_);
v___x_1320_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
return v___x_1320_;
}
}
}
else
{
lean_object* v_a_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1330_; 
v_a_1323_ = lean_ctor_get(v___x_1313_, 0);
v_isSharedCheck_1330_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1330_ == 0)
{
v___x_1325_ = v___x_1313_;
v_isShared_1326_ = v_isSharedCheck_1330_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_a_1323_);
lean_dec(v___x_1313_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1330_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1328_; 
if (v_isShared_1326_ == 0)
{
v___x_1328_ = v___x_1325_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_a_1323_);
v___x_1328_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
return v___x_1328_;
}
}
}
}
else
{
lean_object* v_a_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1338_; 
v_a_1331_ = lean_ctor_get(v___x_1307_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1333_ = v___x_1307_;
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_a_1331_);
lean_dec(v___x_1307_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1336_; 
if (v_isShared_1334_ == 0)
{
v___x_1336_ = v___x_1333_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_a_1331_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo___boxed(lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_){
_start:
{
lean_object* v_res_1350_; 
v_res_1350_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_);
lean_dec(v_a_1348_);
lean_dec_ref(v_a_1347_);
lean_dec(v_a_1346_);
lean_dec_ref(v_a_1345_);
lean_dec(v_a_1344_);
lean_dec_ref(v_a_1343_);
lean_dec(v_a_1342_);
lean_dec_ref(v_a_1341_);
lean_dec(v_a_1340_);
lean_dec(v_a_1339_);
return v_res_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(lean_object* v_info_1351_){
_start:
{
lean_object* v_maxLowerCoeff_1352_; lean_object* v_maxUpperCoeff_1353_; lean_object* v_maxDvdCoeff_1354_; lean_object* v___y_1356_; uint8_t v___x_1358_; 
v_maxLowerCoeff_1352_ = lean_ctor_get(v_info_1351_, 0);
v_maxUpperCoeff_1353_ = lean_ctor_get(v_info_1351_, 1);
v_maxDvdCoeff_1354_ = lean_ctor_get(v_info_1351_, 2);
v___x_1358_ = lean_nat_dec_le(v_maxLowerCoeff_1352_, v_maxUpperCoeff_1353_);
if (v___x_1358_ == 0)
{
v___y_1356_ = v_maxUpperCoeff_1353_;
goto v___jp_1355_;
}
else
{
v___y_1356_ = v_maxLowerCoeff_1352_;
goto v___jp_1355_;
}
v___jp_1355_:
{
uint8_t v___x_1357_; 
v___x_1357_ = lean_nat_dec_le(v_maxDvdCoeff_1354_, v___y_1356_);
if (v___x_1357_ == 0)
{
lean_inc(v_maxDvdCoeff_1354_);
return v_maxDvdCoeff_1354_;
}
else
{
lean_inc(v___y_1356_);
return v___y_1356_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081___boxed(lean_object* v_info_1359_){
_start:
{
lean_object* v_res_1360_; 
v_res_1360_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v_info_1359_);
lean_dec_ref(v_info_1359_);
return v_res_1360_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(lean_object* v_infos_1361_, lean_object* v_x_1362_, lean_object* v_y_1363_){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; uint8_t v___x_1369_; 
v___x_1364_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1365_ = lean_array_get_borrowed(v___x_1364_, v_infos_1361_, v_x_1362_);
v___x_1366_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_1365_);
v___x_1367_ = lean_array_get_borrowed(v___x_1364_, v_infos_1361_, v_y_1363_);
v___x_1368_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_1367_);
v___x_1369_ = lean_nat_dec_lt(v___x_1366_, v___x_1368_);
if (v___x_1369_ == 0)
{
uint8_t v___x_1370_; 
v___x_1370_ = lean_nat_dec_eq(v___x_1366_, v___x_1368_);
lean_dec(v___x_1368_);
lean_dec(v___x_1366_);
if (v___x_1370_ == 0)
{
uint8_t v___x_1371_; 
v___x_1371_ = 0;
return v___x_1371_;
}
else
{
uint8_t v___x_1372_; 
v___x_1372_ = 1;
return v___x_1372_;
}
}
else
{
uint8_t v___x_1373_; 
lean_dec(v___x_1368_);
lean_dec(v___x_1366_);
v___x_1373_ = 2;
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081___boxed(lean_object* v_infos_1374_, lean_object* v_x_1375_, lean_object* v_y_1376_){
_start:
{
uint8_t v_res_1377_; lean_object* v_r_1378_; 
v_res_1377_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(v_infos_1374_, v_x_1375_, v_y_1376_);
lean_dec(v_y_1376_);
lean_dec(v_x_1375_);
lean_dec_ref(v_infos_1374_);
v_r_1378_ = lean_box(v_res_1377_);
return v_r_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(lean_object* v_info_1379_){
_start:
{
lean_object* v_maxLowerCoeff_1380_; lean_object* v_maxUpperCoeff_1381_; lean_object* v_maxDvdCoeff_1382_; lean_object* v___y_1384_; uint8_t v___x_1386_; 
v_maxLowerCoeff_1380_ = lean_ctor_get(v_info_1379_, 0);
v_maxUpperCoeff_1381_ = lean_ctor_get(v_info_1379_, 1);
v_maxDvdCoeff_1382_ = lean_ctor_get(v_info_1379_, 2);
v___x_1386_ = lean_nat_dec_le(v_maxLowerCoeff_1380_, v_maxUpperCoeff_1381_);
if (v___x_1386_ == 0)
{
v___y_1384_ = v_maxLowerCoeff_1380_;
goto v___jp_1383_;
}
else
{
v___y_1384_ = v_maxUpperCoeff_1381_;
goto v___jp_1383_;
}
v___jp_1383_:
{
uint8_t v___x_1385_; 
v___x_1385_ = lean_nat_dec_le(v_maxDvdCoeff_1382_, v___y_1384_);
if (v___x_1385_ == 0)
{
lean_inc(v_maxDvdCoeff_1382_);
return v_maxDvdCoeff_1382_;
}
else
{
lean_inc(v___y_1384_);
return v___y_1384_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082___boxed(lean_object* v_info_1387_){
_start:
{
lean_object* v_res_1388_; 
v_res_1388_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v_info_1387_);
lean_dec_ref(v_info_1387_);
return v_res_1388_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(lean_object* v_infos_1389_, lean_object* v_x_1390_, lean_object* v_y_1391_){
_start:
{
lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; uint8_t v___x_1397_; 
v___x_1392_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1393_ = lean_array_get_borrowed(v___x_1392_, v_infos_1389_, v_x_1390_);
v___x_1394_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v___x_1393_);
v___x_1395_ = lean_array_get_borrowed(v___x_1392_, v_infos_1389_, v_y_1391_);
v___x_1396_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v___x_1395_);
v___x_1397_ = lean_nat_dec_lt(v___x_1394_, v___x_1396_);
if (v___x_1397_ == 0)
{
uint8_t v___x_1398_; 
v___x_1398_ = lean_nat_dec_eq(v___x_1394_, v___x_1396_);
lean_dec(v___x_1396_);
lean_dec(v___x_1394_);
if (v___x_1398_ == 0)
{
uint8_t v___x_1399_; 
v___x_1399_ = 0;
return v___x_1399_;
}
else
{
uint8_t v___x_1400_; 
v___x_1400_ = 1;
return v___x_1400_;
}
}
else
{
uint8_t v___x_1401_; 
lean_dec(v___x_1396_);
lean_dec(v___x_1394_);
v___x_1401_ = 2;
return v___x_1401_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082___boxed(lean_object* v_infos_1402_, lean_object* v_x_1403_, lean_object* v_y_1404_){
_start:
{
uint8_t v_res_1405_; lean_object* v_r_1406_; 
v_res_1405_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(v_infos_1402_, v_x_1403_, v_y_1404_);
lean_dec(v_y_1404_);
lean_dec(v_x_1403_);
lean_dec_ref(v_infos_1402_);
v_r_1406_ = lean_box(v_res_1405_);
return v_r_1406_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(lean_object* v_infos_1407_, lean_object* v_x_1408_, lean_object* v_y_1409_){
_start:
{
lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v_minCoeff_1412_; lean_object* v___x_1413_; lean_object* v_minCoeff_1414_; uint8_t v___x_1415_; 
v___x_1410_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1411_ = lean_array_get_borrowed(v___x_1410_, v_infos_1407_, v_x_1408_);
v_minCoeff_1412_ = lean_ctor_get(v___x_1411_, 3);
v___x_1413_ = lean_array_get_borrowed(v___x_1410_, v_infos_1407_, v_y_1409_);
v_minCoeff_1414_ = lean_ctor_get(v___x_1413_, 3);
v___x_1415_ = lean_nat_dec_lt(v_minCoeff_1412_, v_minCoeff_1414_);
if (v___x_1415_ == 0)
{
uint8_t v___x_1416_; 
v___x_1416_ = lean_nat_dec_eq(v_minCoeff_1412_, v_minCoeff_1414_);
if (v___x_1416_ == 0)
{
uint8_t v___x_1417_; 
v___x_1417_ = 0;
return v___x_1417_;
}
else
{
uint8_t v___x_1418_; 
v___x_1418_ = 1;
return v___x_1418_;
}
}
else
{
uint8_t v___x_1419_; 
v___x_1419_ = 2;
return v___x_1419_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083___boxed(lean_object* v_infos_1420_, lean_object* v_x_1421_, lean_object* v_y_1422_){
_start:
{
uint8_t v_res_1423_; lean_object* v_r_1424_; 
v_res_1423_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(v_infos_1420_, v_x_1421_, v_y_1422_);
lean_dec(v_y_1422_);
lean_dec(v_x_1421_);
lean_dec_ref(v_infos_1420_);
v_r_1424_ = lean_box(v_res_1423_);
return v_r_1424_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(lean_object* v_infos_1425_, lean_object* v_x_1426_, lean_object* v_y_1427_){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v_penalty_1430_; lean_object* v___x_1431_; lean_object* v_penalty_1432_; uint8_t v___x_1433_; 
v___x_1428_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1429_ = lean_array_get_borrowed(v___x_1428_, v_infos_1425_, v_x_1426_);
v_penalty_1430_ = lean_ctor_get(v___x_1429_, 4);
v___x_1431_ = lean_array_get_borrowed(v___x_1428_, v_infos_1425_, v_y_1427_);
v_penalty_1432_ = lean_ctor_get(v___x_1431_, 4);
v___x_1433_ = lean_nat_dec_lt(v_penalty_1430_, v_penalty_1432_);
if (v___x_1433_ == 0)
{
uint8_t v___x_1434_; 
v___x_1434_ = lean_nat_dec_eq(v_penalty_1430_, v_penalty_1432_);
if (v___x_1434_ == 0)
{
uint8_t v___x_1435_; 
v___x_1435_ = 0;
return v___x_1435_;
}
else
{
uint8_t v___x_1436_; 
v___x_1436_ = 1;
return v___x_1436_;
}
}
else
{
uint8_t v___x_1437_; 
v___x_1437_ = 2;
return v___x_1437_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty___boxed(lean_object* v_infos_1438_, lean_object* v_x_1439_, lean_object* v_y_1440_){
_start:
{
uint8_t v_res_1441_; lean_object* v_r_1442_; 
v_res_1441_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(v_infos_1438_, v_x_1439_, v_y_1440_);
lean_dec(v_y_1440_);
lean_dec(v_x_1439_);
lean_dec_ref(v_infos_1438_);
v_r_1442_ = lean_box(v_res_1441_);
return v_r_1442_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(lean_object* v_infos_1443_, lean_object* v_x_1444_, lean_object* v_y_1445_){
_start:
{
uint8_t v___y_1447_; uint8_t v___y_1453_; uint8_t v___y_1456_; uint8_t v___x_1458_; 
v___x_1458_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(v_infos_1443_, v_x_1444_, v_y_1445_);
if (v___x_1458_ == 1)
{
uint8_t v___x_1459_; 
v___x_1459_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(v_infos_1443_, v_x_1444_, v_y_1445_);
v___y_1456_ = v___x_1459_;
goto v___jp_1455_;
}
else
{
v___y_1456_ = v___x_1458_;
goto v___jp_1455_;
}
v___jp_1446_:
{
if (v___y_1447_ == 1)
{
uint8_t v___x_1448_; 
v___x_1448_ = lean_nat_dec_lt(v_x_1444_, v_y_1445_);
if (v___x_1448_ == 0)
{
uint8_t v___x_1449_; 
v___x_1449_ = lean_nat_dec_eq(v_x_1444_, v_y_1445_);
if (v___x_1449_ == 0)
{
uint8_t v___x_1450_; 
v___x_1450_ = 2;
return v___x_1450_;
}
else
{
return v___y_1447_;
}
}
else
{
uint8_t v___x_1451_; 
v___x_1451_ = 0;
return v___x_1451_;
}
}
else
{
return v___y_1447_;
}
}
v___jp_1452_:
{
if (v___y_1453_ == 1)
{
uint8_t v___x_1454_; 
v___x_1454_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(v_infos_1443_, v_x_1444_, v_y_1445_);
v___y_1447_ = v___x_1454_;
goto v___jp_1446_;
}
else
{
v___y_1447_ = v___y_1453_;
goto v___jp_1446_;
}
}
v___jp_1455_:
{
if (v___y_1456_ == 1)
{
uint8_t v___x_1457_; 
v___x_1457_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(v_infos_1443_, v_x_1444_, v_y_1445_);
v___y_1453_ = v___x_1457_;
goto v___jp_1452_;
}
else
{
v___y_1453_ = v___y_1456_;
goto v___jp_1452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp___boxed(lean_object* v_infos_1460_, lean_object* v_x_1461_, lean_object* v_y_1462_){
_start:
{
uint8_t v_res_1463_; lean_object* v_r_1464_; 
v_res_1463_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(v_infos_1460_, v_x_1461_, v_y_1462_);
lean_dec(v_y_1462_);
lean_dec(v_x_1461_);
lean_dec_ref(v_infos_1460_);
v_r_1464_ = lean_box(v_res_1463_);
return v_r_1464_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(lean_object* v_infos_1465_, lean_object* v_x_1466_, lean_object* v_y_1467_){
_start:
{
uint8_t v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; uint8_t v___x_1472_; 
v___x_1468_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(v_infos_1465_, v_x_1466_, v_y_1467_);
v___x_1469_ = lean_box(v___x_1468_);
v___x_1470_ = lean_obj_tag_nat(v___x_1469_);
lean_dec(v___x_1469_);
v___x_1471_ = lean_unsigned_to_nat(0u);
v___x_1472_ = lean_nat_dec_eq(v___x_1470_, v___x_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0___boxed(lean_object* v_infos_1473_, lean_object* v_x_1474_, lean_object* v_y_1475_){
_start:
{
uint8_t v_res_1476_; lean_object* v_r_1477_; 
v_res_1476_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1473_, v_x_1474_, v_y_1475_);
lean_dec(v_y_1475_);
lean_dec(v_x_1474_);
lean_dec_ref(v_infos_1473_);
v_r_1477_ = lean_box(v_res_1476_);
return v_r_1477_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(lean_object* v_infos_1478_, lean_object* v_as_1479_, size_t v_lo_1480_, size_t v_hi_1481_, size_t v_i_1482_, size_t v_k_1483_){
_start:
{
uint8_t v___x_1484_; 
v___x_1484_ = lean_usize_dec_lt(v_k_1483_, v_hi_1481_);
if (v___x_1484_ == 0)
{
uint8_t v___x_1485_; 
v___x_1485_ = lean_usize_dec_eq(v_lo_1480_, v_hi_1481_);
if (v___x_1485_ == 0)
{
lean_object* v_as_1486_; uint8_t v___x_1487_; 
v_as_1486_ = lean_array_uswap(v_as_1479_, v_i_1482_, v_hi_1481_);
v___x_1487_ = lean_usize_dec_le(v_hi_1481_, v_i_1482_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; size_t v___x_1489_; size_t v___x_1490_; 
v___x_1488_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1478_, v_as_1486_, v_lo_1480_, v_i_1482_, v_lo_1480_, v_lo_1480_);
v___x_1489_ = ((size_t)1ULL);
v___x_1490_ = lean_usize_add(v_i_1482_, v___x_1489_);
v_as_1479_ = v___x_1488_;
v_lo_1480_ = v___x_1490_;
v_i_1482_ = v___x_1490_;
v_k_1483_ = v___x_1490_;
goto _start;
}
else
{
return v_as_1486_;
}
}
else
{
return v_as_1479_;
}
}
else
{
lean_object* v___y_1493_; uint8_t v___x_1505_; 
v___x_1505_ = lean_usize_dec_eq(v_k_1483_, v_lo_1480_);
if (v___x_1505_ == 0)
{
v___y_1493_ = v_as_1479_;
goto v___jp_1492_;
}
else
{
size_t v___x_1506_; size_t v___x_1507_; size_t v___x_1508_; size_t v_mid_1509_; lean_object* v___y_1511_; lean_object* v___y_1517_; lean_object* v___x_1522_; lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1506_ = lean_usize_sub(v_hi_1481_, v_lo_1480_);
v___x_1507_ = ((size_t)1ULL);
v___x_1508_ = lean_usize_shift_right(v___x_1506_, v___x_1507_);
v_mid_1509_ = lean_usize_add(v_lo_1480_, v___x_1508_);
v___x_1522_ = lean_array_uget_borrowed(v_as_1479_, v_mid_1509_);
v___x_1523_ = lean_array_uget_borrowed(v_as_1479_, v_lo_1480_);
v___x_1524_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1478_, v___x_1522_, v___x_1523_);
if (v___x_1524_ == 0)
{
v___y_1517_ = v_as_1479_;
goto v___jp_1516_;
}
else
{
lean_object* v___x_1525_; 
v___x_1525_ = lean_array_uswap(v_as_1479_, v_lo_1480_, v_mid_1509_);
v___y_1517_ = v___x_1525_;
goto v___jp_1516_;
}
v___jp_1510_:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1512_ = lean_array_uget_borrowed(v___y_1511_, v_mid_1509_);
v___x_1513_ = lean_array_uget_borrowed(v___y_1511_, v_hi_1481_);
v___x_1514_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1478_, v___x_1512_, v___x_1513_);
if (v___x_1514_ == 0)
{
v___y_1493_ = v___y_1511_;
goto v___jp_1492_;
}
else
{
lean_object* v___x_1515_; 
v___x_1515_ = lean_array_uswap(v___y_1511_, v_mid_1509_, v_hi_1481_);
v___y_1493_ = v___x_1515_;
goto v___jp_1492_;
}
}
v___jp_1516_:
{
lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; 
v___x_1518_ = lean_array_uget_borrowed(v___y_1517_, v_hi_1481_);
v___x_1519_ = lean_array_uget_borrowed(v___y_1517_, v_lo_1480_);
v___x_1520_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1478_, v___x_1518_, v___x_1519_);
if (v___x_1520_ == 0)
{
v___y_1511_ = v___y_1517_;
goto v___jp_1510_;
}
else
{
lean_object* v___x_1521_; 
v___x_1521_ = lean_array_uswap(v___y_1517_, v_lo_1480_, v_hi_1481_);
v___y_1511_ = v___x_1521_;
goto v___jp_1510_;
}
}
}
v___jp_1492_:
{
lean_object* v___x_1494_; lean_object* v___x_1495_; uint8_t v___x_1496_; 
v___x_1494_ = lean_array_uget_borrowed(v___y_1493_, v_k_1483_);
v___x_1495_ = lean_array_uget_borrowed(v___y_1493_, v_hi_1481_);
v___x_1496_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0(v_infos_1478_, v___x_1494_, v___x_1495_);
if (v___x_1496_ == 0)
{
size_t v___x_1497_; size_t v___x_1498_; 
v___x_1497_ = ((size_t)1ULL);
v___x_1498_ = lean_usize_add(v_k_1483_, v___x_1497_);
v_as_1479_ = v___y_1493_;
v_k_1483_ = v___x_1498_;
goto _start;
}
else
{
lean_object* v___x_1500_; size_t v___x_1501_; size_t v___x_1502_; size_t v___x_1503_; 
v___x_1500_ = lean_array_uswap(v___y_1493_, v_i_1482_, v_k_1483_);
v___x_1501_ = ((size_t)1ULL);
v___x_1502_ = lean_usize_add(v_i_1482_, v___x_1501_);
v___x_1503_ = lean_usize_add(v_k_1483_, v___x_1501_);
v_as_1479_ = v___x_1500_;
v_i_1482_ = v___x_1502_;
v_k_1483_ = v___x_1503_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___boxed(lean_object* v_infos_1526_, lean_object* v_as_1527_, lean_object* v_lo_1528_, lean_object* v_hi_1529_, lean_object* v_i_1530_, lean_object* v_k_1531_){
_start:
{
size_t v_lo_boxed_1532_; size_t v_hi_boxed_1533_; size_t v_i_boxed_1534_; size_t v_k_boxed_1535_; lean_object* v_res_1536_; 
v_lo_boxed_1532_ = lean_unbox_usize(v_lo_1528_);
lean_dec(v_lo_1528_);
v_hi_boxed_1533_ = lean_unbox_usize(v_hi_1529_);
lean_dec(v_hi_1529_);
v_i_boxed_1534_ = lean_unbox_usize(v_i_1530_);
lean_dec(v_i_1530_);
v_k_boxed_1535_ = lean_unbox_usize(v_k_1531_);
lean_dec(v_k_1531_);
v_res_1536_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1526_, v_as_1527_, v_lo_boxed_1532_, v_hi_boxed_1533_, v_i_boxed_1534_, v_k_boxed_1535_);
lean_dec_ref(v_infos_1526_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(lean_object* v_infos_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_){
_start:
{
lean_object* v___f_1541_; lean_object* v___x_1542_; 
lean_inc_ref(v_infos_1537_);
v___f_1541_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1541_, 0, v_infos_1537_);
v___x_1542_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1538_, v_a_1539_);
if (lean_ptr_tag(v___x_1542_) == 0)
{
lean_object* v_a_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1576_; 
v_a_1543_ = lean_ctor_get(v___x_1542_, 0);
v_isSharedCheck_1576_ = !lean_is_exclusive(v___x_1542_);
if (v_isSharedCheck_1576_ == 0)
{
v___x_1545_ = v___x_1542_;
v_isShared_1546_ = v_isSharedCheck_1576_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_a_1543_);
lean_dec(v___x_1542_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1576_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v_vars_1547_; lean_object* v_size_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___x_1567_; uint8_t v___x_1568_; 
v_vars_1547_ = lean_ctor_get(v_a_1543_, 0);
lean_inc_ref(v_vars_1547_);
lean_dec(v_a_1543_);
v_size_1548_ = lean_ctor_get(v_vars_1547_, 2);
lean_inc(v_size_1548_);
lean_dec_ref(v_vars_1547_);
v___x_1549_ = l_Array_range(v_size_1548_);
v___x_1550_ = lean_array_get_size(v___x_1549_);
v___x_1567_ = lean_unsigned_to_nat(0u);
v___x_1568_ = lean_nat_dec_eq(v___x_1550_, v___x_1567_);
if (v___x_1568_ == 0)
{
lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___y_1572_; uint8_t v___x_1574_; 
v___x_1569_ = lean_unsigned_to_nat(1u);
v___x_1570_ = lean_nat_sub(v___x_1550_, v___x_1569_);
v___x_1574_ = lean_nat_dec_le(v___x_1567_, v___x_1570_);
if (v___x_1574_ == 0)
{
lean_inc(v___x_1570_);
v___y_1572_ = v___x_1570_;
goto v___jp_1571_;
}
else
{
v___y_1572_ = v___x_1567_;
goto v___jp_1571_;
}
v___jp_1571_:
{
uint8_t v___x_1573_; 
v___x_1573_ = lean_nat_dec_le(v___y_1572_, v___x_1570_);
if (v___x_1573_ == 0)
{
lean_dec(v___x_1570_);
lean_inc(v___y_1572_);
v___y_1552_ = v___y_1572_;
v___y_1553_ = v___y_1572_;
goto v___jp_1551_;
}
else
{
v___y_1552_ = v___y_1572_;
v___y_1553_ = v___x_1570_;
goto v___jp_1551_;
}
}
}
else
{
lean_object* v___x_1575_; 
lean_del_object(v___x_1545_);
lean_dec_ref(v___f_1541_);
lean_dec_ref(v_infos_1537_);
v___x_1575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1549_);
return v___x_1575_;
}
v___jp_1551_:
{
size_t v___x_1554_; lean_object* v___x_1555_; uint8_t v___x_1556_; 
v___x_1554_ = lean_usize_of_nat(v___x_1550_);
v___x_1555_ = lean_usize_to_nat(v___x_1554_);
v___x_1556_ = lean_nat_dec_eq(v___x_1555_, v___x_1550_);
lean_dec(v___x_1555_);
if (v___x_1556_ == 0)
{
lean_object* v___x_1557_; lean_object* v___x_1559_; 
lean_dec_ref(v_infos_1537_);
v___x_1557_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_1541_, v___x_1550_, v___x_1549_, v___y_1552_, v___y_1553_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1553_);
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 0, v___x_1557_);
v___x_1559_ = v___x_1545_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v___x_1557_);
v___x_1559_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
return v___x_1559_;
}
}
else
{
size_t v_lo_1561_; size_t v_hi_1562_; lean_object* v___x_1563_; lean_object* v___x_1565_; 
lean_dec_ref(v___f_1541_);
v_lo_1561_ = lean_usize_of_nat(v___y_1552_);
lean_dec(v___y_1552_);
v_hi_1562_ = lean_usize_of_nat(v___y_1553_);
lean_dec(v___y_1553_);
v___x_1563_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1537_, v___x_1549_, v_lo_1561_, v_hi_1562_, v_lo_1561_, v_lo_1561_);
lean_dec_ref(v_infos_1537_);
if (v_isShared_1546_ == 0)
{
lean_ctor_set(v___x_1545_, 0, v___x_1563_);
v___x_1565_ = v___x_1545_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v___x_1563_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
return v___x_1565_;
}
}
}
}
}
else
{
lean_object* v_a_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1584_; 
lean_dec_ref(v___f_1541_);
lean_dec_ref(v_infos_1537_);
v_a_1577_ = lean_ctor_get(v___x_1542_, 0);
v_isSharedCheck_1584_ = !lean_is_exclusive(v___x_1542_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1579_ = v___x_1542_;
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_a_1577_);
lean_dec(v___x_1542_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___x_1582_; 
if (v_isShared_1580_ == 0)
{
v___x_1582_ = v___x_1579_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v_a_1577_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
return v___x_1582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___boxed(lean_object* v_infos_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_infos_1585_, v_a_1586_, v_a_1587_);
lean_dec_ref(v_a_1587_);
lean_dec(v_a_1586_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(lean_object* v_infos_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_infos_1590_, v_a_1591_, v_a_1599_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___boxed(lean_object* v_infos_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(v_infos_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_);
lean_dec(v_a_1613_);
lean_dec_ref(v_a_1612_);
lean_dec(v_a_1611_);
lean_dec_ref(v_a_1610_);
lean_dec(v_a_1609_);
lean_dec_ref(v_a_1608_);
lean_dec(v_a_1607_);
lean_dec_ref(v_a_1606_);
lean_dec(v_a_1605_);
lean_dec(v_a_1604_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(lean_object* v_infos_1616_, lean_object* v_n_1617_, lean_object* v_as_1618_, size_t v_lo_1619_, size_t v_hi_1620_, size_t v_i_1621_, size_t v_k_1622_, lean_object* v_hli_1623_, lean_object* v_hik_1624_, lean_object* v_hkh_1625_, lean_object* v_hhn_1626_){
_start:
{
lean_object* v___x_1627_; 
v___x_1627_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1616_, v_as_1618_, v_lo_1619_, v_hi_1620_, v_i_1621_, v_k_1622_);
return v___x_1627_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___boxed(lean_object* v_infos_1628_, lean_object* v_n_1629_, lean_object* v_as_1630_, lean_object* v_lo_1631_, lean_object* v_hi_1632_, lean_object* v_i_1633_, lean_object* v_k_1634_, lean_object* v_hli_1635_, lean_object* v_hik_1636_, lean_object* v_hkh_1637_, lean_object* v_hhn_1638_){
_start:
{
size_t v_lo_boxed_1639_; size_t v_hi_boxed_1640_; size_t v_i_boxed_1641_; size_t v_k_boxed_1642_; lean_object* v_res_1643_; 
v_lo_boxed_1639_ = lean_unbox_usize(v_lo_1631_);
lean_dec(v_lo_1631_);
v_hi_boxed_1640_ = lean_unbox_usize(v_hi_1632_);
lean_dec(v_hi_1632_);
v_i_boxed_1641_ = lean_unbox_usize(v_i_1633_);
lean_dec(v_i_1633_);
v_k_boxed_1642_ = lean_unbox_usize(v_k_1634_);
lean_dec(v_k_1634_);
v_res_1643_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(v_infos_1628_, v_n_1629_, v_as_1630_, v_lo_boxed_1639_, v_hi_boxed_1640_, v_i_boxed_1641_, v_k_boxed_1642_, v_hli_1635_, v_hik_1636_, v_hkh_1637_, v_hhn_1638_);
lean_dec(v_n_1629_);
lean_dec_ref(v_infos_1628_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(lean_object* v_perm_1644_, lean_object* v_range_1645_, lean_object* v_b_1646_, lean_object* v_i_1647_){
_start:
{
lean_object* v_stop_1648_; lean_object* v_step_1649_; uint8_t v___x_1650_; 
v_stop_1648_ = lean_ctor_get(v_range_1645_, 1);
v_step_1649_ = lean_ctor_get(v_range_1645_, 2);
v___x_1650_ = lean_nat_dec_lt(v_i_1647_, v_stop_1648_);
if (v___x_1650_ == 0)
{
lean_dec(v_i_1647_);
return v_b_1646_;
}
else
{
lean_object* v___x_1651_; lean_object* v_inv_1652_; lean_object* v___x_1653_; 
v___x_1651_ = lean_array_fget_borrowed(v_perm_1644_, v_i_1647_);
lean_inc(v_i_1647_);
v_inv_1652_ = lean_array_set(v_b_1646_, v___x_1651_, v_i_1647_);
v___x_1653_ = lean_nat_add(v_i_1647_, v_step_1649_);
lean_dec(v_i_1647_);
v_b_1646_ = v_inv_1652_;
v_i_1647_ = v___x_1653_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg___boxed(lean_object* v_perm_1655_, lean_object* v_range_1656_, lean_object* v_b_1657_, lean_object* v_i_1658_){
_start:
{
lean_object* v_res_1659_; 
v_res_1659_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1655_, v_range_1656_, v_b_1657_, v_i_1658_);
lean_dec_ref(v_range_1656_);
lean_dec_ref(v_perm_1655_);
return v_res_1659_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(lean_object* v_perm_1660_){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v_inv_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1661_ = lean_array_get_size(v_perm_1660_);
v___x_1662_ = lean_unsigned_to_nat(0u);
v_inv_1663_ = lean_mk_array(v___x_1661_, v___x_1662_);
v___x_1664_ = lean_unsigned_to_nat(1u);
v___x_1665_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1662_);
lean_ctor_set(v___x_1665_, 1, v___x_1661_);
lean_ctor_set(v___x_1665_, 2, v___x_1664_);
v___x_1666_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1660_, v___x_1665_, v_inv_1663_, v___x_1662_);
lean_dec_ref_known(v___x_1665_, 3);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv___boxed(lean_object* v_perm_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(v_perm_1667_);
lean_dec_ref(v_perm_1667_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0(lean_object* v_perm_1669_, lean_object* v_range_1670_, lean_object* v_b_1671_, lean_object* v_i_1672_, lean_object* v_hs_1673_, lean_object* v_hl_1674_){
_start:
{
lean_object* v___x_1675_; 
v___x_1675_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1669_, v_range_1670_, v_b_1671_, v_i_1672_);
return v___x_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___boxed(lean_object* v_perm_1676_, lean_object* v_range_1677_, lean_object* v_b_1678_, lean_object* v_i_1679_, lean_object* v_hs_1680_, lean_object* v_hl_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0(v_perm_1676_, v_range_1677_, v_b_1678_, v_i_1679_, v_hs_1680_, v_hl_1681_);
lean_dec_ref(v_range_1677_);
lean_dec_ref(v_perm_1676_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder(lean_object* v_p_1683_, lean_object* v_old2new_1684_){
_start:
{
if (lean_ptr_tag(v_p_1683_) == 0)
{
return v_p_1683_;
}
else
{
lean_object* v_k_1685_; lean_object* v_v_1686_; lean_object* v_p_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1697_; 
v_k_1685_ = lean_ctor_get(v_p_1683_, 0);
v_v_1686_ = lean_ctor_get(v_p_1683_, 1);
v_p_1687_ = lean_ctor_get(v_p_1683_, 2);
v_isSharedCheck_1697_ = !lean_is_exclusive(v_p_1683_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1689_ = v_p_1683_;
v_isShared_1690_ = v_isSharedCheck_1697_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_p_1687_);
lean_inc(v_v_1686_);
lean_inc(v_k_1685_);
lean_dec(v_p_1683_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1697_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1695_; 
v___x_1691_ = lean_unsigned_to_nat(0u);
v___x_1692_ = lean_array_get_borrowed(v___x_1691_, v_old2new_1684_, v_v_1686_);
lean_dec(v_v_1686_);
v___x_1693_ = l_Int_Internal_Linear_Poly_reorder(v_p_1687_, v_old2new_1684_);
lean_inc(v___x_1692_);
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 2, v___x_1693_);
lean_ctor_set(v___x_1689_, 1, v___x_1692_);
v___x_1695_ = v___x_1689_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_k_1685_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v___x_1692_);
lean_ctor_set(v_reuseFailAlloc_1696_, 2, v___x_1693_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder___boxed(lean_object* v_p_1698_, lean_object* v_old2new_1699_){
_start:
{
lean_object* v_res_1700_; 
v_res_1700_ = l_Int_Internal_Linear_Poly_reorder(v_p_1698_, v_old2new_1699_);
lean_dec_ref(v_old2new_1699_);
return v_res_1700_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(lean_object* v_c_1701_, lean_object* v_old2new_1702_){
_start:
{
lean_object* v_d_1703_; lean_object* v_p_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v_d_1703_ = lean_ctor_get(v_c_1701_, 0);
lean_inc(v_d_1703_);
v_p_1704_ = lean_ctor_get(v_c_1701_, 1);
lean_inc_ref(v_p_1704_);
v___x_1705_ = l_Int_Internal_Linear_Poly_reorder(v_p_1704_, v_old2new_1702_);
v___x_1706_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1706_, 0, v_c_1701_);
v___x_1707_ = lean_box(0);
v___x_1708_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1708_, 0, v_d_1703_);
lean_ctor_set(v___x_1708_, 1, v___x_1705_);
lean_ctor_set(v___x_1708_, 2, v___x_1706_);
lean_ctor_set(v___x_1708_, 3, v___x_1707_);
v___x_1709_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(v___x_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder___boxed(lean_object* v_c_1710_, lean_object* v_old2new_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(v_c_1710_, v_old2new_1711_);
lean_dec_ref(v_old2new_1711_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(lean_object* v_c_1713_, lean_object* v_old2new_1714_){
_start:
{
lean_object* v_p_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v_p_1715_ = lean_ctor_get(v_c_1713_, 0);
lean_inc_ref(v_p_1715_);
v___x_1716_ = l_Int_Internal_Linear_Poly_reorder(v_p_1715_, v_old2new_1714_);
v___x_1717_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1717_, 0, v_c_1713_);
v___x_1718_ = lean_box(0);
v___x_1719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1716_);
lean_ctor_set(v___x_1719_, 1, v___x_1717_);
lean_ctor_set(v___x_1719_, 2, v___x_1718_);
v___x_1720_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_norm(v___x_1719_);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder___boxed(lean_object* v_c_1721_, lean_object* v_old2new_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_c_1721_, v_old2new_1722_);
lean_dec_ref(v_old2new_1722_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(lean_object* v_c_1724_, lean_object* v_old2new_1725_){
_start:
{
lean_object* v_p_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
v_p_1726_ = lean_ctor_get(v_c_1724_, 0);
lean_inc_ref(v_p_1726_);
v___x_1727_ = l_Int_Internal_Linear_Poly_reorder(v_p_1726_, v_old2new_1725_);
v___x_1728_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1728_, 0, v_c_1724_);
v___x_1729_ = lean_box(0);
v___x_1730_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1727_);
lean_ctor_set(v___x_1730_, 1, v___x_1728_);
lean_ctor_set(v___x_1730_, 2, v___x_1729_);
v___x_1731_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm(v___x_1730_);
return v___x_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder___boxed(lean_object* v_c_1732_, lean_object* v_old2new_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(v_c_1732_, v_old2new_1733_);
lean_dec_ref(v_old2new_1733_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(lean_object* v_c_1735_, lean_object* v_old2new_1736_){
_start:
{
lean_object* v_p_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v_p_1737_ = lean_ctor_get(v_c_1735_, 0);
lean_inc_ref(v_p_1737_);
v___x_1738_ = l_Int_Internal_Linear_Poly_reorder(v_p_1737_, v_old2new_1736_);
v___x_1739_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1739_, 0, v_c_1735_);
v___x_1740_ = lean_box(0);
v___x_1741_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1741_, 0, v___x_1738_);
lean_ctor_set(v___x_1741_, 1, v___x_1739_);
lean_ctor_set(v___x_1741_, 2, v___x_1740_);
v___x_1742_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_norm(v___x_1741_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder___boxed(lean_object* v_c_1743_, lean_object* v_old2new_1744_){
_start:
{
lean_object* v_res_1745_; 
v_res_1745_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(v_c_1743_, v_old2new_1744_);
lean_dec_ref(v_old2new_1744_);
return v_res_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0(lean_object* v_new2old_1746_, lean_object* v_inst_1747_, lean_object* v_m_1748_, lean_object* v_i_1749_, lean_object* v_h_1750_, lean_object* v_____s_1751_){
_start:
{
lean_object* v_j_1752_; lean_object* v___x_1753_; lean_object* v_r_1754_; lean_object* v___x_1755_; 
v_j_1752_ = lean_array_fget_borrowed(v_new2old_1746_, v_i_1749_);
v___x_1753_ = l_Lean_PersistentArray_get_x21___redArg(v_inst_1747_, v_m_1748_, v_j_1752_);
v_r_1754_ = l_Lean_PersistentArray_push___redArg(v_____s_1751_, v___x_1753_);
v___x_1755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1755_, 0, v_r_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0___boxed(lean_object* v_new2old_1756_, lean_object* v_inst_1757_, lean_object* v_m_1758_, lean_object* v_i_1759_, lean_object* v_h_1760_, lean_object* v_____s_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0(v_new2old_1756_, v_inst_1757_, v_m_1758_, v_i_1759_, v_h_1760_, v_____s_1761_);
lean_dec(v_i_1759_);
lean_dec_ref(v_m_1758_);
lean_dec(v_inst_1757_);
lean_dec_ref(v_new2old_1756_);
return v_res_1762_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10(void){
_start:
{
lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1782_ = lean_unsigned_to_nat(32u);
v___x_1783_ = lean_mk_empty_array_with_capacity(v___x_1782_);
v___x_1784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1783_);
return v___x_1784_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11(void){
_start:
{
size_t v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v_r_1790_; 
v___x_1785_ = ((size_t)5ULL);
v___x_1786_ = lean_unsigned_to_nat(0u);
v___x_1787_ = lean_unsigned_to_nat(32u);
v___x_1788_ = lean_mk_empty_array_with_capacity(v___x_1787_);
v___x_1789_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10);
v_r_1790_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_r_1790_, 0, v___x_1789_);
lean_ctor_set(v_r_1790_, 1, v___x_1788_);
lean_ctor_set(v_r_1790_, 2, v___x_1786_);
lean_ctor_set(v_r_1790_, 3, v___x_1786_);
lean_ctor_set_usize(v_r_1790_, 4, v___x_1785_);
return v_r_1790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(lean_object* v_inst_1791_, lean_object* v_m_1792_, lean_object* v_new2old_1793_){
_start:
{
lean_object* v___f_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v_r_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
lean_inc_ref(v_new2old_1793_);
v___f_1794_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1794_, 0, v_new2old_1793_);
lean_closure_set(v___f_1794_, 1, v_inst_1791_);
lean_closure_set(v___f_1794_, 2, v_m_1792_);
v___x_1795_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__9));
v___x_1796_ = lean_unsigned_to_nat(0u);
v_r_1797_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11);
v___x_1798_ = lean_array_get_size(v_new2old_1793_);
lean_dec_ref(v_new2old_1793_);
v___x_1799_ = lean_unsigned_to_nat(1u);
v___x_1800_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1796_);
lean_ctor_set(v___x_1800_, 1, v___x_1798_);
lean_ctor_set(v___x_1800_, 2, v___x_1799_);
v___x_1801_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v___x_1795_, v___x_1800_, v___f_1794_, v_r_1797_, v___x_1796_, lean_box(0), lean_box(0));
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap(lean_object* v_00_u03b1_1802_, lean_object* v_inst_1803_, lean_object* v_m_1804_, lean_object* v_new2old_1805_){
_start:
{
lean_object* v___x_1806_; 
v___x_1806_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v_inst_1803_, v_m_1804_, v_new2old_1805_);
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_1807_, lean_object* v_x_1808_, lean_object* v_x_1809_, lean_object* v_x_1810_){
_start:
{
lean_object* v_ks_1811_; lean_object* v_vs_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1836_; 
v_ks_1811_ = lean_ctor_get(v_x_1807_, 0);
v_vs_1812_ = lean_ctor_get(v_x_1807_, 1);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_x_1807_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1814_ = v_x_1807_;
v_isShared_1815_ = v_isSharedCheck_1836_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_vs_1812_);
lean_inc(v_ks_1811_);
lean_dec(v_x_1807_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1836_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1816_; uint8_t v___x_1817_; 
v___x_1816_ = lean_array_get_size(v_ks_1811_);
v___x_1817_ = lean_nat_dec_lt(v_x_1808_, v___x_1816_);
if (v___x_1817_ == 0)
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1821_; 
lean_dec(v_x_1808_);
v___x_1818_ = lean_array_push(v_ks_1811_, v_x_1809_);
v___x_1819_ = lean_array_push(v_vs_1812_, v_x_1810_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 1, v___x_1819_);
lean_ctor_set(v___x_1814_, 0, v___x_1818_);
v___x_1821_ = v___x_1814_;
goto v_reusejp_1820_;
}
else
{
lean_object* v_reuseFailAlloc_1822_; 
v_reuseFailAlloc_1822_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1822_, 0, v___x_1818_);
lean_ctor_set(v_reuseFailAlloc_1822_, 1, v___x_1819_);
v___x_1821_ = v_reuseFailAlloc_1822_;
goto v_reusejp_1820_;
}
v_reusejp_1820_:
{
return v___x_1821_;
}
}
else
{
lean_object* v_k_x27_1823_; uint8_t v___x_1824_; 
v_k_x27_1823_ = lean_array_fget_borrowed(v_ks_1811_, v_x_1808_);
v___x_1824_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_1809_, v_k_x27_1823_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1826_; 
if (v_isShared_1815_ == 0)
{
v___x_1826_ = v___x_1814_;
goto v_reusejp_1825_;
}
else
{
lean_object* v_reuseFailAlloc_1830_; 
v_reuseFailAlloc_1830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1830_, 0, v_ks_1811_);
lean_ctor_set(v_reuseFailAlloc_1830_, 1, v_vs_1812_);
v___x_1826_ = v_reuseFailAlloc_1830_;
goto v_reusejp_1825_;
}
v_reusejp_1825_:
{
lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1827_ = lean_unsigned_to_nat(1u);
v___x_1828_ = lean_nat_add(v_x_1808_, v___x_1827_);
lean_dec(v_x_1808_);
v_x_1807_ = v___x_1826_;
v_x_1808_ = v___x_1828_;
goto _start;
}
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1831_ = lean_array_fset(v_ks_1811_, v_x_1808_, v_x_1809_);
v___x_1832_ = lean_array_fset(v_vs_1812_, v_x_1808_, v_x_1810_);
lean_dec(v_x_1808_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 1, v___x_1832_);
lean_ctor_set(v___x_1814_, 0, v___x_1831_);
v___x_1834_ = v___x_1814_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___x_1831_);
lean_ctor_set(v_reuseFailAlloc_1835_, 1, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(lean_object* v_n_1837_, lean_object* v_k_1838_, lean_object* v_v_1839_){
_start:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = lean_unsigned_to_nat(0u);
v___x_1841_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(v_n_1837_, v___x_1840_, v_k_1838_, v_v_1839_);
return v___x_1841_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1842_; 
v___x_1842_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(lean_object* v_x_1843_, size_t v_x_1844_, size_t v_x_1845_, lean_object* v_x_1846_, lean_object* v_x_1847_){
_start:
{
if (lean_ptr_tag(v_x_1843_) == 0)
{
lean_object* v_es_1848_; size_t v___x_1849_; size_t v___x_1850_; lean_object* v_j_1851_; lean_object* v___x_1852_; uint8_t v___x_1853_; 
v_es_1848_ = lean_ctor_get(v_x_1843_, 0);
v___x_1849_ = ((size_t)31ULL);
v___x_1850_ = lean_usize_land(v_x_1844_, v___x_1849_);
v_j_1851_ = lean_usize_to_nat(v___x_1850_);
v___x_1852_ = lean_array_get_size(v_es_1848_);
v___x_1853_ = lean_nat_dec_lt(v_j_1851_, v___x_1852_);
if (v___x_1853_ == 0)
{
lean_dec(v_j_1851_);
lean_dec(v_x_1847_);
lean_dec_ref(v_x_1846_);
return v_x_1843_;
}
else
{
lean_object* v___x_1855_; uint8_t v_isShared_1856_; uint8_t v_isSharedCheck_1893_; 
lean_inc_ref(v_es_1848_);
v_isSharedCheck_1893_ = !lean_is_exclusive(v_x_1843_);
if (v_isSharedCheck_1893_ == 0)
{
lean_object* v_unused_1894_; 
v_unused_1894_ = lean_ctor_get(v_x_1843_, 0);
lean_dec(v_unused_1894_);
v___x_1855_ = v_x_1843_;
v_isShared_1856_ = v_isSharedCheck_1893_;
goto v_resetjp_1854_;
}
else
{
lean_dec(v_x_1843_);
v___x_1855_ = lean_box(0);
v_isShared_1856_ = v_isSharedCheck_1893_;
goto v_resetjp_1854_;
}
v_resetjp_1854_:
{
lean_object* v_xs_1857_; lean_object* v_v_1858_; lean_object* v___x_1859_; lean_object* v_xs_x27_1860_; lean_object* v___y_1862_; 
v_xs_1857_ = lean_ensure_exclusive_array(v_es_1848_);
v_v_1858_ = lean_array_fget_borrowed(v_xs_1857_, v_j_1851_);
v___x_1859_ = lean_box(0);
v_xs_x27_1860_ = lean_array_fset_exclusive_no_dec(v_xs_1857_, v_j_1851_, v___x_1859_);
switch(lean_obj_tag(v_v_1858_))
{
case 0:
{
lean_object* v_key_1867_; lean_object* v_val_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1878_; 
v_key_1867_ = lean_ctor_get(v_v_1858_, 0);
v_val_1868_ = lean_ctor_get(v_v_1858_, 1);
v_isSharedCheck_1878_ = !lean_is_exclusive(v_v_1858_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1870_ = v_v_1858_;
v_isShared_1871_ = v_isSharedCheck_1878_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_val_1868_);
lean_inc(v_key_1867_);
lean_dec(v_v_1858_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1878_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
uint8_t v___x_1872_; 
v___x_1872_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_1846_, v_key_1867_);
if (v___x_1872_ == 0)
{
lean_object* v___x_1873_; lean_object* v___x_1874_; 
lean_del_object(v___x_1870_);
v___x_1873_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1867_, v_val_1868_, v_x_1846_, v_x_1847_);
v___x_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
v___y_1862_ = v___x_1874_;
goto v___jp_1861_;
}
else
{
lean_object* v___x_1876_; 
lean_dec(v_val_1868_);
lean_dec(v_key_1867_);
if (v_isShared_1871_ == 0)
{
lean_ctor_set(v___x_1870_, 1, v_x_1847_);
lean_ctor_set(v___x_1870_, 0, v_x_1846_);
v___x_1876_ = v___x_1870_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_x_1846_);
lean_ctor_set(v_reuseFailAlloc_1877_, 1, v_x_1847_);
v___x_1876_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
v___y_1862_ = v___x_1876_;
goto v___jp_1861_;
}
}
}
}
case 1:
{
lean_object* v_node_1879_; lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1891_; 
v_node_1879_ = lean_ctor_get(v_v_1858_, 0);
v_isSharedCheck_1891_ = !lean_is_exclusive(v_v_1858_);
if (v_isSharedCheck_1891_ == 0)
{
v___x_1881_ = v_v_1858_;
v_isShared_1882_ = v_isSharedCheck_1891_;
goto v_resetjp_1880_;
}
else
{
lean_inc(v_node_1879_);
lean_dec(v_v_1858_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1891_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
size_t v___x_1883_; size_t v___x_1884_; size_t v___x_1885_; size_t v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1889_; 
v___x_1883_ = ((size_t)5ULL);
v___x_1884_ = lean_usize_shift_right(v_x_1844_, v___x_1883_);
v___x_1885_ = ((size_t)1ULL);
v___x_1886_ = lean_usize_add(v_x_1845_, v___x_1885_);
v___x_1887_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_node_1879_, v___x_1884_, v___x_1886_, v_x_1846_, v_x_1847_);
if (v_isShared_1882_ == 0)
{
lean_ctor_set(v___x_1881_, 0, v___x_1887_);
v___x_1889_ = v___x_1881_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1890_; 
v_reuseFailAlloc_1890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1890_, 0, v___x_1887_);
v___x_1889_ = v_reuseFailAlloc_1890_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
v___y_1862_ = v___x_1889_;
goto v___jp_1861_;
}
}
}
case 2:
{
lean_object* v___x_1892_; 
v___x_1892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1892_, 0, v_x_1846_);
lean_ctor_set(v___x_1892_, 1, v_x_1847_);
v___y_1862_ = v___x_1892_;
goto v___jp_1861_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1861_:
{
lean_object* v___x_1863_; lean_object* v___x_1865_; 
v___x_1863_ = lean_array_fset(v_xs_x27_1860_, v_j_1851_, v___y_1862_);
lean_dec(v_j_1851_);
if (v_isShared_1856_ == 0)
{
lean_ctor_set(v___x_1855_, 0, v___x_1863_);
v___x_1865_ = v___x_1855_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1863_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
}
}
else
{
lean_object* v_ks_1895_; lean_object* v_vs_1896_; lean_object* v___x_1898_; uint8_t v_isShared_1899_; uint8_t v_isSharedCheck_1914_; 
v_ks_1895_ = lean_ctor_get(v_x_1843_, 0);
v_vs_1896_ = lean_ctor_get(v_x_1843_, 1);
v_isSharedCheck_1914_ = !lean_is_exclusive(v_x_1843_);
if (v_isSharedCheck_1914_ == 0)
{
v___x_1898_ = v_x_1843_;
v_isShared_1899_ = v_isSharedCheck_1914_;
goto v_resetjp_1897_;
}
else
{
lean_inc(v_vs_1896_);
lean_inc(v_ks_1895_);
lean_dec(v_x_1843_);
v___x_1898_ = lean_box(0);
v_isShared_1899_ = v_isSharedCheck_1914_;
goto v_resetjp_1897_;
}
v_resetjp_1897_:
{
lean_object* v___x_1901_; 
if (v_isShared_1899_ == 0)
{
v___x_1901_ = v___x_1898_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v_ks_1895_);
lean_ctor_set(v_reuseFailAlloc_1913_, 1, v_vs_1896_);
v___x_1901_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
lean_object* v_newNode_1902_; size_t v___x_1903_; uint8_t v___x_1904_; 
v_newNode_1902_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(v___x_1901_, v_x_1846_, v_x_1847_);
v___x_1903_ = ((size_t)7ULL);
v___x_1904_ = lean_usize_dec_le(v___x_1903_, v_x_1845_);
if (v___x_1904_ == 0)
{
lean_object* v___x_1905_; lean_object* v___x_1906_; uint8_t v___x_1907_; 
v___x_1905_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1902_);
v___x_1906_ = lean_unsigned_to_nat(4u);
v___x_1907_ = lean_nat_dec_lt(v___x_1905_, v___x_1906_);
lean_dec(v___x_1905_);
if (v___x_1907_ == 0)
{
lean_object* v_ks_1908_; lean_object* v_vs_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v_ks_1908_ = lean_ctor_get(v_newNode_1902_, 0);
lean_inc_ref(v_ks_1908_);
v_vs_1909_ = lean_ctor_get(v_newNode_1902_, 1);
lean_inc_ref(v_vs_1909_);
lean_dec_ref(v_newNode_1902_);
v___x_1910_ = lean_unsigned_to_nat(0u);
v___x_1911_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0);
v___x_1912_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_x_1845_, v_ks_1908_, v_vs_1909_, v___x_1910_, v___x_1911_);
lean_dec_ref(v_vs_1909_);
lean_dec_ref(v_ks_1908_);
return v___x_1912_;
}
else
{
return v_newNode_1902_;
}
}
else
{
return v_newNode_1902_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(size_t v_depth_1915_, lean_object* v_keys_1916_, lean_object* v_vals_1917_, lean_object* v_i_1918_, lean_object* v_entries_1919_){
_start:
{
lean_object* v___x_1920_; uint8_t v___x_1921_; 
v___x_1920_ = lean_array_get_size(v_keys_1916_);
v___x_1921_ = lean_nat_dec_lt(v_i_1918_, v___x_1920_);
if (v___x_1921_ == 0)
{
lean_dec(v_i_1918_);
return v_entries_1919_;
}
else
{
lean_object* v_k_1922_; lean_object* v_v_1923_; uint64_t v___x_1924_; size_t v_h_1925_; size_t v___x_1926_; lean_object* v___x_1927_; size_t v___x_1928_; size_t v___x_1929_; size_t v___x_1930_; size_t v_h_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v_k_1922_ = lean_array_fget_borrowed(v_keys_1916_, v_i_1918_);
v_v_1923_ = lean_array_fget_borrowed(v_vals_1917_, v_i_1918_);
v___x_1924_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_k_1922_);
v_h_1925_ = lean_uint64_to_usize(v___x_1924_);
v___x_1926_ = ((size_t)5ULL);
v___x_1927_ = lean_unsigned_to_nat(1u);
v___x_1928_ = ((size_t)1ULL);
v___x_1929_ = lean_usize_sub(v_depth_1915_, v___x_1928_);
v___x_1930_ = lean_usize_mul(v___x_1926_, v___x_1929_);
v_h_1931_ = lean_usize_shift_right(v_h_1925_, v___x_1930_);
v___x_1932_ = lean_nat_add(v_i_1918_, v___x_1927_);
lean_dec(v_i_1918_);
lean_inc(v_v_1923_);
lean_inc(v_k_1922_);
v___x_1933_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_entries_1919_, v_h_1931_, v_depth_1915_, v_k_1922_, v_v_1923_);
v_i_1918_ = v___x_1932_;
v_entries_1919_ = v___x_1933_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_1935_, lean_object* v_keys_1936_, lean_object* v_vals_1937_, lean_object* v_i_1938_, lean_object* v_entries_1939_){
_start:
{
size_t v_depth_boxed_1940_; lean_object* v_res_1941_; 
v_depth_boxed_1940_ = lean_unbox_usize(v_depth_1935_);
lean_dec(v_depth_1935_);
v_res_1941_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_depth_boxed_1940_, v_keys_1936_, v_vals_1937_, v_i_1938_, v_entries_1939_);
lean_dec_ref(v_vals_1937_);
lean_dec_ref(v_keys_1936_);
return v_res_1941_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___boxed(lean_object* v_x_1942_, lean_object* v_x_1943_, lean_object* v_x_1944_, lean_object* v_x_1945_, lean_object* v_x_1946_){
_start:
{
size_t v_x_818__boxed_1947_; size_t v_x_819__boxed_1948_; lean_object* v_res_1949_; 
v_x_818__boxed_1947_ = lean_unbox_usize(v_x_1943_);
lean_dec(v_x_1943_);
v_x_819__boxed_1948_ = lean_unbox_usize(v_x_1944_);
lean_dec(v_x_1944_);
v_res_1949_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_1942_, v_x_818__boxed_1947_, v_x_819__boxed_1948_, v_x_1945_, v_x_1946_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(lean_object* v_x_1950_, lean_object* v_x_1951_, lean_object* v_x_1952_){
_start:
{
uint64_t v___x_1953_; size_t v___x_1954_; size_t v___x_1955_; lean_object* v___x_1956_; 
v___x_1953_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_1951_);
v___x_1954_ = lean_uint64_to_usize(v___x_1953_);
v___x_1955_ = ((size_t)1ULL);
v___x_1956_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_1950_, v___x_1954_, v___x_1955_, v_x_1951_, v_x_1952_);
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0(lean_object* v_old2new_1957_, lean_object* v_x_1958_, lean_object* v_____s_1959_){
_start:
{
lean_object* v_fst_1960_; lean_object* v_snd_1961_; lean_object* v___x_1962_; lean_object* v_m_x27_1963_; lean_object* v___x_1964_; 
v_fst_1960_ = lean_ctor_get(v_x_1958_, 0);
lean_inc(v_fst_1960_);
v_snd_1961_ = lean_ctor_get(v_x_1958_, 1);
lean_inc(v_snd_1961_);
lean_dec_ref(v_x_1958_);
v___x_1962_ = l_Int_Internal_Linear_Poly_reorder(v_fst_1960_, v_old2new_1957_);
v_m_x27_1963_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(v_____s_1959_, v___x_1962_, v_snd_1961_);
v___x_1964_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1964_, 0, v_m_x27_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0___boxed(lean_object* v_old2new_1965_, lean_object* v_x_1966_, lean_object* v_____s_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0(v_old2new_1965_, v_x_1966_, v_____s_1967_);
lean_dec_ref(v_old2new_1965_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(lean_object* v_f_1969_, lean_object* v_keys_1970_, lean_object* v_vals_1971_, lean_object* v_i_1972_, lean_object* v_acc_1973_){
_start:
{
lean_object* v___x_1974_; uint8_t v___x_1975_; 
v___x_1974_ = lean_array_get_size(v_keys_1970_);
v___x_1975_ = lean_nat_dec_lt(v_i_1972_, v___x_1974_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; 
lean_dec(v_i_1972_);
lean_dec_ref(v_f_1969_);
v___x_1976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1976_, 0, v_acc_1973_);
return v___x_1976_;
}
else
{
lean_object* v_k_1977_; lean_object* v_v_1978_; lean_object* v___x_1979_; 
v_k_1977_ = lean_array_fget_borrowed(v_keys_1970_, v_i_1972_);
v_v_1978_ = lean_array_fget_borrowed(v_vals_1971_, v_i_1972_);
lean_inc_ref(v_f_1969_);
lean_inc(v_v_1978_);
lean_inc(v_k_1977_);
v___x_1979_ = lean_apply_3(v_f_1969_, v_acc_1973_, v_k_1977_, v_v_1978_);
if (lean_ptr_tag(v___x_1979_) == 0)
{
lean_dec(v_i_1972_);
lean_dec_ref(v_f_1969_);
return v___x_1979_;
}
else
{
lean_object* v_a_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; 
v_a_1980_ = lean_ctor_get(v___x_1979_, 0);
lean_inc(v_a_1980_);
lean_dec_ref_known(v___x_1979_, 1);
v___x_1981_ = lean_unsigned_to_nat(1u);
v___x_1982_ = lean_nat_add(v_i_1972_, v___x_1981_);
lean_dec(v_i_1972_);
v_i_1972_ = v___x_1982_;
v_acc_1973_ = v_a_1980_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object* v_f_1984_, lean_object* v_keys_1985_, lean_object* v_vals_1986_, lean_object* v_i_1987_, lean_object* v_acc_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_1984_, v_keys_1985_, v_vals_1986_, v_i_1987_, v_acc_1988_);
lean_dec_ref(v_vals_1986_);
lean_dec_ref(v_keys_1985_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(lean_object* v_f_1990_, lean_object* v_as_1991_, size_t v_i_1992_, size_t v_stop_1993_, lean_object* v_b_1994_){
_start:
{
lean_object* v_a_1996_; lean_object* v___y_2001_; uint8_t v___x_2003_; 
v___x_2003_ = lean_usize_dec_eq(v_i_1992_, v_stop_1993_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; 
v___x_2004_ = lean_array_uget_borrowed(v_as_1991_, v_i_1992_);
switch(lean_obj_tag(v___x_2004_))
{
case 0:
{
lean_object* v_key_2005_; lean_object* v_val_2006_; lean_object* v___x_2007_; 
v_key_2005_ = lean_ctor_get(v___x_2004_, 0);
v_val_2006_ = lean_ctor_get(v___x_2004_, 1);
lean_inc_ref(v_f_1990_);
lean_inc(v_val_2006_);
lean_inc(v_key_2005_);
v___x_2007_ = lean_apply_3(v_f_1990_, v_b_1994_, v_key_2005_, v_val_2006_);
v___y_2001_ = v___x_2007_;
goto v___jp_2000_;
}
case 1:
{
lean_object* v_node_2008_; lean_object* v___x_2009_; 
v_node_2008_ = lean_ctor_get(v___x_2004_, 0);
lean_inc(v_node_2008_);
lean_inc_ref(v_f_1990_);
v___x_2009_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_1990_, v_node_2008_, v_b_1994_);
v___y_2001_ = v___x_2009_;
goto v___jp_2000_;
}
case 2:
{
v_a_1996_ = v_b_1994_;
goto v___jp_1995_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2010_; 
lean_dec_ref(v_f_1990_);
v___x_2010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2010_, 0, v_b_1994_);
return v___x_2010_;
}
v___jp_1995_:
{
size_t v___x_1997_; size_t v___x_1998_; 
v___x_1997_ = ((size_t)1ULL);
v___x_1998_ = lean_usize_add(v_i_1992_, v___x_1997_);
v_i_1992_ = v___x_1998_;
v_b_1994_ = v_a_1996_;
goto _start;
}
v___jp_2000_:
{
if (lean_ptr_tag(v___y_2001_) == 0)
{
lean_dec_ref(v_f_1990_);
return v___y_2001_;
}
else
{
lean_object* v_a_2002_; 
v_a_2002_ = lean_ctor_get(v___y_2001_, 0);
lean_inc(v_a_2002_);
lean_dec_ref_known(v___y_2001_, 1);
v_a_1996_ = v_a_2002_;
goto v___jp_1995_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(lean_object* v_f_2011_, lean_object* v_x_2012_, lean_object* v_x_2013_){
_start:
{
if (lean_ptr_tag(v_x_2012_) == 0)
{
lean_object* v_es_2014_; lean_object* v___x_2016_; uint8_t v_isShared_2017_; uint8_t v_isSharedCheck_2027_; 
v_es_2014_ = lean_ctor_get(v_x_2012_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v_x_2012_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2016_ = v_x_2012_;
v_isShared_2017_ = v_isSharedCheck_2027_;
goto v_resetjp_2015_;
}
else
{
lean_inc(v_es_2014_);
lean_dec(v_x_2012_);
v___x_2016_ = lean_box(0);
v_isShared_2017_ = v_isSharedCheck_2027_;
goto v_resetjp_2015_;
}
v_resetjp_2015_:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
v___x_2018_ = lean_unsigned_to_nat(0u);
v___x_2019_ = lean_array_get_size(v_es_2014_);
v___x_2020_ = lean_nat_dec_lt(v___x_2018_, v___x_2019_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2022_; 
lean_dec_ref(v_es_2014_);
lean_dec_ref(v_f_2011_);
if (v_isShared_2017_ == 0)
{
lean_ctor_set_tag(v___x_2016_, 1);
lean_ctor_set(v___x_2016_, 0, v_x_2013_);
v___x_2022_ = v___x_2016_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_x_2013_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
else
{
size_t v___x_2024_; size_t v___x_2025_; lean_object* v___x_2026_; 
lean_del_object(v___x_2016_);
v___x_2024_ = ((size_t)0ULL);
v___x_2025_ = lean_usize_of_nat(v___x_2019_);
v___x_2026_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_2011_, v_es_2014_, v___x_2024_, v___x_2025_, v_x_2013_);
lean_dec_ref(v_es_2014_);
return v___x_2026_;
}
}
}
else
{
lean_object* v_ks_2028_; lean_object* v_vs_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v_ks_2028_ = lean_ctor_get(v_x_2012_, 0);
lean_inc_ref(v_ks_2028_);
v_vs_2029_ = lean_ctor_get(v_x_2012_, 1);
lean_inc_ref(v_vs_2029_);
lean_dec_ref_known(v_x_2012_, 2);
v___x_2030_ = lean_unsigned_to_nat(0u);
v___x_2031_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_2011_, v_ks_2028_, v_vs_2029_, v___x_2030_, v_x_2013_);
lean_dec_ref(v_vs_2029_);
lean_dec_ref(v_ks_2028_);
return v___x_2031_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object* v_f_2032_, lean_object* v_as_2033_, lean_object* v_i_2034_, lean_object* v_stop_2035_, lean_object* v_b_2036_){
_start:
{
size_t v_i_boxed_2037_; size_t v_stop_boxed_2038_; lean_object* v_res_2039_; 
v_i_boxed_2037_ = lean_unbox_usize(v_i_2034_);
lean_dec(v_i_2034_);
v_stop_boxed_2038_ = lean_unbox_usize(v_stop_2035_);
lean_dec(v_stop_2035_);
v_res_2039_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_2032_, v_as_2033_, v_i_boxed_2037_, v_stop_boxed_2038_, v_b_2036_);
lean_dec_ref(v_as_2033_);
return v_res_2039_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0(lean_object* v_f_2040_, lean_object* v_s_2041_, lean_object* v_a_2042_, lean_object* v_b_2043_){
_start:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2044_, 0, v_a_2042_);
lean_ctor_set(v___x_2044_, 1, v_b_2043_);
v___x_2045_ = lean_apply_2(v_f_2040_, v___x_2044_, v_s_2041_);
if (lean_ptr_tag(v___x_2045_) == 0)
{
lean_object* v_a_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2053_; 
v_a_2046_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2053_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_2048_ = v___x_2045_;
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_a_2046_);
lean_dec(v___x_2045_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___x_2051_; 
if (v_isShared_2049_ == 0)
{
v___x_2051_ = v___x_2048_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_a_2046_);
v___x_2051_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
return v___x_2051_;
}
}
}
else
{
lean_object* v_a_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2061_; 
v_a_2054_ = lean_ctor_get(v___x_2045_, 0);
v_isSharedCheck_2061_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2061_ == 0)
{
v___x_2056_ = v___x_2045_;
v_isShared_2057_ = v_isSharedCheck_2061_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_a_2054_);
lean_dec(v___x_2045_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2061_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v___x_2059_; 
if (v_isShared_2057_ == 0)
{
v___x_2059_ = v___x_2056_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v_a_2054_);
v___x_2059_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
return v___x_2059_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(lean_object* v_map_2062_, lean_object* v_init_2063_, lean_object* v_f_2064_){
_start:
{
lean_object* v___f_2065_; lean_object* v___x_2066_; lean_object* v_a_2067_; 
v___f_2065_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2065_, 0, v_f_2064_);
lean_inc_ref(v_map_2062_);
v___x_2066_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v___f_2065_, v_map_2062_, v_init_2063_);
v_a_2067_ = lean_ctor_get(v___x_2066_, 0);
lean_inc(v_a_2067_);
lean_dec_ref(v___x_2066_);
return v_a_2067_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___boxed(lean_object* v_map_2068_, lean_object* v_init_2069_, lean_object* v_f_2070_){
_start:
{
lean_object* v_res_2071_; 
v_res_2071_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_map_2068_, v_init_2069_, v_f_2070_);
lean_dec_ref(v_map_2068_);
return v_res_2071_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0(void){
_start:
{
lean_object* v___x_2072_; 
v___x_2072_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2072_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1(void){
_start:
{
lean_object* v___x_2073_; lean_object* v_m_x27_2074_; 
v___x_2073_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0);
v_m_x27_2074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_m_x27_2074_, 0, v___x_2073_);
return v_m_x27_2074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits(lean_object* v_m_2075_, lean_object* v_old2new_2076_){
_start:
{
lean_object* v___f_2077_; lean_object* v_m_x27_2078_; lean_object* v___x_2079_; 
v___f_2077_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2077_, 0, v_old2new_2076_);
v_m_x27_2078_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1);
v___x_2079_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_m_2075_, v_m_x27_2078_, v___f_2077_);
return v___x_2079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___boxed(lean_object* v_m_2080_, lean_object* v_old2new_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits(v_m_2080_, v_old2new_2081_);
lean_dec_ref(v_m_2080_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0(lean_object* v_00_u03b2_2083_, lean_object* v_x_2084_, lean_object* v_x_2085_, lean_object* v_x_2086_){
_start:
{
lean_object* v___x_2087_; 
v___x_2087_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(v_x_2084_, v_x_2085_, v_x_2086_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1(lean_object* v_00_u03c3_2088_, lean_object* v_00_u03b2_2089_, lean_object* v_map_2090_, lean_object* v_init_2091_, lean_object* v_f_2092_){
_start:
{
lean_object* v___x_2093_; 
v___x_2093_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_map_2090_, v_init_2091_, v_f_2092_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___boxed(lean_object* v_00_u03c3_2094_, lean_object* v_00_u03b2_2095_, lean_object* v_map_2096_, lean_object* v_init_2097_, lean_object* v_f_2098_){
_start:
{
lean_object* v_res_2099_; 
v_res_2099_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1(v_00_u03c3_2094_, v_00_u03b2_2095_, v_map_2096_, v_init_2097_, v_f_2098_);
lean_dec_ref(v_map_2096_);
return v_res_2099_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0(lean_object* v_00_u03b2_2100_, lean_object* v_x_2101_, size_t v_x_2102_, size_t v_x_2103_, lean_object* v_x_2104_, lean_object* v_x_2105_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_2101_, v_x_2102_, v_x_2103_, v_x_2104_, v_x_2105_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2107_, lean_object* v_x_2108_, lean_object* v_x_2109_, lean_object* v_x_2110_, lean_object* v_x_2111_, lean_object* v_x_2112_){
_start:
{
size_t v_x_1153__boxed_2113_; size_t v_x_1154__boxed_2114_; lean_object* v_res_2115_; 
v_x_1153__boxed_2113_ = lean_unbox_usize(v_x_2109_);
lean_dec(v_x_2109_);
v_x_1154__boxed_2114_ = lean_unbox_usize(v_x_2110_);
lean_dec(v_x_2110_);
v_res_2115_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0(v_00_u03b2_2107_, v_x_2108_, v_x_1153__boxed_2113_, v_x_1154__boxed_2114_, v_x_2111_, v_x_2112_);
return v_res_2115_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg(lean_object* v_map_2116_, lean_object* v_f_2117_, lean_object* v_init_2118_){
_start:
{
lean_object* v___x_2119_; 
v___x_2119_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2117_, v_map_2116_, v_init_2118_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2(lean_object* v_00_u03c3_2120_, lean_object* v_00_u03c3_2121_, lean_object* v_00_u03b2_2122_, lean_object* v_map_2123_, lean_object* v_f_2124_, lean_object* v_init_2125_){
_start:
{
lean_object* v___x_2126_; 
v___x_2126_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2124_, v_map_2123_, v_init_2125_);
return v___x_2126_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2127_, lean_object* v_n_2128_, lean_object* v_k_2129_, lean_object* v_v_2130_){
_start:
{
lean_object* v___x_2131_; 
v___x_2131_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(v_n_2128_, v_k_2129_, v_v_2130_);
return v___x_2131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2132_, size_t v_depth_2133_, lean_object* v_keys_2134_, lean_object* v_vals_2135_, lean_object* v_heq_2136_, lean_object* v_i_2137_, lean_object* v_entries_2138_){
_start:
{
lean_object* v___x_2139_; 
v___x_2139_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_depth_2133_, v_keys_2134_, v_vals_2135_, v_i_2137_, v_entries_2138_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2140_, lean_object* v_depth_2141_, lean_object* v_keys_2142_, lean_object* v_vals_2143_, lean_object* v_heq_2144_, lean_object* v_i_2145_, lean_object* v_entries_2146_){
_start:
{
size_t v_depth_boxed_2147_; lean_object* v_res_2148_; 
v_depth_boxed_2147_ = lean_unbox_usize(v_depth_2141_);
lean_dec(v_depth_2141_);
v_res_2148_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(v_00_u03b2_2140_, v_depth_boxed_2147_, v_keys_2142_, v_vals_2143_, v_heq_2144_, v_i_2145_, v_entries_2146_);
lean_dec_ref(v_vals_2143_);
lean_dec_ref(v_keys_2142_);
return v_res_2148_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5(lean_object* v_00_u03c3_2149_, lean_object* v_00_u03c3_2150_, lean_object* v_00_u03b1_2151_, lean_object* v_00_u03b2_2152_, lean_object* v_f_2153_, lean_object* v_x_2154_, lean_object* v_x_2155_){
_start:
{
lean_object* v___x_2156_; 
v___x_2156_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2153_, v_x_2154_, v_x_2155_);
return v___x_2156_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2157_, lean_object* v_x_2158_, lean_object* v_x_2159_, lean_object* v_x_2160_, lean_object* v_x_2161_){
_start:
{
lean_object* v___x_2162_; 
v___x_2162_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(v_x_2158_, v_x_2159_, v_x_2160_, v_x_2161_);
return v___x_2162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(lean_object* v_00_u03b1_2163_, lean_object* v_00_u03b2_2164_, lean_object* v_00_u03c3_2165_, lean_object* v_00_u03c3_2166_, lean_object* v_f_2167_, lean_object* v_as_2168_, size_t v_i_2169_, size_t v_stop_2170_, lean_object* v_b_2171_){
_start:
{
lean_object* v___x_2172_; 
v___x_2172_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_2167_, v_as_2168_, v_i_2169_, v_stop_2170_, v_b_2171_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2173_, lean_object* v_00_u03b2_2174_, lean_object* v_00_u03c3_2175_, lean_object* v_00_u03c3_2176_, lean_object* v_f_2177_, lean_object* v_as_2178_, lean_object* v_i_2179_, lean_object* v_stop_2180_, lean_object* v_b_2181_){
_start:
{
size_t v_i_boxed_2182_; size_t v_stop_boxed_2183_; lean_object* v_res_2184_; 
v_i_boxed_2182_ = lean_unbox_usize(v_i_2179_);
lean_dec(v_i_2179_);
v_stop_boxed_2183_ = lean_unbox_usize(v_stop_2180_);
lean_dec(v_stop_2180_);
v_res_2184_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(v_00_u03b1_2173_, v_00_u03b2_2174_, v_00_u03c3_2175_, v_00_u03c3_2176_, v_f_2177_, v_as_2178_, v_i_boxed_2182_, v_stop_boxed_2183_, v_b_2181_);
lean_dec_ref(v_as_2178_);
return v_res_2184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(lean_object* v_00_u03c3_2185_, lean_object* v_00_u03c3_2186_, lean_object* v_00_u03b1_2187_, lean_object* v_00_u03b2_2188_, lean_object* v_f_2189_, lean_object* v_keys_2190_, lean_object* v_vals_2191_, lean_object* v_heq_2192_, lean_object* v_i_2193_, lean_object* v_acc_2194_){
_start:
{
lean_object* v___x_2195_; 
v___x_2195_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_2189_, v_keys_2190_, v_vals_2191_, v_i_2193_, v_acc_2194_);
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___boxed(lean_object* v_00_u03c3_2196_, lean_object* v_00_u03c3_2197_, lean_object* v_00_u03b1_2198_, lean_object* v_00_u03b2_2199_, lean_object* v_f_2200_, lean_object* v_keys_2201_, lean_object* v_vals_2202_, lean_object* v_heq_2203_, lean_object* v_i_2204_, lean_object* v_acc_2205_){
_start:
{
lean_object* v_res_2206_; 
v_res_2206_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(v_00_u03c3_2196_, v_00_u03c3_2197_, v_00_u03b1_2198_, v_00_u03b2_2199_, v_f_2200_, v_keys_2201_, v_vals_2202_, v_heq_2203_, v_i_2204_, v_acc_2205_);
lean_dec_ref(v_vals_2202_);
lean_dec_ref(v_keys_2201_);
return v_res_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0(lean_object* v___x_2207_, lean_object* v___x_2208_, lean_object* v_x_2209_){
_start:
{
lean_object* v___x_2210_; 
v___x_2210_ = lean_array_get_borrowed(v___x_2207_, v___x_2208_, v_x_2209_);
lean_inc(v___x_2210_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0___boxed(lean_object* v___x_2211_, lean_object* v___x_2212_, lean_object* v_x_2213_){
_start:
{
lean_object* v_res_2214_; 
v_res_2214_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0(v___x_2211_, v___x_2212_, v_x_2213_);
lean_dec(v_x_2213_);
lean_dec_ref(v___x_2212_);
lean_dec(v___x_2211_);
return v_res_2214_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0(void){
_start:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2215_ = lean_unsigned_to_nat(32u);
v___x_2216_ = lean_mk_empty_array_with_capacity(v___x_2215_);
v___x_2217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
return v___x_2217_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1(void){
_start:
{
size_t v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; 
v___x_2218_ = ((size_t)5ULL);
v___x_2219_ = lean_unsigned_to_nat(0u);
v___x_2220_ = lean_unsigned_to_nat(32u);
v___x_2221_ = lean_mk_empty_array_with_capacity(v___x_2220_);
v___x_2222_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__0);
v___x_2223_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2223_, 0, v___x_2222_);
lean_ctor_set(v___x_2223_, 1, v___x_2221_);
lean_ctor_set(v___x_2223_, 2, v___x_2219_);
lean_ctor_set(v___x_2223_, 3, v___x_2219_);
lean_ctor_set_usize(v___x_2223_, 4, v___x_2218_);
return v___x_2223_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(size_t v_sz_2224_, size_t v_i_2225_, lean_object* v_bs_2226_){
_start:
{
uint8_t v___x_2227_; 
v___x_2227_ = lean_usize_dec_lt(v_i_2225_, v_sz_2224_);
if (v___x_2227_ == 0)
{
return v_bs_2226_;
}
else
{
lean_object* v___x_2228_; lean_object* v_bs_x27_2229_; lean_object* v___x_2230_; size_t v___x_2231_; size_t v___x_2232_; lean_object* v___x_2233_; 
v___x_2228_ = lean_unsigned_to_nat(0u);
v_bs_x27_2229_ = lean_array_uset(v_bs_2226_, v_i_2225_, v___x_2228_);
v___x_2230_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1);
v___x_2231_ = ((size_t)1ULL);
v___x_2232_ = lean_usize_add(v_i_2225_, v___x_2231_);
v___x_2233_ = lean_array_uset(v_bs_x27_2229_, v_i_2225_, v___x_2230_);
v_i_2225_ = v___x_2232_;
v_bs_2226_ = v___x_2233_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___boxed(lean_object* v_sz_2235_, lean_object* v_i_2236_, lean_object* v_bs_2237_){
_start:
{
size_t v_sz_boxed_2238_; size_t v_i_boxed_2239_; lean_object* v_res_2240_; 
v_sz_boxed_2238_ = lean_unbox_usize(v_sz_2235_);
lean_dec(v_sz_2235_);
v_i_boxed_2239_ = lean_unbox_usize(v_i_2236_);
lean_dec(v_i_2236_);
v_res_2240_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_boxed_2238_, v_i_boxed_2239_, v_bs_2237_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(size_t v_sz_2241_, size_t v_i_2242_, lean_object* v_bs_2243_){
_start:
{
uint8_t v___x_2244_; 
v___x_2244_ = lean_usize_dec_lt(v_i_2242_, v_sz_2241_);
if (v___x_2244_ == 0)
{
return v_bs_2243_;
}
else
{
lean_object* v_v_2245_; lean_object* v___x_2246_; lean_object* v_bs_x27_2247_; lean_object* v___x_2248_; size_t v___x_2249_; size_t v___x_2250_; lean_object* v___x_2251_; 
v_v_2245_ = lean_array_uget(v_bs_2243_, v_i_2242_);
v___x_2246_ = lean_unsigned_to_nat(0u);
v_bs_x27_2247_ = lean_array_uset(v_bs_2243_, v_i_2242_, v___x_2246_);
v___x_2248_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__37(v_v_2245_);
v___x_2249_ = ((size_t)1ULL);
v___x_2250_ = lean_usize_add(v_i_2242_, v___x_2249_);
v___x_2251_ = lean_array_uset(v_bs_x27_2247_, v_i_2242_, v___x_2248_);
v_i_2242_ = v___x_2250_;
v_bs_2243_ = v___x_2251_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__37(lean_object* v_x_2253_){
_start:
{
if (lean_ptr_tag(v_x_2253_) == 0)
{
lean_object* v_cs_2254_; lean_object* v___x_2256_; uint8_t v_isShared_2257_; uint8_t v_isSharedCheck_2264_; 
v_cs_2254_ = lean_ctor_get(v_x_2253_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v_x_2253_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2256_ = v_x_2253_;
v_isShared_2257_ = v_isSharedCheck_2264_;
goto v_resetjp_2255_;
}
else
{
lean_inc(v_cs_2254_);
lean_dec(v_x_2253_);
v___x_2256_ = lean_box(0);
v_isShared_2257_ = v_isSharedCheck_2264_;
goto v_resetjp_2255_;
}
v_resetjp_2255_:
{
size_t v_sz_2258_; size_t v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2262_; 
v_sz_2258_ = lean_array_size(v_cs_2254_);
v___x_2259_ = ((size_t)0ULL);
v___x_2260_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(v_sz_2258_, v___x_2259_, v_cs_2254_);
if (v_isShared_2257_ == 0)
{
lean_ctor_set(v___x_2256_, 0, v___x_2260_);
v___x_2262_ = v___x_2256_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v___x_2260_);
v___x_2262_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
return v___x_2262_;
}
}
}
else
{
lean_object* v_vs_2265_; lean_object* v___x_2267_; uint8_t v_isShared_2268_; uint8_t v_isSharedCheck_2275_; 
v_vs_2265_ = lean_ctor_get(v_x_2253_, 0);
v_isSharedCheck_2275_ = !lean_is_exclusive(v_x_2253_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2267_ = v_x_2253_;
v_isShared_2268_ = v_isSharedCheck_2275_;
goto v_resetjp_2266_;
}
else
{
lean_inc(v_vs_2265_);
lean_dec(v_x_2253_);
v___x_2267_ = lean_box(0);
v_isShared_2268_ = v_isSharedCheck_2275_;
goto v_resetjp_2266_;
}
v_resetjp_2266_:
{
size_t v_sz_2269_; size_t v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2273_; 
v_sz_2269_ = lean_array_size(v_vs_2265_);
v___x_2270_ = ((size_t)0ULL);
v___x_2271_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_2269_, v___x_2270_, v_vs_2265_);
if (v_isShared_2268_ == 0)
{
lean_ctor_set(v___x_2267_, 0, v___x_2271_);
v___x_2273_ = v___x_2267_;
goto v_reusejp_2272_;
}
else
{
lean_object* v_reuseFailAlloc_2274_; 
v_reuseFailAlloc_2274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2274_, 0, v___x_2271_);
v___x_2273_ = v_reuseFailAlloc_2274_;
goto v_reusejp_2272_;
}
v_reusejp_2272_:
{
return v___x_2273_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38___boxed(lean_object* v_sz_2276_, lean_object* v_i_2277_, lean_object* v_bs_2278_){
_start:
{
size_t v_sz_boxed_2279_; size_t v_i_boxed_2280_; lean_object* v_res_2281_; 
v_sz_boxed_2279_ = lean_unbox_usize(v_sz_2276_);
lean_dec(v_sz_2276_);
v_i_boxed_2280_ = lean_unbox_usize(v_i_2277_);
lean_dec(v_i_2277_);
v_res_2281_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(v_sz_boxed_2279_, v_i_boxed_2280_, v_bs_2278_);
return v_res_2281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(lean_object* v_x_2282_){
_start:
{
if (lean_ptr_tag(v_x_2282_) == 0)
{
lean_object* v_cs_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2293_; 
v_cs_2283_ = lean_ctor_get(v_x_2282_, 0);
v_isSharedCheck_2293_ = !lean_is_exclusive(v_x_2282_);
if (v_isSharedCheck_2293_ == 0)
{
v___x_2285_ = v_x_2282_;
v_isShared_2286_ = v_isSharedCheck_2293_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_cs_2283_);
lean_dec(v_x_2282_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2293_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
size_t v_sz_2287_; size_t v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2291_; 
v_sz_2287_ = lean_array_size(v_cs_2283_);
v___x_2288_ = ((size_t)0ULL);
v___x_2289_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17_spec__38(v_sz_2287_, v___x_2288_, v_cs_2283_);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 0, v___x_2289_);
v___x_2291_ = v___x_2285_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v___x_2289_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
else
{
lean_object* v_vs_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2304_; 
v_vs_2294_ = lean_ctor_get(v_x_2282_, 0);
v_isSharedCheck_2304_ = !lean_is_exclusive(v_x_2282_);
if (v_isSharedCheck_2304_ == 0)
{
v___x_2296_ = v_x_2282_;
v_isShared_2297_ = v_isSharedCheck_2304_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_vs_2294_);
lean_dec(v_x_2282_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2304_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
size_t v_sz_2298_; size_t v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2302_; 
v_sz_2298_ = lean_array_size(v_vs_2294_);
v___x_2299_ = ((size_t)0ULL);
v___x_2300_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_2298_, v___x_2299_, v_vs_2294_);
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 0, v___x_2300_);
v___x_2302_ = v___x_2296_;
goto v_reusejp_2301_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v___x_2300_);
v___x_2302_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2301_;
}
v_reusejp_2301_:
{
return v___x_2302_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(lean_object* v___x_2305_, lean_object* v_a_2306_, size_t v_sz_2307_, size_t v_i_2308_, lean_object* v_bs_2309_){
_start:
{
uint8_t v___x_2310_; 
v___x_2310_ = lean_usize_dec_lt(v_i_2308_, v_sz_2307_);
if (v___x_2310_ == 0)
{
lean_dec(v_a_2306_);
return v_bs_2309_;
}
else
{
lean_object* v_v_2311_; lean_object* v___x_2312_; lean_object* v_bs_x27_2313_; lean_object* v___y_2315_; 
v_v_2311_ = lean_array_uget(v_bs_2309_, v_i_2308_);
v___x_2312_ = lean_unsigned_to_nat(0u);
v_bs_x27_2313_ = lean_array_uset(v_bs_2309_, v_i_2308_, v___x_2312_);
if (!lean_is_scalar(v_v_2311_))
{
lean_object* v_val_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2339_; 
v_val_2320_ = lean_ctor_get(v_v_2311_, 0);
v_isSharedCheck_2339_ = !lean_is_exclusive(v_v_2311_);
if (v_isSharedCheck_2339_ == 0)
{
v___x_2322_ = v_v_2311_;
v_isShared_2323_ = v_isSharedCheck_2339_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_val_2320_);
lean_dec(v_v_2311_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2339_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2324_; lean_object* v_p_2325_; lean_object* v_h_2326_; lean_object* v___x_2328_; uint8_t v_isShared_2329_; uint8_t v_isSharedCheck_2337_; 
v___x_2324_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_val_2320_, v___x_2305_);
v_p_2325_ = lean_ctor_get(v___x_2324_, 0);
v_h_2326_ = lean_ctor_get(v___x_2324_, 1);
v_isSharedCheck_2337_ = !lean_is_exclusive(v___x_2324_);
if (v_isSharedCheck_2337_ == 0)
{
lean_object* v_unused_2338_; 
v_unused_2338_ = lean_ctor_get(v___x_2324_, 2);
lean_dec(v_unused_2338_);
v___x_2328_ = v___x_2324_;
v_isShared_2329_ = v_isSharedCheck_2337_;
goto v_resetjp_2327_;
}
else
{
lean_inc(v_h_2326_);
lean_inc(v_p_2325_);
lean_dec(v___x_2324_);
v___x_2328_ = lean_box(0);
v_isShared_2329_ = v_isSharedCheck_2337_;
goto v_resetjp_2327_;
}
v_resetjp_2327_:
{
lean_object* v___x_2331_; 
lean_inc(v_a_2306_);
if (v_isShared_2323_ == 0)
{
lean_ctor_set(v___x_2322_, 0, v_a_2306_);
v___x_2331_ = v___x_2322_;
goto v_reusejp_2330_;
}
else
{
lean_object* v_reuseFailAlloc_2336_; 
v_reuseFailAlloc_2336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2336_, 0, v_a_2306_);
v___x_2331_ = v_reuseFailAlloc_2336_;
goto v_reusejp_2330_;
}
v_reusejp_2330_:
{
lean_object* v___x_2333_; 
if (v_isShared_2329_ == 0)
{
lean_ctor_set(v___x_2328_, 2, v___x_2331_);
v___x_2333_ = v___x_2328_;
goto v_reusejp_2332_;
}
else
{
lean_object* v_reuseFailAlloc_2335_; 
v_reuseFailAlloc_2335_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2335_, 0, v_p_2325_);
lean_ctor_set(v_reuseFailAlloc_2335_, 1, v_h_2326_);
lean_ctor_set(v_reuseFailAlloc_2335_, 2, v___x_2331_);
v___x_2333_ = v_reuseFailAlloc_2335_;
goto v_reusejp_2332_;
}
v_reusejp_2332_:
{
lean_object* v___x_2334_; 
v___x_2334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2333_);
v___y_2315_ = v___x_2334_;
goto v___jp_2314_;
}
}
}
}
}
else
{
v___y_2315_ = v_v_2311_;
goto v___jp_2314_;
}
v___jp_2314_:
{
size_t v___x_2316_; size_t v___x_2317_; lean_object* v___x_2318_; 
v___x_2316_ = ((size_t)1ULL);
v___x_2317_ = lean_usize_add(v_i_2308_, v___x_2316_);
v___x_2318_ = lean_array_uset(v_bs_x27_2313_, v_i_2308_, v___y_2315_);
v_i_2308_ = v___x_2317_;
v_bs_2309_ = v___x_2318_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23___boxed(lean_object* v___x_2340_, lean_object* v_a_2341_, lean_object* v_sz_2342_, lean_object* v_i_2343_, lean_object* v_bs_2344_){
_start:
{
size_t v_sz_boxed_2345_; size_t v_i_boxed_2346_; lean_object* v_res_2347_; 
v_sz_boxed_2345_ = lean_unbox_usize(v_sz_2342_);
lean_dec(v_sz_2342_);
v_i_boxed_2346_ = lean_unbox_usize(v_i_2343_);
lean_dec(v_i_2343_);
v_res_2347_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2340_, v_a_2341_, v_sz_boxed_2345_, v_i_boxed_2346_, v_bs_2344_);
lean_dec_ref(v___x_2340_);
return v_res_2347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(lean_object* v___x_2348_, lean_object* v_a_2349_, size_t v_sz_2350_, size_t v_i_2351_, lean_object* v_bs_2352_){
_start:
{
uint8_t v___x_2353_; 
v___x_2353_ = lean_usize_dec_lt(v_i_2351_, v_sz_2350_);
if (v___x_2353_ == 0)
{
lean_dec(v_a_2349_);
return v_bs_2352_;
}
else
{
lean_object* v_v_2354_; lean_object* v___x_2355_; lean_object* v_bs_x27_2356_; lean_object* v___y_2358_; 
v_v_2354_ = lean_array_uget(v_bs_2352_, v_i_2351_);
v___x_2355_ = lean_unsigned_to_nat(0u);
v_bs_x27_2356_ = lean_array_uset(v_bs_2352_, v_i_2351_, v___x_2355_);
if (!lean_is_scalar(v_v_2354_))
{
lean_object* v_val_2363_; lean_object* v___x_2365_; uint8_t v_isShared_2366_; uint8_t v_isSharedCheck_2382_; 
v_val_2363_ = lean_ctor_get(v_v_2354_, 0);
v_isSharedCheck_2382_ = !lean_is_exclusive(v_v_2354_);
if (v_isSharedCheck_2382_ == 0)
{
v___x_2365_ = v_v_2354_;
v_isShared_2366_ = v_isSharedCheck_2382_;
goto v_resetjp_2364_;
}
else
{
lean_inc(v_val_2363_);
lean_dec(v_v_2354_);
v___x_2365_ = lean_box(0);
v_isShared_2366_ = v_isSharedCheck_2382_;
goto v_resetjp_2364_;
}
v_resetjp_2364_:
{
lean_object* v___x_2367_; lean_object* v_p_2368_; lean_object* v_h_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2380_; 
v___x_2367_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_val_2363_, v___x_2348_);
v_p_2368_ = lean_ctor_get(v___x_2367_, 0);
v_h_2369_ = lean_ctor_get(v___x_2367_, 1);
v_isSharedCheck_2380_ = !lean_is_exclusive(v___x_2367_);
if (v_isSharedCheck_2380_ == 0)
{
lean_object* v_unused_2381_; 
v_unused_2381_ = lean_ctor_get(v___x_2367_, 2);
lean_dec(v_unused_2381_);
v___x_2371_ = v___x_2367_;
v_isShared_2372_ = v_isSharedCheck_2380_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_h_2369_);
lean_inc(v_p_2368_);
lean_dec(v___x_2367_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2380_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2374_; 
lean_inc(v_a_2349_);
if (v_isShared_2366_ == 0)
{
lean_ctor_set(v___x_2365_, 0, v_a_2349_);
v___x_2374_ = v___x_2365_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v_a_2349_);
v___x_2374_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
lean_object* v___x_2376_; 
if (v_isShared_2372_ == 0)
{
lean_ctor_set(v___x_2371_, 2, v___x_2374_);
v___x_2376_ = v___x_2371_;
goto v_reusejp_2375_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v_p_2368_);
lean_ctor_set(v_reuseFailAlloc_2378_, 1, v_h_2369_);
lean_ctor_set(v_reuseFailAlloc_2378_, 2, v___x_2374_);
v___x_2376_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2375_;
}
v_reusejp_2375_:
{
lean_object* v___x_2377_; 
v___x_2377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2377_, 0, v___x_2376_);
v___y_2358_ = v___x_2377_;
goto v___jp_2357_;
}
}
}
}
}
else
{
v___y_2358_ = v_v_2354_;
goto v___jp_2357_;
}
v___jp_2357_:
{
size_t v___x_2359_; size_t v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; 
v___x_2359_ = ((size_t)1ULL);
v___x_2360_ = lean_usize_add(v_i_2351_, v___x_2359_);
v___x_2361_ = lean_array_uset(v_bs_x27_2356_, v_i_2351_, v___y_2358_);
v___x_2362_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2348_, v_a_2349_, v_sz_2350_, v___x_2360_, v___x_2361_);
return v___x_2362_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11___boxed(lean_object* v___x_2383_, lean_object* v_a_2384_, lean_object* v_sz_2385_, lean_object* v_i_2386_, lean_object* v_bs_2387_){
_start:
{
size_t v_sz_boxed_2388_; size_t v_i_boxed_2389_; lean_object* v_res_2390_; 
v_sz_boxed_2388_ = lean_unbox_usize(v_sz_2385_);
lean_dec(v_sz_2385_);
v_i_boxed_2389_ = lean_unbox_usize(v_i_2386_);
lean_dec(v_i_2386_);
v_res_2390_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(v___x_2383_, v_a_2384_, v_sz_boxed_2388_, v_i_boxed_2389_, v_bs_2387_);
lean_dec_ref(v___x_2383_);
return v_res_2390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(size_t v_sz_2391_, size_t v_i_2392_, lean_object* v_bs_2393_){
_start:
{
uint8_t v___x_2394_; 
v___x_2394_ = lean_usize_dec_lt(v_i_2392_, v_sz_2391_);
if (v___x_2394_ == 0)
{
return v_bs_2393_;
}
else
{
lean_object* v___x_2395_; lean_object* v_bs_x27_2396_; lean_object* v___x_2397_; size_t v___x_2398_; size_t v___x_2399_; lean_object* v___x_2400_; 
v___x_2395_ = lean_unsigned_to_nat(0u);
v_bs_x27_2396_ = lean_array_uset(v_bs_2393_, v_i_2392_, v___x_2395_);
v___x_2397_ = lean_box(1);
v___x_2398_ = ((size_t)1ULL);
v___x_2399_ = lean_usize_add(v_i_2392_, v___x_2398_);
v___x_2400_ = lean_array_uset(v_bs_x27_2396_, v_i_2392_, v___x_2397_);
v_i_2392_ = v___x_2399_;
v_bs_2393_ = v___x_2400_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26___boxed(lean_object* v_sz_2402_, lean_object* v_i_2403_, lean_object* v_bs_2404_){
_start:
{
size_t v_sz_boxed_2405_; size_t v_i_boxed_2406_; lean_object* v_res_2407_; 
v_sz_boxed_2405_ = lean_unbox_usize(v_sz_2402_);
lean_dec(v_sz_2402_);
v_i_boxed_2406_ = lean_unbox_usize(v_i_2403_);
lean_dec(v_i_2403_);
v_res_2407_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_boxed_2405_, v_i_boxed_2406_, v_bs_2404_);
return v_res_2407_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(size_t v_sz_2408_, size_t v_i_2409_, lean_object* v_bs_2410_){
_start:
{
uint8_t v___x_2411_; 
v___x_2411_ = lean_usize_dec_lt(v_i_2409_, v_sz_2408_);
if (v___x_2411_ == 0)
{
return v_bs_2410_;
}
else
{
lean_object* v___x_2412_; lean_object* v_bs_x27_2413_; lean_object* v___x_2414_; size_t v___x_2415_; size_t v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; 
v___x_2412_ = lean_unsigned_to_nat(0u);
v_bs_x27_2413_ = lean_array_uset(v_bs_2410_, v_i_2409_, v___x_2412_);
v___x_2414_ = lean_box(1);
v___x_2415_ = ((size_t)1ULL);
v___x_2416_ = lean_usize_add(v_i_2409_, v___x_2415_);
v___x_2417_ = lean_array_uset(v_bs_x27_2413_, v_i_2409_, v___x_2414_);
v___x_2418_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_2408_, v___x_2416_, v___x_2417_);
return v___x_2418_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13___boxed(lean_object* v_sz_2419_, lean_object* v_i_2420_, lean_object* v_bs_2421_){
_start:
{
size_t v_sz_boxed_2422_; size_t v_i_boxed_2423_; lean_object* v_res_2424_; 
v_sz_boxed_2422_ = lean_unbox_usize(v_sz_2419_);
lean_dec(v_sz_2419_);
v_i_boxed_2423_ = lean_unbox_usize(v_i_2420_);
lean_dec(v_i_2420_);
v_res_2424_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(v_sz_boxed_2422_, v_i_boxed_2423_, v_bs_2421_);
return v_res_2424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(size_t v_sz_2425_, size_t v_i_2426_, lean_object* v_bs_2427_){
_start:
{
uint8_t v___x_2428_; 
v___x_2428_ = lean_usize_dec_lt(v_i_2426_, v_sz_2425_);
if (v___x_2428_ == 0)
{
return v_bs_2427_;
}
else
{
lean_object* v___x_2429_; lean_object* v_bs_x27_2430_; lean_object* v___x_2431_; size_t v___x_2432_; size_t v___x_2433_; lean_object* v___x_2434_; 
v___x_2429_ = lean_unsigned_to_nat(0u);
v_bs_x27_2430_ = lean_array_uset(v_bs_2427_, v_i_2426_, v___x_2429_);
v___x_2431_ = lean_box(0);
v___x_2432_ = ((size_t)1ULL);
v___x_2433_ = lean_usize_add(v_i_2426_, v___x_2432_);
v___x_2434_ = lean_array_uset(v_bs_x27_2430_, v_i_2426_, v___x_2431_);
v_i_2426_ = v___x_2433_;
v_bs_2427_ = v___x_2434_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8___boxed(lean_object* v_sz_2436_, lean_object* v_i_2437_, lean_object* v_bs_2438_){
_start:
{
size_t v_sz_boxed_2439_; size_t v_i_boxed_2440_; lean_object* v_res_2441_; 
v_sz_boxed_2439_ = lean_unbox_usize(v_sz_2436_);
lean_dec(v_sz_2436_);
v_i_boxed_2440_ = lean_unbox_usize(v_i_2437_);
lean_dec(v_i_2437_);
v_res_2441_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(v_sz_boxed_2439_, v_i_boxed_2440_, v_bs_2438_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(lean_object* v___x_2442_, lean_object* v_a_2443_, size_t v_sz_2444_, size_t v_i_2445_, lean_object* v_bs_2446_){
_start:
{
uint8_t v___x_2447_; 
v___x_2447_ = lean_usize_dec_lt(v_i_2445_, v_sz_2444_);
if (v___x_2447_ == 0)
{
lean_dec(v_a_2443_);
return v_bs_2446_;
}
else
{
lean_object* v_v_2448_; lean_object* v___x_2449_; lean_object* v_bs_x27_2450_; lean_object* v___x_2451_; size_t v___x_2452_; size_t v___x_2453_; lean_object* v___x_2454_; 
v_v_2448_ = lean_array_uget(v_bs_2446_, v_i_2445_);
v___x_2449_ = lean_unsigned_to_nat(0u);
v_bs_x27_2450_ = lean_array_uset(v_bs_2446_, v_i_2445_, v___x_2449_);
lean_inc(v_a_2443_);
v___x_2451_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31(v___x_2442_, v_a_2443_, v_v_2448_);
v___x_2452_ = ((size_t)1ULL);
v___x_2453_ = lean_usize_add(v_i_2445_, v___x_2452_);
v___x_2454_ = lean_array_uset(v_bs_x27_2450_, v_i_2445_, v___x_2451_);
v_i_2445_ = v___x_2453_;
v_bs_2446_ = v___x_2454_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31(lean_object* v___x_2456_, lean_object* v_a_2457_, lean_object* v_x_2458_){
_start:
{
if (lean_ptr_tag(v_x_2458_) == 0)
{
lean_object* v_cs_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2469_; 
v_cs_2459_ = lean_ctor_get(v_x_2458_, 0);
v_isSharedCheck_2469_ = !lean_is_exclusive(v_x_2458_);
if (v_isSharedCheck_2469_ == 0)
{
v___x_2461_ = v_x_2458_;
v_isShared_2462_ = v_isSharedCheck_2469_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_cs_2459_);
lean_dec(v_x_2458_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2469_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
size_t v_sz_2463_; size_t v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2467_; 
v_sz_2463_ = lean_array_size(v_cs_2459_);
v___x_2464_ = ((size_t)0ULL);
v___x_2465_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(v___x_2456_, v_a_2457_, v_sz_2463_, v___x_2464_, v_cs_2459_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 0, v___x_2465_);
v___x_2467_ = v___x_2461_;
goto v_reusejp_2466_;
}
else
{
lean_object* v_reuseFailAlloc_2468_; 
v_reuseFailAlloc_2468_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2468_, 0, v___x_2465_);
v___x_2467_ = v_reuseFailAlloc_2468_;
goto v_reusejp_2466_;
}
v_reusejp_2466_:
{
return v___x_2467_;
}
}
}
else
{
lean_object* v_vs_2470_; lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2480_; 
v_vs_2470_ = lean_ctor_get(v_x_2458_, 0);
v_isSharedCheck_2480_ = !lean_is_exclusive(v_x_2458_);
if (v_isSharedCheck_2480_ == 0)
{
v___x_2472_ = v_x_2458_;
v_isShared_2473_ = v_isSharedCheck_2480_;
goto v_resetjp_2471_;
}
else
{
lean_inc(v_vs_2470_);
lean_dec(v_x_2458_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2480_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
size_t v_sz_2474_; size_t v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2478_; 
v_sz_2474_ = lean_array_size(v_vs_2470_);
v___x_2475_ = ((size_t)0ULL);
v___x_2476_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2456_, v_a_2457_, v_sz_2474_, v___x_2475_, v_vs_2470_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 0, v___x_2476_);
v___x_2478_ = v___x_2472_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v___x_2476_);
v___x_2478_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
return v___x_2478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31___boxed(lean_object* v___x_2481_, lean_object* v_a_2482_, lean_object* v_x_2483_){
_start:
{
lean_object* v_res_2484_; 
v_res_2484_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__31(v___x_2481_, v_a_2482_, v_x_2483_);
lean_dec_ref(v___x_2481_);
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32___boxed(lean_object* v___x_2485_, lean_object* v_a_2486_, lean_object* v_sz_2487_, lean_object* v_i_2488_, lean_object* v_bs_2489_){
_start:
{
size_t v_sz_boxed_2490_; size_t v_i_boxed_2491_; lean_object* v_res_2492_; 
v_sz_boxed_2490_ = lean_unbox_usize(v_sz_2487_);
lean_dec(v_sz_2487_);
v_i_boxed_2491_ = lean_unbox_usize(v_i_2488_);
lean_dec(v_i_2488_);
v_res_2492_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(v___x_2485_, v_a_2486_, v_sz_boxed_2490_, v_i_boxed_2491_, v_bs_2489_);
lean_dec_ref(v___x_2485_);
return v_res_2492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(lean_object* v___x_2493_, lean_object* v_a_2494_, lean_object* v_x_2495_){
_start:
{
if (lean_ptr_tag(v_x_2495_) == 0)
{
lean_object* v_cs_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2506_; 
v_cs_2496_ = lean_ctor_get(v_x_2495_, 0);
v_isSharedCheck_2506_ = !lean_is_exclusive(v_x_2495_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2498_ = v_x_2495_;
v_isShared_2499_ = v_isSharedCheck_2506_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_cs_2496_);
lean_dec(v_x_2495_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2506_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
size_t v_sz_2500_; size_t v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2504_; 
v_sz_2500_ = lean_array_size(v_cs_2496_);
v___x_2501_ = ((size_t)0ULL);
v___x_2502_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15_spec__32(v___x_2493_, v_a_2494_, v_sz_2500_, v___x_2501_, v_cs_2496_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 0, v___x_2502_);
v___x_2504_ = v___x_2498_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v___x_2502_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
else
{
lean_object* v_vs_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2517_; 
v_vs_2507_ = lean_ctor_get(v_x_2495_, 0);
v_isSharedCheck_2517_ = !lean_is_exclusive(v_x_2495_);
if (v_isSharedCheck_2517_ == 0)
{
v___x_2509_ = v_x_2495_;
v_isShared_2510_ = v_isSharedCheck_2517_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_vs_2507_);
lean_dec(v_x_2495_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2517_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
size_t v_sz_2511_; size_t v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2515_; 
v_sz_2511_ = lean_array_size(v_vs_2507_);
v___x_2512_ = ((size_t)0ULL);
v___x_2513_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__23(v___x_2493_, v_a_2494_, v_sz_2511_, v___x_2512_, v_vs_2507_);
if (v_isShared_2510_ == 0)
{
lean_ctor_set(v___x_2509_, 0, v___x_2513_);
v___x_2515_ = v___x_2509_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v___x_2513_);
v___x_2515_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
return v___x_2515_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15___boxed(lean_object* v___x_2518_, lean_object* v_a_2519_, lean_object* v_x_2520_){
_start:
{
lean_object* v_res_2521_; 
v_res_2521_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(v___x_2518_, v_a_2519_, v_x_2520_);
lean_dec_ref(v___x_2518_);
return v_res_2521_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0(void){
_start:
{
lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2522_ = lean_unsigned_to_nat(32u);
v___x_2523_ = lean_mk_empty_array_with_capacity(v___x_2522_);
v___x_2524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2524_, 0, v___x_2523_);
return v___x_2524_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1(void){
_start:
{
size_t v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2525_ = ((size_t)5ULL);
v___x_2526_ = lean_unsigned_to_nat(0u);
v___x_2527_ = lean_unsigned_to_nat(32u);
v___x_2528_ = lean_mk_empty_array_with_capacity(v___x_2527_);
v___x_2529_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__0);
v___x_2530_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
lean_ctor_set(v___x_2530_, 1, v___x_2528_);
lean_ctor_set(v___x_2530_, 2, v___x_2526_);
lean_ctor_set(v___x_2530_, 3, v___x_2526_);
lean_ctor_set_usize(v___x_2530_, 4, v___x_2525_);
return v___x_2530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(size_t v_sz_2531_, size_t v_i_2532_, lean_object* v_bs_2533_){
_start:
{
uint8_t v___x_2534_; 
v___x_2534_ = lean_usize_dec_lt(v_i_2532_, v_sz_2531_);
if (v___x_2534_ == 0)
{
return v_bs_2533_;
}
else
{
lean_object* v___x_2535_; lean_object* v_bs_x27_2536_; lean_object* v___x_2537_; size_t v___x_2538_; size_t v___x_2539_; lean_object* v___x_2540_; 
v___x_2535_ = lean_unsigned_to_nat(0u);
v_bs_x27_2536_ = lean_array_uset(v_bs_2533_, v_i_2532_, v___x_2535_);
v___x_2537_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1);
v___x_2538_ = ((size_t)1ULL);
v___x_2539_ = lean_usize_add(v_i_2532_, v___x_2538_);
v___x_2540_ = lean_array_uset(v_bs_x27_2536_, v_i_2532_, v___x_2537_);
v_i_2532_ = v___x_2539_;
v_bs_2533_ = v___x_2540_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___boxed(lean_object* v_sz_2542_, lean_object* v_i_2543_, lean_object* v_bs_2544_){
_start:
{
size_t v_sz_boxed_2545_; size_t v_i_boxed_2546_; lean_object* v_res_2547_; 
v_sz_boxed_2545_ = lean_unbox_usize(v_sz_2542_);
lean_dec(v_sz_2542_);
v_i_boxed_2546_ = lean_unbox_usize(v_i_2543_);
lean_dec(v_i_2543_);
v_res_2547_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_boxed_2545_, v_i_boxed_2546_, v_bs_2544_);
return v_res_2547_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(size_t v_sz_2548_, size_t v_i_2549_, lean_object* v_bs_2550_){
_start:
{
uint8_t v___x_2551_; 
v___x_2551_ = lean_usize_dec_lt(v_i_2549_, v_sz_2548_);
if (v___x_2551_ == 0)
{
return v_bs_2550_;
}
else
{
lean_object* v___x_2552_; lean_object* v_bs_x27_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; size_t v___x_2557_; size_t v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
v___x_2552_ = lean_unsigned_to_nat(0u);
v_bs_x27_2553_ = lean_array_uset(v_bs_2550_, v_i_2549_, v___x_2552_);
v___x_2554_ = lean_unsigned_to_nat(32u);
v___x_2555_ = lean_mk_empty_array_with_capacity(v___x_2554_);
lean_dec_ref(v___x_2555_);
v___x_2556_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21___closed__1);
v___x_2557_ = ((size_t)1ULL);
v___x_2558_ = lean_usize_add(v_i_2549_, v___x_2557_);
v___x_2559_ = lean_array_uset(v_bs_x27_2553_, v_i_2549_, v___x_2556_);
v___x_2560_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_2548_, v___x_2558_, v___x_2559_);
return v___x_2560_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10___boxed(lean_object* v_sz_2561_, lean_object* v_i_2562_, lean_object* v_bs_2563_){
_start:
{
size_t v_sz_boxed_2564_; size_t v_i_boxed_2565_; lean_object* v_res_2566_; 
v_sz_boxed_2564_ = lean_unbox_usize(v_sz_2561_);
lean_dec(v_sz_2561_);
v_i_boxed_2565_ = lean_unbox_usize(v_i_2562_);
lean_dec(v_i_2562_);
v_res_2566_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(v_sz_boxed_2564_, v_i_boxed_2565_, v_bs_2563_);
return v_res_2566_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(size_t v_sz_2567_, size_t v_i_2568_, lean_object* v_bs_2569_){
_start:
{
uint8_t v___x_2570_; 
v___x_2570_ = lean_usize_dec_lt(v_i_2568_, v_sz_2567_);
if (v___x_2570_ == 0)
{
return v_bs_2569_;
}
else
{
lean_object* v_v_2571_; lean_object* v___x_2572_; lean_object* v_bs_x27_2573_; lean_object* v___x_2574_; size_t v___x_2575_; size_t v___x_2576_; lean_object* v___x_2577_; 
v_v_2571_ = lean_array_uget(v_bs_2569_, v_i_2568_);
v___x_2572_ = lean_unsigned_to_nat(0u);
v_bs_x27_2573_ = lean_array_uset(v_bs_2569_, v_i_2568_, v___x_2572_);
v___x_2574_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__28(v_v_2571_);
v___x_2575_ = ((size_t)1ULL);
v___x_2576_ = lean_usize_add(v_i_2568_, v___x_2575_);
v___x_2577_ = lean_array_uset(v_bs_x27_2573_, v_i_2568_, v___x_2574_);
v_i_2568_ = v___x_2576_;
v_bs_2569_ = v___x_2577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__28(lean_object* v_x_2579_){
_start:
{
if (lean_ptr_tag(v_x_2579_) == 0)
{
lean_object* v_cs_2580_; lean_object* v___x_2582_; uint8_t v_isShared_2583_; uint8_t v_isSharedCheck_2590_; 
v_cs_2580_ = lean_ctor_get(v_x_2579_, 0);
v_isSharedCheck_2590_ = !lean_is_exclusive(v_x_2579_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2582_ = v_x_2579_;
v_isShared_2583_ = v_isSharedCheck_2590_;
goto v_resetjp_2581_;
}
else
{
lean_inc(v_cs_2580_);
lean_dec(v_x_2579_);
v___x_2582_ = lean_box(0);
v_isShared_2583_ = v_isSharedCheck_2590_;
goto v_resetjp_2581_;
}
v_resetjp_2581_:
{
size_t v_sz_2584_; size_t v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2588_; 
v_sz_2584_ = lean_array_size(v_cs_2580_);
v___x_2585_ = ((size_t)0ULL);
v___x_2586_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(v_sz_2584_, v___x_2585_, v_cs_2580_);
if (v_isShared_2583_ == 0)
{
lean_ctor_set(v___x_2582_, 0, v___x_2586_);
v___x_2588_ = v___x_2582_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v___x_2586_);
v___x_2588_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
return v___x_2588_;
}
}
}
else
{
lean_object* v_vs_2591_; lean_object* v___x_2593_; uint8_t v_isShared_2594_; uint8_t v_isSharedCheck_2601_; 
v_vs_2591_ = lean_ctor_get(v_x_2579_, 0);
v_isSharedCheck_2601_ = !lean_is_exclusive(v_x_2579_);
if (v_isSharedCheck_2601_ == 0)
{
v___x_2593_ = v_x_2579_;
v_isShared_2594_ = v_isSharedCheck_2601_;
goto v_resetjp_2592_;
}
else
{
lean_inc(v_vs_2591_);
lean_dec(v_x_2579_);
v___x_2593_ = lean_box(0);
v_isShared_2594_ = v_isSharedCheck_2601_;
goto v_resetjp_2592_;
}
v_resetjp_2592_:
{
size_t v_sz_2595_; size_t v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2599_; 
v_sz_2595_ = lean_array_size(v_vs_2591_);
v___x_2596_ = ((size_t)0ULL);
v___x_2597_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_2595_, v___x_2596_, v_vs_2591_);
if (v_isShared_2594_ == 0)
{
lean_ctor_set(v___x_2593_, 0, v___x_2597_);
v___x_2599_ = v___x_2593_;
goto v_reusejp_2598_;
}
else
{
lean_object* v_reuseFailAlloc_2600_; 
v_reuseFailAlloc_2600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2600_, 0, v___x_2597_);
v___x_2599_ = v_reuseFailAlloc_2600_;
goto v_reusejp_2598_;
}
v_reusejp_2598_:
{
return v___x_2599_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29___boxed(lean_object* v_sz_2602_, lean_object* v_i_2603_, lean_object* v_bs_2604_){
_start:
{
size_t v_sz_boxed_2605_; size_t v_i_boxed_2606_; lean_object* v_res_2607_; 
v_sz_boxed_2605_ = lean_unbox_usize(v_sz_2602_);
lean_dec(v_sz_2602_);
v_i_boxed_2606_ = lean_unbox_usize(v_i_2603_);
lean_dec(v_i_2603_);
v_res_2607_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(v_sz_boxed_2605_, v_i_boxed_2606_, v_bs_2604_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(lean_object* v_x_2608_){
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
v___x_2615_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14_spec__29(v_sz_2613_, v___x_2614_, v_cs_2609_);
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
v___x_2626_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__26(v_sz_2624_, v___x_2625_, v_vs_2620_);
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
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(lean_object* v___x_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_){
_start:
{
if (!lean_is_scalar(v_a_2632_))
{
lean_object* v_head_2635_; lean_object* v_tail_2636_; lean_object* v___x_2638_; uint8_t v_isShared_2639_; uint8_t v_isSharedCheck_2646_; 
v_head_2635_ = lean_ctor_get(v_a_2632_, 0);
v_tail_2636_ = lean_ctor_get(v_a_2632_, 1);
v_isSharedCheck_2646_ = !lean_is_exclusive(v_a_2632_);
if (v_isSharedCheck_2646_ == 0)
{
v___x_2638_ = v_a_2632_;
v_isShared_2639_ = v_isSharedCheck_2646_;
goto v_resetjp_2637_;
}
else
{
lean_inc(v_tail_2636_);
lean_inc(v_head_2635_);
lean_dec(v_a_2632_);
v___x_2638_ = lean_box(0);
v_isShared_2639_ = v_isSharedCheck_2646_;
goto v_resetjp_2637_;
}
v_resetjp_2637_:
{
lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2643_; 
v___x_2640_ = lean_unsigned_to_nat(0u);
v___x_2641_ = lean_array_get_borrowed(v___x_2640_, v___x_2631_, v_head_2635_);
lean_dec(v_head_2635_);
lean_inc(v___x_2641_);
if (v_isShared_2639_ == 0)
{
lean_ctor_set(v___x_2638_, 1, v_a_2633_);
lean_ctor_set(v___x_2638_, 0, v___x_2641_);
v___x_2643_ = v___x_2638_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2641_);
lean_ctor_set(v_reuseFailAlloc_2645_, 1, v_a_2633_);
v___x_2643_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
v_a_2632_ = v_tail_2636_;
v_a_2633_ = v___x_2643_;
goto _start;
}
}
}
else
{
lean_object* v___x_2634_; 
v___x_2634_ = l_List_reverse___redArg(v_a_2633_);
return v___x_2634_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12___boxed(lean_object* v___x_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_){
_start:
{
lean_object* v_res_2650_; 
v_res_2650_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(v___x_2647_, v_a_2648_, v_a_2649_);
lean_dec_ref(v___x_2647_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40(size_t v_sz_2651_, size_t v_i_2652_, lean_object* v_bs_2653_){
_start:
{
uint8_t v___x_2654_; 
v___x_2654_ = lean_usize_dec_lt(v_i_2652_, v_sz_2651_);
if (v___x_2654_ == 0)
{
return v_bs_2653_;
}
else
{
lean_object* v_v_2655_; lean_object* v___x_2656_; lean_object* v_bs_x27_2657_; lean_object* v___x_2658_; size_t v___x_2659_; size_t v___x_2660_; lean_object* v___x_2661_; 
v_v_2655_ = lean_array_uget(v_bs_2653_, v_i_2652_);
v___x_2656_ = lean_unsigned_to_nat(0u);
v_bs_x27_2657_ = lean_array_uset(v_bs_2653_, v_i_2652_, v___x_2656_);
v___x_2658_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(v_v_2655_);
v___x_2659_ = ((size_t)1ULL);
v___x_2660_ = lean_usize_add(v_i_2652_, v___x_2659_);
v___x_2661_ = lean_array_uset(v_bs_x27_2657_, v_i_2652_, v___x_2658_);
v_i_2652_ = v___x_2660_;
v_bs_2653_ = v___x_2661_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(lean_object* v_x_2663_){
_start:
{
if (lean_ptr_tag(v_x_2663_) == 0)
{
lean_object* v_cs_2664_; lean_object* v___x_2666_; uint8_t v_isShared_2667_; uint8_t v_isSharedCheck_2674_; 
v_cs_2664_ = lean_ctor_get(v_x_2663_, 0);
v_isSharedCheck_2674_ = !lean_is_exclusive(v_x_2663_);
if (v_isSharedCheck_2674_ == 0)
{
v___x_2666_ = v_x_2663_;
v_isShared_2667_ = v_isSharedCheck_2674_;
goto v_resetjp_2665_;
}
else
{
lean_inc(v_cs_2664_);
lean_dec(v_x_2663_);
v___x_2666_ = lean_box(0);
v_isShared_2667_ = v_isSharedCheck_2674_;
goto v_resetjp_2665_;
}
v_resetjp_2665_:
{
size_t v_sz_2668_; size_t v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2672_; 
v_sz_2668_ = lean_array_size(v_cs_2664_);
v___x_2669_ = ((size_t)0ULL);
v___x_2670_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40(v_sz_2668_, v___x_2669_, v_cs_2664_);
if (v_isShared_2667_ == 0)
{
lean_ctor_set(v___x_2666_, 0, v___x_2670_);
v___x_2672_ = v___x_2666_;
goto v_reusejp_2671_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v___x_2670_);
v___x_2672_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2671_;
}
v_reusejp_2671_:
{
return v___x_2672_;
}
}
}
else
{
lean_object* v_vs_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2685_; 
v_vs_2675_ = lean_ctor_get(v_x_2663_, 0);
v_isSharedCheck_2685_ = !lean_is_exclusive(v_x_2663_);
if (v_isSharedCheck_2685_ == 0)
{
v___x_2677_ = v_x_2663_;
v_isShared_2678_ = v_isSharedCheck_2685_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_vs_2675_);
lean_dec(v_x_2663_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2685_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
size_t v_sz_2679_; size_t v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2683_; 
v_sz_2679_ = lean_array_size(v_vs_2675_);
v___x_2680_ = ((size_t)0ULL);
v___x_2681_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(v_sz_2679_, v___x_2680_, v_vs_2675_);
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 0, v___x_2681_);
v___x_2683_ = v___x_2677_;
goto v_reusejp_2682_;
}
else
{
lean_object* v_reuseFailAlloc_2684_; 
v_reuseFailAlloc_2684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2684_, 0, v___x_2681_);
v___x_2683_ = v_reuseFailAlloc_2684_;
goto v_reusejp_2682_;
}
v_reusejp_2682_:
{
return v___x_2683_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40___boxed(lean_object* v_sz_2686_, lean_object* v_i_2687_, lean_object* v_bs_2688_){
_start:
{
size_t v_sz_boxed_2689_; size_t v_i_boxed_2690_; lean_object* v_res_2691_; 
v_sz_boxed_2689_ = lean_unbox_usize(v_sz_2686_);
lean_dec(v_sz_2686_);
v_i_boxed_2690_ = lean_unbox_usize(v_i_2687_);
lean_dec(v_i_2687_);
v_res_2691_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__40(v_sz_boxed_2689_, v_i_boxed_2690_, v_bs_2688_);
return v_res_2691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(size_t v_sz_2692_, size_t v_i_2693_, lean_object* v_bs_2694_){
_start:
{
uint8_t v___x_2695_; 
v___x_2695_ = lean_usize_dec_lt(v_i_2693_, v_sz_2692_);
if (v___x_2695_ == 0)
{
return v_bs_2694_;
}
else
{
lean_object* v___x_2696_; lean_object* v_bs_x27_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; size_t v___x_2701_; size_t v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2696_ = lean_unsigned_to_nat(0u);
v_bs_x27_2697_ = lean_array_uset(v_bs_2694_, v_i_2693_, v___x_2696_);
v___x_2698_ = lean_unsigned_to_nat(32u);
v___x_2699_ = lean_mk_empty_array_with_capacity(v___x_2698_);
lean_dec_ref(v___x_2699_);
v___x_2700_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19___closed__1);
v___x_2701_ = ((size_t)1ULL);
v___x_2702_ = lean_usize_add(v_i_2693_, v___x_2701_);
v___x_2703_ = lean_array_uset(v_bs_x27_2697_, v_i_2693_, v___x_2700_);
v___x_2704_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__19(v_sz_2692_, v___x_2702_, v___x_2703_);
return v___x_2704_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9___boxed(lean_object* v_sz_2705_, lean_object* v_i_2706_, lean_object* v_bs_2707_){
_start:
{
size_t v_sz_boxed_2708_; size_t v_i_boxed_2709_; lean_object* v_res_2710_; 
v_sz_boxed_2708_ = lean_unbox_usize(v_sz_2705_);
lean_dec(v_sz_2705_);
v_i_boxed_2709_ = lean_unbox_usize(v_i_2706_);
lean_dec(v_i_2706_);
v_res_2710_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_sz_boxed_2708_, v_i_boxed_2709_, v_bs_2707_);
return v_res_2710_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(size_t v_sz_2711_, size_t v_i_2712_, lean_object* v_bs_2713_){
_start:
{
uint8_t v___x_2714_; 
v___x_2714_ = lean_usize_dec_lt(v_i_2712_, v_sz_2711_);
if (v___x_2714_ == 0)
{
return v_bs_2713_;
}
else
{
lean_object* v_v_2715_; lean_object* v___x_2716_; lean_object* v_bs_x27_2717_; lean_object* v___x_2718_; size_t v___x_2719_; size_t v___x_2720_; lean_object* v___x_2721_; 
v_v_2715_ = lean_array_uget(v_bs_2713_, v_i_2712_);
v___x_2716_ = lean_unsigned_to_nat(0u);
v_bs_x27_2717_ = lean_array_uset(v_bs_2713_, v_i_2712_, v___x_2716_);
v___x_2718_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__34(v_v_2715_);
v___x_2719_ = ((size_t)1ULL);
v___x_2720_ = lean_usize_add(v_i_2712_, v___x_2719_);
v___x_2721_ = lean_array_uset(v_bs_x27_2717_, v_i_2712_, v___x_2718_);
v_i_2712_ = v___x_2720_;
v_bs_2713_ = v___x_2721_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__34(lean_object* v_x_2723_){
_start:
{
if (lean_ptr_tag(v_x_2723_) == 0)
{
lean_object* v_cs_2724_; lean_object* v___x_2726_; uint8_t v_isShared_2727_; uint8_t v_isSharedCheck_2734_; 
v_cs_2724_ = lean_ctor_get(v_x_2723_, 0);
v_isSharedCheck_2734_ = !lean_is_exclusive(v_x_2723_);
if (v_isSharedCheck_2734_ == 0)
{
v___x_2726_ = v_x_2723_;
v_isShared_2727_ = v_isSharedCheck_2734_;
goto v_resetjp_2725_;
}
else
{
lean_inc(v_cs_2724_);
lean_dec(v_x_2723_);
v___x_2726_ = lean_box(0);
v_isShared_2727_ = v_isSharedCheck_2734_;
goto v_resetjp_2725_;
}
v_resetjp_2725_:
{
size_t v_sz_2728_; size_t v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2732_; 
v_sz_2728_ = lean_array_size(v_cs_2724_);
v___x_2729_ = ((size_t)0ULL);
v___x_2730_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(v_sz_2728_, v___x_2729_, v_cs_2724_);
if (v_isShared_2727_ == 0)
{
lean_ctor_set(v___x_2726_, 0, v___x_2730_);
v___x_2732_ = v___x_2726_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v___x_2730_);
v___x_2732_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
return v___x_2732_;
}
}
}
else
{
lean_object* v_vs_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2745_; 
v_vs_2735_ = lean_ctor_get(v_x_2723_, 0);
v_isSharedCheck_2745_ = !lean_is_exclusive(v_x_2723_);
if (v_isSharedCheck_2745_ == 0)
{
v___x_2737_ = v_x_2723_;
v_isShared_2738_ = v_isSharedCheck_2745_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_vs_2735_);
lean_dec(v_x_2723_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2745_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
size_t v_sz_2739_; size_t v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2743_; 
v_sz_2739_ = lean_array_size(v_vs_2735_);
v___x_2740_ = ((size_t)0ULL);
v___x_2741_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_2739_, v___x_2740_, v_vs_2735_);
if (v_isShared_2738_ == 0)
{
lean_ctor_set(v___x_2737_, 0, v___x_2741_);
v___x_2743_ = v___x_2737_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2744_; 
v_reuseFailAlloc_2744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2744_, 0, v___x_2741_);
v___x_2743_ = v_reuseFailAlloc_2744_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
return v___x_2743_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35___boxed(lean_object* v_sz_2746_, lean_object* v_i_2747_, lean_object* v_bs_2748_){
_start:
{
size_t v_sz_boxed_2749_; size_t v_i_boxed_2750_; lean_object* v_res_2751_; 
v_sz_boxed_2749_ = lean_unbox_usize(v_sz_2746_);
lean_dec(v_sz_2746_);
v_i_boxed_2750_ = lean_unbox_usize(v_i_2747_);
lean_dec(v_i_2747_);
v_res_2751_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(v_sz_boxed_2749_, v_i_boxed_2750_, v_bs_2748_);
return v_res_2751_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(lean_object* v_x_2752_){
_start:
{
if (lean_ptr_tag(v_x_2752_) == 0)
{
lean_object* v_cs_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2763_; 
v_cs_2753_ = lean_ctor_get(v_x_2752_, 0);
v_isSharedCheck_2763_ = !lean_is_exclusive(v_x_2752_);
if (v_isSharedCheck_2763_ == 0)
{
v___x_2755_ = v_x_2752_;
v_isShared_2756_ = v_isSharedCheck_2763_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_cs_2753_);
lean_dec(v_x_2752_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2763_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
size_t v_sz_2757_; size_t v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2761_; 
v_sz_2757_ = lean_array_size(v_cs_2753_);
v___x_2758_ = ((size_t)0ULL);
v___x_2759_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16_spec__35(v_sz_2757_, v___x_2758_, v_cs_2753_);
if (v_isShared_2756_ == 0)
{
lean_ctor_set(v___x_2755_, 0, v___x_2759_);
v___x_2761_ = v___x_2755_;
goto v_reusejp_2760_;
}
else
{
lean_object* v_reuseFailAlloc_2762_; 
v_reuseFailAlloc_2762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2762_, 0, v___x_2759_);
v___x_2761_ = v_reuseFailAlloc_2762_;
goto v_reusejp_2760_;
}
v_reusejp_2760_:
{
return v___x_2761_;
}
}
}
else
{
lean_object* v_vs_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2774_; 
v_vs_2764_ = lean_ctor_get(v_x_2752_, 0);
v_isSharedCheck_2774_ = !lean_is_exclusive(v_x_2752_);
if (v_isSharedCheck_2774_ == 0)
{
v___x_2766_ = v_x_2752_;
v_isShared_2767_ = v_isSharedCheck_2774_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_vs_2764_);
lean_dec(v_x_2752_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2774_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
size_t v_sz_2768_; size_t v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2772_; 
v_sz_2768_ = lean_array_size(v_vs_2764_);
v___x_2769_ = ((size_t)0ULL);
v___x_2770_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__21(v_sz_2768_, v___x_2769_, v_vs_2764_);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 0, v___x_2770_);
v___x_2772_ = v___x_2766_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v___x_2770_);
v___x_2772_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
return v___x_2772_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(lean_object* v_f_2775_, lean_object* v_as_2776_, lean_object* v_i_2777_, lean_object* v_acc_2778_){
_start:
{
lean_object* v___x_2779_; uint8_t v___x_2780_; 
v___x_2779_ = lean_array_get_size(v_as_2776_);
v___x_2780_ = lean_nat_dec_eq(v_i_2777_, v___x_2779_);
if (v___x_2780_ == 0)
{
lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2781_ = lean_array_fget_borrowed(v_as_2776_, v_i_2777_);
lean_inc(v_f_2775_);
lean_inc(v___x_2781_);
v___x_2782_ = lean_apply_1(v_f_2775_, v___x_2781_);
v___x_2783_ = lean_unsigned_to_nat(1u);
v___x_2784_ = lean_nat_add(v_i_2777_, v___x_2783_);
lean_dec(v_i_2777_);
v___x_2785_ = lean_array_push(v_acc_2778_, v___x_2782_);
v_i_2777_ = v___x_2784_;
v_acc_2778_ = v___x_2785_;
goto _start;
}
else
{
lean_dec(v_i_2777_);
lean_dec(v_f_2775_);
return v_acc_2778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg___boxed(lean_object* v_f_2787_, lean_object* v_as_2788_, lean_object* v_i_2789_, lean_object* v_acc_2790_){
_start:
{
lean_object* v_res_2791_; 
v_res_2791_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(v_f_2787_, v_as_2788_, v_i_2789_, v_acc_2790_);
lean_dec_ref(v_as_2788_);
return v_res_2791_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(lean_object* v_f_2792_, lean_object* v_as_2793_){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2794_ = lean_unsigned_to_nat(0u);
v___x_2795_ = lean_array_get_size(v_as_2793_);
v___x_2796_ = lean_mk_empty_array_with_capacity(v___x_2795_);
v___x_2797_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(v_f_2792_, v_as_2793_, v___x_2794_, v___x_2796_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg___boxed(lean_object* v_f_2798_, lean_object* v_as_2799_){
_start:
{
lean_object* v_res_2800_; 
v_res_2800_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(v_f_2798_, v_as_2799_);
lean_dec_ref(v_as_2799_);
return v_res_2800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(lean_object* v_f_2801_, size_t v_sz_2802_, size_t v_i_2803_, lean_object* v_bs_2804_){
_start:
{
uint8_t v___x_2805_; 
v___x_2805_ = lean_usize_dec_lt(v_i_2803_, v_sz_2802_);
if (v___x_2805_ == 0)
{
lean_dec(v_f_2801_);
return v_bs_2804_;
}
else
{
lean_object* v_v_2806_; lean_object* v___x_2807_; lean_object* v_bs_x27_2808_; lean_object* v___y_2810_; 
v_v_2806_ = lean_array_uget(v_bs_2804_, v_i_2803_);
v___x_2807_ = lean_unsigned_to_nat(0u);
v_bs_x27_2808_ = lean_array_uset(v_bs_2804_, v_i_2803_, v___x_2807_);
switch(lean_obj_tag(v_v_2806_))
{
case 0:
{
lean_object* v_key_2815_; lean_object* v_val_2816_; lean_object* v___x_2818_; uint8_t v_isShared_2819_; uint8_t v_isSharedCheck_2824_; 
v_key_2815_ = lean_ctor_get(v_v_2806_, 0);
v_val_2816_ = lean_ctor_get(v_v_2806_, 1);
v_isSharedCheck_2824_ = !lean_is_exclusive(v_v_2806_);
if (v_isSharedCheck_2824_ == 0)
{
v___x_2818_ = v_v_2806_;
v_isShared_2819_ = v_isSharedCheck_2824_;
goto v_resetjp_2817_;
}
else
{
lean_inc(v_val_2816_);
lean_inc(v_key_2815_);
lean_dec(v_v_2806_);
v___x_2818_ = lean_box(0);
v_isShared_2819_ = v_isSharedCheck_2824_;
goto v_resetjp_2817_;
}
v_resetjp_2817_:
{
lean_object* v___x_2820_; lean_object* v___x_2822_; 
lean_inc(v_f_2801_);
v___x_2820_ = lean_apply_1(v_f_2801_, v_val_2816_);
if (v_isShared_2819_ == 0)
{
lean_ctor_set(v___x_2818_, 1, v___x_2820_);
v___x_2822_ = v___x_2818_;
goto v_reusejp_2821_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v_key_2815_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v___x_2820_);
v___x_2822_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2821_;
}
v_reusejp_2821_:
{
v___y_2810_ = v___x_2822_;
goto v___jp_2809_;
}
}
}
case 1:
{
lean_object* v_node_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2833_; 
v_node_2825_ = lean_ctor_get(v_v_2806_, 0);
v_isSharedCheck_2833_ = !lean_is_exclusive(v_v_2806_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2827_ = v_v_2806_;
v_isShared_2828_ = v_isSharedCheck_2833_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_node_2825_);
lean_dec(v_v_2806_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2833_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v___x_2829_; lean_object* v___x_2831_; 
lean_inc(v_f_2801_);
v___x_2829_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_2801_, v_node_2825_);
if (v_isShared_2828_ == 0)
{
lean_ctor_set(v___x_2827_, 0, v___x_2829_);
v___x_2831_ = v___x_2827_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v___x_2829_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
v___y_2810_ = v___x_2831_;
goto v___jp_2809_;
}
}
}
case 2:
{
lean_object* v___x_2834_; 
v___x_2834_ = lean_box(2);
v___y_2810_ = v___x_2834_;
goto v___jp_2809_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2809_:
{
size_t v___x_2811_; size_t v___x_2812_; lean_object* v___x_2813_; 
v___x_2811_ = ((size_t)1ULL);
v___x_2812_ = lean_usize_add(v_i_2803_, v___x_2811_);
v___x_2813_ = lean_array_uset(v_bs_x27_2808_, v_i_2803_, v___y_2810_);
v_i_2803_ = v___x_2812_;
v_bs_2804_ = v___x_2813_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(lean_object* v_f_2835_, lean_object* v_n_2836_){
_start:
{
if (lean_ptr_tag(v_n_2836_) == 0)
{
lean_object* v_es_2837_; lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2847_; 
v_es_2837_ = lean_ctor_get(v_n_2836_, 0);
v_isSharedCheck_2847_ = !lean_is_exclusive(v_n_2836_);
if (v_isSharedCheck_2847_ == 0)
{
v___x_2839_ = v_n_2836_;
v_isShared_2840_ = v_isSharedCheck_2847_;
goto v_resetjp_2838_;
}
else
{
lean_inc(v_es_2837_);
lean_dec(v_n_2836_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2847_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
size_t v_sz_2841_; size_t v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2845_; 
v_sz_2841_ = lean_array_size(v_es_2837_);
v___x_2842_ = ((size_t)0ULL);
v___x_2843_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(v_f_2835_, v_sz_2841_, v___x_2842_, v_es_2837_);
if (v_isShared_2840_ == 0)
{
lean_ctor_set(v___x_2839_, 0, v___x_2843_);
v___x_2845_ = v___x_2839_;
goto v_reusejp_2844_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v___x_2843_);
v___x_2845_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2844_;
}
v_reusejp_2844_:
{
return v___x_2845_;
}
}
}
else
{
lean_object* v_ks_2848_; lean_object* v_vs_2849_; lean_object* v___x_2851_; uint8_t v_isShared_2852_; uint8_t v_isSharedCheck_2857_; 
v_ks_2848_ = lean_ctor_get(v_n_2836_, 0);
v_vs_2849_ = lean_ctor_get(v_n_2836_, 1);
v_isSharedCheck_2857_ = !lean_is_exclusive(v_n_2836_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2851_ = v_n_2836_;
v_isShared_2852_ = v_isSharedCheck_2857_;
goto v_resetjp_2850_;
}
else
{
lean_inc(v_vs_2849_);
lean_inc(v_ks_2848_);
lean_dec(v_n_2836_);
v___x_2851_ = lean_box(0);
v_isShared_2852_ = v_isSharedCheck_2857_;
goto v_resetjp_2850_;
}
v_resetjp_2850_:
{
lean_object* v_val_2853_; lean_object* v___x_2855_; 
v_val_2853_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(v_f_2835_, v_vs_2849_);
lean_dec_ref(v_vs_2849_);
if (v_isShared_2852_ == 0)
{
lean_ctor_set(v___x_2851_, 1, v_val_2853_);
v___x_2855_ = v___x_2851_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v_ks_2848_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_val_2853_);
v___x_2855_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
return v___x_2855_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg___boxed(lean_object* v_f_2858_, lean_object* v_sz_2859_, lean_object* v_i_2860_, lean_object* v_bs_2861_){
_start:
{
size_t v_sz_boxed_2862_; size_t v_i_boxed_2863_; lean_object* v_res_2864_; 
v_sz_boxed_2862_ = lean_unbox_usize(v_sz_2859_);
lean_dec(v_sz_2859_);
v_i_boxed_2863_ = lean_unbox_usize(v_i_2860_);
lean_dec(v_i_2860_);
v_res_2864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(v_f_2858_, v_sz_boxed_2862_, v_i_boxed_2863_, v_bs_2861_);
return v_res_2864_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0(lean_object* v_f_2865_, lean_object* v_x_2866_){
_start:
{
lean_object* v___x_2867_; 
v___x_2867_ = lean_apply_1(v_f_2865_, v_x_2866_);
return v___x_2867_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(lean_object* v_pm_2868_, lean_object* v_f_2869_){
_start:
{
lean_object* v___f_2870_; lean_object* v___x_2871_; 
v___f_2870_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2870_, 0, v_f_2869_);
v___x_2871_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v___f_2870_, v_pm_2868_);
return v___x_2871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(lean_object* v___x_2872_, lean_object* v_a_2873_, lean_object* v___f_2874_, size_t v___x_2875_, lean_object* v___x_2876_, lean_object* v_a_2877_, uint8_t v___x_2878_, lean_object* v___x_2879_, lean_object* v___x_2880_, lean_object* v_s_2881_){
_start:
{
lean_object* v_vars_2882_; lean_object* v_varMap_2883_; lean_object* v_varsHistory_2884_; lean_object* v_natToIntMap_2885_; lean_object* v_natDef_2886_; lean_object* v_dvds_2887_; lean_object* v_lowers_2888_; lean_object* v_uppers_2889_; lean_object* v_diseqs_2890_; lean_object* v_elimEqs_2891_; lean_object* v_active_2892_; lean_object* v_elimStack_2893_; lean_object* v_occurs_2894_; lean_object* v_assignment_2895_; lean_object* v_nextCnstrId_2896_; uint8_t v_caseSplits_2897_; lean_object* v_steps_2898_; lean_object* v_penalties_2899_; lean_object* v_numReorderRequests_2900_; lean_object* v_conflict_x3f_2901_; lean_object* v_divMod_2902_; uint8_t v_usedCommRing_2903_; lean_object* v_nonlinearOccs_2904_; lean_object* v___x_2906_; uint8_t v_isShared_2907_; uint8_t v_isSharedCheck_3066_; 
v_vars_2882_ = lean_ctor_get(v_s_2881_, 0);
v_varMap_2883_ = lean_ctor_get(v_s_2881_, 1);
v_varsHistory_2884_ = lean_ctor_get(v_s_2881_, 2);
v_natToIntMap_2885_ = lean_ctor_get(v_s_2881_, 3);
v_natDef_2886_ = lean_ctor_get(v_s_2881_, 4);
v_dvds_2887_ = lean_ctor_get(v_s_2881_, 5);
v_lowers_2888_ = lean_ctor_get(v_s_2881_, 6);
v_uppers_2889_ = lean_ctor_get(v_s_2881_, 7);
v_diseqs_2890_ = lean_ctor_get(v_s_2881_, 8);
v_elimEqs_2891_ = lean_ctor_get(v_s_2881_, 9);
v_active_2892_ = lean_ctor_get(v_s_2881_, 10);
v_elimStack_2893_ = lean_ctor_get(v_s_2881_, 11);
v_occurs_2894_ = lean_ctor_get(v_s_2881_, 12);
v_assignment_2895_ = lean_ctor_get(v_s_2881_, 13);
v_nextCnstrId_2896_ = lean_ctor_get(v_s_2881_, 14);
v_caseSplits_2897_ = lean_ctor_get_uint8(v_s_2881_, sizeof(void*)*22);
v_steps_2898_ = lean_ctor_get(v_s_2881_, 15);
v_penalties_2899_ = lean_ctor_get(v_s_2881_, 16);
v_numReorderRequests_2900_ = lean_ctor_get(v_s_2881_, 17);
v_conflict_x3f_2901_ = lean_ctor_get(v_s_2881_, 18);
v_divMod_2902_ = lean_ctor_get(v_s_2881_, 20);
v_usedCommRing_2903_ = lean_ctor_get_uint8(v_s_2881_, sizeof(void*)*22 + 1);
v_nonlinearOccs_2904_ = lean_ctor_get(v_s_2881_, 21);
v_isSharedCheck_3066_ = !lean_is_exclusive(v_s_2881_);
if (v_isSharedCheck_3066_ == 0)
{
lean_object* v_unused_3067_; 
v_unused_3067_ = lean_ctor_get(v_s_2881_, 19);
lean_dec(v_unused_3067_);
v___x_2906_ = v_s_2881_;
v_isShared_2907_ = v_isSharedCheck_3066_;
goto v_resetjp_2905_;
}
else
{
lean_inc(v_nonlinearOccs_2904_);
lean_inc(v_divMod_2902_);
lean_inc(v_conflict_x3f_2901_);
lean_inc(v_numReorderRequests_2900_);
lean_inc(v_penalties_2899_);
lean_inc(v_steps_2898_);
lean_inc(v_nextCnstrId_2896_);
lean_inc(v_assignment_2895_);
lean_inc(v_occurs_2894_);
lean_inc(v_elimStack_2893_);
lean_inc(v_active_2892_);
lean_inc(v_elimEqs_2891_);
lean_inc(v_diseqs_2890_);
lean_inc(v_uppers_2889_);
lean_inc(v_lowers_2888_);
lean_inc(v_dvds_2887_);
lean_inc(v_natDef_2886_);
lean_inc(v_natToIntMap_2885_);
lean_inc(v_varsHistory_2884_);
lean_inc(v_varMap_2883_);
lean_inc(v_vars_2882_);
lean_dec(v_s_2881_);
v___x_2906_ = lean_box(0);
v_isShared_2907_ = v_isSharedCheck_3066_;
goto v_resetjp_2905_;
}
v_resetjp_2905_:
{
lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___y_2918_; lean_object* v___y_2919_; lean_object* v___y_2920_; lean_object* v___y_2921_; lean_object* v___y_2941_; lean_object* v___y_2942_; lean_object* v___y_2943_; lean_object* v_tail_2944_; lean_object* v_size_2945_; size_t v_shift_2946_; lean_object* v_tailOff_2947_; lean_object* v___y_2948_; lean_object* v___y_2949_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_3019_; lean_object* v___y_3020_; lean_object* v___y_3041_; uint8_t v___x_3061_; 
lean_inc_ref(v_a_2873_);
lean_inc_ref(v_vars_2882_);
v___x_2908_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2872_, v_vars_2882_, v_a_2873_);
lean_inc_ref(v___f_2874_);
lean_inc_ref(v_varMap_2883_);
v___x_2909_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_varMap_2883_, v___f_2874_);
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v_vars_2882_);
lean_ctor_set(v___x_2910_, 1, v_varMap_2883_);
v___x_2911_ = l_Lean_PersistentArray_push___redArg(v_varsHistory_2884_, v___x_2910_);
v___x_2912_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_natDef_2886_, v___f_2874_);
v___x_3061_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_dvds_2887_);
if (v___x_3061_ == 0)
{
lean_object* v_root_3062_; lean_object* v___x_3063_; 
v_root_3062_ = lean_ctor_get(v_dvds_2887_, 0);
lean_inc_ref(v_root_3062_);
v___x_3063_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(v_root_3062_);
v___y_3041_ = v___x_3063_;
goto v___jp_3040_;
}
else
{
lean_object* v___x_3064_; lean_object* v___x_3065_; 
v___x_3064_ = lean_mk_empty_array_with_capacity(v___x_2879_);
v___x_3065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3064_);
v___y_3041_ = v___x_3065_;
goto v___jp_3040_;
}
v___jp_2913_:
{
lean_object* v_tail_2922_; lean_object* v_size_2923_; size_t v_shift_2924_; lean_object* v_tailOff_2925_; lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2938_; 
v_tail_2922_ = lean_ctor_get(v_occurs_2894_, 1);
v_size_2923_ = lean_ctor_get(v_occurs_2894_, 2);
v_shift_2924_ = lean_ctor_get_usize(v_occurs_2894_, 4);
v_tailOff_2925_ = lean_ctor_get(v_occurs_2894_, 3);
v_isSharedCheck_2938_ = !lean_is_exclusive(v_occurs_2894_);
if (v_isSharedCheck_2938_ == 0)
{
lean_object* v_unused_2939_; 
v_unused_2939_ = lean_ctor_get(v_occurs_2894_, 0);
lean_dec(v_unused_2939_);
v___x_2927_ = v_occurs_2894_;
v_isShared_2928_ = v_isSharedCheck_2938_;
goto v_resetjp_2926_;
}
else
{
lean_inc(v_tailOff_2925_);
lean_inc(v_size_2923_);
lean_inc(v_tail_2922_);
lean_dec(v_occurs_2894_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2938_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
size_t v_sz_2929_; lean_object* v___x_2930_; lean_object* v___x_2932_; 
v_sz_2929_ = lean_array_size(v_tail_2922_);
v___x_2930_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(v_sz_2929_, v___x_2875_, v_tail_2922_);
if (v_isShared_2928_ == 0)
{
lean_ctor_set(v___x_2927_, 1, v___x_2930_);
lean_ctor_set(v___x_2927_, 0, v___y_2921_);
v___x_2932_ = v___x_2927_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2937_; 
v_reuseFailAlloc_2937_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2937_, 0, v___y_2921_);
lean_ctor_set(v_reuseFailAlloc_2937_, 1, v___x_2930_);
lean_ctor_set(v_reuseFailAlloc_2937_, 2, v_size_2923_);
lean_ctor_set(v_reuseFailAlloc_2937_, 3, v_tailOff_2925_);
lean_ctor_set_usize(v_reuseFailAlloc_2937_, 4, v_shift_2924_);
v___x_2932_ = v_reuseFailAlloc_2937_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
lean_object* v___x_2933_; lean_object* v___x_2935_; 
v___x_2933_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1);
if (v_isShared_2907_ == 0)
{
lean_ctor_set(v___x_2906_, 19, v___x_2933_);
lean_ctor_set(v___x_2906_, 12, v___x_2932_);
lean_ctor_set(v___x_2906_, 11, v___y_2914_);
lean_ctor_set(v___x_2906_, 10, v___y_2917_);
lean_ctor_set(v___x_2906_, 9, v___y_2915_);
lean_ctor_set(v___x_2906_, 8, v___y_2919_);
lean_ctor_set(v___x_2906_, 7, v___y_2918_);
lean_ctor_set(v___x_2906_, 6, v___y_2916_);
lean_ctor_set(v___x_2906_, 5, v___y_2920_);
lean_ctor_set(v___x_2906_, 4, v___x_2912_);
lean_ctor_set(v___x_2906_, 2, v___x_2911_);
lean_ctor_set(v___x_2906_, 1, v___x_2909_);
lean_ctor_set(v___x_2906_, 0, v___x_2908_);
v___x_2935_ = v___x_2906_;
goto v_reusejp_2934_;
}
else
{
lean_object* v_reuseFailAlloc_2936_; 
v_reuseFailAlloc_2936_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_2936_, 0, v___x_2908_);
lean_ctor_set(v_reuseFailAlloc_2936_, 1, v___x_2909_);
lean_ctor_set(v_reuseFailAlloc_2936_, 2, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2936_, 3, v_natToIntMap_2885_);
lean_ctor_set(v_reuseFailAlloc_2936_, 4, v___x_2912_);
lean_ctor_set(v_reuseFailAlloc_2936_, 5, v___y_2920_);
lean_ctor_set(v_reuseFailAlloc_2936_, 6, v___y_2916_);
lean_ctor_set(v_reuseFailAlloc_2936_, 7, v___y_2918_);
lean_ctor_set(v_reuseFailAlloc_2936_, 8, v___y_2919_);
lean_ctor_set(v_reuseFailAlloc_2936_, 9, v___y_2915_);
lean_ctor_set(v_reuseFailAlloc_2936_, 10, v___y_2917_);
lean_ctor_set(v_reuseFailAlloc_2936_, 11, v___y_2914_);
lean_ctor_set(v_reuseFailAlloc_2936_, 12, v___x_2932_);
lean_ctor_set(v_reuseFailAlloc_2936_, 13, v_assignment_2895_);
lean_ctor_set(v_reuseFailAlloc_2936_, 14, v_nextCnstrId_2896_);
lean_ctor_set(v_reuseFailAlloc_2936_, 15, v_steps_2898_);
lean_ctor_set(v_reuseFailAlloc_2936_, 16, v_penalties_2899_);
lean_ctor_set(v_reuseFailAlloc_2936_, 17, v_numReorderRequests_2900_);
lean_ctor_set(v_reuseFailAlloc_2936_, 18, v_conflict_x3f_2901_);
lean_ctor_set(v_reuseFailAlloc_2936_, 19, v___x_2933_);
lean_ctor_set(v_reuseFailAlloc_2936_, 20, v_divMod_2902_);
lean_ctor_set(v_reuseFailAlloc_2936_, 21, v_nonlinearOccs_2904_);
lean_ctor_set_uint8(v_reuseFailAlloc_2936_, sizeof(void*)*22, v_caseSplits_2897_);
lean_ctor_set_uint8(v_reuseFailAlloc_2936_, sizeof(void*)*22 + 1, v_usedCommRing_2903_);
v___x_2935_ = v_reuseFailAlloc_2936_;
goto v_reusejp_2934_;
}
v_reusejp_2934_:
{
return v___x_2935_;
}
}
}
}
v___jp_2940_:
{
size_t v_sz_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; uint8_t v___x_2957_; 
v_sz_2950_ = lean_array_size(v_tail_2944_);
v___x_2951_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(v___x_2876_, v_a_2877_, v_sz_2950_, v___x_2875_, v_tail_2944_);
v___x_2952_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2952_, 0, v___y_2949_);
lean_ctor_set(v___x_2952_, 1, v___x_2951_);
lean_ctor_set(v___x_2952_, 2, v_size_2945_);
lean_ctor_set(v___x_2952_, 3, v_tailOff_2947_);
lean_ctor_set_usize(v___x_2952_, 4, v_shift_2946_);
v___x_2953_ = lean_box(v___x_2878_);
v___x_2954_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2953_, v_active_2892_, v_a_2873_);
v___x_2955_ = lean_box(0);
v___x_2956_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(v___x_2876_, v_elimStack_2893_, v___x_2955_);
v___x_2957_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_occurs_2894_);
if (v___x_2957_ == 0)
{
lean_object* v_root_2958_; lean_object* v___x_2959_; 
v_root_2958_ = lean_ctor_get(v_occurs_2894_, 0);
lean_inc_ref(v_root_2958_);
v___x_2959_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(v_root_2958_);
v___y_2914_ = v___x_2956_;
v___y_2915_ = v___x_2952_;
v___y_2916_ = v___y_2941_;
v___y_2917_ = v___x_2954_;
v___y_2918_ = v___y_2942_;
v___y_2919_ = v___y_2943_;
v___y_2920_ = v___y_2948_;
v___y_2921_ = v___x_2959_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2960_ = lean_mk_empty_array_with_capacity(v___x_2879_);
v___x_2961_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2961_, 0, v___x_2960_);
v___y_2914_ = v___x_2956_;
v___y_2915_ = v___x_2952_;
v___y_2916_ = v___y_2941_;
v___y_2917_ = v___x_2954_;
v___y_2918_ = v___y_2942_;
v___y_2919_ = v___y_2943_;
v___y_2920_ = v___y_2948_;
v___y_2921_ = v___x_2961_;
goto v___jp_2913_;
}
}
v___jp_2962_:
{
lean_object* v_tail_2967_; lean_object* v_size_2968_; size_t v_shift_2969_; lean_object* v_tailOff_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_2993_; 
v_tail_2967_ = lean_ctor_get(v_diseqs_2890_, 1);
v_size_2968_ = lean_ctor_get(v_diseqs_2890_, 2);
v_shift_2969_ = lean_ctor_get_usize(v_diseqs_2890_, 4);
v_tailOff_2970_ = lean_ctor_get(v_diseqs_2890_, 3);
v_isSharedCheck_2993_ = !lean_is_exclusive(v_diseqs_2890_);
if (v_isSharedCheck_2993_ == 0)
{
lean_object* v_unused_2994_; 
v_unused_2994_ = lean_ctor_get(v_diseqs_2890_, 0);
lean_dec(v_unused_2994_);
v___x_2972_ = v_diseqs_2890_;
v_isShared_2973_ = v_isSharedCheck_2993_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_tailOff_2970_);
lean_inc(v_size_2968_);
lean_inc(v_tail_2967_);
lean_dec(v_diseqs_2890_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_2993_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
size_t v_sz_2974_; lean_object* v___x_2975_; lean_object* v___x_2977_; 
v_sz_2974_ = lean_array_size(v_tail_2967_);
v___x_2975_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(v_sz_2974_, v___x_2875_, v_tail_2967_);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 1, v___x_2975_);
lean_ctor_set(v___x_2972_, 0, v___y_2966_);
v___x_2977_ = v___x_2972_;
goto v_reusejp_2976_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v___y_2966_);
lean_ctor_set(v_reuseFailAlloc_2992_, 1, v___x_2975_);
lean_ctor_set(v_reuseFailAlloc_2992_, 2, v_size_2968_);
lean_ctor_set(v_reuseFailAlloc_2992_, 3, v_tailOff_2970_);
lean_ctor_set_usize(v_reuseFailAlloc_2992_, 4, v_shift_2969_);
v___x_2977_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2976_;
}
v_reusejp_2976_:
{
lean_object* v___x_2978_; uint8_t v___x_2979_; 
lean_inc_ref(v_a_2873_);
v___x_2978_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2880_, v_elimEqs_2891_, v_a_2873_);
v___x_2979_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v___x_2978_);
if (v___x_2979_ == 0)
{
lean_object* v_root_2980_; lean_object* v_tail_2981_; lean_object* v_size_2982_; size_t v_shift_2983_; lean_object* v_tailOff_2984_; lean_object* v___x_2985_; 
v_root_2980_ = lean_ctor_get(v___x_2978_, 0);
lean_inc_ref(v_root_2980_);
v_tail_2981_ = lean_ctor_get(v___x_2978_, 1);
lean_inc_ref(v_tail_2981_);
v_size_2982_ = lean_ctor_get(v___x_2978_, 2);
lean_inc(v_size_2982_);
v_shift_2983_ = lean_ctor_get_usize(v___x_2978_, 4);
v_tailOff_2984_ = lean_ctor_get(v___x_2978_, 3);
lean_inc(v_tailOff_2984_);
lean_dec_ref(v___x_2978_);
lean_inc(v_a_2877_);
v___x_2985_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(v___x_2876_, v_a_2877_, v_root_2980_);
v___y_2941_ = v___y_2963_;
v___y_2942_ = v___y_2964_;
v___y_2943_ = v___x_2977_;
v_tail_2944_ = v_tail_2981_;
v_size_2945_ = v_size_2982_;
v_shift_2946_ = v_shift_2983_;
v_tailOff_2947_ = v_tailOff_2984_;
v___y_2948_ = v___y_2965_;
v___y_2949_ = v___x_2985_;
goto v___jp_2940_;
}
else
{
lean_object* v_tail_2986_; lean_object* v_size_2987_; size_t v_shift_2988_; lean_object* v_tailOff_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; 
v_tail_2986_ = lean_ctor_get(v___x_2978_, 1);
lean_inc_ref(v_tail_2986_);
v_size_2987_ = lean_ctor_get(v___x_2978_, 2);
lean_inc(v_size_2987_);
v_shift_2988_ = lean_ctor_get_usize(v___x_2978_, 4);
v_tailOff_2989_ = lean_ctor_get(v___x_2978_, 3);
lean_inc(v_tailOff_2989_);
lean_dec_ref(v___x_2978_);
v___x_2990_ = lean_mk_empty_array_with_capacity(v___x_2879_);
v___x_2991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2991_, 0, v___x_2990_);
v___y_2941_ = v___y_2963_;
v___y_2942_ = v___y_2964_;
v___y_2943_ = v___x_2977_;
v_tail_2944_ = v_tail_2986_;
v_size_2945_ = v_size_2987_;
v_shift_2946_ = v_shift_2988_;
v_tailOff_2947_ = v_tailOff_2989_;
v___y_2948_ = v___y_2965_;
v___y_2949_ = v___x_2991_;
goto v___jp_2940_;
}
}
}
}
v___jp_2995_:
{
lean_object* v_tail_2999_; lean_object* v_size_3000_; size_t v_shift_3001_; lean_object* v_tailOff_3002_; lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3016_; 
v_tail_2999_ = lean_ctor_get(v_uppers_2889_, 1);
v_size_3000_ = lean_ctor_get(v_uppers_2889_, 2);
v_shift_3001_ = lean_ctor_get_usize(v_uppers_2889_, 4);
v_tailOff_3002_ = lean_ctor_get(v_uppers_2889_, 3);
v_isSharedCheck_3016_ = !lean_is_exclusive(v_uppers_2889_);
if (v_isSharedCheck_3016_ == 0)
{
lean_object* v_unused_3017_; 
v_unused_3017_ = lean_ctor_get(v_uppers_2889_, 0);
lean_dec(v_unused_3017_);
v___x_3004_ = v_uppers_2889_;
v_isShared_3005_ = v_isSharedCheck_3016_;
goto v_resetjp_3003_;
}
else
{
lean_inc(v_tailOff_3002_);
lean_inc(v_size_3000_);
lean_inc(v_tail_2999_);
lean_dec(v_uppers_2889_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3016_;
goto v_resetjp_3003_;
}
v_resetjp_3003_:
{
size_t v_sz_3006_; lean_object* v___x_3007_; lean_object* v___x_3009_; 
v_sz_3006_ = lean_array_size(v_tail_2999_);
v___x_3007_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_sz_3006_, v___x_2875_, v_tail_2999_);
if (v_isShared_3005_ == 0)
{
lean_ctor_set(v___x_3004_, 1, v___x_3007_);
lean_ctor_set(v___x_3004_, 0, v___y_2998_);
v___x_3009_ = v___x_3004_;
goto v_reusejp_3008_;
}
else
{
lean_object* v_reuseFailAlloc_3015_; 
v_reuseFailAlloc_3015_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3015_, 0, v___y_2998_);
lean_ctor_set(v_reuseFailAlloc_3015_, 1, v___x_3007_);
lean_ctor_set(v_reuseFailAlloc_3015_, 2, v_size_3000_);
lean_ctor_set(v_reuseFailAlloc_3015_, 3, v_tailOff_3002_);
lean_ctor_set_usize(v_reuseFailAlloc_3015_, 4, v_shift_3001_);
v___x_3009_ = v_reuseFailAlloc_3015_;
goto v_reusejp_3008_;
}
v_reusejp_3008_:
{
uint8_t v___x_3010_; 
v___x_3010_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_diseqs_2890_);
if (v___x_3010_ == 0)
{
lean_object* v_root_3011_; lean_object* v___x_3012_; 
v_root_3011_ = lean_ctor_get(v_diseqs_2890_, 0);
lean_inc_ref(v_root_3011_);
v___x_3012_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(v_root_3011_);
v___y_2963_ = v___y_2996_;
v___y_2964_ = v___x_3009_;
v___y_2965_ = v___y_2997_;
v___y_2966_ = v___x_3012_;
goto v___jp_2962_;
}
else
{
lean_object* v___x_3013_; lean_object* v___x_3014_; 
v___x_3013_ = lean_mk_empty_array_with_capacity(v___x_2879_);
v___x_3014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3014_, 0, v___x_3013_);
v___y_2963_ = v___y_2996_;
v___y_2964_ = v___x_3009_;
v___y_2965_ = v___y_2997_;
v___y_2966_ = v___x_3014_;
goto v___jp_2962_;
}
}
}
}
v___jp_3018_:
{
lean_object* v_tail_3021_; lean_object* v_size_3022_; size_t v_shift_3023_; lean_object* v_tailOff_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3038_; 
v_tail_3021_ = lean_ctor_get(v_lowers_2888_, 1);
v_size_3022_ = lean_ctor_get(v_lowers_2888_, 2);
v_shift_3023_ = lean_ctor_get_usize(v_lowers_2888_, 4);
v_tailOff_3024_ = lean_ctor_get(v_lowers_2888_, 3);
v_isSharedCheck_3038_ = !lean_is_exclusive(v_lowers_2888_);
if (v_isSharedCheck_3038_ == 0)
{
lean_object* v_unused_3039_; 
v_unused_3039_ = lean_ctor_get(v_lowers_2888_, 0);
lean_dec(v_unused_3039_);
v___x_3026_ = v_lowers_2888_;
v_isShared_3027_ = v_isSharedCheck_3038_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_tailOff_3024_);
lean_inc(v_size_3022_);
lean_inc(v_tail_3021_);
lean_dec(v_lowers_2888_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3038_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
size_t v_sz_3028_; lean_object* v___x_3029_; lean_object* v___x_3031_; 
v_sz_3028_ = lean_array_size(v_tail_3021_);
v___x_3029_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_sz_3028_, v___x_2875_, v_tail_3021_);
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 1, v___x_3029_);
lean_ctor_set(v___x_3026_, 0, v___y_3020_);
v___x_3031_ = v___x_3026_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3037_; 
v_reuseFailAlloc_3037_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3037_, 0, v___y_3020_);
lean_ctor_set(v_reuseFailAlloc_3037_, 1, v___x_3029_);
lean_ctor_set(v_reuseFailAlloc_3037_, 2, v_size_3022_);
lean_ctor_set(v_reuseFailAlloc_3037_, 3, v_tailOff_3024_);
lean_ctor_set_usize(v_reuseFailAlloc_3037_, 4, v_shift_3023_);
v___x_3031_ = v_reuseFailAlloc_3037_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
uint8_t v___x_3032_; 
v___x_3032_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_uppers_2889_);
if (v___x_3032_ == 0)
{
lean_object* v_root_3033_; lean_object* v___x_3034_; 
v_root_3033_ = lean_ctor_get(v_uppers_2889_, 0);
lean_inc_ref(v_root_3033_);
v___x_3034_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(v_root_3033_);
v___y_2996_ = v___x_3031_;
v___y_2997_ = v___y_3019_;
v___y_2998_ = v___x_3034_;
goto v___jp_2995_;
}
else
{
lean_object* v___x_3035_; lean_object* v___x_3036_; 
v___x_3035_ = lean_mk_empty_array_with_capacity(v___x_2879_);
v___x_3036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3035_);
v___y_2996_ = v___x_3031_;
v___y_2997_ = v___y_3019_;
v___y_2998_ = v___x_3036_;
goto v___jp_2995_;
}
}
}
}
v___jp_3040_:
{
lean_object* v_tail_3042_; lean_object* v_size_3043_; size_t v_shift_3044_; lean_object* v_tailOff_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3059_; 
v_tail_3042_ = lean_ctor_get(v_dvds_2887_, 1);
v_size_3043_ = lean_ctor_get(v_dvds_2887_, 2);
v_shift_3044_ = lean_ctor_get_usize(v_dvds_2887_, 4);
v_tailOff_3045_ = lean_ctor_get(v_dvds_2887_, 3);
v_isSharedCheck_3059_ = !lean_is_exclusive(v_dvds_2887_);
if (v_isSharedCheck_3059_ == 0)
{
lean_object* v_unused_3060_; 
v_unused_3060_ = lean_ctor_get(v_dvds_2887_, 0);
lean_dec(v_unused_3060_);
v___x_3047_ = v_dvds_2887_;
v_isShared_3048_ = v_isSharedCheck_3059_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_tailOff_3045_);
lean_inc(v_size_3043_);
lean_inc(v_tail_3042_);
lean_dec(v_dvds_2887_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3059_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
size_t v_sz_3049_; lean_object* v___x_3050_; lean_object* v___x_3052_; 
v_sz_3049_ = lean_array_size(v_tail_3042_);
v___x_3050_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(v_sz_3049_, v___x_2875_, v_tail_3042_);
if (v_isShared_3048_ == 0)
{
lean_ctor_set(v___x_3047_, 1, v___x_3050_);
lean_ctor_set(v___x_3047_, 0, v___y_3041_);
v___x_3052_ = v___x_3047_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v___y_3041_);
lean_ctor_set(v_reuseFailAlloc_3058_, 1, v___x_3050_);
lean_ctor_set(v_reuseFailAlloc_3058_, 2, v_size_3043_);
lean_ctor_set(v_reuseFailAlloc_3058_, 3, v_tailOff_3045_);
lean_ctor_set_usize(v_reuseFailAlloc_3058_, 4, v_shift_3044_);
v___x_3052_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
uint8_t v___x_3053_; 
v___x_3053_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_hasEmptyRoot(lean_box(0), v_lowers_2888_);
if (v___x_3053_ == 0)
{
lean_object* v_root_3054_; lean_object* v___x_3055_; 
v_root_3054_ = lean_ctor_get(v_lowers_2888_, 0);
lean_inc_ref(v_root_3054_);
v___x_3055_ = l_Lean_PersistentArray_mapMAux___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(v_root_3054_);
v___y_3019_ = v___x_3052_;
v___y_3020_ = v___x_3055_;
goto v___jp_3018_;
}
else
{
lean_object* v___x_3056_; lean_object* v___x_3057_; 
v___x_3056_ = lean_mk_empty_array_with_capacity(v___x_2879_);
v___x_3057_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3057_, 0, v___x_3056_);
v___y_3019_ = v___x_3052_;
v___y_3020_ = v___x_3057_;
goto v___jp_3018_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed(lean_object* v___x_3068_, lean_object* v_a_3069_, lean_object* v___f_3070_, lean_object* v___x_3071_, lean_object* v___x_3072_, lean_object* v_a_3073_, lean_object* v___x_3074_, lean_object* v___x_3075_, lean_object* v___x_3076_, lean_object* v_s_3077_){
_start:
{
size_t v___x_117164__boxed_3078_; uint8_t v___x_117167__boxed_3079_; lean_object* v_res_3080_; 
v___x_117164__boxed_3078_ = lean_unbox_usize(v___x_3071_);
lean_dec(v___x_3071_);
v___x_117167__boxed_3079_ = lean_unbox(v___x_3074_);
v_res_3080_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(v___x_3068_, v_a_3069_, v___f_3070_, v___x_117164__boxed_3078_, v___x_3072_, v_a_3073_, v___x_117167__boxed_3079_, v___x_3075_, v___x_3076_, v_s_3077_);
lean_dec(v___x_3075_);
lean_dec_ref(v___x_3072_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(lean_object* v___x_3081_, size_t v_sz_3082_, size_t v_i_3083_, lean_object* v_bs_3084_){
_start:
{
uint8_t v___x_3085_; 
v___x_3085_ = lean_usize_dec_lt(v_i_3083_, v_sz_3082_);
if (v___x_3085_ == 0)
{
return v_bs_3084_;
}
else
{
lean_object* v_v_3086_; lean_object* v___x_3087_; lean_object* v_bs_x27_3088_; lean_object* v___x_3089_; size_t v___x_3090_; size_t v___x_3091_; lean_object* v___x_3092_; 
v_v_3086_ = lean_array_uget(v_bs_3084_, v_i_3083_);
v___x_3087_ = lean_unsigned_to_nat(0u);
v_bs_x27_3088_ = lean_array_uset(v_bs_3084_, v_i_3083_, v___x_3087_);
v___x_3089_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(v_v_3086_, v___x_3081_);
v___x_3090_ = ((size_t)1ULL);
v___x_3091_ = lean_usize_add(v_i_3083_, v___x_3090_);
v___x_3092_ = lean_array_uset(v_bs_x27_3088_, v_i_3083_, v___x_3089_);
v_i_3083_ = v___x_3091_;
v_bs_3084_ = v___x_3092_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4___boxed(lean_object* v___x_3094_, lean_object* v_sz_3095_, lean_object* v_i_3096_, lean_object* v_bs_3097_){
_start:
{
size_t v_sz_boxed_3098_; size_t v_i_boxed_3099_; lean_object* v_res_3100_; 
v_sz_boxed_3098_ = lean_unbox_usize(v_sz_3095_);
lean_dec(v_sz_3095_);
v_i_boxed_3099_ = lean_unbox_usize(v_i_3096_);
lean_dec(v_i_3096_);
v_res_3100_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(v___x_3094_, v_sz_boxed_3098_, v_i_boxed_3099_, v_bs_3097_);
lean_dec_ref(v___x_3094_);
return v_res_3100_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(lean_object* v___x_3101_, size_t v_sz_3102_, size_t v_i_3103_, lean_object* v_bs_3104_){
_start:
{
uint8_t v___x_3105_; 
v___x_3105_ = lean_usize_dec_lt(v_i_3103_, v_sz_3102_);
if (v___x_3105_ == 0)
{
return v_bs_3104_;
}
else
{
lean_object* v_v_3106_; lean_object* v___x_3107_; lean_object* v_bs_x27_3108_; lean_object* v___x_3109_; size_t v___x_3110_; size_t v___x_3111_; lean_object* v___x_3112_; 
v_v_3106_ = lean_array_uget(v_bs_3104_, v_i_3103_);
v___x_3107_ = lean_unsigned_to_nat(0u);
v_bs_x27_3108_ = lean_array_uset(v_bs_3104_, v_i_3103_, v___x_3107_);
v___x_3109_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(v_v_3106_, v___x_3101_);
v___x_3110_ = ((size_t)1ULL);
v___x_3111_ = lean_usize_add(v_i_3103_, v___x_3110_);
v___x_3112_ = lean_array_uset(v_bs_x27_3108_, v_i_3103_, v___x_3109_);
v_i_3103_ = v___x_3111_;
v_bs_3104_ = v___x_3112_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2___boxed(lean_object* v___x_3114_, lean_object* v_sz_3115_, lean_object* v_i_3116_, lean_object* v_bs_3117_){
_start:
{
size_t v_sz_boxed_3118_; size_t v_i_boxed_3119_; lean_object* v_res_3120_; 
v_sz_boxed_3118_ = lean_unbox_usize(v_sz_3115_);
lean_dec(v_sz_3115_);
v_i_boxed_3119_ = lean_unbox_usize(v_i_3116_);
lean_dec(v_i_3116_);
v_res_3120_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(v___x_3114_, v_sz_boxed_3118_, v_i_boxed_3119_, v_bs_3117_);
lean_dec_ref(v___x_3114_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(lean_object* v_as_3121_, size_t v_sz_3122_, size_t v_i_3123_, lean_object* v_b_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_){
_start:
{
uint8_t v___x_3136_; 
v___x_3136_ = lean_usize_dec_lt(v_i_3123_, v_sz_3122_);
if (v___x_3136_ == 0)
{
lean_object* v___x_3137_; 
v___x_3137_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3137_, 0, v_b_3124_);
return v___x_3137_;
}
else
{
lean_object* v___x_3138_; lean_object* v_a_3139_; lean_object* v___x_3140_; 
v___x_3138_ = lean_box(0);
v_a_3139_ = lean_array_uget_borrowed(v_as_3121_, v_i_3123_);
lean_inc(v_a_3139_);
v___x_3140_ = lean_grind_cutsat_assert_le(v_a_3139_, v___y_3125_, v___y_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_);
if (lean_ptr_tag(v___x_3140_) == 0)
{
size_t v___x_3141_; size_t v___x_3142_; 
lean_dec_ref_known(v___x_3140_, 1);
v___x_3141_ = ((size_t)1ULL);
v___x_3142_ = lean_usize_add(v_i_3123_, v___x_3141_);
v_i_3123_ = v___x_3142_;
v_b_3124_ = v___x_3138_;
goto _start;
}
else
{
return v___x_3140_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20___boxed(lean_object* v_as_3144_, lean_object* v_sz_3145_, lean_object* v_i_3146_, lean_object* v_b_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_){
_start:
{
size_t v_sz_boxed_3159_; size_t v_i_boxed_3160_; lean_object* v_res_3161_; 
v_sz_boxed_3159_ = lean_unbox_usize(v_sz_3145_);
lean_dec(v_sz_3145_);
v_i_boxed_3160_ = lean_unbox_usize(v_i_3146_);
lean_dec(v_i_3146_);
v_res_3161_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(v_as_3144_, v_sz_boxed_3159_, v_i_boxed_3160_, v_b_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_);
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec(v___y_3155_);
lean_dec_ref(v___y_3154_);
lean_dec(v___y_3153_);
lean_dec_ref(v___y_3152_);
lean_dec(v___y_3151_);
lean_dec_ref(v___y_3150_);
lean_dec(v___y_3149_);
lean_dec(v___y_3148_);
lean_dec_ref(v_as_3144_);
return v_res_3161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(lean_object* v___x_3162_, size_t v_sz_3163_, size_t v_i_3164_, lean_object* v_bs_3165_){
_start:
{
uint8_t v___x_3166_; 
v___x_3166_ = lean_usize_dec_lt(v_i_3164_, v_sz_3163_);
if (v___x_3166_ == 0)
{
return v_bs_3165_;
}
else
{
lean_object* v_v_3167_; lean_object* v___x_3168_; lean_object* v_bs_x27_3169_; lean_object* v___x_3170_; size_t v___x_3171_; size_t v___x_3172_; lean_object* v___x_3173_; 
v_v_3167_ = lean_array_uget(v_bs_3165_, v_i_3164_);
v___x_3168_ = lean_unsigned_to_nat(0u);
v_bs_x27_3169_ = lean_array_uset(v_bs_3165_, v_i_3164_, v___x_3168_);
v___x_3170_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(v_v_3167_, v___x_3162_);
v___x_3171_ = ((size_t)1ULL);
v___x_3172_ = lean_usize_add(v_i_3164_, v___x_3171_);
v___x_3173_ = lean_array_uset(v_bs_x27_3169_, v_i_3164_, v___x_3170_);
v_i_3164_ = v___x_3172_;
v_bs_3165_ = v___x_3173_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6___boxed(lean_object* v___x_3175_, lean_object* v_sz_3176_, lean_object* v_i_3177_, lean_object* v_bs_3178_){
_start:
{
size_t v_sz_boxed_3179_; size_t v_i_boxed_3180_; lean_object* v_res_3181_; 
v_sz_boxed_3179_ = lean_unbox_usize(v_sz_3176_);
lean_dec(v_sz_3176_);
v_i_boxed_3180_ = lean_unbox_usize(v_i_3177_);
lean_dec(v_i_3177_);
v_res_3181_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(v___x_3175_, v_sz_boxed_3179_, v_i_boxed_3180_, v_bs_3178_);
lean_dec_ref(v___x_3175_);
return v_res_3181_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(lean_object* v_msgData_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_){
_start:
{
lean_object* v___x_3188_; lean_object* v_env_3189_; uint8_t v___x_3190_; lean_object* v_env_3191_; lean_object* v___x_3192_; lean_object* v_toCold_3193_; lean_object* v_mctx_3194_; lean_object* v_lctx_3195_; lean_object* v_options_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; 
v___x_3188_ = lean_st_ref_get(v___y_3186_);
v_env_3189_ = lean_ctor_get(v___x_3188_, 0);
lean_inc_ref(v_env_3189_);
lean_dec(v___x_3188_);
v___x_3190_ = 0;
v_env_3191_ = l_Lean_Environment_setRecordingDeps(v_env_3189_, v___x_3190_);
v___x_3192_ = lean_st_ref_get(v___y_3184_);
v_toCold_3193_ = lean_ctor_get(v___y_3185_, 0);
v_mctx_3194_ = lean_ctor_get(v___x_3192_, 0);
lean_inc_ref(v_mctx_3194_);
lean_dec(v___x_3192_);
v_lctx_3195_ = lean_ctor_get(v___y_3183_, 2);
v_options_3196_ = lean_ctor_get(v_toCold_3193_, 2);
lean_inc_ref(v_options_3196_);
lean_inc_ref(v_lctx_3195_);
v___x_3197_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3197_, 0, v_env_3191_);
lean_ctor_set(v___x_3197_, 1, v_mctx_3194_);
lean_ctor_set(v___x_3197_, 2, v_lctx_3195_);
lean_ctor_set(v___x_3197_, 3, v_options_3196_);
v___x_3198_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3198_, 0, v___x_3197_);
lean_ctor_set(v___x_3198_, 1, v_msgData_3182_);
v___x_3199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3198_);
return v___x_3199_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46___boxed(lean_object* v_msgData_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_){
_start:
{
lean_object* v_res_3206_; 
v_res_3206_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(v_msgData_3200_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
lean_dec(v___y_3204_);
lean_dec_ref(v___y_3203_);
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
return v_res_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(lean_object* v_cls_3210_, lean_object* v_msg_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_){
_start:
{
lean_object* v_ref_3217_; lean_object* v___x_3218_; lean_object* v_a_3219_; lean_object* v___x_3221_; uint8_t v_isShared_3222_; uint8_t v_isSharedCheck_3264_; 
v_ref_3217_ = lean_ctor_get(v___y_3214_, 2);
v___x_3218_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23_spec__46(v_msg_3211_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_);
v_a_3219_ = lean_ctor_get(v___x_3218_, 0);
v_isSharedCheck_3264_ = !lean_is_exclusive(v___x_3218_);
if (v_isSharedCheck_3264_ == 0)
{
v___x_3221_ = v___x_3218_;
v_isShared_3222_ = v_isSharedCheck_3264_;
goto v_resetjp_3220_;
}
else
{
lean_inc(v_a_3219_);
lean_dec(v___x_3218_);
v___x_3221_ = lean_box(0);
v_isShared_3222_ = v_isSharedCheck_3264_;
goto v_resetjp_3220_;
}
v_resetjp_3220_:
{
lean_object* v___x_3223_; lean_object* v_traceState_3224_; lean_object* v_env_3225_; lean_object* v_nextMacroScope_3226_; lean_object* v_ngen_3227_; lean_object* v_auxDeclNGen_3228_; lean_object* v_cache_3229_; lean_object* v_recordedDeps_3230_; lean_object* v_messages_3231_; lean_object* v_infoState_3232_; lean_object* v_snapshotTasks_3233_; lean_object* v___x_3235_; uint8_t v_isShared_3236_; uint8_t v_isSharedCheck_3263_; 
v___x_3223_ = lean_st_ref_take(v___y_3215_);
v_traceState_3224_ = lean_ctor_get(v___x_3223_, 4);
v_env_3225_ = lean_ctor_get(v___x_3223_, 0);
v_nextMacroScope_3226_ = lean_ctor_get(v___x_3223_, 1);
v_ngen_3227_ = lean_ctor_get(v___x_3223_, 2);
v_auxDeclNGen_3228_ = lean_ctor_get(v___x_3223_, 3);
v_cache_3229_ = lean_ctor_get(v___x_3223_, 5);
v_recordedDeps_3230_ = lean_ctor_get(v___x_3223_, 6);
v_messages_3231_ = lean_ctor_get(v___x_3223_, 7);
v_infoState_3232_ = lean_ctor_get(v___x_3223_, 8);
v_snapshotTasks_3233_ = lean_ctor_get(v___x_3223_, 9);
v_isSharedCheck_3263_ = !lean_is_exclusive(v___x_3223_);
if (v_isSharedCheck_3263_ == 0)
{
v___x_3235_ = v___x_3223_;
v_isShared_3236_ = v_isSharedCheck_3263_;
goto v_resetjp_3234_;
}
else
{
lean_inc(v_snapshotTasks_3233_);
lean_inc(v_infoState_3232_);
lean_inc(v_messages_3231_);
lean_inc(v_recordedDeps_3230_);
lean_inc(v_cache_3229_);
lean_inc(v_traceState_3224_);
lean_inc(v_auxDeclNGen_3228_);
lean_inc(v_ngen_3227_);
lean_inc(v_nextMacroScope_3226_);
lean_inc(v_env_3225_);
lean_dec(v___x_3223_);
v___x_3235_ = lean_box(0);
v_isShared_3236_ = v_isSharedCheck_3263_;
goto v_resetjp_3234_;
}
v_resetjp_3234_:
{
uint64_t v_tid_3237_; lean_object* v_traces_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3262_; 
v_tid_3237_ = lean_ctor_get_uint64(v_traceState_3224_, sizeof(void*)*1);
v_traces_3238_ = lean_ctor_get(v_traceState_3224_, 0);
v_isSharedCheck_3262_ = !lean_is_exclusive(v_traceState_3224_);
if (v_isSharedCheck_3262_ == 0)
{
v___x_3240_ = v_traceState_3224_;
v_isShared_3241_ = v_isSharedCheck_3262_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_traces_3238_);
lean_dec(v_traceState_3224_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3262_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___x_3242_; lean_object* v___x_3243_; double v___x_3244_; uint8_t v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3253_; 
v___x_3242_ = lean_box(0);
v___x_3243_ = lean_box(0);
v___x_3244_ = lean_float_of_bits(0ULL);
v___x_3245_ = 0;
v___x_3246_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__0));
v___x_3247_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3247_, 0, v_cls_3210_);
lean_ctor_set(v___x_3247_, 1, v___x_3243_);
lean_ctor_set(v___x_3247_, 2, v___x_3246_);
lean_ctor_set_float(v___x_3247_, sizeof(void*)*3, v___x_3244_);
lean_ctor_set_float(v___x_3247_, sizeof(void*)*3 + 8, v___x_3244_);
lean_ctor_set_uint8(v___x_3247_, sizeof(void*)*3 + 16, v___x_3245_);
v___x_3248_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___closed__1));
v___x_3249_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3247_);
lean_ctor_set(v___x_3249_, 1, v_a_3219_);
lean_ctor_set(v___x_3249_, 2, v___x_3248_);
lean_inc(v_ref_3217_);
v___x_3250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3250_, 0, v_ref_3217_);
lean_ctor_set(v___x_3250_, 1, v___x_3249_);
v___x_3251_ = l_Lean_PersistentArray_push___redArg(v_traces_3238_, v___x_3250_);
if (v_isShared_3241_ == 0)
{
lean_ctor_set(v___x_3240_, 0, v___x_3251_);
v___x_3253_ = v___x_3240_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3261_; 
v_reuseFailAlloc_3261_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3261_, 0, v___x_3251_);
lean_ctor_set_uint64(v_reuseFailAlloc_3261_, sizeof(void*)*1, v_tid_3237_);
v___x_3253_ = v_reuseFailAlloc_3261_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
lean_object* v___x_3255_; 
if (v_isShared_3236_ == 0)
{
lean_ctor_set(v___x_3235_, 4, v___x_3253_);
v___x_3255_ = v___x_3235_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v_env_3225_);
lean_ctor_set(v_reuseFailAlloc_3260_, 1, v_nextMacroScope_3226_);
lean_ctor_set(v_reuseFailAlloc_3260_, 2, v_ngen_3227_);
lean_ctor_set(v_reuseFailAlloc_3260_, 3, v_auxDeclNGen_3228_);
lean_ctor_set(v_reuseFailAlloc_3260_, 4, v___x_3253_);
lean_ctor_set(v_reuseFailAlloc_3260_, 5, v_cache_3229_);
lean_ctor_set(v_reuseFailAlloc_3260_, 6, v_recordedDeps_3230_);
lean_ctor_set(v_reuseFailAlloc_3260_, 7, v_messages_3231_);
lean_ctor_set(v_reuseFailAlloc_3260_, 8, v_infoState_3232_);
lean_ctor_set(v_reuseFailAlloc_3260_, 9, v_snapshotTasks_3233_);
v___x_3255_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3256_; lean_object* v___x_3258_; 
v___x_3256_ = lean_st_ref_put(v___y_3215_, v___x_3255_);
if (v_isShared_3222_ == 0)
{
lean_ctor_set(v___x_3221_, 0, v___x_3242_);
v___x_3258_ = v___x_3221_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v___x_3242_);
v___x_3258_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
return v___x_3258_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg___boxed(lean_object* v_cls_3265_, lean_object* v_msg_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_){
_start:
{
lean_object* v_res_3272_; 
v_res_3272_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v_cls_3265_, v_msg_3266_, v___y_3267_, v___y_3268_, v___y_3269_, v___y_3270_);
lean_dec(v___y_3270_);
lean_dec_ref(v___y_3269_);
lean_dec(v___y_3268_);
lean_dec_ref(v___y_3267_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(lean_object* v_as_3273_, size_t v_i_3274_, size_t v_stop_3275_, lean_object* v_b_3276_){
_start:
{
lean_object* v___y_3278_; uint8_t v___x_3282_; 
v___x_3282_ = lean_usize_dec_eq(v_i_3274_, v_stop_3275_);
if (v___x_3282_ == 0)
{
lean_object* v___x_3283_; 
v___x_3283_ = lean_array_uget_borrowed(v_as_3273_, v_i_3274_);
if (!lean_is_scalar(v___x_3283_))
{
lean_object* v_val_3284_; lean_object* v___x_3285_; 
v_val_3284_ = lean_ctor_get(v___x_3283_, 0);
lean_inc(v_val_3284_);
v___x_3285_ = lean_array_push(v_b_3276_, v_val_3284_);
v___y_3278_ = v___x_3285_;
goto v___jp_3277_;
}
else
{
v___y_3278_ = v_b_3276_;
goto v___jp_3277_;
}
}
else
{
return v_b_3276_;
}
v___jp_3277_:
{
size_t v___x_3279_; size_t v___x_3280_; 
v___x_3279_ = ((size_t)1ULL);
v___x_3280_ = lean_usize_add(v_i_3274_, v___x_3279_);
v_i_3274_ = v___x_3280_;
v_b_3276_ = v___y_3278_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2___boxed(lean_object* v_as_3286_, lean_object* v_i_3287_, lean_object* v_stop_3288_, lean_object* v_b_3289_){
_start:
{
size_t v_i_boxed_3290_; size_t v_stop_boxed_3291_; lean_object* v_res_3292_; 
v_i_boxed_3290_ = lean_unbox_usize(v_i_3287_);
lean_dec(v_i_3287_);
v_stop_boxed_3291_ = lean_unbox_usize(v_stop_3288_);
lean_dec(v_stop_3288_);
v_res_3292_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_as_3286_, v_i_boxed_3290_, v_stop_boxed_3291_, v_b_3289_);
lean_dec_ref(v_as_3286_);
return v_res_3292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(lean_object* v_x_3293_, lean_object* v_x_3294_){
_start:
{
if (lean_ptr_tag(v_x_3293_) == 0)
{
lean_object* v_cs_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; uint8_t v___x_3298_; 
v_cs_3295_ = lean_ctor_get(v_x_3293_, 0);
v___x_3296_ = lean_unsigned_to_nat(0u);
v___x_3297_ = lean_array_get_size(v_cs_3295_);
v___x_3298_ = lean_nat_dec_lt(v___x_3296_, v___x_3297_);
if (v___x_3298_ == 0)
{
return v_x_3294_;
}
else
{
size_t v___x_3299_; size_t v___x_3300_; lean_object* v___x_3301_; 
v___x_3299_ = ((size_t)0ULL);
v___x_3300_ = lean_usize_of_nat(v___x_3297_);
v___x_3301_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_cs_3295_, v___x_3299_, v___x_3300_, v_x_3294_);
return v___x_3301_;
}
}
else
{
lean_object* v_vs_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; uint8_t v___x_3305_; 
v_vs_3302_ = lean_ctor_get(v_x_3293_, 0);
v___x_3303_ = lean_unsigned_to_nat(0u);
v___x_3304_ = lean_array_get_size(v_vs_3302_);
v___x_3305_ = lean_nat_dec_lt(v___x_3303_, v___x_3304_);
if (v___x_3305_ == 0)
{
return v_x_3294_;
}
else
{
size_t v___x_3306_; size_t v___x_3307_; lean_object* v___x_3308_; 
v___x_3306_ = ((size_t)0ULL);
v___x_3307_ = lean_usize_of_nat(v___x_3304_);
v___x_3308_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_vs_3302_, v___x_3306_, v___x_3307_, v_x_3294_);
return v___x_3308_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(lean_object* v_as_3309_, size_t v_i_3310_, size_t v_stop_3311_, lean_object* v_b_3312_){
_start:
{
uint8_t v___x_3313_; 
v___x_3313_ = lean_usize_dec_eq(v_i_3310_, v_stop_3311_);
if (v___x_3313_ == 0)
{
lean_object* v___x_3314_; lean_object* v___x_3315_; size_t v___x_3316_; size_t v___x_3317_; 
v___x_3314_ = lean_array_uget_borrowed(v_as_3309_, v_i_3310_);
v___x_3315_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v___x_3314_, v_b_3312_);
v___x_3316_ = ((size_t)1ULL);
v___x_3317_ = lean_usize_add(v_i_3310_, v___x_3316_);
v_i_3310_ = v___x_3317_;
v_b_3312_ = v___x_3315_;
goto _start;
}
else
{
return v_b_3312_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2___boxed(lean_object* v_as_3319_, lean_object* v_i_3320_, lean_object* v_stop_3321_, lean_object* v_b_3322_){
_start:
{
size_t v_i_boxed_3323_; size_t v_stop_boxed_3324_; lean_object* v_res_3325_; 
v_i_boxed_3323_ = lean_unbox_usize(v_i_3320_);
lean_dec(v_i_3320_);
v_stop_boxed_3324_ = lean_unbox_usize(v_stop_3321_);
lean_dec(v_stop_3321_);
v_res_3325_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_as_3319_, v_i_boxed_3323_, v_stop_boxed_3324_, v_b_3322_);
lean_dec_ref(v_as_3319_);
return v_res_3325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3___boxed(lean_object* v_x_3326_, lean_object* v_x_3327_){
_start:
{
lean_object* v_res_3328_; 
v_res_3328_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v_x_3326_, v_x_3327_);
lean_dec_ref(v_x_3326_);
return v_res_3328_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_3329_; 
v___x_3329_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(lean_object* v_x_3330_, size_t v_x_3331_, size_t v_x_3332_, lean_object* v_x_3333_){
_start:
{
if (lean_ptr_tag(v_x_3330_) == 0)
{
lean_object* v_cs_3334_; lean_object* v___x_3335_; size_t v___x_3336_; lean_object* v_j_3337_; lean_object* v___x_3338_; size_t v___x_3339_; size_t v___x_3340_; size_t v___x_3341_; size_t v___x_3342_; size_t v___x_3343_; size_t v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; uint8_t v___x_3349_; 
v_cs_3334_ = lean_ctor_get(v_x_3330_, 0);
v___x_3335_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3336_ = lean_usize_shift_right(v_x_3331_, v_x_3332_);
v_j_3337_ = lean_usize_to_nat(v___x_3336_);
v___x_3338_ = lean_array_get_borrowed(v___x_3335_, v_cs_3334_, v_j_3337_);
v___x_3339_ = ((size_t)1ULL);
v___x_3340_ = lean_usize_shift_left(v___x_3339_, v_x_3332_);
v___x_3341_ = lean_usize_sub(v___x_3340_, v___x_3339_);
v___x_3342_ = lean_usize_land(v_x_3331_, v___x_3341_);
v___x_3343_ = ((size_t)5ULL);
v___x_3344_ = lean_usize_sub(v_x_3332_, v___x_3343_);
v___x_3345_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v___x_3338_, v___x_3342_, v___x_3344_, v_x_3333_);
v___x_3346_ = lean_unsigned_to_nat(1u);
v___x_3347_ = lean_nat_add(v_j_3337_, v___x_3346_);
lean_dec(v_j_3337_);
v___x_3348_ = lean_array_get_size(v_cs_3334_);
v___x_3349_ = lean_nat_dec_lt(v___x_3347_, v___x_3348_);
if (v___x_3349_ == 0)
{
lean_dec(v___x_3347_);
return v___x_3345_;
}
else
{
size_t v___x_3350_; size_t v___x_3351_; lean_object* v___x_3352_; 
v___x_3350_ = lean_usize_of_nat(v___x_3347_);
lean_dec(v___x_3347_);
v___x_3351_ = lean_usize_of_nat(v___x_3348_);
v___x_3352_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_cs_3334_, v___x_3350_, v___x_3351_, v___x_3345_);
return v___x_3352_;
}
}
else
{
lean_object* v_vs_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; uint8_t v___x_3356_; 
v_vs_3353_ = lean_ctor_get(v_x_3330_, 0);
v___x_3354_ = lean_usize_to_nat(v_x_3331_);
v___x_3355_ = lean_array_get_size(v_vs_3353_);
v___x_3356_ = lean_nat_dec_lt(v___x_3354_, v___x_3355_);
if (v___x_3356_ == 0)
{
lean_dec(v___x_3354_);
return v_x_3333_;
}
else
{
size_t v___x_3357_; size_t v___x_3358_; lean_object* v___x_3359_; 
v___x_3357_ = lean_usize_of_nat(v___x_3354_);
lean_dec(v___x_3354_);
v___x_3358_ = lean_usize_of_nat(v___x_3355_);
v___x_3359_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_vs_3353_, v___x_3357_, v___x_3358_, v_x_3333_);
return v___x_3359_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___boxed(lean_object* v_x_3360_, lean_object* v_x_3361_, lean_object* v_x_3362_, lean_object* v_x_3363_){
_start:
{
size_t v_x_117716__boxed_3364_; size_t v_x_117717__boxed_3365_; lean_object* v_res_3366_; 
v_x_117716__boxed_3364_ = lean_unbox_usize(v_x_3361_);
lean_dec(v_x_3361_);
v_x_117717__boxed_3365_ = lean_unbox_usize(v_x_3362_);
lean_dec(v_x_3362_);
v_res_3366_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v_x_3360_, v_x_117716__boxed_3364_, v_x_117717__boxed_3365_, v_x_3363_);
lean_dec_ref(v_x_3360_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(lean_object* v_t_3367_, lean_object* v_init_3368_, lean_object* v_start_3369_){
_start:
{
lean_object* v___x_3370_; uint8_t v___x_3371_; 
v___x_3370_ = lean_unsigned_to_nat(0u);
v___x_3371_ = lean_nat_dec_eq(v_start_3369_, v___x_3370_);
if (v___x_3371_ == 0)
{
lean_object* v_root_3372_; lean_object* v_tail_3373_; size_t v_shift_3374_; lean_object* v_tailOff_3375_; uint8_t v___x_3376_; 
v_root_3372_ = lean_ctor_get(v_t_3367_, 0);
v_tail_3373_ = lean_ctor_get(v_t_3367_, 1);
v_shift_3374_ = lean_ctor_get_usize(v_t_3367_, 4);
v_tailOff_3375_ = lean_ctor_get(v_t_3367_, 3);
v___x_3376_ = lean_nat_dec_le(v_tailOff_3375_, v_start_3369_);
if (v___x_3376_ == 0)
{
size_t v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; uint8_t v___x_3380_; 
v___x_3377_ = lean_usize_of_nat(v_start_3369_);
v___x_3378_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v_root_3372_, v___x_3377_, v_shift_3374_, v_init_3368_);
v___x_3379_ = lean_array_get_size(v_tail_3373_);
v___x_3380_ = lean_nat_dec_lt(v___x_3370_, v___x_3379_);
if (v___x_3380_ == 0)
{
return v___x_3378_;
}
else
{
size_t v___x_3381_; size_t v___x_3382_; lean_object* v___x_3383_; 
v___x_3381_ = ((size_t)0ULL);
v___x_3382_ = lean_usize_of_nat(v___x_3379_);
v___x_3383_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3373_, v___x_3381_, v___x_3382_, v___x_3378_);
return v___x_3383_;
}
}
else
{
lean_object* v___x_3384_; lean_object* v___x_3385_; uint8_t v___x_3386_; 
v___x_3384_ = lean_nat_sub(v_start_3369_, v_tailOff_3375_);
v___x_3385_ = lean_array_get_size(v_tail_3373_);
v___x_3386_ = lean_nat_dec_lt(v___x_3384_, v___x_3385_);
if (v___x_3386_ == 0)
{
lean_dec(v___x_3384_);
return v_init_3368_;
}
else
{
size_t v___x_3387_; size_t v___x_3388_; lean_object* v___x_3389_; 
v___x_3387_ = lean_usize_of_nat(v___x_3384_);
lean_dec(v___x_3384_);
v___x_3388_ = lean_usize_of_nat(v___x_3385_);
v___x_3389_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3373_, v___x_3387_, v___x_3388_, v_init_3368_);
return v___x_3389_;
}
}
}
else
{
lean_object* v_root_3390_; lean_object* v_tail_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; uint8_t v___x_3394_; 
v_root_3390_ = lean_ctor_get(v_t_3367_, 0);
v_tail_3391_ = lean_ctor_get(v_t_3367_, 1);
v___x_3392_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v_root_3390_, v_init_3368_);
v___x_3393_ = lean_array_get_size(v_tail_3391_);
v___x_3394_ = lean_nat_dec_lt(v___x_3370_, v___x_3393_);
if (v___x_3394_ == 0)
{
return v___x_3392_;
}
else
{
size_t v___x_3395_; size_t v___x_3396_; lean_object* v___x_3397_; 
v___x_3395_ = ((size_t)0ULL);
v___x_3396_ = lean_usize_of_nat(v___x_3393_);
v___x_3397_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3391_, v___x_3395_, v___x_3396_, v___x_3392_);
return v___x_3397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1___boxed(lean_object* v_t_3398_, lean_object* v_init_3399_, lean_object* v_start_3400_){
_start:
{
lean_object* v_res_3401_; 
v_res_3401_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(v_t_3398_, v_init_3399_, v_start_3400_);
lean_dec(v_start_3400_);
lean_dec_ref(v_t_3398_);
return v_res_3401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(lean_object* v_as_3402_, size_t v_i_3403_, size_t v_stop_3404_, lean_object* v_b_3405_){
_start:
{
uint8_t v___x_3406_; 
v___x_3406_ = lean_usize_dec_eq(v_i_3403_, v_stop_3404_);
if (v___x_3406_ == 0)
{
lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; size_t v___x_3410_; size_t v___x_3411_; 
v___x_3407_ = lean_array_uget_borrowed(v_as_3402_, v_i_3403_);
v___x_3408_ = l_Lean_PersistentArray_toArray___redArg(v___x_3407_);
v___x_3409_ = l_Array_append___redArg(v_b_3405_, v___x_3408_);
lean_dec_ref(v___x_3408_);
v___x_3410_ = ((size_t)1ULL);
v___x_3411_ = lean_usize_add(v_i_3403_, v___x_3410_);
v_i_3403_ = v___x_3411_;
v_b_3405_ = v___x_3409_;
goto _start;
}
else
{
return v_b_3405_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12___boxed(lean_object* v_as_3413_, lean_object* v_i_3414_, lean_object* v_stop_3415_, lean_object* v_b_3416_){
_start:
{
size_t v_i_boxed_3417_; size_t v_stop_boxed_3418_; lean_object* v_res_3419_; 
v_i_boxed_3417_ = lean_unbox_usize(v_i_3414_);
lean_dec(v_i_3414_);
v_stop_boxed_3418_ = lean_unbox_usize(v_stop_3415_);
lean_dec(v_stop_3415_);
v_res_3419_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_as_3413_, v_i_boxed_3417_, v_stop_boxed_3418_, v_b_3416_);
lean_dec_ref(v_as_3413_);
return v_res_3419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(lean_object* v_x_3420_, lean_object* v_x_3421_){
_start:
{
if (lean_ptr_tag(v_x_3420_) == 0)
{
lean_object* v_cs_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; uint8_t v___x_3425_; 
v_cs_3422_ = lean_ctor_get(v_x_3420_, 0);
v___x_3423_ = lean_unsigned_to_nat(0u);
v___x_3424_ = lean_array_get_size(v_cs_3422_);
v___x_3425_ = lean_nat_dec_lt(v___x_3423_, v___x_3424_);
if (v___x_3425_ == 0)
{
return v_x_3421_;
}
else
{
size_t v___x_3426_; size_t v___x_3427_; lean_object* v___x_3428_; 
v___x_3426_ = ((size_t)0ULL);
v___x_3427_ = lean_usize_of_nat(v___x_3424_);
v___x_3428_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_cs_3422_, v___x_3426_, v___x_3427_, v_x_3421_);
return v___x_3428_;
}
}
else
{
lean_object* v_vs_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; uint8_t v___x_3432_; 
v_vs_3429_ = lean_ctor_get(v_x_3420_, 0);
v___x_3430_ = lean_unsigned_to_nat(0u);
v___x_3431_ = lean_array_get_size(v_vs_3429_);
v___x_3432_ = lean_nat_dec_lt(v___x_3430_, v___x_3431_);
if (v___x_3432_ == 0)
{
return v_x_3421_;
}
else
{
size_t v___x_3433_; size_t v___x_3434_; lean_object* v___x_3435_; 
v___x_3433_ = ((size_t)0ULL);
v___x_3434_ = lean_usize_of_nat(v___x_3431_);
v___x_3435_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_vs_3429_, v___x_3433_, v___x_3434_, v_x_3421_);
return v___x_3435_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(lean_object* v_as_3436_, size_t v_i_3437_, size_t v_stop_3438_, lean_object* v_b_3439_){
_start:
{
uint8_t v___x_3440_; 
v___x_3440_ = lean_usize_dec_eq(v_i_3437_, v_stop_3438_);
if (v___x_3440_ == 0)
{
lean_object* v___x_3441_; lean_object* v___x_3442_; size_t v___x_3443_; size_t v___x_3444_; 
v___x_3441_ = lean_array_uget_borrowed(v_as_3436_, v_i_3437_);
v___x_3442_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v___x_3441_, v_b_3439_);
v___x_3443_ = ((size_t)1ULL);
v___x_3444_ = lean_usize_add(v_i_3437_, v___x_3443_);
v_i_3437_ = v___x_3444_;
v_b_3439_ = v___x_3442_;
goto _start;
}
else
{
return v_b_3439_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14___boxed(lean_object* v_as_3446_, lean_object* v_i_3447_, lean_object* v_stop_3448_, lean_object* v_b_3449_){
_start:
{
size_t v_i_boxed_3450_; size_t v_stop_boxed_3451_; lean_object* v_res_3452_; 
v_i_boxed_3450_ = lean_unbox_usize(v_i_3447_);
lean_dec(v_i_3447_);
v_stop_boxed_3451_ = lean_unbox_usize(v_stop_3448_);
lean_dec(v_stop_3448_);
v_res_3452_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_as_3446_, v_i_boxed_3450_, v_stop_boxed_3451_, v_b_3449_);
lean_dec_ref(v_as_3446_);
return v_res_3452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13___boxed(lean_object* v_x_3453_, lean_object* v_x_3454_){
_start:
{
lean_object* v_res_3455_; 
v_res_3455_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v_x_3453_, v_x_3454_);
lean_dec_ref(v_x_3453_);
return v_res_3455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(lean_object* v_x_3456_, size_t v_x_3457_, size_t v_x_3458_, lean_object* v_x_3459_){
_start:
{
if (lean_ptr_tag(v_x_3456_) == 0)
{
lean_object* v_cs_3460_; lean_object* v___x_3461_; size_t v___x_3462_; lean_object* v_j_3463_; lean_object* v___x_3464_; size_t v___x_3465_; size_t v___x_3466_; size_t v___x_3467_; size_t v___x_3468_; size_t v___x_3469_; size_t v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; uint8_t v___x_3475_; 
v_cs_3460_ = lean_ctor_get(v_x_3456_, 0);
v___x_3461_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3462_ = lean_usize_shift_right(v_x_3457_, v_x_3458_);
v_j_3463_ = lean_usize_to_nat(v___x_3462_);
v___x_3464_ = lean_array_get_borrowed(v___x_3461_, v_cs_3460_, v_j_3463_);
v___x_3465_ = ((size_t)1ULL);
v___x_3466_ = lean_usize_shift_left(v___x_3465_, v_x_3458_);
v___x_3467_ = lean_usize_sub(v___x_3466_, v___x_3465_);
v___x_3468_ = lean_usize_land(v_x_3457_, v___x_3467_);
v___x_3469_ = ((size_t)5ULL);
v___x_3470_ = lean_usize_sub(v_x_3458_, v___x_3469_);
v___x_3471_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v___x_3464_, v___x_3468_, v___x_3470_, v_x_3459_);
v___x_3472_ = lean_unsigned_to_nat(1u);
v___x_3473_ = lean_nat_add(v_j_3463_, v___x_3472_);
lean_dec(v_j_3463_);
v___x_3474_ = lean_array_get_size(v_cs_3460_);
v___x_3475_ = lean_nat_dec_lt(v___x_3473_, v___x_3474_);
if (v___x_3475_ == 0)
{
lean_dec(v___x_3473_);
return v___x_3471_;
}
else
{
size_t v___x_3476_; size_t v___x_3477_; lean_object* v___x_3478_; 
v___x_3476_ = lean_usize_of_nat(v___x_3473_);
lean_dec(v___x_3473_);
v___x_3477_ = lean_usize_of_nat(v___x_3474_);
v___x_3478_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_cs_3460_, v___x_3476_, v___x_3477_, v___x_3471_);
return v___x_3478_;
}
}
else
{
lean_object* v_vs_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; uint8_t v___x_3482_; 
v_vs_3479_ = lean_ctor_get(v_x_3456_, 0);
v___x_3480_ = lean_usize_to_nat(v_x_3457_);
v___x_3481_ = lean_array_get_size(v_vs_3479_);
v___x_3482_ = lean_nat_dec_lt(v___x_3480_, v___x_3481_);
if (v___x_3482_ == 0)
{
lean_dec(v___x_3480_);
return v_x_3459_;
}
else
{
size_t v___x_3483_; size_t v___x_3484_; lean_object* v___x_3485_; 
v___x_3483_ = lean_usize_of_nat(v___x_3480_);
lean_dec(v___x_3480_);
v___x_3484_ = lean_usize_of_nat(v___x_3481_);
v___x_3485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_vs_3479_, v___x_3483_, v___x_3484_, v_x_3459_);
return v___x_3485_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11___boxed(lean_object* v_x_3486_, lean_object* v_x_3487_, lean_object* v_x_3488_, lean_object* v_x_3489_){
_start:
{
size_t v_x_117884__boxed_3490_; size_t v_x_117885__boxed_3491_; lean_object* v_res_3492_; 
v_x_117884__boxed_3490_ = lean_unbox_usize(v_x_3487_);
lean_dec(v_x_3487_);
v_x_117885__boxed_3491_ = lean_unbox_usize(v_x_3488_);
lean_dec(v_x_3488_);
v_res_3492_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v_x_3486_, v_x_117884__boxed_3490_, v_x_117885__boxed_3491_, v_x_3489_);
lean_dec_ref(v_x_3486_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(lean_object* v_t_3493_, lean_object* v_init_3494_, lean_object* v_start_3495_){
_start:
{
lean_object* v___x_3496_; uint8_t v___x_3497_; 
v___x_3496_ = lean_unsigned_to_nat(0u);
v___x_3497_ = lean_nat_dec_eq(v_start_3495_, v___x_3496_);
if (v___x_3497_ == 0)
{
lean_object* v_root_3498_; lean_object* v_tail_3499_; size_t v_shift_3500_; lean_object* v_tailOff_3501_; uint8_t v___x_3502_; 
v_root_3498_ = lean_ctor_get(v_t_3493_, 0);
v_tail_3499_ = lean_ctor_get(v_t_3493_, 1);
v_shift_3500_ = lean_ctor_get_usize(v_t_3493_, 4);
v_tailOff_3501_ = lean_ctor_get(v_t_3493_, 3);
v___x_3502_ = lean_nat_dec_le(v_tailOff_3501_, v_start_3495_);
if (v___x_3502_ == 0)
{
size_t v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; uint8_t v___x_3506_; 
v___x_3503_ = lean_usize_of_nat(v_start_3495_);
v___x_3504_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v_root_3498_, v___x_3503_, v_shift_3500_, v_init_3494_);
v___x_3505_ = lean_array_get_size(v_tail_3499_);
v___x_3506_ = lean_nat_dec_lt(v___x_3496_, v___x_3505_);
if (v___x_3506_ == 0)
{
return v___x_3504_;
}
else
{
size_t v___x_3507_; size_t v___x_3508_; lean_object* v___x_3509_; 
v___x_3507_ = ((size_t)0ULL);
v___x_3508_ = lean_usize_of_nat(v___x_3505_);
v___x_3509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3499_, v___x_3507_, v___x_3508_, v___x_3504_);
return v___x_3509_;
}
}
else
{
lean_object* v___x_3510_; lean_object* v___x_3511_; uint8_t v___x_3512_; 
v___x_3510_ = lean_nat_sub(v_start_3495_, v_tailOff_3501_);
v___x_3511_ = lean_array_get_size(v_tail_3499_);
v___x_3512_ = lean_nat_dec_lt(v___x_3510_, v___x_3511_);
if (v___x_3512_ == 0)
{
lean_dec(v___x_3510_);
return v_init_3494_;
}
else
{
size_t v___x_3513_; size_t v___x_3514_; lean_object* v___x_3515_; 
v___x_3513_ = lean_usize_of_nat(v___x_3510_);
lean_dec(v___x_3510_);
v___x_3514_ = lean_usize_of_nat(v___x_3511_);
v___x_3515_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3499_, v___x_3513_, v___x_3514_, v_init_3494_);
return v___x_3515_;
}
}
}
else
{
lean_object* v_root_3516_; lean_object* v_tail_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; uint8_t v___x_3520_; 
v_root_3516_ = lean_ctor_get(v_t_3493_, 0);
v_tail_3517_ = lean_ctor_get(v_t_3493_, 1);
v___x_3518_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v_root_3516_, v_init_3494_);
v___x_3519_ = lean_array_get_size(v_tail_3517_);
v___x_3520_ = lean_nat_dec_lt(v___x_3496_, v___x_3519_);
if (v___x_3520_ == 0)
{
return v___x_3518_;
}
else
{
size_t v___x_3521_; size_t v___x_3522_; lean_object* v___x_3523_; 
v___x_3521_ = ((size_t)0ULL);
v___x_3522_ = lean_usize_of_nat(v___x_3519_);
v___x_3523_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3517_, v___x_3521_, v___x_3522_, v___x_3518_);
return v___x_3523_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5___boxed(lean_object* v_t_3524_, lean_object* v_init_3525_, lean_object* v_start_3526_){
_start:
{
lean_object* v_res_3527_; 
v_res_3527_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(v_t_3524_, v_init_3525_, v_start_3526_);
lean_dec(v_start_3526_);
lean_dec_ref(v_t_3524_);
return v_res_3527_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__22(lean_object* v_a_3528_, lean_object* v_a_3529_){
_start:
{
if (!lean_is_scalar(v_a_3528_))
{
lean_object* v_head_3531_; lean_object* v_tail_3532_; lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3543_; 
v_head_3531_ = lean_ctor_get(v_a_3528_, 0);
v_tail_3532_ = lean_ctor_get(v_a_3528_, 1);
v_isSharedCheck_3543_ = !lean_is_exclusive(v_a_3528_);
if (v_isSharedCheck_3543_ == 0)
{
v___x_3534_ = v_a_3528_;
v_isShared_3535_ = v_isSharedCheck_3543_;
goto v_resetjp_3533_;
}
else
{
lean_inc(v_tail_3532_);
lean_inc(v_head_3531_);
lean_dec(v_a_3528_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3543_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3540_; 
v___x_3536_ = l_Nat_reprFast(v_head_3531_);
lean_dec(v_head_3531_);
v___x_3537_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3536_);
v___x_3538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3537_);
if (v_isShared_3535_ == 0)
{
lean_ctor_set(v___x_3534_, 1, v_a_3529_);
lean_ctor_set(v___x_3534_, 0, v___x_3538_);
v___x_3540_ = v___x_3534_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3542_; 
v_reuseFailAlloc_3542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3542_, 0, v___x_3538_);
lean_ctor_set(v_reuseFailAlloc_3542_, 1, v_a_3529_);
v___x_3540_ = v_reuseFailAlloc_3542_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
v_a_3528_ = v_tail_3532_;
v_a_3529_ = v___x_3540_;
goto _start;
}
}
}
else
{
lean_object* v___x_3530_; 
v___x_3530_ = l_List_reverse___redArg(v_a_3529_);
return v___x_3530_;
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(lean_object* v___x_3544_, uint8_t v_force_3545_, uint8_t v___x_3546_, lean_object* v_a_3547_, uint8_t v___x_3548_, lean_object* v_x_3549_){
_start:
{
if (!lean_is_scalar(v_x_3549_))
{
lean_object* v_head_3551_; lean_object* v_tail_3552_; uint8_t v___y_3554_; lean_object* v___x_3556_; lean_object* v___x_3557_; uint8_t v___x_3558_; 
v_head_3551_ = lean_ctor_get(v_x_3549_, 0);
v_tail_3552_ = lean_ctor_get(v_x_3549_, 1);
v___x_3556_ = lean_unsigned_to_nat(0u);
v___x_3557_ = lean_array_get_borrowed(v___x_3556_, v___x_3544_, v_head_3551_);
v___x_3558_ = lean_nat_dec_eq(v___x_3557_, v_head_3551_);
if (v___x_3558_ == 0)
{
uint8_t v___x_3559_; 
v___x_3559_ = 1;
if (v_force_3545_ == 0)
{
if (v___x_3546_ == 0)
{
lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; uint8_t v___x_3564_; 
v___x_3560_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_3561_ = lean_unsigned_to_nat(1u);
v___x_3562_ = lean_array_get_borrowed(v___x_3560_, v_a_3547_, v_head_3551_);
v___x_3563_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_3562_);
v___x_3564_ = lean_nat_dec_lt(v___x_3561_, v___x_3563_);
lean_dec(v___x_3563_);
v___y_3554_ = v___x_3564_;
goto v___jp_3553_;
}
else
{
return v___x_3559_;
}
}
else
{
return v___x_3559_;
}
}
else
{
v___y_3554_ = v___x_3548_;
goto v___jp_3553_;
}
v___jp_3553_:
{
if (v___y_3554_ == 0)
{
v_x_3549_ = v_tail_3552_;
goto _start;
}
else
{
return v___y_3554_;
}
}
}
else
{
uint8_t v___x_3550_; 
v___x_3550_ = 0;
return v___x_3550_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0___boxed(lean_object* v___x_3565_, lean_object* v_force_3566_, lean_object* v___x_3567_, lean_object* v_a_3568_, lean_object* v___x_3569_, lean_object* v_x_3570_){
_start:
{
uint8_t v_force_boxed_3571_; uint8_t v___x_118022__boxed_3572_; uint8_t v___x_118024__boxed_3573_; uint8_t v_res_3574_; lean_object* v_r_3575_; 
v_force_boxed_3571_ = lean_unbox(v_force_3566_);
v___x_118022__boxed_3572_ = lean_unbox(v___x_3567_);
v___x_118024__boxed_3573_ = lean_unbox(v___x_3569_);
v_res_3574_ = l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(v___x_3565_, v_force_boxed_3571_, v___x_118022__boxed_3572_, v_a_3568_, v___x_118024__boxed_3573_, v_x_3570_);
lean_dec(v_x_3570_);
lean_dec_ref(v_a_3568_);
lean_dec_ref(v___x_3565_);
v_r_3575_ = lean_box(v_res_3574_);
return v_r_3575_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(lean_object* v_as_3576_, size_t v_sz_3577_, size_t v_i_3578_, lean_object* v_b_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_){
_start:
{
uint8_t v___x_3591_; 
v___x_3591_ = lean_usize_dec_lt(v_i_3578_, v_sz_3577_);
if (v___x_3591_ == 0)
{
lean_object* v___x_3592_; 
v___x_3592_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3592_, 0, v_b_3579_);
return v___x_3592_;
}
else
{
lean_object* v___x_3593_; lean_object* v_a_3594_; lean_object* v___x_3595_; 
v___x_3593_ = lean_box(0);
v_a_3594_ = lean_array_uget_borrowed(v_as_3576_, v_i_3578_);
lean_inc_ref(v___y_3588_);
lean_inc(v_a_3594_);
v___x_3595_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(v_a_3594_, v___y_3580_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_);
if (lean_ptr_tag(v___x_3595_) == 0)
{
size_t v___x_3596_; size_t v___x_3597_; 
lean_dec_ref_known(v___x_3595_, 1);
v___x_3596_ = ((size_t)1ULL);
v___x_3597_ = lean_usize_add(v_i_3578_, v___x_3596_);
v_i_3578_ = v___x_3597_;
v_b_3579_ = v___x_3593_;
goto _start;
}
else
{
return v___x_3595_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19___boxed(lean_object* v_as_3599_, lean_object* v_sz_3600_, lean_object* v_i_3601_, lean_object* v_b_3602_, lean_object* v___y_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_){
_start:
{
size_t v_sz_boxed_3614_; size_t v_i_boxed_3615_; lean_object* v_res_3616_; 
v_sz_boxed_3614_ = lean_unbox_usize(v_sz_3600_);
lean_dec(v_sz_3600_);
v_i_boxed_3615_ = lean_unbox_usize(v_i_3601_);
lean_dec(v_i_3601_);
v_res_3616_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(v_as_3599_, v_sz_boxed_3614_, v_i_boxed_3615_, v_b_3602_, v___y_3603_, v___y_3604_, v___y_3605_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_);
lean_dec(v___y_3612_);
lean_dec_ref(v___y_3611_);
lean_dec(v___y_3610_);
lean_dec_ref(v___y_3609_);
lean_dec(v___y_3608_);
lean_dec_ref(v___y_3607_);
lean_dec(v___y_3606_);
lean_dec_ref(v___y_3605_);
lean_dec(v___y_3604_);
lean_dec(v___y_3603_);
lean_dec_ref(v_as_3599_);
return v_res_3616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(lean_object* v_as_3617_, size_t v_sz_3618_, size_t v_i_3619_, lean_object* v_b_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_){
_start:
{
uint8_t v___x_3632_; 
v___x_3632_ = lean_usize_dec_lt(v_i_3619_, v_sz_3618_);
if (v___x_3632_ == 0)
{
lean_object* v___x_3633_; 
v___x_3633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3633_, 0, v_b_3620_);
return v___x_3633_;
}
else
{
lean_object* v___x_3634_; lean_object* v_a_3635_; lean_object* v___x_3636_; 
v___x_3634_ = lean_box(0);
v_a_3635_ = lean_array_uget_borrowed(v_as_3617_, v_i_3619_);
lean_inc(v_a_3635_);
v___x_3636_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_assert(v_a_3635_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_);
if (lean_ptr_tag(v___x_3636_) == 0)
{
size_t v___x_3637_; size_t v___x_3638_; 
lean_dec_ref_known(v___x_3636_, 1);
v___x_3637_ = ((size_t)1ULL);
v___x_3638_ = lean_usize_add(v_i_3619_, v___x_3637_);
v_i_3619_ = v___x_3638_;
v_b_3620_ = v___x_3634_;
goto _start;
}
else
{
return v___x_3636_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21___boxed(lean_object* v_as_3640_, lean_object* v_sz_3641_, lean_object* v_i_3642_, lean_object* v_b_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_, lean_object* v___y_3654_){
_start:
{
size_t v_sz_boxed_3655_; size_t v_i_boxed_3656_; lean_object* v_res_3657_; 
v_sz_boxed_3655_ = lean_unbox_usize(v_sz_3641_);
lean_dec(v_sz_3641_);
v_i_boxed_3656_ = lean_unbox_usize(v_i_3642_);
lean_dec(v_i_3642_);
v_res_3657_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(v_as_3640_, v_sz_boxed_3655_, v_i_boxed_3656_, v_b_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_, v___y_3649_, v___y_3650_, v___y_3651_, v___y_3652_, v___y_3653_);
lean_dec(v___y_3653_);
lean_dec_ref(v___y_3652_);
lean_dec(v___y_3651_);
lean_dec_ref(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec(v___y_3645_);
lean_dec(v___y_3644_);
lean_dec_ref(v_as_3640_);
return v_res_3657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(lean_object* v_as_3658_, size_t v_i_3659_, size_t v_stop_3660_, lean_object* v_b_3661_){
_start:
{
uint8_t v___x_3662_; 
v___x_3662_ = lean_usize_dec_eq(v_i_3659_, v_stop_3660_);
if (v___x_3662_ == 0)
{
lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; size_t v___x_3666_; size_t v___x_3667_; 
v___x_3663_ = lean_array_uget_borrowed(v_as_3658_, v_i_3659_);
v___x_3664_ = l_Lean_PersistentArray_toArray___redArg(v___x_3663_);
v___x_3665_ = l_Array_append___redArg(v_b_3661_, v___x_3664_);
lean_dec_ref(v___x_3664_);
v___x_3666_ = ((size_t)1ULL);
v___x_3667_ = lean_usize_add(v_i_3659_, v___x_3666_);
v_i_3659_ = v___x_3667_;
v_b_3661_ = v___x_3665_;
goto _start;
}
else
{
return v_b_3661_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7___boxed(lean_object* v_as_3669_, lean_object* v_i_3670_, lean_object* v_stop_3671_, lean_object* v_b_3672_){
_start:
{
size_t v_i_boxed_3673_; size_t v_stop_boxed_3674_; lean_object* v_res_3675_; 
v_i_boxed_3673_ = lean_unbox_usize(v_i_3670_);
lean_dec(v_i_3670_);
v_stop_boxed_3674_ = lean_unbox_usize(v_stop_3671_);
lean_dec(v_stop_3671_);
v_res_3675_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_as_3669_, v_i_boxed_3673_, v_stop_boxed_3674_, v_b_3672_);
lean_dec_ref(v_as_3669_);
return v_res_3675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(lean_object* v_x_3676_, lean_object* v_x_3677_){
_start:
{
if (lean_ptr_tag(v_x_3676_) == 0)
{
lean_object* v_cs_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
v_cs_3678_ = lean_ctor_get(v_x_3676_, 0);
v___x_3679_ = lean_unsigned_to_nat(0u);
v___x_3680_ = lean_array_get_size(v_cs_3678_);
v___x_3681_ = lean_nat_dec_lt(v___x_3679_, v___x_3680_);
if (v___x_3681_ == 0)
{
return v_x_3677_;
}
else
{
size_t v___x_3682_; size_t v___x_3683_; lean_object* v___x_3684_; 
v___x_3682_ = ((size_t)0ULL);
v___x_3683_ = lean_usize_of_nat(v___x_3680_);
v___x_3684_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_cs_3678_, v___x_3682_, v___x_3683_, v_x_3677_);
return v___x_3684_;
}
}
else
{
lean_object* v_vs_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; uint8_t v___x_3688_; 
v_vs_3685_ = lean_ctor_get(v_x_3676_, 0);
v___x_3686_ = lean_unsigned_to_nat(0u);
v___x_3687_ = lean_array_get_size(v_vs_3685_);
v___x_3688_ = lean_nat_dec_lt(v___x_3686_, v___x_3687_);
if (v___x_3688_ == 0)
{
return v_x_3677_;
}
else
{
size_t v___x_3689_; size_t v___x_3690_; lean_object* v___x_3691_; 
v___x_3689_ = ((size_t)0ULL);
v___x_3690_ = lean_usize_of_nat(v___x_3687_);
v___x_3691_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_vs_3685_, v___x_3689_, v___x_3690_, v_x_3677_);
return v___x_3691_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(lean_object* v_as_3692_, size_t v_i_3693_, size_t v_stop_3694_, lean_object* v_b_3695_){
_start:
{
uint8_t v___x_3696_; 
v___x_3696_ = lean_usize_dec_eq(v_i_3693_, v_stop_3694_);
if (v___x_3696_ == 0)
{
lean_object* v___x_3697_; lean_object* v___x_3698_; size_t v___x_3699_; size_t v___x_3700_; 
v___x_3697_ = lean_array_uget_borrowed(v_as_3692_, v_i_3693_);
v___x_3698_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v___x_3697_, v_b_3695_);
v___x_3699_ = ((size_t)1ULL);
v___x_3700_ = lean_usize_add(v_i_3693_, v___x_3699_);
v_i_3693_ = v___x_3700_;
v_b_3695_ = v___x_3698_;
goto _start;
}
else
{
return v_b_3695_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8___boxed(lean_object* v_as_3702_, lean_object* v_i_3703_, lean_object* v_stop_3704_, lean_object* v_b_3705_){
_start:
{
size_t v_i_boxed_3706_; size_t v_stop_boxed_3707_; lean_object* v_res_3708_; 
v_i_boxed_3706_ = lean_unbox_usize(v_i_3703_);
lean_dec(v_i_3703_);
v_stop_boxed_3707_ = lean_unbox_usize(v_stop_3704_);
lean_dec(v_stop_3704_);
v_res_3708_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_as_3702_, v_i_boxed_3706_, v_stop_boxed_3707_, v_b_3705_);
lean_dec_ref(v_as_3702_);
return v_res_3708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8___boxed(lean_object* v_x_3709_, lean_object* v_x_3710_){
_start:
{
lean_object* v_res_3711_; 
v_res_3711_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v_x_3709_, v_x_3710_);
lean_dec_ref(v_x_3709_);
return v_res_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(lean_object* v_x_3712_, size_t v_x_3713_, size_t v_x_3714_, lean_object* v_x_3715_){
_start:
{
if (lean_ptr_tag(v_x_3712_) == 0)
{
lean_object* v_cs_3716_; lean_object* v___x_3717_; size_t v___x_3718_; lean_object* v_j_3719_; lean_object* v___x_3720_; size_t v___x_3721_; size_t v___x_3722_; size_t v___x_3723_; size_t v___x_3724_; size_t v___x_3725_; size_t v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; uint8_t v___x_3731_; 
v_cs_3716_ = lean_ctor_get(v_x_3712_, 0);
v___x_3717_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3718_ = lean_usize_shift_right(v_x_3713_, v_x_3714_);
v_j_3719_ = lean_usize_to_nat(v___x_3718_);
v___x_3720_ = lean_array_get_borrowed(v___x_3717_, v_cs_3716_, v_j_3719_);
v___x_3721_ = ((size_t)1ULL);
v___x_3722_ = lean_usize_shift_left(v___x_3721_, v_x_3714_);
v___x_3723_ = lean_usize_sub(v___x_3722_, v___x_3721_);
v___x_3724_ = lean_usize_land(v_x_3713_, v___x_3723_);
v___x_3725_ = ((size_t)5ULL);
v___x_3726_ = lean_usize_sub(v_x_3714_, v___x_3725_);
v___x_3727_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v___x_3720_, v___x_3724_, v___x_3726_, v_x_3715_);
v___x_3728_ = lean_unsigned_to_nat(1u);
v___x_3729_ = lean_nat_add(v_j_3719_, v___x_3728_);
lean_dec(v_j_3719_);
v___x_3730_ = lean_array_get_size(v_cs_3716_);
v___x_3731_ = lean_nat_dec_lt(v___x_3729_, v___x_3730_);
if (v___x_3731_ == 0)
{
lean_dec(v___x_3729_);
return v___x_3727_;
}
else
{
size_t v___x_3732_; size_t v___x_3733_; lean_object* v___x_3734_; 
v___x_3732_ = lean_usize_of_nat(v___x_3729_);
lean_dec(v___x_3729_);
v___x_3733_ = lean_usize_of_nat(v___x_3730_);
v___x_3734_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_cs_3716_, v___x_3732_, v___x_3733_, v___x_3727_);
return v___x_3734_;
}
}
else
{
lean_object* v_vs_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; uint8_t v___x_3738_; 
v_vs_3735_ = lean_ctor_get(v_x_3712_, 0);
v___x_3736_ = lean_usize_to_nat(v_x_3713_);
v___x_3737_ = lean_array_get_size(v_vs_3735_);
v___x_3738_ = lean_nat_dec_lt(v___x_3736_, v___x_3737_);
if (v___x_3738_ == 0)
{
lean_dec(v___x_3736_);
return v_x_3715_;
}
else
{
size_t v___x_3739_; size_t v___x_3740_; lean_object* v___x_3741_; 
v___x_3739_ = lean_usize_of_nat(v___x_3736_);
lean_dec(v___x_3736_);
v___x_3740_ = lean_usize_of_nat(v___x_3737_);
v___x_3741_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_vs_3735_, v___x_3739_, v___x_3740_, v_x_3715_);
return v___x_3741_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6___boxed(lean_object* v_x_3742_, lean_object* v_x_3743_, lean_object* v_x_3744_, lean_object* v_x_3745_){
_start:
{
size_t v_x_118226__boxed_3746_; size_t v_x_118227__boxed_3747_; lean_object* v_res_3748_; 
v_x_118226__boxed_3746_ = lean_unbox_usize(v_x_3743_);
lean_dec(v_x_3743_);
v_x_118227__boxed_3747_ = lean_unbox_usize(v_x_3744_);
lean_dec(v_x_3744_);
v_res_3748_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v_x_3742_, v_x_118226__boxed_3746_, v_x_118227__boxed_3747_, v_x_3745_);
lean_dec_ref(v_x_3742_);
return v_res_3748_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(lean_object* v_t_3749_, lean_object* v_init_3750_, lean_object* v_start_3751_){
_start:
{
lean_object* v___x_3752_; uint8_t v___x_3753_; 
v___x_3752_ = lean_unsigned_to_nat(0u);
v___x_3753_ = lean_nat_dec_eq(v_start_3751_, v___x_3752_);
if (v___x_3753_ == 0)
{
lean_object* v_root_3754_; lean_object* v_tail_3755_; size_t v_shift_3756_; lean_object* v_tailOff_3757_; uint8_t v___x_3758_; 
v_root_3754_ = lean_ctor_get(v_t_3749_, 0);
v_tail_3755_ = lean_ctor_get(v_t_3749_, 1);
v_shift_3756_ = lean_ctor_get_usize(v_t_3749_, 4);
v_tailOff_3757_ = lean_ctor_get(v_t_3749_, 3);
v___x_3758_ = lean_nat_dec_le(v_tailOff_3757_, v_start_3751_);
if (v___x_3758_ == 0)
{
size_t v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; uint8_t v___x_3762_; 
v___x_3759_ = lean_usize_of_nat(v_start_3751_);
v___x_3760_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v_root_3754_, v___x_3759_, v_shift_3756_, v_init_3750_);
v___x_3761_ = lean_array_get_size(v_tail_3755_);
v___x_3762_ = lean_nat_dec_lt(v___x_3752_, v___x_3761_);
if (v___x_3762_ == 0)
{
return v___x_3760_;
}
else
{
size_t v___x_3763_; size_t v___x_3764_; lean_object* v___x_3765_; 
v___x_3763_ = ((size_t)0ULL);
v___x_3764_ = lean_usize_of_nat(v___x_3761_);
v___x_3765_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3755_, v___x_3763_, v___x_3764_, v___x_3760_);
return v___x_3765_;
}
}
else
{
lean_object* v___x_3766_; lean_object* v___x_3767_; uint8_t v___x_3768_; 
v___x_3766_ = lean_nat_sub(v_start_3751_, v_tailOff_3757_);
v___x_3767_ = lean_array_get_size(v_tail_3755_);
v___x_3768_ = lean_nat_dec_lt(v___x_3766_, v___x_3767_);
if (v___x_3768_ == 0)
{
lean_dec(v___x_3766_);
return v_init_3750_;
}
else
{
size_t v___x_3769_; size_t v___x_3770_; lean_object* v___x_3771_; 
v___x_3769_ = lean_usize_of_nat(v___x_3766_);
lean_dec(v___x_3766_);
v___x_3770_ = lean_usize_of_nat(v___x_3767_);
v___x_3771_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3755_, v___x_3769_, v___x_3770_, v_init_3750_);
return v___x_3771_;
}
}
}
else
{
lean_object* v_root_3772_; lean_object* v_tail_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; uint8_t v___x_3776_; 
v_root_3772_ = lean_ctor_get(v_t_3749_, 0);
v_tail_3773_ = lean_ctor_get(v_t_3749_, 1);
v___x_3774_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v_root_3772_, v_init_3750_);
v___x_3775_ = lean_array_get_size(v_tail_3773_);
v___x_3776_ = lean_nat_dec_lt(v___x_3752_, v___x_3775_);
if (v___x_3776_ == 0)
{
return v___x_3774_;
}
else
{
size_t v___x_3777_; size_t v___x_3778_; lean_object* v___x_3779_; 
v___x_3777_ = ((size_t)0ULL);
v___x_3778_ = lean_usize_of_nat(v___x_3775_);
v___x_3779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3773_, v___x_3777_, v___x_3778_, v___x_3774_);
return v___x_3779_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3___boxed(lean_object* v_t_3780_, lean_object* v_init_3781_, lean_object* v_start_3782_){
_start:
{
lean_object* v_res_3783_; 
v_res_3783_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_t_3780_, v_init_3781_, v_start_3782_);
lean_dec(v_start_3782_);
lean_dec_ref(v_t_3780_);
return v_res_3783_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3(void){
_start:
{
lean_object* v___x_3788_; lean_object* v___x_3789_; 
v___x_3788_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__2));
v___x_3789_ = l_Lean_stringToMessageData(v___x_3788_);
return v___x_3789_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11(void){
_start:
{
lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; 
v___x_3803_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10));
v___x_3804_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
v___x_3805_ = l_Lean_Name_append(v___x_3804_, v___x_3803_);
return v___x_3805_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13(void){
_start:
{
lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3807_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__12));
v___x_3808_ = l_Lean_stringToMessageData(v___x_3807_);
return v___x_3808_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15(void){
_start:
{
lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; 
v___x_3813_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14));
v___x_3814_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
v___x_3815_ = l_Lean_Name_append(v___x_3814_, v___x_3813_);
return v___x_3815_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17(void){
_start:
{
lean_object* v___x_3817_; lean_object* v___x_3818_; 
v___x_3817_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__16));
v___x_3818_ = l_Lean_stringToMessageData(v___x_3817_);
return v___x_3818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(uint8_t v_force_3821_, lean_object* v_a_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_, lean_object* v_a_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_, lean_object* v_a_3830_, lean_object* v_a_3831_){
_start:
{
lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; uint8_t v___x_3836_; lean_object* v___x_3837_; 
v___x_3833_ = lean_unsigned_to_nat(0u);
v___x_3834_ = l_Lean_instInhabitedExpr;
v___x_3835_ = lean_box(0);
v___x_3836_ = 0;
v___x_3837_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_3822_, v_a_3830_);
if (lean_ptr_tag(v___x_3837_) == 0)
{
lean_object* v_a_3838_; lean_object* v___x_3840_; uint8_t v_isShared_3841_; uint8_t v_isSharedCheck_3990_; 
v_a_3838_ = lean_ctor_get(v___x_3837_, 0);
v_isSharedCheck_3990_ = !lean_is_exclusive(v___x_3837_);
if (v_isSharedCheck_3990_ == 0)
{
v___x_3840_ = v___x_3837_;
v_isShared_3841_ = v_isSharedCheck_3990_;
goto v_resetjp_3839_;
}
else
{
lean_inc(v_a_3838_);
lean_dec(v___x_3837_);
v___x_3840_ = lean_box(0);
v_isShared_3841_ = v_isSharedCheck_3990_;
goto v_resetjp_3839_;
}
v_resetjp_3839_:
{
lean_object* v_vars_3842_; lean_object* v_varsHistory_3843_; lean_object* v_dvds_3844_; lean_object* v_lowers_3845_; lean_object* v_uppers_3846_; lean_object* v_diseqs_3847_; uint8_t v___x_3848_; 
v_vars_3842_ = lean_ctor_get(v_a_3838_, 0);
lean_inc_ref(v_vars_3842_);
v_varsHistory_3843_ = lean_ctor_get(v_a_3838_, 2);
lean_inc_ref(v_varsHistory_3843_);
v_dvds_3844_ = lean_ctor_get(v_a_3838_, 5);
lean_inc_ref(v_dvds_3844_);
v_lowers_3845_ = lean_ctor_get(v_a_3838_, 6);
lean_inc_ref(v_lowers_3845_);
v_uppers_3846_ = lean_ctor_get(v_a_3838_, 7);
lean_inc_ref(v_uppers_3846_);
v_diseqs_3847_ = lean_ctor_get(v_a_3838_, 8);
lean_inc_ref(v_diseqs_3847_);
lean_dec(v_a_3838_);
v___x_3848_ = l_Lean_PersistentArray_isEmpty___redArg(v_vars_3842_);
if (v___x_3848_ == 0)
{
lean_object* v___x_3849_; 
lean_del_object(v___x_3840_);
v___x_3849_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(v_a_3822_, v_a_3823_, v_a_3824_, v_a_3825_, v_a_3826_, v_a_3827_, v_a_3828_, v_a_3829_, v_a_3830_, v_a_3831_);
if (lean_ptr_tag(v___x_3849_) == 0)
{
lean_object* v_a_3850_; lean_object* v___x_3851_; 
v_a_3850_ = lean_ctor_get(v___x_3849_, 0);
lean_inc_n(v_a_3850_, 2);
lean_dec_ref_known(v___x_3849_, 1);
v___x_3851_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_a_3850_, v_a_3822_, v_a_3830_);
if (lean_ptr_tag(v___x_3851_) == 0)
{
lean_object* v_a_3852_; lean_object* v___x_3854_; uint8_t v_isShared_3855_; uint8_t v_isSharedCheck_3969_; 
v_a_3852_ = lean_ctor_get(v___x_3851_, 0);
v_isSharedCheck_3969_ = !lean_is_exclusive(v___x_3851_);
if (v_isSharedCheck_3969_ == 0)
{
v___x_3854_ = v___x_3851_;
v_isShared_3855_ = v_isSharedCheck_3969_;
goto v_resetjp_3853_;
}
else
{
lean_inc(v_a_3852_);
lean_dec(v___x_3851_);
v___x_3854_ = lean_box(0);
v_isShared_3855_ = v_isSharedCheck_3969_;
goto v_resetjp_3853_;
}
v_resetjp_3853_:
{
lean_object* v_size_3856_; lean_object* v___x_3857_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3866_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v_options_3869_; lean_object* v_inheritedTraceOptions_3870_; lean_object* v___y_3871_; uint8_t v___x_3884_; lean_object* v___x_3885_; uint8_t v___x_3886_; 
v_size_3856_ = lean_ctor_get(v_vars_3842_, 2);
lean_inc(v_size_3856_);
lean_dec_ref(v_vars_3842_);
v___x_3857_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(v_a_3852_);
v___x_3884_ = l_Lean_PersistentArray_isEmpty___redArg(v_varsHistory_3843_);
v___x_3885_ = l_List_range(v_size_3856_);
v___x_3886_ = l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(v___x_3857_, v_force_3821_, v___x_3884_, v_a_3850_, v___x_3848_, v___x_3885_);
lean_dec(v___x_3885_);
lean_dec(v_a_3850_);
if (v___x_3886_ == 0)
{
lean_object* v___x_3887_; lean_object* v___x_3889_; 
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
lean_dec_ref(v_diseqs_3847_);
lean_dec_ref(v_uppers_3846_);
lean_dec_ref(v_lowers_3845_);
lean_dec_ref(v_dvds_3844_);
lean_dec_ref(v_varsHistory_3843_);
v___x_3887_ = lean_box(0);
if (v_isShared_3855_ == 0)
{
lean_ctor_set(v___x_3854_, 0, v___x_3887_);
v___x_3889_ = v___x_3854_;
goto v_reusejp_3888_;
}
else
{
lean_object* v_reuseFailAlloc_3890_; 
v_reuseFailAlloc_3890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3890_, 0, v___x_3887_);
v___x_3889_ = v_reuseFailAlloc_3890_;
goto v_reusejp_3888_;
}
v_reusejp_3888_:
{
return v___x_3889_;
}
}
else
{
lean_object* v_toCold_3891_; lean_object* v_options_3892_; lean_object* v_inheritedTraceOptions_3893_; uint8_t v_hasTrace_3894_; lean_object* v___f_3895_; lean_object* v___y_3897_; lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v___y_3900_; lean_object* v___y_3901_; lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v___y_3905_; lean_object* v___y_3906_; 
lean_del_object(v___x_3854_);
v_toCold_3891_ = lean_ctor_get(v_a_3830_, 0);
v_options_3892_ = lean_ctor_get(v_toCold_3891_, 2);
v_inheritedTraceOptions_3893_ = lean_ctor_get(v_toCold_3891_, 11);
v_hasTrace_3894_ = lean_ctor_get_uint8(v_options_3892_, sizeof(void*)*1);
lean_inc_ref(v___x_3857_);
v___f_3895_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3895_, 0, v___x_3833_);
lean_closure_set(v___f_3895_, 1, v___x_3857_);
if (v_hasTrace_3894_ == 0)
{
lean_dec_ref(v_varsHistory_3843_);
v___y_3897_ = v_a_3822_;
v___y_3898_ = v_a_3823_;
v___y_3899_ = v_a_3824_;
v___y_3900_ = v_a_3825_;
v___y_3901_ = v_a_3826_;
v___y_3902_ = v_a_3827_;
v___y_3903_ = v_a_3828_;
v___y_3904_ = v_a_3829_;
v___y_3905_ = v_a_3830_;
v___y_3906_ = v_a_3831_;
goto v___jp_3896_;
}
else
{
lean_object* v___x_3957_; lean_object* v___x_3958_; uint8_t v___x_3959_; 
v___x_3957_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14));
v___x_3958_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15);
v___x_3959_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3893_, v_options_3892_, v___x_3958_);
if (v___x_3959_ == 0)
{
lean_dec_ref(v_varsHistory_3843_);
v___y_3897_ = v_a_3822_;
v___y_3898_ = v_a_3823_;
v___y_3899_ = v_a_3824_;
v___y_3900_ = v_a_3825_;
v___y_3901_ = v_a_3826_;
v___y_3902_ = v_a_3827_;
v___y_3903_ = v_a_3828_;
v___y_3904_ = v_a_3829_;
v___y_3905_ = v_a_3830_;
v___y_3906_ = v_a_3831_;
goto v___jp_3896_;
}
else
{
lean_object* v_size_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; 
v_size_3960_ = lean_ctor_get(v_varsHistory_3843_, 2);
lean_inc(v_size_3960_);
lean_dec_ref(v_varsHistory_3843_);
v___x_3961_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17);
v___x_3962_ = lean_unsigned_to_nat(1u);
v___x_3963_ = lean_nat_add(v_size_3960_, v___x_3962_);
lean_dec(v_size_3960_);
v___x_3964_ = l_Nat_reprFast(v___x_3963_);
lean_dec(v___x_3963_);
v___x_3965_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3964_);
v___x_3966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
v___x_3967_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3967_, 0, v___x_3961_);
lean_ctor_set(v___x_3967_, 1, v___x_3966_);
v___x_3968_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v___x_3957_, v___x_3967_, v_a_3828_, v_a_3829_, v_a_3830_, v_a_3831_);
if (lean_ptr_tag(v___x_3968_) == 0)
{
lean_dec_ref_known(v___x_3968_, 1);
v___y_3897_ = v_a_3822_;
v___y_3898_ = v_a_3823_;
v___y_3899_ = v_a_3824_;
v___y_3900_ = v_a_3825_;
v___y_3901_ = v_a_3826_;
v___y_3902_ = v_a_3827_;
v___y_3903_ = v_a_3828_;
v___y_3904_ = v_a_3829_;
v___y_3905_ = v_a_3830_;
v___y_3906_ = v_a_3831_;
goto v___jp_3896_;
}
else
{
lean_dec_ref(v___f_3895_);
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
lean_dec_ref(v_diseqs_3847_);
lean_dec_ref(v_uppers_3846_);
lean_dec_ref(v_lowers_3845_);
lean_dec_ref(v_dvds_3844_);
return v___x_3968_;
}
}
}
v___jp_3896_:
{
lean_object* v___x_3907_; 
v___x_3907_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
if (lean_ptr_tag(v___x_3907_) == 0)
{
lean_object* v___x_3908_; lean_object* v___x_3909_; size_t v_sz_3910_; size_t v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; size_t v_sz_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; size_t v_sz_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; 
lean_dec_ref_known(v___x_3907_, 1);
v___x_3908_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__7));
v___x_3909_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(v_dvds_3844_, v___x_3908_, v___x_3833_);
lean_dec_ref(v_dvds_3844_);
v_sz_3910_ = lean_array_size(v___x_3909_);
v___x_3911_ = ((size_t)0ULL);
v___x_3912_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(v___x_3857_, v_sz_3910_, v___x_3911_, v___x_3909_);
v___x_3913_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_lowers_3845_, v___x_3908_, v___x_3833_);
lean_dec_ref(v_lowers_3845_);
v___x_3914_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_uppers_3846_, v___x_3913_, v___x_3833_);
lean_dec_ref(v_uppers_3846_);
v_sz_3915_ = lean_array_size(v___x_3914_);
v___x_3916_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(v___x_3857_, v_sz_3915_, v___x_3911_, v___x_3914_);
v___x_3917_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(v_diseqs_3847_, v___x_3908_, v___x_3833_);
lean_dec_ref(v_diseqs_3847_);
v_sz_3918_ = lean_array_size(v___x_3917_);
v___x_3919_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(v___x_3857_, v_sz_3918_, v___x_3911_, v___x_3917_);
v___x_3920_ = l_Lean_Meta_Grind_getGoalStackDepth___redArg(v___y_3897_);
if (lean_ptr_tag(v___x_3920_) == 0)
{
lean_object* v_a_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___f_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; 
v_a_3921_ = lean_ctor_get(v___x_3920_, 0);
lean_inc(v_a_3921_);
lean_dec_ref_known(v___x_3920_, 1);
v___x_3922_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed__const__1));
v___x_3923_ = lean_box(v___x_3836_);
lean_inc_ref(v___x_3857_);
lean_inc(v_a_3852_);
v___f_3924_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed), 10, 9);
lean_closure_set(v___f_3924_, 0, v___x_3834_);
lean_closure_set(v___f_3924_, 1, v_a_3852_);
lean_closure_set(v___f_3924_, 2, v___f_3895_);
lean_closure_set(v___f_3924_, 3, v___x_3922_);
lean_closure_set(v___f_3924_, 4, v___x_3857_);
lean_closure_set(v___f_3924_, 5, v_a_3921_);
lean_closure_set(v___f_3924_, 6, v___x_3923_);
lean_closure_set(v___f_3924_, 7, v___x_3833_);
lean_closure_set(v___f_3924_, 8, v___x_3835_);
v___x_3925_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
v___x_3926_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3925_, v___f_3924_, v___y_3897_);
if (lean_ptr_tag(v___x_3926_) == 0)
{
lean_object* v___x_3927_; size_t v_sz_3928_; lean_object* v___x_3929_; 
lean_dec_ref_known(v___x_3926_, 1);
v___x_3927_ = lean_box(0);
v_sz_3928_ = lean_array_size(v___x_3912_);
v___x_3929_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__19(v___x_3912_, v_sz_3928_, v___x_3911_, v___x_3927_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
lean_dec_ref(v___x_3912_);
if (lean_ptr_tag(v___x_3929_) == 0)
{
size_t v_sz_3930_; lean_object* v___x_3931_; 
lean_dec_ref_known(v___x_3929_, 1);
v_sz_3930_ = lean_array_size(v___x_3916_);
v___x_3931_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__20(v___x_3916_, v_sz_3930_, v___x_3911_, v___x_3927_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
lean_dec_ref(v___x_3916_);
if (lean_ptr_tag(v___x_3931_) == 0)
{
size_t v_sz_3932_; lean_object* v___x_3933_; 
lean_dec_ref_known(v___x_3931_, 1);
v_sz_3932_ = lean_array_size(v___x_3919_);
v___x_3933_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__21(v___x_3919_, v_sz_3932_, v___x_3911_, v___x_3927_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
lean_dec_ref(v___x_3919_);
if (lean_ptr_tag(v___x_3933_) == 0)
{
lean_object* v_toCold_3934_; lean_object* v_options_3935_; uint8_t v_hasTrace_3936_; 
lean_dec_ref_known(v___x_3933_, 1);
v_toCold_3934_ = lean_ctor_get(v___y_3905_, 0);
v_options_3935_ = lean_ctor_get(v_toCold_3934_, 2);
v_hasTrace_3936_ = lean_ctor_get_uint8(v_options_3935_, sizeof(void*)*1);
if (v_hasTrace_3936_ == 0)
{
lean_object* v___x_3937_; 
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
v___x_3937_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
return v___x_3937_;
}
else
{
lean_object* v_inheritedTraceOptions_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; uint8_t v___x_3941_; 
v_inheritedTraceOptions_3938_ = lean_ctor_get(v_toCold_3934_, 11);
v___x_3939_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10));
v___x_3940_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11);
v___x_3941_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3938_, v_options_3935_, v___x_3940_);
if (v___x_3941_ == 0)
{
lean_dec(v_a_3852_);
v___y_3859_ = v___x_3939_;
v___y_3860_ = v___y_3897_;
v___y_3861_ = v___y_3898_;
v___y_3862_ = v___y_3899_;
v___y_3863_ = v___y_3900_;
v___y_3864_ = v___y_3901_;
v___y_3865_ = v___y_3902_;
v___y_3866_ = v___y_3903_;
v___y_3867_ = v___y_3904_;
v___y_3868_ = v___y_3905_;
v_options_3869_ = v_options_3935_;
v_inheritedTraceOptions_3870_ = v_inheritedTraceOptions_3938_;
v___y_3871_ = v___y_3906_;
goto v___jp_3858_;
}
else
{
lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; 
v___x_3942_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13);
v___x_3943_ = lean_array_to_list(v_a_3852_);
v___x_3944_ = lean_box(0);
v___x_3945_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__22(v___x_3943_, v___x_3944_);
v___x_3946_ = l_Lean_MessageData_ofList(v___x_3945_);
v___x_3947_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3942_);
lean_ctor_set(v___x_3947_, 1, v___x_3946_);
v___x_3948_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v___x_3939_, v___x_3947_, v___y_3903_, v___y_3904_, v___y_3905_, v___y_3906_);
if (lean_ptr_tag(v___x_3948_) == 0)
{
lean_dec_ref_known(v___x_3948_, 1);
v___y_3859_ = v___x_3939_;
v___y_3860_ = v___y_3897_;
v___y_3861_ = v___y_3898_;
v___y_3862_ = v___y_3899_;
v___y_3863_ = v___y_3900_;
v___y_3864_ = v___y_3901_;
v___y_3865_ = v___y_3902_;
v___y_3866_ = v___y_3903_;
v___y_3867_ = v___y_3904_;
v___y_3868_ = v___y_3905_;
v_options_3869_ = v_options_3935_;
v_inheritedTraceOptions_3870_ = v_inheritedTraceOptions_3938_;
v___y_3871_ = v___y_3906_;
goto v___jp_3858_;
}
else
{
lean_dec_ref(v___x_3857_);
return v___x_3948_;
}
}
}
}
else
{
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
return v___x_3933_;
}
}
else
{
lean_dec_ref(v___x_3919_);
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
return v___x_3931_;
}
}
else
{
lean_dec_ref(v___x_3919_);
lean_dec_ref(v___x_3916_);
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
return v___x_3929_;
}
}
else
{
lean_dec_ref(v___x_3919_);
lean_dec_ref(v___x_3916_);
lean_dec_ref(v___x_3912_);
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
return v___x_3926_;
}
}
else
{
lean_object* v_a_3949_; lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3956_; 
lean_dec_ref(v___x_3919_);
lean_dec_ref(v___x_3916_);
lean_dec_ref(v___x_3912_);
lean_dec_ref(v___f_3895_);
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
v_a_3949_ = lean_ctor_get(v___x_3920_, 0);
v_isSharedCheck_3956_ = !lean_is_exclusive(v___x_3920_);
if (v_isSharedCheck_3956_ == 0)
{
v___x_3951_ = v___x_3920_;
v_isShared_3952_ = v_isSharedCheck_3956_;
goto v_resetjp_3950_;
}
else
{
lean_inc(v_a_3949_);
lean_dec(v___x_3920_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3956_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___x_3954_; 
if (v_isShared_3952_ == 0)
{
v___x_3954_ = v___x_3951_;
goto v_reusejp_3953_;
}
else
{
lean_object* v_reuseFailAlloc_3955_; 
v_reuseFailAlloc_3955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3955_, 0, v_a_3949_);
v___x_3954_ = v_reuseFailAlloc_3955_;
goto v_reusejp_3953_;
}
v_reusejp_3953_:
{
return v___x_3954_;
}
}
}
}
else
{
lean_dec_ref(v___f_3895_);
lean_dec_ref(v___x_3857_);
lean_dec(v_a_3852_);
lean_dec_ref(v_diseqs_3847_);
lean_dec_ref(v_uppers_3846_);
lean_dec_ref(v_lowers_3845_);
lean_dec_ref(v_dvds_3844_);
return v___x_3907_;
}
}
}
v___jp_3858_:
{
lean_object* v___x_3872_; lean_object* v___x_3873_; uint8_t v___x_3874_; 
v___x_3872_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
lean_inc(v___y_3859_);
v___x_3873_ = l_Lean_Name_append(v___x_3872_, v___y_3859_);
v___x_3874_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3870_, v_options_3869_, v___x_3873_);
lean_dec(v___x_3873_);
if (v___x_3874_ == 0)
{
lean_object* v___x_3875_; 
lean_dec(v___y_3859_);
lean_dec_ref(v___x_3857_);
v___x_3875_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3871_);
return v___x_3875_;
}
else
{
lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; 
v___x_3876_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3);
v___x_3877_ = lean_array_to_list(v___x_3857_);
v___x_3878_ = lean_box(0);
v___x_3879_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__22(v___x_3877_, v___x_3878_);
v___x_3880_ = l_Lean_MessageData_ofList(v___x_3879_);
v___x_3881_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3881_, 0, v___x_3876_);
lean_ctor_set(v___x_3881_, 1, v___x_3880_);
v___x_3882_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v___y_3859_, v___x_3881_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3871_);
if (lean_ptr_tag(v___x_3882_) == 0)
{
lean_object* v___x_3883_; 
lean_dec_ref_known(v___x_3882_, 1);
v___x_3883_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_, v___y_3871_);
return v___x_3883_;
}
else
{
return v___x_3882_;
}
}
}
}
}
else
{
lean_object* v_a_3970_; lean_object* v___x_3972_; uint8_t v_isShared_3973_; uint8_t v_isSharedCheck_3977_; 
lean_dec(v_a_3850_);
lean_dec_ref(v_diseqs_3847_);
lean_dec_ref(v_uppers_3846_);
lean_dec_ref(v_lowers_3845_);
lean_dec_ref(v_dvds_3844_);
lean_dec_ref(v_varsHistory_3843_);
lean_dec_ref(v_vars_3842_);
v_a_3970_ = lean_ctor_get(v___x_3851_, 0);
v_isSharedCheck_3977_ = !lean_is_exclusive(v___x_3851_);
if (v_isSharedCheck_3977_ == 0)
{
v___x_3972_ = v___x_3851_;
v_isShared_3973_ = v_isSharedCheck_3977_;
goto v_resetjp_3971_;
}
else
{
lean_inc(v_a_3970_);
lean_dec(v___x_3851_);
v___x_3972_ = lean_box(0);
v_isShared_3973_ = v_isSharedCheck_3977_;
goto v_resetjp_3971_;
}
v_resetjp_3971_:
{
lean_object* v___x_3975_; 
if (v_isShared_3973_ == 0)
{
v___x_3975_ = v___x_3972_;
goto v_reusejp_3974_;
}
else
{
lean_object* v_reuseFailAlloc_3976_; 
v_reuseFailAlloc_3976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3976_, 0, v_a_3970_);
v___x_3975_ = v_reuseFailAlloc_3976_;
goto v_reusejp_3974_;
}
v_reusejp_3974_:
{
return v___x_3975_;
}
}
}
}
else
{
lean_object* v_a_3978_; lean_object* v___x_3980_; uint8_t v_isShared_3981_; uint8_t v_isSharedCheck_3985_; 
lean_dec_ref(v_diseqs_3847_);
lean_dec_ref(v_uppers_3846_);
lean_dec_ref(v_lowers_3845_);
lean_dec_ref(v_dvds_3844_);
lean_dec_ref(v_varsHistory_3843_);
lean_dec_ref(v_vars_3842_);
v_a_3978_ = lean_ctor_get(v___x_3849_, 0);
v_isSharedCheck_3985_ = !lean_is_exclusive(v___x_3849_);
if (v_isSharedCheck_3985_ == 0)
{
v___x_3980_ = v___x_3849_;
v_isShared_3981_ = v_isSharedCheck_3985_;
goto v_resetjp_3979_;
}
else
{
lean_inc(v_a_3978_);
lean_dec(v___x_3849_);
v___x_3980_ = lean_box(0);
v_isShared_3981_ = v_isSharedCheck_3985_;
goto v_resetjp_3979_;
}
v_resetjp_3979_:
{
lean_object* v___x_3983_; 
if (v_isShared_3981_ == 0)
{
v___x_3983_ = v___x_3980_;
goto v_reusejp_3982_;
}
else
{
lean_object* v_reuseFailAlloc_3984_; 
v_reuseFailAlloc_3984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3984_, 0, v_a_3978_);
v___x_3983_ = v_reuseFailAlloc_3984_;
goto v_reusejp_3982_;
}
v_reusejp_3982_:
{
return v___x_3983_;
}
}
}
}
else
{
lean_object* v___x_3986_; lean_object* v___x_3988_; 
lean_dec_ref(v_diseqs_3847_);
lean_dec_ref(v_uppers_3846_);
lean_dec_ref(v_lowers_3845_);
lean_dec_ref(v_dvds_3844_);
lean_dec_ref(v_varsHistory_3843_);
lean_dec_ref(v_vars_3842_);
v___x_3986_ = lean_box(0);
if (v_isShared_3841_ == 0)
{
lean_ctor_set(v___x_3840_, 0, v___x_3986_);
v___x_3988_ = v___x_3840_;
goto v_reusejp_3987_;
}
else
{
lean_object* v_reuseFailAlloc_3989_; 
v_reuseFailAlloc_3989_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3989_, 0, v___x_3986_);
v___x_3988_ = v_reuseFailAlloc_3989_;
goto v_reusejp_3987_;
}
v_reusejp_3987_:
{
return v___x_3988_;
}
}
}
}
else
{
lean_object* v_a_3991_; lean_object* v___x_3993_; uint8_t v_isShared_3994_; uint8_t v_isSharedCheck_3998_; 
v_a_3991_ = lean_ctor_get(v___x_3837_, 0);
v_isSharedCheck_3998_ = !lean_is_exclusive(v___x_3837_);
if (v_isSharedCheck_3998_ == 0)
{
v___x_3993_ = v___x_3837_;
v_isShared_3994_ = v_isSharedCheck_3998_;
goto v_resetjp_3992_;
}
else
{
lean_inc(v_a_3991_);
lean_dec(v___x_3837_);
v___x_3993_ = lean_box(0);
v_isShared_3994_ = v_isSharedCheck_3998_;
goto v_resetjp_3992_;
}
v_resetjp_3992_:
{
lean_object* v___x_3996_; 
if (v_isShared_3994_ == 0)
{
v___x_3996_ = v___x_3993_;
goto v_reusejp_3995_;
}
else
{
lean_object* v_reuseFailAlloc_3997_; 
v_reuseFailAlloc_3997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3997_, 0, v_a_3991_);
v___x_3996_ = v_reuseFailAlloc_3997_;
goto v_reusejp_3995_;
}
v_reusejp_3995_:
{
return v___x_3996_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed(lean_object* v_force_3999_, lean_object* v_a_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_){
_start:
{
uint8_t v_force_boxed_4011_; lean_object* v_res_4012_; 
v_force_boxed_4011_ = lean_unbox(v_force_3999_);
v_res_4012_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(v_force_boxed_4011_, v_a_4000_, v_a_4001_, v_a_4002_, v_a_4003_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
lean_dec(v_a_4009_);
lean_dec_ref(v_a_4008_);
lean_dec(v_a_4007_);
lean_dec_ref(v_a_4006_);
lean_dec(v_a_4005_);
lean_dec_ref(v_a_4004_);
lean_dec(v_a_4003_);
lean_dec_ref(v_a_4002_);
lean_dec(v_a_4001_);
lean_dec(v_a_4000_);
return v_res_4012_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7(lean_object* v_00_u03b2_4013_, lean_object* v_00_u03c3_4014_, lean_object* v_pm_4015_, lean_object* v_f_4016_){
_start:
{
lean_object* v___x_4017_; 
v___x_4017_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_pm_4015_, v_f_4016_);
return v___x_4017_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23(lean_object* v_cls_4018_, lean_object* v_msg_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_){
_start:
{
lean_object* v___x_4031_; 
v___x_4031_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___redArg(v_cls_4018_, v_msg_4019_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
return v___x_4031_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23___boxed(lean_object* v_cls_4032_, lean_object* v_msg_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_){
_start:
{
lean_object* v_res_4045_; 
v_res_4045_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__23(v_cls_4032_, v_msg_4033_, v___y_4034_, v___y_4035_, v___y_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_);
lean_dec(v___y_4043_);
lean_dec_ref(v___y_4042_);
lean_dec(v___y_4041_);
lean_dec_ref(v___y_4040_);
lean_dec(v___y_4039_);
lean_dec_ref(v___y_4038_);
lean_dec(v___y_4037_);
lean_dec_ref(v___y_4036_);
lean_dec(v___y_4035_);
lean_dec(v___y_4034_);
return v_res_4045_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16___redArg(lean_object* v_pm_4046_, lean_object* v_f_4047_){
_start:
{
lean_object* v___x_4048_; 
v___x_4048_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_4047_, v_pm_4046_);
return v___x_4048_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16(lean_object* v_00_u03b2_4049_, lean_object* v_00_u03c3_4050_, lean_object* v_pm_4051_, lean_object* v_f_4052_){
_start:
{
lean_object* v___x_4053_; 
v___x_4053_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_4052_, v_pm_4051_);
return v___x_4053_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20(lean_object* v_00_u03b1_4054_, lean_object* v_00_u03b2_4055_, lean_object* v_00_u03c3_4056_, lean_object* v_f_4057_, lean_object* v_n_4058_){
_start:
{
lean_object* v___x_4059_; 
v___x_4059_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_4057_, v_n_4058_);
return v___x_4059_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38(lean_object* v_00_u03b1_4060_, lean_object* v_00_u03b2_4061_, lean_object* v_00_u03c3_4062_, lean_object* v_f_4063_, size_t v_sz_4064_, size_t v_i_4065_, lean_object* v_bs_4066_){
_start:
{
lean_object* v___x_4067_; 
v___x_4067_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___redArg(v_f_4063_, v_sz_4064_, v_i_4065_, v_bs_4066_);
return v___x_4067_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38___boxed(lean_object* v_00_u03b1_4068_, lean_object* v_00_u03b2_4069_, lean_object* v_00_u03c3_4070_, lean_object* v_f_4071_, lean_object* v_sz_4072_, lean_object* v_i_4073_, lean_object* v_bs_4074_){
_start:
{
size_t v_sz_boxed_4075_; size_t v_i_boxed_4076_; lean_object* v_res_4077_; 
v_sz_boxed_4075_ = lean_unbox_usize(v_sz_4072_);
lean_dec(v_sz_4072_);
v_i_boxed_4076_ = lean_unbox_usize(v_i_4073_);
lean_dec(v_i_4073_);
v_res_4077_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__38(v_00_u03b1_4068_, v_00_u03b2_4069_, v_00_u03c3_4070_, v_f_4071_, v_sz_boxed_4075_, v_i_boxed_4076_, v_bs_4074_);
return v_res_4077_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39(lean_object* v_00_u03b1_4078_, lean_object* v_00_u03b2_4079_, lean_object* v_f_4080_, lean_object* v_as_4081_){
_start:
{
lean_object* v___x_4082_; 
v___x_4082_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___redArg(v_f_4080_, v_as_4081_);
return v___x_4082_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39___boxed(lean_object* v_00_u03b1_4083_, lean_object* v_00_u03b2_4084_, lean_object* v_f_4085_, lean_object* v_as_4086_){
_start:
{
lean_object* v_res_4087_; 
v_res_4087_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39(v_00_u03b1_4083_, v_00_u03b2_4084_, v_f_4085_, v_as_4086_);
lean_dec_ref(v_as_4086_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53(lean_object* v_00_u03b1_4088_, lean_object* v_00_u03b2_4089_, lean_object* v_f_4090_, lean_object* v_as_4091_, lean_object* v_i_4092_, lean_object* v_acc_4093_, lean_object* v_hle_4094_){
_start:
{
lean_object* v___x_4095_; 
v___x_4095_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___redArg(v_f_4090_, v_as_4091_, v_i_4092_, v_acc_4093_);
return v___x_4095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53___boxed(lean_object* v_00_u03b1_4096_, lean_object* v_00_u03b2_4097_, lean_object* v_f_4098_, lean_object* v_as_4099_, lean_object* v_i_4100_, lean_object* v_acc_4101_, lean_object* v_hle_4102_){
_start:
{
lean_object* v_res_4103_; 
v_res_4103_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__39_spec__53(v_00_u03b1_4096_, v_00_u03b2_4097_, v_f_4098_, v_as_4099_, v_i_4100_, v_acc_4101_, v_hle_4102_);
lean_dec_ref(v_as_4099_);
return v_res_4103_;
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
