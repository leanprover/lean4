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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Array_range(lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_norm(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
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
uint8_t lean_usize_dec_le(size_t, size_t);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__32(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__32___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31_spec__40(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31_spec__40___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24_spec__31(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24_spec__31___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__19(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__19___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18_spec__23(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18_spec__23___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__28(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27_spec__35(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27_spec__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21_spec__27(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21_spec__27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__38(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(lean_object* v_keys_364_, lean_object* v_vals_365_, lean_object* v_i_366_, lean_object* v_k_367_){
_start:
{
lean_object* v___x_368_; uint8_t v___x_369_; 
v___x_368_ = lean_array_get_size(v_keys_364_);
v___x_369_ = lean_nat_dec_lt(v_i_366_, v___x_368_);
if (v___x_369_ == 0)
{
lean_object* v___x_370_; 
lean_dec(v_i_366_);
v___x_370_ = lean_box(0);
return v___x_370_;
}
else
{
lean_object* v_k_x27_371_; size_t v___x_372_; size_t v___x_373_; uint8_t v___x_374_; 
v_k_x27_371_ = lean_array_fget_borrowed(v_keys_364_, v_i_366_);
v___x_372_ = lean_ptr_addr(v_k_367_);
v___x_373_ = lean_ptr_addr(v_k_x27_371_);
v___x_374_ = lean_usize_dec_eq(v___x_372_, v___x_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_add(v_i_366_, v___x_375_);
lean_dec(v_i_366_);
v_i_366_ = v___x_376_;
goto _start;
}
else
{
lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_378_ = lean_array_fget_borrowed(v_vals_365_, v_i_366_);
lean_dec(v_i_366_);
lean_inc(v___x_378_);
v___x_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
return v___x_379_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg___boxed(lean_object* v_keys_380_, lean_object* v_vals_381_, lean_object* v_i_382_, lean_object* v_k_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_keys_380_, v_vals_381_, v_i_382_, v_k_383_);
lean_dec_ref(v_k_383_);
lean_dec_ref(v_vals_381_);
lean_dec_ref(v_keys_380_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(lean_object* v_x_385_, size_t v_x_386_, lean_object* v_x_387_){
_start:
{
if (lean_ptr_tag(v_x_385_) == 0)
{
lean_object* v_es_388_; lean_object* v___x_389_; size_t v___x_390_; size_t v___x_391_; lean_object* v_j_392_; lean_object* v___x_393_; 
v_es_388_ = lean_ctor_get(v_x_385_, 0);
v___x_389_ = lean_box(2);
v___x_390_ = ((size_t)31ULL);
v___x_391_ = lean_usize_land(v_x_386_, v___x_390_);
v_j_392_ = lean_usize_to_nat(v___x_391_);
v___x_393_ = lean_array_get_borrowed(v___x_389_, v_es_388_, v_j_392_);
lean_dec(v_j_392_);
switch(lean_obj_tag(v___x_393_))
{
case 0:
{
lean_object* v_key_394_; lean_object* v_val_395_; size_t v___x_396_; size_t v___x_397_; uint8_t v___x_398_; 
v_key_394_ = lean_ctor_get(v___x_393_, 0);
v_val_395_ = lean_ctor_get(v___x_393_, 1);
v___x_396_ = lean_ptr_addr(v_x_387_);
v___x_397_ = lean_ptr_addr(v_key_394_);
v___x_398_ = lean_usize_dec_eq(v___x_396_, v___x_397_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; 
v___x_399_ = lean_box(0);
return v___x_399_;
}
else
{
lean_object* v___x_400_; 
lean_inc(v_val_395_);
v___x_400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_400_, 0, v_val_395_);
return v___x_400_;
}
}
case 1:
{
lean_object* v_node_401_; size_t v___x_402_; size_t v___x_403_; 
v_node_401_ = lean_ctor_get(v___x_393_, 0);
v___x_402_ = ((size_t)5ULL);
v___x_403_ = lean_usize_shift_right(v_x_386_, v___x_402_);
v_x_385_ = v_node_401_;
v_x_386_ = v___x_403_;
goto _start;
}
default: 
{
lean_object* v___x_405_; 
v___x_405_ = lean_box(0);
return v___x_405_;
}
}
}
else
{
lean_object* v_ks_406_; lean_object* v_vs_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v_ks_406_ = lean_ctor_get(v_x_385_, 0);
v_vs_407_ = lean_ctor_get(v_x_385_, 1);
v___x_408_ = lean_unsigned_to_nat(0u);
v___x_409_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_ks_406_, v_vs_407_, v___x_408_, v_x_387_);
return v___x_409_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg___boxed(lean_object* v_x_410_, lean_object* v_x_411_, lean_object* v_x_412_){
_start:
{
size_t v_x_30922__boxed_413_; lean_object* v_res_414_; 
v_x_30922__boxed_413_ = lean_unbox_usize(v_x_411_);
lean_dec(v_x_411_);
v_res_414_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_410_, v_x_30922__boxed_413_, v_x_412_);
lean_dec_ref(v_x_412_);
lean_dec_ref(v_x_410_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(lean_object* v_x_415_, lean_object* v_x_416_){
_start:
{
size_t v___x_417_; size_t v___x_418_; size_t v___x_419_; uint64_t v___x_420_; size_t v___x_421_; lean_object* v___x_422_; 
v___x_417_ = lean_ptr_addr(v_x_416_);
v___x_418_ = ((size_t)3ULL);
v___x_419_ = lean_usize_shift_right(v___x_417_, v___x_418_);
v___x_420_ = lean_usize_to_uint64(v___x_419_);
v___x_421_ = lean_uint64_to_usize(v___x_420_);
v___x_422_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_415_, v___x_421_, v_x_416_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg___boxed(lean_object* v_x_423_, lean_object* v_x_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_x_423_, v_x_424_);
lean_dec_ref(v_x_424_);
lean_dec_ref(v_x_423_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(lean_object* v_as_429_, size_t v_sz_430_, size_t v_i_431_, lean_object* v_b_432_, lean_object* v___y_433_){
_start:
{
uint8_t v___x_435_; 
v___x_435_ = lean_usize_dec_lt(v_i_431_, v_sz_430_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v_b_432_);
lean_ctor_set(v___x_436_, 1, v___y_433_);
v___x_437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
return v___x_437_;
}
else
{
lean_object* v_a_438_; lean_object* v_p_439_; lean_object* v___x_440_; 
lean_dec_ref(v_b_432_);
v_a_438_ = lean_array_uget_borrowed(v_as_429_, v_i_431_);
v_p_439_ = lean_ctor_get(v_a_438_, 0);
lean_inc_ref(v_p_439_);
v___x_440_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_439_, v___y_433_);
if (lean_ptr_tag(v___x_440_) == 0)
{
lean_object* v_a_441_; lean_object* v_snd_442_; lean_object* v___x_443_; size_t v___x_444_; size_t v___x_445_; 
v_a_441_ = lean_ctor_get(v___x_440_, 0);
lean_inc(v_a_441_);
lean_dec_ref_known(v___x_440_, 1);
v_snd_442_ = lean_ctor_get(v_a_441_, 1);
lean_inc(v_snd_442_);
lean_dec(v_a_441_);
v___x_443_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_444_ = ((size_t)1ULL);
v___x_445_ = lean_usize_add(v_i_431_, v___x_444_);
v_i_431_ = v___x_445_;
v_b_432_ = v___x_443_;
v___y_433_ = v_snd_442_;
goto _start;
}
else
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_454_; 
v_a_447_ = lean_ctor_get(v___x_440_, 0);
v_isSharedCheck_454_ = !lean_is_exclusive(v___x_440_);
if (v_isSharedCheck_454_ == 0)
{
v___x_449_ = v___x_440_;
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v___x_440_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_454_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_452_; 
if (v_isShared_450_ == 0)
{
v___x_452_ = v___x_449_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v_a_447_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_as_455_, lean_object* v_sz_456_, lean_object* v_i_457_, lean_object* v_b_458_, lean_object* v___y_459_, lean_object* v___y_460_){
_start:
{
size_t v_sz_boxed_461_; size_t v_i_boxed_462_; lean_object* v_res_463_; 
v_sz_boxed_461_ = lean_unbox_usize(v_sz_456_);
lean_dec(v_sz_456_);
v_i_boxed_462_ = lean_unbox_usize(v_i_457_);
lean_dec(v_i_457_);
v_res_463_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_455_, v_sz_boxed_461_, v_i_boxed_462_, v_b_458_, v___y_459_);
lean_dec_ref(v_as_455_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(lean_object* v_as_464_, size_t v_sz_465_, size_t v_i_466_, lean_object* v_b_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
uint8_t v___x_480_; 
v___x_480_ = lean_usize_dec_lt(v_i_466_, v_sz_465_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_481_, 0, v_b_467_);
lean_ctor_set(v___x_481_, 1, v___y_468_);
v___x_482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_482_, 0, v___x_481_);
return v___x_482_;
}
else
{
lean_object* v_a_483_; lean_object* v_p_484_; lean_object* v___x_485_; 
lean_dec_ref(v_b_467_);
v_a_483_ = lean_array_uget_borrowed(v_as_464_, v_i_466_);
v_p_484_ = lean_ctor_get(v_a_483_, 0);
lean_inc_ref(v_p_484_);
v___x_485_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_484_, v___y_468_);
if (lean_ptr_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v_snd_487_; lean_object* v___x_488_; size_t v___x_489_; size_t v___x_490_; lean_object* v___x_491_; 
v_a_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v___x_485_, 1);
v_snd_487_ = lean_ctor_get(v_a_486_, 1);
lean_inc(v_snd_487_);
lean_dec(v_a_486_);
v___x_488_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg___closed__0));
v___x_489_ = ((size_t)1ULL);
v___x_490_ = lean_usize_add(v_i_466_, v___x_489_);
v___x_491_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_464_, v_sz_465_, v___x_490_, v___x_488_, v_snd_487_);
return v___x_491_;
}
else
{
lean_object* v_a_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_499_; 
v_a_492_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_499_ == 0)
{
v___x_494_ = v___x_485_;
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_a_492_);
lean_dec(v___x_485_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_499_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v___x_497_; 
if (v_isShared_495_ == 0)
{
v___x_497_ = v___x_494_;
goto v_reusejp_496_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_a_492_);
v___x_497_ = v_reuseFailAlloc_498_;
goto v_reusejp_496_;
}
v_reusejp_496_:
{
return v___x_497_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1___boxed(lean_object* v_as_500_, lean_object* v_sz_501_, lean_object* v_i_502_, lean_object* v_b_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_){
_start:
{
size_t v_sz_boxed_516_; size_t v_i_boxed_517_; lean_object* v_res_518_; 
v_sz_boxed_516_ = lean_unbox_usize(v_sz_501_);
lean_dec(v_sz_501_);
v_i_boxed_517_ = lean_unbox_usize(v_i_502_);
lean_dec(v_i_502_);
v_res_518_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(v_as_500_, v_sz_boxed_516_, v_i_boxed_517_, v_b_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_);
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
lean_dec(v___y_508_);
lean_dec_ref(v___y_507_);
lean_dec(v___y_506_);
lean_dec(v___y_505_);
lean_dec_ref(v_as_500_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(lean_object* v_as_522_, size_t v_sz_523_, size_t v_i_524_, lean_object* v_b_525_, lean_object* v___y_526_){
_start:
{
uint8_t v___x_528_; 
v___x_528_ = lean_usize_dec_lt(v_i_524_, v_sz_523_);
if (v___x_528_ == 0)
{
lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v_b_525_);
lean_ctor_set(v___x_529_, 1, v___y_526_);
v___x_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
return v___x_530_;
}
else
{
lean_object* v_a_531_; lean_object* v_p_532_; lean_object* v___x_533_; 
lean_dec_ref(v_b_525_);
v_a_531_ = lean_array_uget_borrowed(v_as_522_, v_i_524_);
v_p_532_ = lean_ctor_get(v_a_531_, 0);
lean_inc_ref(v_p_532_);
v___x_533_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_532_, v___y_526_);
if (lean_ptr_tag(v___x_533_) == 0)
{
lean_object* v_a_534_; lean_object* v_snd_535_; lean_object* v___x_536_; size_t v___x_537_; size_t v___x_538_; 
v_a_534_ = lean_ctor_get(v___x_533_, 0);
lean_inc(v_a_534_);
lean_dec_ref_known(v___x_533_, 1);
v_snd_535_ = lean_ctor_get(v_a_534_, 1);
lean_inc(v_snd_535_);
lean_dec(v_a_534_);
v___x_536_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0));
v___x_537_ = ((size_t)1ULL);
v___x_538_ = lean_usize_add(v_i_524_, v___x_537_);
v_i_524_ = v___x_538_;
v_b_525_ = v___x_536_;
v___y_526_ = v_snd_535_;
goto _start;
}
else
{
lean_object* v_a_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_547_; 
v_a_540_ = lean_ctor_get(v___x_533_, 0);
v_isSharedCheck_547_ = !lean_is_exclusive(v___x_533_);
if (v_isSharedCheck_547_ == 0)
{
v___x_542_ = v___x_533_;
v_isShared_543_ = v_isSharedCheck_547_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_a_540_);
lean_dec(v___x_533_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_547_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___x_545_; 
if (v_isShared_543_ == 0)
{
v___x_545_ = v___x_542_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_a_540_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_548_, lean_object* v_sz_549_, lean_object* v_i_550_, lean_object* v_b_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
size_t v_sz_boxed_554_; size_t v_i_boxed_555_; lean_object* v_res_556_; 
v_sz_boxed_554_ = lean_unbox_usize(v_sz_549_);
lean_dec(v_sz_549_);
v_i_boxed_555_ = lean_unbox_usize(v_i_550_);
lean_dec(v_i_550_);
v_res_556_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_548_, v_sz_boxed_554_, v_i_boxed_555_, v_b_551_, v___y_552_);
lean_dec_ref(v_as_548_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(lean_object* v_as_557_, size_t v_sz_558_, size_t v_i_559_, lean_object* v_b_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
uint8_t v___x_573_; 
v___x_573_ = lean_usize_dec_lt(v_i_559_, v_sz_558_);
if (v___x_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_574_, 0, v_b_560_);
lean_ctor_set(v___x_574_, 1, v___y_561_);
v___x_575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_575_, 0, v___x_574_);
return v___x_575_;
}
else
{
lean_object* v_a_576_; lean_object* v_p_577_; lean_object* v___x_578_; 
lean_dec_ref(v_b_560_);
v_a_576_ = lean_array_uget_borrowed(v_as_557_, v_i_559_);
v_p_577_ = lean_ctor_get(v_a_576_, 0);
lean_inc_ref(v_p_577_);
v___x_578_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_visitPoly___redArg(v_p_577_, v___y_561_);
if (lean_ptr_tag(v___x_578_) == 0)
{
lean_object* v_a_579_; lean_object* v_snd_580_; lean_object* v___x_581_; size_t v___x_582_; size_t v___x_583_; lean_object* v___x_584_; 
v_a_579_ = lean_ctor_get(v___x_578_, 0);
lean_inc(v_a_579_);
lean_dec_ref_known(v___x_578_, 1);
v_snd_580_ = lean_ctor_get(v_a_579_, 1);
lean_inc(v_snd_580_);
lean_dec(v_a_579_);
v___x_581_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg___closed__0));
v___x_582_ = ((size_t)1ULL);
v___x_583_ = lean_usize_add(v_i_559_, v___x_582_);
v___x_584_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_557_, v_sz_558_, v___x_583_, v___x_581_, v_snd_580_);
return v___x_584_;
}
else
{
lean_object* v_a_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_592_; 
v_a_585_ = lean_ctor_get(v___x_578_, 0);
v_isSharedCheck_592_ = !lean_is_exclusive(v___x_578_);
if (v_isSharedCheck_592_ == 0)
{
v___x_587_ = v___x_578_;
v_isShared_588_ = v_isSharedCheck_592_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_a_585_);
lean_dec(v___x_578_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_592_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_590_; 
if (v_isShared_588_ == 0)
{
v___x_590_ = v___x_587_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_a_585_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2___boxed(lean_object* v_as_593_, lean_object* v_sz_594_, lean_object* v_i_595_, lean_object* v_b_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
size_t v_sz_boxed_609_; size_t v_i_boxed_610_; lean_object* v_res_611_; 
v_sz_boxed_609_ = lean_unbox_usize(v_sz_594_);
lean_dec(v_sz_594_);
v_i_boxed_610_ = lean_unbox_usize(v_i_595_);
lean_dec(v_i_595_);
v_res_611_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(v_as_593_, v_sz_boxed_609_, v_i_boxed_610_, v_b_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec(v___y_598_);
lean_dec_ref(v_as_593_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(lean_object* v_init_612_, lean_object* v_n_613_, lean_object* v_b_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
if (lean_ptr_tag(v_n_613_) == 0)
{
lean_object* v_cs_627_; lean_object* v___x_628_; lean_object* v___x_629_; size_t v_sz_630_; size_t v___x_631_; lean_object* v___x_632_; 
v_cs_627_ = lean_ctor_get(v_n_613_, 0);
v___x_628_ = lean_box(0);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v_b_614_);
v_sz_630_ = lean_array_size(v_cs_627_);
v___x_631_ = ((size_t)0ULL);
v___x_632_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(v_init_612_, v_cs_627_, v_sz_630_, v___x_631_, v___x_629_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
if (lean_ptr_tag(v___x_632_) == 0)
{
lean_object* v_a_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_667_; 
v_a_633_ = lean_ctor_get(v___x_632_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_667_ == 0)
{
v___x_635_ = v___x_632_;
v_isShared_636_ = v_isSharedCheck_667_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_a_633_);
lean_dec(v___x_632_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_667_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v_fst_637_; lean_object* v_fst_638_; 
v_fst_637_ = lean_ctor_get(v_a_633_, 0);
lean_inc(v_fst_637_);
v_fst_638_ = lean_ctor_get(v_fst_637_, 0);
if (!lean_is_scalar(v_fst_638_))
{
lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_664_; 
lean_inc_ref(v_fst_638_);
v_isSharedCheck_664_ = !lean_is_exclusive(v_fst_637_);
if (v_isSharedCheck_664_ == 0)
{
lean_object* v_unused_665_; lean_object* v_unused_666_; 
v_unused_665_ = lean_ctor_get(v_fst_637_, 1);
lean_dec(v_unused_665_);
v_unused_666_ = lean_ctor_get(v_fst_637_, 0);
lean_dec(v_unused_666_);
v___x_654_ = v_fst_637_;
v_isShared_655_ = v_isSharedCheck_664_;
goto v_resetjp_653_;
}
else
{
lean_dec(v_fst_637_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_664_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v_snd_656_; lean_object* v_val_657_; lean_object* v___x_659_; 
v_snd_656_ = lean_ctor_get(v_a_633_, 1);
lean_inc(v_snd_656_);
lean_dec(v_a_633_);
v_val_657_ = lean_ctor_get(v_fst_638_, 0);
lean_inc(v_val_657_);
lean_dec_ref_known(v_fst_638_, 1);
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 1, v_snd_656_);
lean_ctor_set(v___x_654_, 0, v_val_657_);
v___x_659_ = v___x_654_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_val_657_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_snd_656_);
v___x_659_ = v_reuseFailAlloc_663_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
lean_object* v___x_661_; 
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_659_);
v___x_661_ = v___x_635_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_659_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
return v___x_661_;
}
}
}
}
else
{
lean_object* v_snd_639_; lean_object* v_snd_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_651_; 
v_snd_639_ = lean_ctor_get(v_a_633_, 1);
lean_inc(v_snd_639_);
lean_dec(v_a_633_);
v_snd_640_ = lean_ctor_get(v_fst_637_, 1);
v_isSharedCheck_651_ = !lean_is_exclusive(v_fst_637_);
if (v_isSharedCheck_651_ == 0)
{
lean_object* v_unused_652_; 
v_unused_652_ = lean_ctor_get(v_fst_637_, 0);
lean_dec(v_unused_652_);
v___x_642_ = v_fst_637_;
v_isShared_643_ = v_isSharedCheck_651_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_snd_640_);
lean_dec(v_fst_637_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_651_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_644_; lean_object* v___x_646_; 
v___x_644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_644_, 0, v_snd_640_);
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 1, v_snd_639_);
lean_ctor_set(v___x_642_, 0, v___x_644_);
v___x_646_ = v___x_642_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_644_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_snd_639_);
v___x_646_ = v_reuseFailAlloc_650_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
lean_object* v___x_648_; 
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_646_);
v___x_648_ = v___x_635_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v___x_646_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
}
}
}
else
{
lean_object* v_a_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_675_; 
v_a_668_ = lean_ctor_get(v___x_632_, 0);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_632_);
if (v_isSharedCheck_675_ == 0)
{
v___x_670_ = v___x_632_;
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_a_668_);
lean_dec(v___x_632_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_673_; 
if (v_isShared_671_ == 0)
{
v___x_673_ = v___x_670_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_a_668_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
}
}
else
{
lean_object* v_vs_676_; lean_object* v___x_677_; lean_object* v___x_678_; size_t v_sz_679_; size_t v___x_680_; lean_object* v___x_681_; 
v_vs_676_ = lean_ctor_get(v_n_613_, 0);
v___x_677_ = lean_box(0);
v___x_678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
lean_ctor_set(v___x_678_, 1, v_b_614_);
v_sz_679_ = lean_array_size(v_vs_676_);
v___x_680_ = ((size_t)0ULL);
v___x_681_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2(v_vs_676_, v_sz_679_, v___x_680_, v___x_678_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
if (lean_ptr_tag(v___x_681_) == 0)
{
lean_object* v_a_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_716_; 
v_a_682_ = lean_ctor_get(v___x_681_, 0);
v_isSharedCheck_716_ = !lean_is_exclusive(v___x_681_);
if (v_isSharedCheck_716_ == 0)
{
v___x_684_ = v___x_681_;
v_isShared_685_ = v_isSharedCheck_716_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_a_682_);
lean_dec(v___x_681_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_716_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v_fst_686_; lean_object* v_fst_687_; 
v_fst_686_ = lean_ctor_get(v_a_682_, 0);
lean_inc(v_fst_686_);
v_fst_687_ = lean_ctor_get(v_fst_686_, 0);
if (!lean_is_scalar(v_fst_687_))
{
lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_713_; 
lean_inc_ref(v_fst_687_);
v_isSharedCheck_713_ = !lean_is_exclusive(v_fst_686_);
if (v_isSharedCheck_713_ == 0)
{
lean_object* v_unused_714_; lean_object* v_unused_715_; 
v_unused_714_ = lean_ctor_get(v_fst_686_, 1);
lean_dec(v_unused_714_);
v_unused_715_ = lean_ctor_get(v_fst_686_, 0);
lean_dec(v_unused_715_);
v___x_703_ = v_fst_686_;
v_isShared_704_ = v_isSharedCheck_713_;
goto v_resetjp_702_;
}
else
{
lean_dec(v_fst_686_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_713_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v_snd_705_; lean_object* v_val_706_; lean_object* v___x_708_; 
v_snd_705_ = lean_ctor_get(v_a_682_, 1);
lean_inc(v_snd_705_);
lean_dec(v_a_682_);
v_val_706_ = lean_ctor_get(v_fst_687_, 0);
lean_inc(v_val_706_);
lean_dec_ref_known(v_fst_687_, 1);
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 1, v_snd_705_);
lean_ctor_set(v___x_703_, 0, v_val_706_);
v___x_708_ = v___x_703_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_val_706_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_snd_705_);
v___x_708_ = v_reuseFailAlloc_712_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_710_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 0, v___x_708_);
v___x_710_ = v___x_684_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___x_708_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
}
else
{
lean_object* v_snd_688_; lean_object* v_snd_689_; lean_object* v___x_691_; uint8_t v_isShared_692_; uint8_t v_isSharedCheck_700_; 
v_snd_688_ = lean_ctor_get(v_a_682_, 1);
lean_inc(v_snd_688_);
lean_dec(v_a_682_);
v_snd_689_ = lean_ctor_get(v_fst_686_, 1);
v_isSharedCheck_700_ = !lean_is_exclusive(v_fst_686_);
if (v_isSharedCheck_700_ == 0)
{
lean_object* v_unused_701_; 
v_unused_701_ = lean_ctor_get(v_fst_686_, 0);
lean_dec(v_unused_701_);
v___x_691_ = v_fst_686_;
v_isShared_692_ = v_isSharedCheck_700_;
goto v_resetjp_690_;
}
else
{
lean_inc(v_snd_689_);
lean_dec(v_fst_686_);
v___x_691_ = lean_box(0);
v_isShared_692_ = v_isSharedCheck_700_;
goto v_resetjp_690_;
}
v_resetjp_690_:
{
lean_object* v___x_693_; lean_object* v___x_695_; 
v___x_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_693_, 0, v_snd_689_);
if (v_isShared_692_ == 0)
{
lean_ctor_set(v___x_691_, 1, v_snd_688_);
lean_ctor_set(v___x_691_, 0, v___x_693_);
v___x_695_ = v___x_691_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_693_);
lean_ctor_set(v_reuseFailAlloc_699_, 1, v_snd_688_);
v___x_695_ = v_reuseFailAlloc_699_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v___x_697_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 0, v___x_695_);
v___x_697_ = v___x_684_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v___x_695_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
return v___x_697_;
}
}
}
}
}
}
else
{
lean_object* v_a_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_724_; 
v_a_717_ = lean_ctor_get(v___x_681_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v___x_681_);
if (v_isSharedCheck_724_ == 0)
{
v___x_719_ = v___x_681_;
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_a_717_);
lean_dec(v___x_681_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_722_; 
if (v_isShared_720_ == 0)
{
v___x_722_ = v___x_719_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_a_717_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(lean_object* v_init_725_, lean_object* v_as_726_, size_t v_sz_727_, size_t v_i_728_, lean_object* v_b_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
uint8_t v___x_742_; 
v___x_742_ = lean_usize_dec_lt(v_i_728_, v_sz_727_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v_b_729_);
lean_ctor_set(v___x_743_, 1, v___y_730_);
v___x_744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
return v___x_744_;
}
else
{
lean_object* v_snd_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_795_; 
v_snd_745_ = lean_ctor_get(v_b_729_, 1);
v_isSharedCheck_795_ = !lean_is_exclusive(v_b_729_);
if (v_isSharedCheck_795_ == 0)
{
lean_object* v_unused_796_; 
v_unused_796_ = lean_ctor_get(v_b_729_, 0);
lean_dec(v_unused_796_);
v___x_747_ = v_b_729_;
v_isShared_748_ = v_isSharedCheck_795_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_snd_745_);
lean_dec(v_b_729_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_795_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; lean_object* v_a_750_; lean_object* v___x_751_; 
v___x_749_ = lean_box(0);
v_a_750_ = lean_array_uget_borrowed(v_as_726_, v_i_728_);
lean_inc(v_snd_745_);
v___x_751_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_725_, v_a_750_, v_snd_745_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_, v___y_740_);
if (lean_ptr_tag(v___x_751_) == 0)
{
lean_object* v_a_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_786_; 
v_a_752_ = lean_ctor_get(v___x_751_, 0);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_786_ == 0)
{
v___x_754_ = v___x_751_;
v_isShared_755_ = v_isSharedCheck_786_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_a_752_);
lean_dec(v___x_751_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_786_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v_fst_756_; 
v_fst_756_ = lean_ctor_get(v_a_752_, 0);
lean_inc(v_fst_756_);
if (lean_obj_tag(v_fst_756_) == 0)
{
lean_object* v_snd_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_771_; 
v_snd_757_ = lean_ctor_get(v_a_752_, 1);
v_isSharedCheck_771_ = !lean_is_exclusive(v_a_752_);
if (v_isSharedCheck_771_ == 0)
{
lean_object* v_unused_772_; 
v_unused_772_ = lean_ctor_get(v_a_752_, 0);
lean_dec(v_unused_772_);
v___x_759_ = v_a_752_;
v_isShared_760_ = v_isSharedCheck_771_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_snd_757_);
lean_dec(v_a_752_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_771_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_761_, 0, v_fst_756_);
if (v_isShared_760_ == 0)
{
lean_ctor_set(v___x_759_, 1, v_snd_745_);
lean_ctor_set(v___x_759_, 0, v___x_761_);
v___x_763_ = v___x_759_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_snd_745_);
v___x_763_ = v_reuseFailAlloc_770_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_765_; 
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 1, v_snd_757_);
lean_ctor_set(v___x_747_, 0, v___x_763_);
v___x_765_ = v___x_747_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_763_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_snd_757_);
v___x_765_ = v_reuseFailAlloc_769_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
lean_object* v___x_767_; 
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 0, v___x_765_);
v___x_767_ = v___x_754_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v___x_765_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
}
}
}
else
{
lean_object* v_snd_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_784_; 
lean_del_object(v___x_754_);
lean_del_object(v___x_747_);
lean_dec(v_snd_745_);
v_snd_773_ = lean_ctor_get(v_a_752_, 1);
v_isSharedCheck_784_ = !lean_is_exclusive(v_a_752_);
if (v_isSharedCheck_784_ == 0)
{
lean_object* v_unused_785_; 
v_unused_785_ = lean_ctor_get(v_a_752_, 0);
lean_dec(v_unused_785_);
v___x_775_ = v_a_752_;
v_isShared_776_ = v_isSharedCheck_784_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_snd_773_);
lean_dec(v_a_752_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_784_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
lean_object* v_a_777_; lean_object* v___x_779_; 
v_a_777_ = lean_ctor_get(v_fst_756_, 0);
lean_inc(v_a_777_);
lean_dec_ref_known(v_fst_756_, 1);
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 1, v_a_777_);
lean_ctor_set(v___x_775_, 0, v___x_749_);
v___x_779_ = v___x_775_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_749_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_a_777_);
v___x_779_ = v_reuseFailAlloc_783_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
size_t v___x_780_; size_t v___x_781_; 
v___x_780_ = ((size_t)1ULL);
v___x_781_ = lean_usize_add(v_i_728_, v___x_780_);
v_i_728_ = v___x_781_;
v_b_729_ = v___x_779_;
v___y_730_ = v_snd_773_;
goto _start;
}
}
}
}
}
else
{
lean_object* v_a_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_794_; 
lean_del_object(v___x_747_);
lean_dec(v_snd_745_);
v_a_787_ = lean_ctor_get(v___x_751_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_794_ == 0)
{
v___x_789_ = v___x_751_;
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_a_787_);
lean_dec(v___x_751_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_794_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_792_; 
if (v_isShared_790_ == 0)
{
v___x_792_ = v___x_789_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_a_787_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_init_797_ = _args[0];
lean_object* v_as_798_ = _args[1];
lean_object* v_sz_799_ = _args[2];
lean_object* v_i_800_ = _args[3];
lean_object* v_b_801_ = _args[4];
lean_object* v___y_802_ = _args[5];
lean_object* v___y_803_ = _args[6];
lean_object* v___y_804_ = _args[7];
lean_object* v___y_805_ = _args[8];
lean_object* v___y_806_ = _args[9];
lean_object* v___y_807_ = _args[10];
lean_object* v___y_808_ = _args[11];
lean_object* v___y_809_ = _args[12];
lean_object* v___y_810_ = _args[13];
lean_object* v___y_811_ = _args[14];
lean_object* v___y_812_ = _args[15];
lean_object* v___y_813_ = _args[16];
_start:
{
size_t v_sz_boxed_814_; size_t v_i_boxed_815_; lean_object* v_res_816_; 
v_sz_boxed_814_ = lean_unbox_usize(v_sz_799_);
lean_dec(v_sz_799_);
v_i_boxed_815_ = lean_unbox_usize(v_i_800_);
lean_dec(v_i_800_);
v_res_816_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__1(v_init_797_, v_as_798_, v_sz_boxed_814_, v_i_boxed_815_, v_b_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec(v___y_803_);
lean_dec_ref(v_as_798_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0___boxed(lean_object* v_init_817_, lean_object* v_n_818_, lean_object* v_b_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_817_, v_n_818_, v_b_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
lean_dec(v___y_830_);
lean_dec_ref(v___y_829_);
lean_dec(v___y_828_);
lean_dec_ref(v___y_827_);
lean_dec(v___y_826_);
lean_dec_ref(v___y_825_);
lean_dec(v___y_824_);
lean_dec_ref(v___y_823_);
lean_dec(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v_n_818_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(lean_object* v_t_833_, lean_object* v_init_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_b_848_; lean_object* v___y_849_; lean_object* v_root_852_; lean_object* v_tail_853_; lean_object* v___x_854_; 
v_root_852_ = lean_ctor_get(v_t_833_, 0);
v_tail_853_ = lean_ctor_get(v_t_833_, 1);
v___x_854_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0(v_init_834_, v_root_852_, v_init_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
if (lean_ptr_tag(v___x_854_) == 0)
{
lean_object* v_a_855_; lean_object* v_fst_856_; 
v_a_855_ = lean_ctor_get(v___x_854_, 0);
lean_inc(v_a_855_);
lean_dec_ref_known(v___x_854_, 1);
v_fst_856_ = lean_ctor_get(v_a_855_, 0);
lean_inc(v_fst_856_);
if (lean_obj_tag(v_fst_856_) == 0)
{
lean_object* v_snd_857_; lean_object* v_a_858_; 
v_snd_857_ = lean_ctor_get(v_a_855_, 1);
lean_inc(v_snd_857_);
lean_dec(v_a_855_);
v_a_858_ = lean_ctor_get(v_fst_856_, 0);
lean_inc(v_a_858_);
lean_dec_ref_known(v_fst_856_, 1);
v_b_848_ = v_a_858_;
v___y_849_ = v_snd_857_;
goto v___jp_847_;
}
else
{
lean_object* v_snd_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_901_; 
v_snd_859_ = lean_ctor_get(v_a_855_, 1);
v_isSharedCheck_901_ = !lean_is_exclusive(v_a_855_);
if (v_isSharedCheck_901_ == 0)
{
lean_object* v_unused_902_; 
v_unused_902_ = lean_ctor_get(v_a_855_, 0);
lean_dec(v_unused_902_);
v___x_861_ = v_a_855_;
v_isShared_862_ = v_isSharedCheck_901_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_snd_859_);
lean_dec(v_a_855_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_901_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v_a_863_; lean_object* v___x_864_; lean_object* v___x_866_; 
v_a_863_ = lean_ctor_get(v_fst_856_, 0);
lean_inc(v_a_863_);
lean_dec_ref_known(v_fst_856_, 1);
v___x_864_ = lean_box(0);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 1, v_a_863_);
lean_ctor_set(v___x_861_, 0, v___x_864_);
v___x_866_ = v___x_861_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_a_863_);
v___x_866_ = v_reuseFailAlloc_900_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
size_t v_sz_867_; size_t v___x_868_; lean_object* v___x_869_; 
v_sz_867_ = lean_array_size(v_tail_853_);
v___x_868_ = ((size_t)0ULL);
v___x_869_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1(v_tail_853_, v_sz_867_, v___x_868_, v___x_866_, v_snd_859_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
if (lean_ptr_tag(v___x_869_) == 0)
{
lean_object* v_a_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_891_; 
v_a_870_ = lean_ctor_get(v___x_869_, 0);
v_isSharedCheck_891_ = !lean_is_exclusive(v___x_869_);
if (v_isSharedCheck_891_ == 0)
{
v___x_872_ = v___x_869_;
v_isShared_873_ = v_isSharedCheck_891_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_a_870_);
lean_dec(v___x_869_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_891_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v_fst_874_; lean_object* v_fst_875_; 
v_fst_874_ = lean_ctor_get(v_a_870_, 0);
lean_inc(v_fst_874_);
v_fst_875_ = lean_ctor_get(v_fst_874_, 0);
if (!lean_is_scalar(v_fst_875_))
{
lean_object* v_snd_889_; lean_object* v_val_890_; 
lean_inc_ref(v_fst_875_);
lean_dec(v_fst_874_);
lean_del_object(v___x_872_);
v_snd_889_ = lean_ctor_get(v_a_870_, 1);
lean_inc(v_snd_889_);
lean_dec(v_a_870_);
v_val_890_ = lean_ctor_get(v_fst_875_, 0);
lean_inc(v_val_890_);
lean_dec_ref_known(v_fst_875_, 1);
v_b_848_ = v_val_890_;
v___y_849_ = v_snd_889_;
goto v___jp_847_;
}
else
{
lean_object* v_snd_876_; lean_object* v_snd_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_887_; 
v_snd_876_ = lean_ctor_get(v_a_870_, 1);
lean_inc(v_snd_876_);
lean_dec(v_a_870_);
v_snd_877_ = lean_ctor_get(v_fst_874_, 1);
v_isSharedCheck_887_ = !lean_is_exclusive(v_fst_874_);
if (v_isSharedCheck_887_ == 0)
{
lean_object* v_unused_888_; 
v_unused_888_ = lean_ctor_get(v_fst_874_, 0);
lean_dec(v_unused_888_);
v___x_879_ = v_fst_874_;
v_isShared_880_ = v_isSharedCheck_887_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_snd_877_);
lean_dec(v_fst_874_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_887_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_882_; 
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 1, v_snd_876_);
lean_ctor_set(v___x_879_, 0, v_snd_877_);
v___x_882_ = v___x_879_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v_snd_877_);
lean_ctor_set(v_reuseFailAlloc_886_, 1, v_snd_876_);
v___x_882_ = v_reuseFailAlloc_886_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
lean_object* v___x_884_; 
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 0, v___x_882_);
v___x_884_ = v___x_872_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v___x_882_);
v___x_884_ = v_reuseFailAlloc_885_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
return v___x_884_;
}
}
}
}
}
}
else
{
lean_object* v_a_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_899_; 
v_a_892_ = lean_ctor_get(v___x_869_, 0);
v_isSharedCheck_899_ = !lean_is_exclusive(v___x_869_);
if (v_isSharedCheck_899_ == 0)
{
v___x_894_ = v___x_869_;
v_isShared_895_ = v_isSharedCheck_899_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_a_892_);
lean_dec(v___x_869_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_899_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_897_; 
if (v_isShared_895_ == 0)
{
v___x_897_ = v___x_894_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_a_892_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
return v___x_897_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_910_; 
v_a_903_ = lean_ctor_get(v___x_854_, 0);
v_isSharedCheck_910_ = !lean_is_exclusive(v___x_854_);
if (v_isSharedCheck_910_ == 0)
{
v___x_905_ = v___x_854_;
v_isShared_906_ = v_isSharedCheck_910_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_a_903_);
lean_dec(v___x_854_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_910_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v___x_908_; 
if (v_isShared_906_ == 0)
{
v___x_908_ = v___x_905_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v_a_903_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
}
v___jp_847_:
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v_b_848_);
lean_ctor_set(v___x_850_, 1, v___y_849_);
v___x_851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
return v___x_851_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0___boxed(lean_object* v_t_911_, lean_object* v_init_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v_t_911_, v_init_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec(v___y_921_);
lean_dec_ref(v___y_920_);
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec(v___y_915_);
lean_dec(v___y_914_);
lean_dec_ref(v_t_911_);
return v_res_925_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(lean_object* v_xs_926_, lean_object* v_i_927_){
_start:
{
lean_object* v_size_928_; uint8_t v___x_929_; 
v_size_928_ = lean_ctor_get(v_xs_926_, 2);
v___x_929_ = lean_nat_dec_lt(v_i_927_, v_size_928_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0___boxed(lean_object* v_xs_930_, lean_object* v_i_931_){
_start:
{
uint8_t v_res_932_; lean_object* v_r_933_; 
v_res_932_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_xs_930_, v_i_931_);
lean_dec(v_i_931_);
lean_dec_ref(v_xs_930_);
v_r_933_ = lean_box(v_res_932_);
return v_r_933_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l_Lean_instInhabitedPersistentArray_default___redArg();
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(lean_object* v_a_935_, lean_object* v___x_936_, lean_object* v_range_937_, lean_object* v_b_938_, lean_object* v_i_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v_stop_952_; lean_object* v_step_953_; uint8_t v___x_954_; 
v_stop_952_ = lean_ctor_get(v_range_937_, 1);
v_step_953_ = lean_ctor_get(v_range_937_, 2);
v___x_954_ = lean_nat_dec_lt(v_i_939_, v_stop_952_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; lean_object* v___x_956_; 
lean_dec(v_i_939_);
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v_b_938_);
lean_ctor_set(v___x_955_, 1, v___y_940_);
v___x_956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_956_, 0, v___x_955_);
return v___x_956_;
}
else
{
lean_object* v_dvds_957_; lean_object* v_lowers_958_; lean_object* v_uppers_959_; lean_object* v_penalties_960_; lean_object* v_size_961_; lean_object* v___x_962_; lean_object* v_snd_964_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___x_976_; lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___y_980_; lean_object* v___y_981_; lean_object* v___y_982_; lean_object* v___y_983_; lean_object* v___y_984_; lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v___y_987_; lean_object* v___y_988_; lean_object* v___y_989_; lean_object* v___x_997_; lean_object* v___y_999_; lean_object* v___y_1000_; lean_object* v___y_1001_; lean_object* v___y_1002_; lean_object* v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; lean_object* v___y_1009_; lean_object* v___y_1010_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1044_; lean_object* v___x_1064_; uint8_t v___x_1065_; 
v_dvds_957_ = lean_ctor_get(v_a_935_, 5);
v_lowers_958_ = lean_ctor_get(v_a_935_, 6);
v_uppers_959_ = lean_ctor_get(v_a_935_, 7);
v_penalties_960_ = lean_ctor_get(v_a_935_, 16);
v_size_961_ = lean_ctor_get(v___x_936_, 2);
v___x_962_ = lean_box(0);
v___x_976_ = lean_box(0);
v___x_997_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___closed__0);
v___x_1064_ = l_Lean_instInhabitedExpr;
v___x_1065_ = lean_nat_dec_lt(v_i_939_, v_size_961_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; 
v___x_1066_ = l_outOfBounds___redArg(v___x_1064_);
v___y_1044_ = v___x_1066_;
goto v___jp_1043_;
}
else
{
lean_object* v___x_1067_; 
v___x_1067_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1064_, v___x_936_, v_i_939_);
v___y_1044_ = v___x_1067_;
goto v___jp_1043_;
}
v___jp_963_:
{
lean_object* v___x_965_; 
v___x_965_ = lean_nat_add(v_i_939_, v_step_953_);
lean_dec(v_i_939_);
v_b_938_ = v___x_962_;
v_i_939_ = v___x_965_;
v___y_940_ = v_snd_964_;
goto _start;
}
v___jp_967_:
{
if (lean_obj_tag(v___y_969_) == 1)
{
lean_object* v_val_970_; lean_object* v_d_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v_a_974_; lean_object* v_snd_975_; 
v_val_970_ = lean_ctor_get(v___y_969_, 0);
lean_inc(v_val_970_);
lean_dec_ref_known(v___y_969_, 1);
v_d_971_ = lean_ctor_get(v_val_970_, 0);
lean_inc(v_d_971_);
lean_dec(v_val_970_);
v___x_972_ = lean_nat_abs(v_d_971_);
lean_dec(v_d_971_);
v___x_973_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_updateDvd___redArg(v___x_972_, v_i_939_, v___y_968_);
v_a_974_ = lean_ctor_get(v___x_973_, 0);
lean_inc(v_a_974_);
lean_dec_ref(v___x_973_);
v_snd_975_ = lean_ctor_get(v_a_974_, 1);
lean_inc(v_snd_975_);
lean_dec(v_a_974_);
v_snd_964_ = v_snd_975_;
goto v___jp_963_;
}
else
{
lean_dec(v___y_969_);
v_snd_964_ = v___y_968_;
goto v___jp_963_;
}
}
v___jp_977_:
{
lean_object* v___x_990_; 
v___x_990_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v___y_989_, v___x_962_, v___y_982_, v___y_980_, v___y_986_, v___y_985_, v___y_988_, v___y_979_, v___y_981_, v___y_987_, v___y_984_, v___y_983_, v___y_978_);
lean_dec_ref(v___y_989_);
if (lean_ptr_tag(v___x_990_) == 0)
{
lean_object* v_a_991_; lean_object* v_snd_992_; lean_object* v_size_993_; uint8_t v___x_994_; 
v_a_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_a_991_);
lean_dec_ref_known(v___x_990_, 1);
v_snd_992_ = lean_ctor_get(v_a_991_, 1);
lean_inc(v_snd_992_);
lean_dec(v_a_991_);
v_size_993_ = lean_ctor_get(v_dvds_957_, 2);
v___x_994_ = lean_nat_dec_lt(v_i_939_, v_size_993_);
if (v___x_994_ == 0)
{
lean_object* v___x_995_; 
v___x_995_ = l_outOfBounds___redArg(v___x_976_);
v___y_968_ = v_snd_992_;
v___y_969_ = v___x_995_;
goto v___jp_967_;
}
else
{
lean_object* v___x_996_; 
v___x_996_ = l_Lean_PersistentArray_get_x21___redArg(v___x_976_, v_dvds_957_, v_i_939_);
v___y_968_ = v_snd_992_;
v___y_969_ = v___x_996_;
goto v___jp_967_;
}
}
else
{
lean_dec(v_i_939_);
return v___x_990_;
}
}
v___jp_998_:
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0(v___y_1010_, v___x_962_, v___y_1008_, v___y_1001_, v___y_1006_, v___y_1005_, v___y_1009_, v___y_1000_, v___y_1002_, v___y_1007_, v___y_1004_, v___y_1003_, v___y_999_);
lean_dec_ref(v___y_1010_);
if (lean_ptr_tag(v___x_1011_) == 0)
{
lean_object* v_a_1012_; lean_object* v_snd_1013_; uint8_t v___x_1014_; 
v_a_1012_ = lean_ctor_get(v___x_1011_, 0);
lean_inc(v_a_1012_);
lean_dec_ref_known(v___x_1011_, 1);
v_snd_1013_ = lean_ctor_get(v_a_1012_, 1);
lean_inc(v_snd_1013_);
lean_dec(v_a_1012_);
v___x_1014_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_uppers_959_, v_i_939_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; 
v___x_1015_ = l_outOfBounds___redArg(v___x_997_);
v___y_978_ = v___y_999_;
v___y_979_ = v___y_1000_;
v___y_980_ = v___y_1001_;
v___y_981_ = v___y_1002_;
v___y_982_ = v_snd_1013_;
v___y_983_ = v___y_1003_;
v___y_984_ = v___y_1004_;
v___y_985_ = v___y_1005_;
v___y_986_ = v___y_1006_;
v___y_987_ = v___y_1007_;
v___y_988_ = v___y_1009_;
v___y_989_ = v___x_1015_;
goto v___jp_977_;
}
else
{
lean_object* v___x_1016_; 
v___x_1016_ = l_Lean_PersistentArray_get_x21___redArg(v___x_997_, v_uppers_959_, v_i_939_);
v___y_978_ = v___y_999_;
v___y_979_ = v___y_1000_;
v___y_980_ = v___y_1001_;
v___y_981_ = v___y_1002_;
v___y_982_ = v_snd_1013_;
v___y_983_ = v___y_1003_;
v___y_984_ = v___y_1004_;
v___y_985_ = v___y_1005_;
v___y_986_ = v___y_1006_;
v___y_987_ = v___y_1007_;
v___y_988_ = v___y_1009_;
v___y_989_ = v___x_1016_;
goto v___jp_977_;
}
}
else
{
lean_dec(v_i_939_);
return v___x_1011_;
}
}
v___jp_1017_:
{
lean_object* v___x_1029_; 
v___x_1029_ = l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(v_i_939_, v___y_1019_, v___y_1027_);
if (lean_ptr_tag(v___x_1029_) == 0)
{
lean_object* v_a_1030_; uint8_t v___x_1031_; 
v_a_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_a_1030_);
lean_dec_ref_known(v___x_1029_, 1);
v___x_1031_ = lean_unbox(v_a_1030_);
lean_dec(v_a_1030_);
if (v___x_1031_ == 0)
{
uint8_t v___x_1032_; 
v___x_1032_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___lam__0(v_lowers_958_, v_i_939_);
if (v___x_1032_ == 0)
{
lean_object* v___x_1033_; 
v___x_1033_ = l_outOfBounds___redArg(v___x_997_);
v___y_999_ = v___y_1028_;
v___y_1000_ = v___y_1023_;
v___y_1001_ = v___y_1019_;
v___y_1002_ = v___y_1024_;
v___y_1003_ = v___y_1027_;
v___y_1004_ = v___y_1026_;
v___y_1005_ = v___y_1021_;
v___y_1006_ = v___y_1020_;
v___y_1007_ = v___y_1025_;
v___y_1008_ = v___y_1018_;
v___y_1009_ = v___y_1022_;
v___y_1010_ = v___x_1033_;
goto v___jp_998_;
}
else
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Lean_PersistentArray_get_x21___redArg(v___x_997_, v_lowers_958_, v_i_939_);
v___y_999_ = v___y_1028_;
v___y_1000_ = v___y_1023_;
v___y_1001_ = v___y_1019_;
v___y_1002_ = v___y_1024_;
v___y_1003_ = v___y_1027_;
v___y_1004_ = v___y_1026_;
v___y_1005_ = v___y_1021_;
v___y_1006_ = v___y_1020_;
v___y_1007_ = v___y_1025_;
v___y_1008_ = v___y_1018_;
v___y_1009_ = v___y_1022_;
v___y_1010_ = v___x_1034_;
goto v___jp_998_;
}
}
else
{
v_snd_964_ = v___y_1018_;
goto v___jp_963_;
}
}
else
{
lean_object* v_a_1035_; lean_object* v___x_1037_; uint8_t v_isShared_1038_; uint8_t v_isSharedCheck_1042_; 
lean_dec_ref(v___y_1018_);
lean_dec(v_i_939_);
v_a_1035_ = lean_ctor_get(v___x_1029_, 0);
v_isSharedCheck_1042_ = !lean_is_exclusive(v___x_1029_);
if (v_isSharedCheck_1042_ == 0)
{
v___x_1037_ = v___x_1029_;
v_isShared_1038_ = v_isSharedCheck_1042_;
goto v_resetjp_1036_;
}
else
{
lean_inc(v_a_1035_);
lean_dec(v___x_1029_);
v___x_1037_ = lean_box(0);
v_isShared_1038_ = v_isSharedCheck_1042_;
goto v_resetjp_1036_;
}
v_resetjp_1036_:
{
lean_object* v___x_1040_; 
if (v_isShared_1038_ == 0)
{
v___x_1040_ = v___x_1037_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1041_; 
v_reuseFailAlloc_1041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1041_, 0, v_a_1035_);
v___x_1040_ = v_reuseFailAlloc_1041_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
return v___x_1040_;
}
}
}
}
v___jp_1043_:
{
lean_object* v___x_1045_; 
v___x_1045_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_penalties_960_, v___y_1044_);
lean_dec_ref(v___y_1044_);
if (lean_obj_tag(v___x_1045_) == 1)
{
lean_object* v_val_1046_; lean_object* v___x_1047_; uint8_t v___x_1048_; 
v_val_1046_ = lean_ctor_get(v___x_1045_, 0);
lean_inc(v_val_1046_);
lean_dec_ref_known(v___x_1045_, 1);
v___x_1047_ = lean_array_get_size(v___y_940_);
v___x_1048_ = lean_nat_dec_lt(v_i_939_, v___x_1047_);
if (v___x_1048_ == 0)
{
lean_dec(v_val_1046_);
v___y_1018_ = v___y_940_;
v___y_1019_ = v___y_941_;
v___y_1020_ = v___y_942_;
v___y_1021_ = v___y_943_;
v___y_1022_ = v___y_944_;
v___y_1023_ = v___y_945_;
v___y_1024_ = v___y_946_;
v___y_1025_ = v___y_947_;
v___y_1026_ = v___y_948_;
v___y_1027_ = v___y_949_;
v___y_1028_ = v___y_950_;
goto v___jp_1017_;
}
else
{
lean_object* v_v_1049_; lean_object* v_maxLowerCoeff_1050_; lean_object* v_maxUpperCoeff_1051_; lean_object* v_maxDvdCoeff_1052_; lean_object* v_minCoeff_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1062_; 
v_v_1049_ = lean_array_fget(v___y_940_, v_i_939_);
v_maxLowerCoeff_1050_ = lean_ctor_get(v_v_1049_, 0);
v_maxUpperCoeff_1051_ = lean_ctor_get(v_v_1049_, 1);
v_maxDvdCoeff_1052_ = lean_ctor_get(v_v_1049_, 2);
v_minCoeff_1053_ = lean_ctor_get(v_v_1049_, 3);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_v_1049_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; 
v_unused_1063_ = lean_ctor_get(v_v_1049_, 4);
lean_dec(v_unused_1063_);
v___x_1055_ = v_v_1049_;
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_minCoeff_1053_);
lean_inc(v_maxDvdCoeff_1052_);
lean_inc(v_maxUpperCoeff_1051_);
lean_inc(v_maxLowerCoeff_1050_);
lean_dec(v_v_1049_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v_xs_x27_1057_; lean_object* v___x_1059_; 
v_xs_x27_1057_ = lean_array_fset(v___y_940_, v_i_939_, v___x_962_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 4, v_val_1046_);
v___x_1059_ = v___x_1055_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_maxLowerCoeff_1050_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_maxUpperCoeff_1051_);
lean_ctor_set(v_reuseFailAlloc_1061_, 2, v_maxDvdCoeff_1052_);
lean_ctor_set(v_reuseFailAlloc_1061_, 3, v_minCoeff_1053_);
lean_ctor_set(v_reuseFailAlloc_1061_, 4, v_val_1046_);
v___x_1059_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1060_; 
v___x_1060_ = lean_array_fset(v_xs_x27_1057_, v_i_939_, v___x_1059_);
v___y_1018_ = v___x_1060_;
v___y_1019_ = v___y_941_;
v___y_1020_ = v___y_942_;
v___y_1021_ = v___y_943_;
v___y_1022_ = v___y_944_;
v___y_1023_ = v___y_945_;
v___y_1024_ = v___y_946_;
v___y_1025_ = v___y_947_;
v___y_1026_ = v___y_948_;
v___y_1027_ = v___y_949_;
v___y_1028_ = v___y_950_;
goto v___jp_1017_;
}
}
}
}
else
{
lean_dec(v___x_1045_);
v___y_1018_ = v___y_940_;
v___y_1019_ = v___y_941_;
v___y_1020_ = v___y_942_;
v___y_1021_ = v___y_943_;
v___y_1022_ = v___y_944_;
v___y_1023_ = v___y_945_;
v___y_1024_ = v___y_946_;
v___y_1025_ = v___y_947_;
v___y_1026_ = v___y_948_;
v___y_1027_ = v___y_949_;
v___y_1028_ = v___y_950_;
goto v___jp_1017_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_a_1068_ = _args[0];
lean_object* v___x_1069_ = _args[1];
lean_object* v_range_1070_ = _args[2];
lean_object* v_b_1071_ = _args[3];
lean_object* v_i_1072_ = _args[4];
lean_object* v___y_1073_ = _args[5];
lean_object* v___y_1074_ = _args[6];
lean_object* v___y_1075_ = _args[7];
lean_object* v___y_1076_ = _args[8];
lean_object* v___y_1077_ = _args[9];
lean_object* v___y_1078_ = _args[10];
lean_object* v___y_1079_ = _args[11];
lean_object* v___y_1080_ = _args[12];
lean_object* v___y_1081_ = _args[13];
lean_object* v___y_1082_ = _args[14];
lean_object* v___y_1083_ = _args[15];
lean_object* v___y_1084_ = _args[16];
_start:
{
lean_object* v_res_1085_; 
v_res_1085_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_1068_, v___x_1069_, v_range_1070_, v_b_1071_, v_i_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1080_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec(v___y_1074_);
lean_dec_ref(v_range_1070_);
lean_dec_ref(v___x_1069_);
lean_dec_ref(v_a_1068_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v___x_1098_; 
v___x_1098_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1087_, v_a_1095_);
if (lean_ptr_tag(v___x_1098_) == 0)
{
lean_object* v_a_1099_; lean_object* v_vars_1100_; lean_object* v_size_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v_a_1099_ = lean_ctor_get(v___x_1098_, 0);
lean_inc(v_a_1099_);
lean_dec_ref_known(v___x_1098_, 1);
v_vars_1100_ = lean_ctor_get(v_a_1099_, 0);
lean_inc_ref(v_vars_1100_);
v_size_1101_ = lean_ctor_get(v_vars_1100_, 2);
v___x_1102_ = lean_unsigned_to_nat(0u);
v___x_1103_ = lean_unsigned_to_nat(1u);
lean_inc(v_size_1101_);
v___x_1104_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1104_, 0, v___x_1102_);
lean_ctor_set(v___x_1104_, 1, v_size_1101_);
lean_ctor_set(v___x_1104_, 2, v___x_1103_);
v___x_1105_ = lean_box(0);
v___x_1106_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_1099_, v_vars_1100_, v___x_1104_, v___x_1105_, v___x_1102_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_);
lean_dec_ref_known(v___x_1104_, 3);
lean_dec_ref(v_vars_1100_);
lean_dec(v_a_1099_);
if (lean_ptr_tag(v___x_1106_) == 0)
{
lean_object* v_a_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1123_; 
v_a_1107_ = lean_ctor_get(v___x_1106_, 0);
v_isSharedCheck_1123_ = !lean_is_exclusive(v___x_1106_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1109_ = v___x_1106_;
v_isShared_1110_ = v_isSharedCheck_1123_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_a_1107_);
lean_dec(v___x_1106_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1123_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v_snd_1111_; lean_object* v___x_1113_; uint8_t v_isShared_1114_; uint8_t v_isSharedCheck_1121_; 
v_snd_1111_ = lean_ctor_get(v_a_1107_, 1);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_a_1107_);
if (v_isSharedCheck_1121_ == 0)
{
lean_object* v_unused_1122_; 
v_unused_1122_ = lean_ctor_get(v_a_1107_, 0);
lean_dec(v_unused_1122_);
v___x_1113_ = v_a_1107_;
v_isShared_1114_ = v_isSharedCheck_1121_;
goto v_resetjp_1112_;
}
else
{
lean_inc(v_snd_1111_);
lean_dec(v_a_1107_);
v___x_1113_ = lean_box(0);
v_isShared_1114_ = v_isSharedCheck_1121_;
goto v_resetjp_1112_;
}
v_resetjp_1112_:
{
lean_object* v___x_1116_; 
if (v_isShared_1114_ == 0)
{
lean_ctor_set(v___x_1113_, 0, v___x_1105_);
v___x_1116_ = v___x_1113_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v___x_1105_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v_snd_1111_);
v___x_1116_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
lean_object* v___x_1118_; 
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 0, v___x_1116_);
v___x_1118_ = v___x_1109_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v___x_1116_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
}
else
{
return v___x_1106_;
}
}
else
{
lean_object* v_a_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1131_; 
lean_dec_ref(v_a_1086_);
v_a_1124_ = lean_ctor_get(v___x_1098_, 0);
v_isSharedCheck_1131_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1126_ = v___x_1098_;
v_isShared_1127_ = v_isSharedCheck_1131_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_a_1124_);
lean_dec(v___x_1098_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1131_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1129_; 
if (v_isShared_1127_ == 0)
{
v___x_1129_ = v___x_1126_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v_a_1124_);
v___x_1129_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
return v___x_1129_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go___boxed(lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_);
lean_dec(v_a_1142_);
lean_dec_ref(v_a_1141_);
lean_dec(v_a_1140_);
lean_dec_ref(v_a_1139_);
lean_dec(v_a_1138_);
lean_dec_ref(v_a_1137_);
lean_dec(v_a_1136_);
lean_dec_ref(v_a_1135_);
lean_dec(v_a_1134_);
lean_dec(v_a_1133_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(lean_object* v_00_u03b2_1145_, lean_object* v_x_1146_, lean_object* v_x_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___redArg(v_x_1146_, v_x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1___boxed(lean_object* v_00_u03b2_1149_, lean_object* v_x_1150_, lean_object* v_x_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1(v_00_u03b2_1149_, v_x_1150_, v_x_1151_);
lean_dec_ref(v_x_1151_);
lean_dec_ref(v_x_1150_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(lean_object* v_a_1153_, lean_object* v___x_1154_, lean_object* v_range_1155_, lean_object* v_b_1156_, lean_object* v_i_1157_, lean_object* v_hs_1158_, lean_object* v_hl_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___redArg(v_a_1153_, v___x_1154_, v_range_1155_, v_b_1156_, v_i_1157_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2___boxed(lean_object** _args){
lean_object* v_a_1173_ = _args[0];
lean_object* v___x_1174_ = _args[1];
lean_object* v_range_1175_ = _args[2];
lean_object* v_b_1176_ = _args[3];
lean_object* v_i_1177_ = _args[4];
lean_object* v_hs_1178_ = _args[5];
lean_object* v_hl_1179_ = _args[6];
lean_object* v___y_1180_ = _args[7];
lean_object* v___y_1181_ = _args[8];
lean_object* v___y_1182_ = _args[9];
lean_object* v___y_1183_ = _args[10];
lean_object* v___y_1184_ = _args[11];
lean_object* v___y_1185_ = _args[12];
lean_object* v___y_1186_ = _args[13];
lean_object* v___y_1187_ = _args[14];
lean_object* v___y_1188_ = _args[15];
lean_object* v___y_1189_ = _args[16];
lean_object* v___y_1190_ = _args[17];
lean_object* v___y_1191_ = _args[18];
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__2(v_a_1173_, v___x_1174_, v_range_1175_, v_b_1176_, v_i_1177_, v_hs_1178_, v_hl_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v_range_1175_);
lean_dec_ref(v___x_1174_);
lean_dec_ref(v_a_1173_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(lean_object* v_00_u03b2_1193_, lean_object* v_x_1194_, size_t v_x_1195_, lean_object* v_x_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___redArg(v_x_1194_, v_x_1195_, v_x_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1198_, lean_object* v_x_1199_, lean_object* v_x_1200_, lean_object* v_x_1201_){
_start:
{
size_t v_x_32144__boxed_1202_; lean_object* v_res_1203_; 
v_x_32144__boxed_1202_ = lean_unbox_usize(v_x_1200_);
lean_dec(v_x_1200_);
v_res_1203_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3(v_00_u03b2_1198_, v_x_1199_, v_x_32144__boxed_1202_, v_x_1201_);
lean_dec_ref(v_x_1201_);
lean_dec_ref(v_x_1199_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(lean_object* v_as_1204_, size_t v_sz_1205_, size_t v_i_1206_, lean_object* v_b_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
lean_object* v___x_1220_; 
v___x_1220_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___redArg(v_as_1204_, v_sz_1205_, v_i_1206_, v_b_1207_, v___y_1208_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4___boxed(lean_object* v_as_1221_, lean_object* v_sz_1222_, lean_object* v_i_1223_, lean_object* v_b_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
size_t v_sz_boxed_1237_; size_t v_i_boxed_1238_; lean_object* v_res_1239_; 
v_sz_boxed_1237_ = lean_unbox_usize(v_sz_1222_);
lean_dec(v_sz_1222_);
v_i_boxed_1238_ = lean_unbox_usize(v_i_1223_);
lean_dec(v_i_1223_);
v_res_1239_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__1_spec__4(v_as_1221_, v_sz_boxed_1237_, v_i_boxed_1238_, v_b_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec_ref(v_as_1221_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(lean_object* v_00_u03b2_1240_, lean_object* v_keys_1241_, lean_object* v_vals_1242_, lean_object* v_heq_1243_, lean_object* v_i_1244_, lean_object* v_k_1245_){
_start:
{
lean_object* v___x_1246_; 
v___x_1246_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___redArg(v_keys_1241_, v_vals_1242_, v_i_1244_, v_k_1245_);
return v___x_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7___boxed(lean_object* v_00_u03b2_1247_, lean_object* v_keys_1248_, lean_object* v_vals_1249_, lean_object* v_heq_1250_, lean_object* v_i_1251_, lean_object* v_k_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__1_spec__3_spec__7(v_00_u03b2_1247_, v_keys_1248_, v_vals_1249_, v_heq_1250_, v_i_1251_, v_k_1252_);
lean_dec_ref(v_k_1252_);
lean_dec_ref(v_vals_1249_);
lean_dec_ref(v_keys_1248_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(lean_object* v_as_1254_, size_t v_sz_1255_, size_t v_i_1256_, lean_object* v_b_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___redArg(v_as_1254_, v_sz_1255_, v_i_1256_, v_b_1257_, v___y_1258_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_as_1271_, lean_object* v_sz_1272_, lean_object* v_i_1273_, lean_object* v_b_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
size_t v_sz_boxed_1287_; size_t v_i_boxed_1288_; lean_object* v_res_1289_; 
v_sz_boxed_1287_ = lean_unbox_usize(v_sz_1272_);
lean_dec(v_sz_1272_);
v_i_boxed_1288_ = lean_unbox_usize(v_i_1273_);
lean_dec(v_i_1273_);
v_res_1289_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go_spec__0_spec__0_spec__2_spec__5(v_as_1271_, v_sz_boxed_1287_, v_i_boxed_1288_, v_b_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec(v___y_1276_);
lean_dec_ref(v_as_1271_);
return v_res_1289_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1290_, v_a_1298_);
if (lean_ptr_tag(v___x_1301_) == 0)
{
lean_object* v_a_1302_; lean_object* v_vars_1303_; lean_object* v_size_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; 
v_a_1302_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1302_);
lean_dec_ref_known(v___x_1301_, 1);
v_vars_1303_ = lean_ctor_get(v_a_1302_, 0);
lean_inc_ref(v_vars_1303_);
lean_dec(v_a_1302_);
v_size_1304_ = lean_ctor_get(v_vars_1303_, 2);
lean_inc(v_size_1304_);
lean_dec_ref(v_vars_1303_);
v___x_1305_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default___closed__0));
v___x_1306_ = lean_mk_array(v_size_1304_, v___x_1305_);
v___x_1307_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo_go(v___x_1306_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
if (lean_ptr_tag(v___x_1307_) == 0)
{
lean_object* v_a_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1316_; 
v_a_1308_ = lean_ctor_get(v___x_1307_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1310_ = v___x_1307_;
v_isShared_1311_ = v_isSharedCheck_1316_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_a_1308_);
lean_dec(v___x_1307_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1316_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_snd_1312_; lean_object* v___x_1314_; 
v_snd_1312_ = lean_ctor_get(v_a_1308_, 1);
lean_inc(v_snd_1312_);
lean_dec(v_a_1308_);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 0, v_snd_1312_);
v___x_1314_ = v___x_1310_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v_snd_1312_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
else
{
lean_object* v_a_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1324_; 
v_a_1317_ = lean_ctor_get(v___x_1307_, 0);
v_isSharedCheck_1324_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1319_ = v___x_1307_;
v_isShared_1320_ = v_isSharedCheck_1324_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_a_1317_);
lean_dec(v___x_1307_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1324_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
lean_object* v___x_1322_; 
if (v_isShared_1320_ == 0)
{
v___x_1322_ = v___x_1319_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_a_1317_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
return v___x_1322_;
}
}
}
}
else
{
lean_object* v_a_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1332_; 
v_a_1325_ = lean_ctor_get(v___x_1301_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___x_1301_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1327_ = v___x_1301_;
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_a_1325_);
lean_dec(v___x_1301_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1332_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v___x_1330_; 
if (v_isShared_1328_ == 0)
{
v___x_1330_ = v___x_1327_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_a_1325_);
v___x_1330_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
return v___x_1330_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo___boxed(lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_);
lean_dec(v_a_1342_);
lean_dec_ref(v_a_1341_);
lean_dec(v_a_1340_);
lean_dec_ref(v_a_1339_);
lean_dec(v_a_1338_);
lean_dec_ref(v_a_1337_);
lean_dec(v_a_1336_);
lean_dec_ref(v_a_1335_);
lean_dec(v_a_1334_);
lean_dec(v_a_1333_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(lean_object* v_info_1345_){
_start:
{
lean_object* v_maxLowerCoeff_1346_; lean_object* v_maxUpperCoeff_1347_; lean_object* v_maxDvdCoeff_1348_; lean_object* v___y_1350_; uint8_t v___x_1352_; 
v_maxLowerCoeff_1346_ = lean_ctor_get(v_info_1345_, 0);
v_maxUpperCoeff_1347_ = lean_ctor_get(v_info_1345_, 1);
v_maxDvdCoeff_1348_ = lean_ctor_get(v_info_1345_, 2);
v___x_1352_ = lean_nat_dec_le(v_maxLowerCoeff_1346_, v_maxUpperCoeff_1347_);
if (v___x_1352_ == 0)
{
v___y_1350_ = v_maxUpperCoeff_1347_;
goto v___jp_1349_;
}
else
{
v___y_1350_ = v_maxLowerCoeff_1346_;
goto v___jp_1349_;
}
v___jp_1349_:
{
uint8_t v___x_1351_; 
v___x_1351_ = lean_nat_dec_le(v_maxDvdCoeff_1348_, v___y_1350_);
if (v___x_1351_ == 0)
{
lean_inc(v_maxDvdCoeff_1348_);
return v_maxDvdCoeff_1348_;
}
else
{
lean_inc(v___y_1350_);
return v___y_1350_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081___boxed(lean_object* v_info_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v_info_1353_);
lean_dec_ref(v_info_1353_);
return v_res_1354_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(lean_object* v_infos_1355_, lean_object* v_x_1356_, lean_object* v_y_1357_){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; uint8_t v___x_1363_; 
v___x_1358_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1359_ = lean_array_get_borrowed(v___x_1358_, v_infos_1355_, v_x_1356_);
v___x_1360_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_1359_);
v___x_1361_ = lean_array_get_borrowed(v___x_1358_, v_infos_1355_, v_y_1357_);
v___x_1362_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_1361_);
v___x_1363_ = lean_nat_dec_lt(v___x_1360_, v___x_1362_);
if (v___x_1363_ == 0)
{
uint8_t v___x_1364_; 
v___x_1364_ = lean_nat_dec_eq(v___x_1360_, v___x_1362_);
lean_dec(v___x_1362_);
lean_dec(v___x_1360_);
if (v___x_1364_ == 0)
{
uint8_t v___x_1365_; 
v___x_1365_ = 0;
return v___x_1365_;
}
else
{
uint8_t v___x_1366_; 
v___x_1366_ = 1;
return v___x_1366_;
}
}
else
{
uint8_t v___x_1367_; 
lean_dec(v___x_1362_);
lean_dec(v___x_1360_);
v___x_1367_ = 2;
return v___x_1367_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081___boxed(lean_object* v_infos_1368_, lean_object* v_x_1369_, lean_object* v_y_1370_){
_start:
{
uint8_t v_res_1371_; lean_object* v_r_1372_; 
v_res_1371_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(v_infos_1368_, v_x_1369_, v_y_1370_);
lean_dec(v_y_1370_);
lean_dec(v_x_1369_);
lean_dec_ref(v_infos_1368_);
v_r_1372_ = lean_box(v_res_1371_);
return v_r_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(lean_object* v_info_1373_){
_start:
{
lean_object* v_maxLowerCoeff_1374_; lean_object* v_maxUpperCoeff_1375_; lean_object* v_maxDvdCoeff_1376_; lean_object* v___y_1378_; uint8_t v___x_1380_; 
v_maxLowerCoeff_1374_ = lean_ctor_get(v_info_1373_, 0);
v_maxUpperCoeff_1375_ = lean_ctor_get(v_info_1373_, 1);
v_maxDvdCoeff_1376_ = lean_ctor_get(v_info_1373_, 2);
v___x_1380_ = lean_nat_dec_le(v_maxLowerCoeff_1374_, v_maxUpperCoeff_1375_);
if (v___x_1380_ == 0)
{
v___y_1378_ = v_maxLowerCoeff_1374_;
goto v___jp_1377_;
}
else
{
v___y_1378_ = v_maxUpperCoeff_1375_;
goto v___jp_1377_;
}
v___jp_1377_:
{
uint8_t v___x_1379_; 
v___x_1379_ = lean_nat_dec_le(v_maxDvdCoeff_1376_, v___y_1378_);
if (v___x_1379_ == 0)
{
lean_inc(v_maxDvdCoeff_1376_);
return v_maxDvdCoeff_1376_;
}
else
{
lean_inc(v___y_1378_);
return v___y_1378_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082___boxed(lean_object* v_info_1381_){
_start:
{
lean_object* v_res_1382_; 
v_res_1382_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v_info_1381_);
lean_dec_ref(v_info_1381_);
return v_res_1382_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(lean_object* v_infos_1383_, lean_object* v_x_1384_, lean_object* v_y_1385_){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; uint8_t v___x_1391_; 
v___x_1386_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1387_ = lean_array_get_borrowed(v___x_1386_, v_infos_1383_, v_x_1384_);
v___x_1388_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v___x_1387_);
v___x_1389_ = lean_array_get_borrowed(v___x_1386_, v_infos_1383_, v_y_1385_);
v___x_1390_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2082(v___x_1389_);
v___x_1391_ = lean_nat_dec_lt(v___x_1388_, v___x_1390_);
if (v___x_1391_ == 0)
{
uint8_t v___x_1392_; 
v___x_1392_ = lean_nat_dec_eq(v___x_1388_, v___x_1390_);
lean_dec(v___x_1390_);
lean_dec(v___x_1388_);
if (v___x_1392_ == 0)
{
uint8_t v___x_1393_; 
v___x_1393_ = 0;
return v___x_1393_;
}
else
{
uint8_t v___x_1394_; 
v___x_1394_ = 1;
return v___x_1394_;
}
}
else
{
uint8_t v___x_1395_; 
lean_dec(v___x_1390_);
lean_dec(v___x_1388_);
v___x_1395_ = 2;
return v___x_1395_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082___boxed(lean_object* v_infos_1396_, lean_object* v_x_1397_, lean_object* v_y_1398_){
_start:
{
uint8_t v_res_1399_; lean_object* v_r_1400_; 
v_res_1399_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(v_infos_1396_, v_x_1397_, v_y_1398_);
lean_dec(v_y_1398_);
lean_dec(v_x_1397_);
lean_dec_ref(v_infos_1396_);
v_r_1400_ = lean_box(v_res_1399_);
return v_r_1400_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(lean_object* v_infos_1401_, lean_object* v_x_1402_, lean_object* v_y_1403_){
_start:
{
lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v_minCoeff_1406_; lean_object* v___x_1407_; lean_object* v_minCoeff_1408_; uint8_t v___x_1409_; 
v___x_1404_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1405_ = lean_array_get_borrowed(v___x_1404_, v_infos_1401_, v_x_1402_);
v_minCoeff_1406_ = lean_ctor_get(v___x_1405_, 3);
v___x_1407_ = lean_array_get_borrowed(v___x_1404_, v_infos_1401_, v_y_1403_);
v_minCoeff_1408_ = lean_ctor_get(v___x_1407_, 3);
v___x_1409_ = lean_nat_dec_lt(v_minCoeff_1406_, v_minCoeff_1408_);
if (v___x_1409_ == 0)
{
uint8_t v___x_1410_; 
v___x_1410_ = lean_nat_dec_eq(v_minCoeff_1406_, v_minCoeff_1408_);
if (v___x_1410_ == 0)
{
uint8_t v___x_1411_; 
v___x_1411_ = 0;
return v___x_1411_;
}
else
{
uint8_t v___x_1412_; 
v___x_1412_ = 1;
return v___x_1412_;
}
}
else
{
uint8_t v___x_1413_; 
v___x_1413_ = 2;
return v___x_1413_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083___boxed(lean_object* v_infos_1414_, lean_object* v_x_1415_, lean_object* v_y_1416_){
_start:
{
uint8_t v_res_1417_; lean_object* v_r_1418_; 
v_res_1417_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(v_infos_1414_, v_x_1415_, v_y_1416_);
lean_dec(v_y_1416_);
lean_dec(v_x_1415_);
lean_dec_ref(v_infos_1414_);
v_r_1418_ = lean_box(v_res_1417_);
return v_r_1418_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(lean_object* v_infos_1419_, lean_object* v_x_1420_, lean_object* v_y_1421_){
_start:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v_penalty_1424_; lean_object* v___x_1425_; lean_object* v_penalty_1426_; uint8_t v___x_1427_; 
v___x_1422_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_1423_ = lean_array_get_borrowed(v___x_1422_, v_infos_1419_, v_x_1420_);
v_penalty_1424_ = lean_ctor_get(v___x_1423_, 4);
v___x_1425_ = lean_array_get_borrowed(v___x_1422_, v_infos_1419_, v_y_1421_);
v_penalty_1426_ = lean_ctor_get(v___x_1425_, 4);
v___x_1427_ = lean_nat_dec_lt(v_penalty_1424_, v_penalty_1426_);
if (v___x_1427_ == 0)
{
uint8_t v___x_1428_; 
v___x_1428_ = lean_nat_dec_eq(v_penalty_1424_, v_penalty_1426_);
if (v___x_1428_ == 0)
{
uint8_t v___x_1429_; 
v___x_1429_ = 0;
return v___x_1429_;
}
else
{
uint8_t v___x_1430_; 
v___x_1430_ = 1;
return v___x_1430_;
}
}
else
{
uint8_t v___x_1431_; 
v___x_1431_ = 2;
return v___x_1431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty___boxed(lean_object* v_infos_1432_, lean_object* v_x_1433_, lean_object* v_y_1434_){
_start:
{
uint8_t v_res_1435_; lean_object* v_r_1436_; 
v_res_1435_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(v_infos_1432_, v_x_1433_, v_y_1434_);
lean_dec(v_y_1434_);
lean_dec(v_x_1433_);
lean_dec_ref(v_infos_1432_);
v_r_1436_ = lean_box(v_res_1435_);
return v_r_1436_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(lean_object* v_infos_1437_, lean_object* v_x_1438_, lean_object* v_y_1439_){
_start:
{
uint8_t v___y_1441_; uint8_t v___y_1447_; uint8_t v___y_1450_; uint8_t v___x_1452_; 
v___x_1452_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmpPenalty(v_infos_1437_, v_x_1438_, v_y_1439_);
if (v___x_1452_ == 1)
{
uint8_t v___x_1453_; 
v___x_1453_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2081(v_infos_1437_, v_x_1438_, v_y_1439_);
v___y_1450_ = v___x_1453_;
goto v___jp_1449_;
}
else
{
v___y_1450_ = v___x_1452_;
goto v___jp_1449_;
}
v___jp_1440_:
{
if (v___y_1441_ == 1)
{
uint8_t v___x_1442_; 
v___x_1442_ = lean_nat_dec_lt(v_x_1438_, v_y_1439_);
if (v___x_1442_ == 0)
{
uint8_t v___x_1443_; 
v___x_1443_ = lean_nat_dec_eq(v_x_1438_, v_y_1439_);
if (v___x_1443_ == 0)
{
uint8_t v___x_1444_; 
v___x_1444_ = 2;
return v___x_1444_;
}
else
{
return v___y_1441_;
}
}
else
{
uint8_t v___x_1445_; 
v___x_1445_ = 0;
return v___x_1445_;
}
}
else
{
return v___y_1441_;
}
}
v___jp_1446_:
{
if (v___y_1447_ == 1)
{
uint8_t v___x_1448_; 
v___x_1448_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2083(v_infos_1437_, v_x_1438_, v_y_1439_);
v___y_1441_ = v___x_1448_;
goto v___jp_1440_;
}
else
{
v___y_1441_ = v___y_1447_;
goto v___jp_1440_;
}
}
v___jp_1449_:
{
if (v___y_1450_ == 1)
{
uint8_t v___x_1451_; 
v___x_1451_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp_u2082(v_infos_1437_, v_x_1438_, v_y_1439_);
v___y_1447_ = v___x_1451_;
goto v___jp_1446_;
}
else
{
v___y_1447_ = v___y_1450_;
goto v___jp_1446_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp___boxed(lean_object* v_infos_1454_, lean_object* v_x_1455_, lean_object* v_y_1456_){
_start:
{
uint8_t v_res_1457_; lean_object* v_r_1458_; 
v_res_1457_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(v_infos_1454_, v_x_1455_, v_y_1456_);
lean_dec(v_y_1456_);
lean_dec(v_x_1455_);
lean_dec_ref(v_infos_1454_);
v_r_1458_ = lean_box(v_res_1457_);
return v_r_1458_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0(lean_object* v_infos_1459_, lean_object* v_x_1460_, lean_object* v_y_1461_){
_start:
{
uint8_t v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; uint8_t v___x_1466_; 
v___x_1462_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(v_infos_1459_, v_x_1460_, v_y_1461_);
v___x_1463_ = lean_box(v___x_1462_);
v___x_1464_ = lean_obj_tag_nat(v___x_1463_);
lean_dec(v___x_1463_);
v___x_1465_ = lean_unsigned_to_nat(0u);
v___x_1466_ = lean_nat_dec_eq(v___x_1464_, v___x_1465_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0___boxed(lean_object* v_infos_1467_, lean_object* v_x_1468_, lean_object* v_y_1469_){
_start:
{
uint8_t v_res_1470_; lean_object* v_r_1471_; 
v_res_1470_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0(v_infos_1467_, v_x_1468_, v_y_1469_);
lean_dec(v_y_1469_);
lean_dec(v_x_1468_);
lean_dec_ref(v_infos_1467_);
v_r_1471_ = lean_box(v_res_1470_);
return v_r_1471_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___redArg(lean_object* v_infos_1472_, lean_object* v_hi_1473_, lean_object* v_pivot_1474_, lean_object* v_as_1475_, lean_object* v_i_1476_, lean_object* v_k_1477_){
_start:
{
uint8_t v___x_1478_; 
v___x_1478_ = lean_nat_dec_lt(v_k_1477_, v_hi_1473_);
if (v___x_1478_ == 0)
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
lean_dec(v_k_1477_);
v___x_1479_ = lean_array_fswap(v_as_1475_, v_i_1476_, v_hi_1473_);
v___x_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1480_, 0, v_i_1476_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
return v___x_1480_;
}
else
{
lean_object* v___x_1481_; uint8_t v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; uint8_t v___x_1486_; 
v___x_1481_ = lean_array_fget_borrowed(v_as_1475_, v_k_1477_);
v___x_1482_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_cmp(v_infos_1472_, v___x_1481_, v_pivot_1474_);
v___x_1483_ = lean_box(v___x_1482_);
v___x_1484_ = lean_obj_tag_nat(v___x_1483_);
lean_dec(v___x_1483_);
v___x_1485_ = lean_unsigned_to_nat(0u);
v___x_1486_ = lean_nat_dec_eq(v___x_1484_, v___x_1485_);
if (v___x_1486_ == 0)
{
lean_object* v___x_1487_; lean_object* v___x_1488_; 
v___x_1487_ = lean_unsigned_to_nat(1u);
v___x_1488_ = lean_nat_add(v_k_1477_, v___x_1487_);
lean_dec(v_k_1477_);
v_k_1477_ = v___x_1488_;
goto _start;
}
else
{
lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1490_ = lean_array_fswap(v_as_1475_, v_i_1476_, v_k_1477_);
v___x_1491_ = lean_unsigned_to_nat(1u);
v___x_1492_ = lean_nat_add(v_i_1476_, v___x_1491_);
lean_dec(v_i_1476_);
v___x_1493_ = lean_nat_add(v_k_1477_, v___x_1491_);
lean_dec(v_k_1477_);
v_as_1475_ = v___x_1490_;
v_i_1476_ = v___x_1492_;
v_k_1477_ = v___x_1493_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___redArg___boxed(lean_object* v_infos_1495_, lean_object* v_hi_1496_, lean_object* v_pivot_1497_, lean_object* v_as_1498_, lean_object* v_i_1499_, lean_object* v_k_1500_){
_start:
{
lean_object* v_res_1501_; 
v_res_1501_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___redArg(v_infos_1495_, v_hi_1496_, v_pivot_1497_, v_as_1498_, v_i_1499_, v_k_1500_);
lean_dec(v_pivot_1497_);
lean_dec(v_hi_1496_);
lean_dec_ref(v_infos_1495_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(lean_object* v_infos_1502_, lean_object* v_n_1503_, lean_object* v_as_1504_, lean_object* v_lo_1505_, lean_object* v_hi_1506_){
_start:
{
lean_object* v___y_1508_; uint8_t v___x_1518_; 
v___x_1518_ = lean_nat_dec_lt(v_lo_1505_, v_hi_1506_);
if (v___x_1518_ == 0)
{
lean_dec(v_lo_1505_);
return v_as_1504_;
}
else
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v_mid_1521_; lean_object* v___y_1523_; lean_object* v___y_1529_; lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1519_ = lean_nat_add(v_lo_1505_, v_hi_1506_);
v___x_1520_ = lean_unsigned_to_nat(1u);
v_mid_1521_ = lean_nat_shiftr(v___x_1519_, v___x_1520_);
lean_dec(v___x_1519_);
v___x_1534_ = lean_array_fget_borrowed(v_as_1504_, v_mid_1521_);
v___x_1535_ = lean_array_fget_borrowed(v_as_1504_, v_lo_1505_);
v___x_1536_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0(v_infos_1502_, v___x_1534_, v___x_1535_);
if (v___x_1536_ == 0)
{
v___y_1529_ = v_as_1504_;
goto v___jp_1528_;
}
else
{
lean_object* v___x_1537_; 
v___x_1537_ = lean_array_fswap(v_as_1504_, v_lo_1505_, v_mid_1521_);
v___y_1529_ = v___x_1537_;
goto v___jp_1528_;
}
v___jp_1522_:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; uint8_t v___x_1526_; 
v___x_1524_ = lean_array_fget_borrowed(v___y_1523_, v_mid_1521_);
v___x_1525_ = lean_array_fget_borrowed(v___y_1523_, v_hi_1506_);
v___x_1526_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0(v_infos_1502_, v___x_1524_, v___x_1525_);
if (v___x_1526_ == 0)
{
lean_dec(v_mid_1521_);
v___y_1508_ = v___y_1523_;
goto v___jp_1507_;
}
else
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_array_fswap(v___y_1523_, v_mid_1521_, v_hi_1506_);
lean_dec(v_mid_1521_);
v___y_1508_ = v___x_1527_;
goto v___jp_1507_;
}
}
v___jp_1528_:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1530_ = lean_array_fget_borrowed(v___y_1529_, v_hi_1506_);
v___x_1531_ = lean_array_fget_borrowed(v___y_1529_, v_lo_1505_);
v___x_1532_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___lam__0(v_infos_1502_, v___x_1530_, v___x_1531_);
if (v___x_1532_ == 0)
{
v___y_1523_ = v___y_1529_;
goto v___jp_1522_;
}
else
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_array_fswap(v___y_1529_, v_lo_1505_, v_hi_1506_);
v___y_1523_ = v___x_1533_;
goto v___jp_1522_;
}
}
}
v___jp_1507_:
{
lean_object* v_pivot_1509_; lean_object* v___x_1510_; lean_object* v_fst_1511_; lean_object* v_snd_1512_; uint8_t v___x_1513_; 
v_pivot_1509_ = lean_array_fget(v___y_1508_, v_hi_1506_);
lean_inc_n(v_lo_1505_, 2);
v___x_1510_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___redArg(v_infos_1502_, v_hi_1506_, v_pivot_1509_, v___y_1508_, v_lo_1505_, v_lo_1505_);
lean_dec(v_pivot_1509_);
v_fst_1511_ = lean_ctor_get(v___x_1510_, 0);
lean_inc(v_fst_1511_);
v_snd_1512_ = lean_ctor_get(v___x_1510_, 1);
lean_inc(v_snd_1512_);
lean_dec_ref(v___x_1510_);
v___x_1513_ = lean_nat_dec_le(v_hi_1506_, v_fst_1511_);
if (v___x_1513_ == 0)
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1514_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1502_, v_n_1503_, v_snd_1512_, v_lo_1505_, v_fst_1511_);
v___x_1515_ = lean_unsigned_to_nat(1u);
v___x_1516_ = lean_nat_add(v_fst_1511_, v___x_1515_);
lean_dec(v_fst_1511_);
v_as_1504_ = v___x_1514_;
v_lo_1505_ = v___x_1516_;
goto _start;
}
else
{
lean_dec(v_fst_1511_);
lean_dec(v_lo_1505_);
return v_snd_1512_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg___boxed(lean_object* v_infos_1538_, lean_object* v_n_1539_, lean_object* v_as_1540_, lean_object* v_lo_1541_, lean_object* v_hi_1542_){
_start:
{
lean_object* v_res_1543_; 
v_res_1543_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1538_, v_n_1539_, v_as_1540_, v_lo_1541_, v_hi_1542_);
lean_dec(v_hi_1542_);
lean_dec(v_n_1539_);
lean_dec_ref(v_infos_1538_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(lean_object* v_infos_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_){
_start:
{
lean_object* v___x_1548_; 
v___x_1548_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1545_, v_a_1546_);
if (lean_ptr_tag(v___x_1548_) == 0)
{
lean_object* v_a_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1573_; 
v_a_1549_ = lean_ctor_get(v___x_1548_, 0);
v_isSharedCheck_1573_ = !lean_is_exclusive(v___x_1548_);
if (v_isSharedCheck_1573_ == 0)
{
v___x_1551_ = v___x_1548_;
v_isShared_1552_ = v_isSharedCheck_1573_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_a_1549_);
lean_dec(v___x_1548_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1573_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v_vars_1553_; lean_object* v_size_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___x_1564_; uint8_t v___x_1565_; 
v_vars_1553_ = lean_ctor_get(v_a_1549_, 0);
lean_inc_ref(v_vars_1553_);
lean_dec(v_a_1549_);
v_size_1554_ = lean_ctor_get(v_vars_1553_, 2);
lean_inc(v_size_1554_);
lean_dec_ref(v_vars_1553_);
v___x_1555_ = l_Array_range(v_size_1554_);
v___x_1556_ = lean_array_get_size(v___x_1555_);
v___x_1564_ = lean_unsigned_to_nat(0u);
v___x_1565_ = lean_nat_dec_eq(v___x_1556_, v___x_1564_);
if (v___x_1565_ == 0)
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___y_1569_; uint8_t v___x_1571_; 
v___x_1566_ = lean_unsigned_to_nat(1u);
v___x_1567_ = lean_nat_sub(v___x_1556_, v___x_1566_);
v___x_1571_ = lean_nat_dec_le(v___x_1564_, v___x_1567_);
if (v___x_1571_ == 0)
{
lean_inc(v___x_1567_);
v___y_1569_ = v___x_1567_;
goto v___jp_1568_;
}
else
{
v___y_1569_ = v___x_1564_;
goto v___jp_1568_;
}
v___jp_1568_:
{
uint8_t v___x_1570_; 
v___x_1570_ = lean_nat_dec_le(v___y_1569_, v___x_1567_);
if (v___x_1570_ == 0)
{
lean_dec(v___x_1567_);
lean_inc(v___y_1569_);
v___y_1558_ = v___y_1569_;
v___y_1559_ = v___y_1569_;
goto v___jp_1557_;
}
else
{
v___y_1558_ = v___y_1569_;
v___y_1559_ = v___x_1567_;
goto v___jp_1557_;
}
}
}
else
{
lean_object* v___x_1572_; 
lean_del_object(v___x_1551_);
v___x_1572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1555_);
return v___x_1572_;
}
v___jp_1557_:
{
lean_object* v___x_1560_; lean_object* v___x_1562_; 
v___x_1560_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1544_, v___x_1556_, v___x_1555_, v___y_1558_, v___y_1559_);
lean_dec(v___y_1559_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 0, v___x_1560_);
v___x_1562_ = v___x_1551_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1563_; 
v_reuseFailAlloc_1563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1563_, 0, v___x_1560_);
v___x_1562_ = v_reuseFailAlloc_1563_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
return v___x_1562_;
}
}
}
}
else
{
lean_object* v_a_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1581_; 
v_a_1574_ = lean_ctor_get(v___x_1548_, 0);
v_isSharedCheck_1581_ = !lean_is_exclusive(v___x_1548_);
if (v_isSharedCheck_1581_ == 0)
{
v___x_1576_ = v___x_1548_;
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_a_1574_);
lean_dec(v___x_1548_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1581_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1579_; 
if (v_isShared_1577_ == 0)
{
v___x_1579_ = v___x_1576_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_a_1574_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return v___x_1579_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg___boxed(lean_object* v_infos_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v_res_1586_; 
v_res_1586_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_infos_1582_, v_a_1583_, v_a_1584_);
lean_dec_ref(v_a_1584_);
lean_dec(v_a_1583_);
lean_dec_ref(v_infos_1582_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(lean_object* v_infos_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_){
_start:
{
lean_object* v___x_1599_; 
v___x_1599_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_infos_1587_, v_a_1588_, v_a_1596_);
return v___x_1599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___boxed(lean_object* v_infos_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_){
_start:
{
lean_object* v_res_1612_; 
v_res_1612_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars(v_infos_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_);
lean_dec(v_a_1610_);
lean_dec_ref(v_a_1609_);
lean_dec(v_a_1608_);
lean_dec_ref(v_a_1607_);
lean_dec(v_a_1606_);
lean_dec_ref(v_a_1605_);
lean_dec(v_a_1604_);
lean_dec_ref(v_a_1603_);
lean_dec(v_a_1602_);
lean_dec(v_a_1601_);
lean_dec_ref(v_infos_1600_);
return v_res_1612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(lean_object* v_infos_1613_, lean_object* v_n_1614_, lean_object* v_as_1615_, lean_object* v_lo_1616_, lean_object* v_hi_1617_, lean_object* v_w_1618_, lean_object* v_hlo_1619_, lean_object* v_hhi_1620_){
_start:
{
lean_object* v___x_1621_; 
v___x_1621_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___redArg(v_infos_1613_, v_n_1614_, v_as_1615_, v_lo_1616_, v_hi_1617_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0___boxed(lean_object* v_infos_1622_, lean_object* v_n_1623_, lean_object* v_as_1624_, lean_object* v_lo_1625_, lean_object* v_hi_1626_, lean_object* v_w_1627_, lean_object* v_hlo_1628_, lean_object* v_hhi_1629_){
_start:
{
lean_object* v_res_1630_; 
v_res_1630_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0(v_infos_1622_, v_n_1623_, v_as_1624_, v_lo_1625_, v_hi_1626_, v_w_1627_, v_hlo_1628_, v_hhi_1629_);
lean_dec(v_hi_1626_);
lean_dec(v_n_1623_);
lean_dec_ref(v_infos_1622_);
return v_res_1630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0(lean_object* v_infos_1631_, lean_object* v_n_1632_, lean_object* v_lo_1633_, lean_object* v_hi_1634_, lean_object* v_hhi_1635_, lean_object* v_pivot_1636_, lean_object* v_as_1637_, lean_object* v_i_1638_, lean_object* v_k_1639_, lean_object* v_ilo_1640_, lean_object* v_ik_1641_, lean_object* v_w_1642_){
_start:
{
lean_object* v___x_1643_; 
v___x_1643_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___redArg(v_infos_1631_, v_hi_1634_, v_pivot_1636_, v_as_1637_, v_i_1638_, v_k_1639_);
return v___x_1643_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0___boxed(lean_object* v_infos_1644_, lean_object* v_n_1645_, lean_object* v_lo_1646_, lean_object* v_hi_1647_, lean_object* v_hhi_1648_, lean_object* v_pivot_1649_, lean_object* v_as_1650_, lean_object* v_i_1651_, lean_object* v_k_1652_, lean_object* v_ilo_1653_, lean_object* v_ik_1654_, lean_object* v_w_1655_){
_start:
{
lean_object* v_res_1656_; 
v_res_1656_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars_spec__0_spec__0(v_infos_1644_, v_n_1645_, v_lo_1646_, v_hi_1647_, v_hhi_1648_, v_pivot_1649_, v_as_1650_, v_i_1651_, v_k_1652_, v_ilo_1653_, v_ik_1654_, v_w_1655_);
lean_dec(v_pivot_1649_);
lean_dec(v_hi_1647_);
lean_dec(v_lo_1646_);
lean_dec(v_n_1645_);
lean_dec_ref(v_infos_1644_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(lean_object* v_perm_1657_, lean_object* v_range_1658_, lean_object* v_b_1659_, lean_object* v_i_1660_){
_start:
{
lean_object* v_stop_1661_; lean_object* v_step_1662_; uint8_t v___x_1663_; 
v_stop_1661_ = lean_ctor_get(v_range_1658_, 1);
v_step_1662_ = lean_ctor_get(v_range_1658_, 2);
v___x_1663_ = lean_nat_dec_lt(v_i_1660_, v_stop_1661_);
if (v___x_1663_ == 0)
{
lean_dec(v_i_1660_);
return v_b_1659_;
}
else
{
lean_object* v___x_1664_; lean_object* v_inv_1665_; lean_object* v___x_1666_; 
v___x_1664_ = lean_array_fget_borrowed(v_perm_1657_, v_i_1660_);
lean_inc(v_i_1660_);
v_inv_1665_ = lean_array_set(v_b_1659_, v___x_1664_, v_i_1660_);
v___x_1666_ = lean_nat_add(v_i_1660_, v_step_1662_);
lean_dec(v_i_1660_);
v_b_1659_ = v_inv_1665_;
v_i_1660_ = v___x_1666_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg___boxed(lean_object* v_perm_1668_, lean_object* v_range_1669_, lean_object* v_b_1670_, lean_object* v_i_1671_){
_start:
{
lean_object* v_res_1672_; 
v_res_1672_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1668_, v_range_1669_, v_b_1670_, v_i_1671_);
lean_dec_ref(v_range_1669_);
lean_dec_ref(v_perm_1668_);
return v_res_1672_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(lean_object* v_perm_1673_){
_start:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v_inv_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; 
v___x_1674_ = lean_array_get_size(v_perm_1673_);
v___x_1675_ = lean_unsigned_to_nat(0u);
v_inv_1676_ = lean_mk_array(v___x_1674_, v___x_1675_);
v___x_1677_ = lean_unsigned_to_nat(1u);
v___x_1678_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1675_);
lean_ctor_set(v___x_1678_, 1, v___x_1674_);
lean_ctor_set(v___x_1678_, 2, v___x_1677_);
v___x_1679_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1673_, v___x_1678_, v_inv_1676_, v___x_1675_);
lean_dec_ref_known(v___x_1678_, 3);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv___boxed(lean_object* v_perm_1680_){
_start:
{
lean_object* v_res_1681_; 
v_res_1681_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(v_perm_1680_);
lean_dec_ref(v_perm_1680_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0(lean_object* v_perm_1682_, lean_object* v_range_1683_, lean_object* v_b_1684_, lean_object* v_i_1685_, lean_object* v_hs_1686_, lean_object* v_hl_1687_){
_start:
{
lean_object* v___x_1688_; 
v___x_1688_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___redArg(v_perm_1682_, v_range_1683_, v_b_1684_, v_i_1685_);
return v___x_1688_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0___boxed(lean_object* v_perm_1689_, lean_object* v_range_1690_, lean_object* v_b_1691_, lean_object* v_i_1692_, lean_object* v_hs_1693_, lean_object* v_hl_1694_){
_start:
{
lean_object* v_res_1695_; 
v_res_1695_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv_spec__0(v_perm_1689_, v_range_1690_, v_b_1691_, v_i_1692_, v_hs_1693_, v_hl_1694_);
lean_dec_ref(v_range_1690_);
lean_dec_ref(v_perm_1689_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder(lean_object* v_p_1696_, lean_object* v_old2new_1697_){
_start:
{
if (lean_ptr_tag(v_p_1696_) == 0)
{
return v_p_1696_;
}
else
{
lean_object* v_k_1698_; lean_object* v_v_1699_; lean_object* v_p_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1710_; 
v_k_1698_ = lean_ctor_get(v_p_1696_, 0);
v_v_1699_ = lean_ctor_get(v_p_1696_, 1);
v_p_1700_ = lean_ctor_get(v_p_1696_, 2);
v_isSharedCheck_1710_ = !lean_is_exclusive(v_p_1696_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1702_ = v_p_1696_;
v_isShared_1703_ = v_isSharedCheck_1710_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_p_1700_);
lean_inc(v_v_1699_);
lean_inc(v_k_1698_);
lean_dec(v_p_1696_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1710_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1708_; 
v___x_1704_ = lean_unsigned_to_nat(0u);
v___x_1705_ = lean_array_get_borrowed(v___x_1704_, v_old2new_1697_, v_v_1699_);
lean_dec(v_v_1699_);
v___x_1706_ = l_Int_Internal_Linear_Poly_reorder(v_p_1700_, v_old2new_1697_);
lean_inc(v___x_1705_);
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 2, v___x_1706_);
lean_ctor_set(v___x_1702_, 1, v___x_1705_);
v___x_1708_ = v___x_1702_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1709_; 
v_reuseFailAlloc_1709_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1709_, 0, v_k_1698_);
lean_ctor_set(v_reuseFailAlloc_1709_, 1, v___x_1705_);
lean_ctor_set(v_reuseFailAlloc_1709_, 2, v___x_1706_);
v___x_1708_ = v_reuseFailAlloc_1709_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
return v___x_1708_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_reorder___boxed(lean_object* v_p_1711_, lean_object* v_old2new_1712_){
_start:
{
lean_object* v_res_1713_; 
v_res_1713_ = l_Int_Internal_Linear_Poly_reorder(v_p_1711_, v_old2new_1712_);
lean_dec_ref(v_old2new_1712_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(lean_object* v_c_1714_, lean_object* v_old2new_1715_){
_start:
{
lean_object* v_d_1716_; lean_object* v_p_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v_d_1716_ = lean_ctor_get(v_c_1714_, 0);
lean_inc(v_d_1716_);
v_p_1717_ = lean_ctor_get(v_c_1714_, 1);
lean_inc_ref(v_p_1717_);
v___x_1718_ = l_Int_Internal_Linear_Poly_reorder(v_p_1717_, v_old2new_1715_);
v___x_1719_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1719_, 0, v_c_1714_);
v___x_1720_ = lean_box(0);
v___x_1721_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1721_, 0, v_d_1716_);
lean_ctor_set(v___x_1721_, 1, v___x_1718_);
lean_ctor_set(v___x_1721_, 2, v___x_1719_);
lean_ctor_set(v___x_1721_, 3, v___x_1720_);
v___x_1722_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_norm(v___x_1721_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder___boxed(lean_object* v_c_1723_, lean_object* v_old2new_1724_){
_start:
{
lean_object* v_res_1725_; 
v_res_1725_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(v_c_1723_, v_old2new_1724_);
lean_dec_ref(v_old2new_1724_);
return v_res_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(lean_object* v_c_1726_, lean_object* v_old2new_1727_){
_start:
{
lean_object* v_p_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
v_p_1728_ = lean_ctor_get(v_c_1726_, 0);
lean_inc_ref(v_p_1728_);
v___x_1729_ = l_Int_Internal_Linear_Poly_reorder(v_p_1728_, v_old2new_1727_);
v___x_1730_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v___x_1730_, 0, v_c_1726_);
v___x_1731_ = lean_box(0);
v___x_1732_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1732_, 0, v___x_1729_);
lean_ctor_set(v___x_1732_, 1, v___x_1730_);
lean_ctor_set(v___x_1732_, 2, v___x_1731_);
v___x_1733_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_norm(v___x_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder___boxed(lean_object* v_c_1734_, lean_object* v_old2new_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_c_1734_, v_old2new_1735_);
lean_dec_ref(v_old2new_1735_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(lean_object* v_c_1737_, lean_object* v_old2new_1738_){
_start:
{
lean_object* v_p_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
v_p_1739_ = lean_ctor_get(v_c_1737_, 0);
lean_inc_ref(v_p_1739_);
v___x_1740_ = l_Int_Internal_Linear_Poly_reorder(v_p_1739_, v_old2new_1738_);
v___x_1741_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1741_, 0, v_c_1737_);
v___x_1742_ = lean_box(0);
v___x_1743_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1740_);
lean_ctor_set(v___x_1743_, 1, v___x_1741_);
lean_ctor_set(v___x_1743_, 2, v___x_1742_);
v___x_1744_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_norm(v___x_1743_);
return v___x_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder___boxed(lean_object* v_c_1745_, lean_object* v_old2new_1746_){
_start:
{
lean_object* v_res_1747_; 
v_res_1747_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(v_c_1745_, v_old2new_1746_);
lean_dec_ref(v_old2new_1746_);
return v_res_1747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(lean_object* v_c_1748_, lean_object* v_old2new_1749_){
_start:
{
lean_object* v_p_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; 
v_p_1750_ = lean_ctor_get(v_c_1748_, 0);
lean_inc_ref(v_p_1750_);
v___x_1751_ = l_Int_Internal_Linear_Poly_reorder(v_p_1750_, v_old2new_1749_);
v___x_1752_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1752_, 0, v_c_1748_);
v___x_1753_ = lean_box(0);
v___x_1754_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1751_);
lean_ctor_set(v___x_1754_, 1, v___x_1752_);
lean_ctor_set(v___x_1754_, 2, v___x_1753_);
v___x_1755_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_norm(v___x_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder___boxed(lean_object* v_c_1756_, lean_object* v_old2new_1757_){
_start:
{
lean_object* v_res_1758_; 
v_res_1758_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(v_c_1756_, v_old2new_1757_);
lean_dec_ref(v_old2new_1757_);
return v_res_1758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0(lean_object* v_new2old_1759_, lean_object* v_inst_1760_, lean_object* v_m_1761_, lean_object* v_i_1762_, lean_object* v_h_1763_, lean_object* v_____s_1764_){
_start:
{
lean_object* v_j_1765_; lean_object* v___x_1766_; lean_object* v_r_1767_; lean_object* v___x_1768_; 
v_j_1765_ = lean_array_fget_borrowed(v_new2old_1759_, v_i_1762_);
v___x_1766_ = l_Lean_PersistentArray_get_x21___redArg(v_inst_1760_, v_m_1761_, v_j_1765_);
v_r_1767_ = l_Lean_PersistentArray_push___redArg(v_____s_1764_, v___x_1766_);
v___x_1768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1768_, 0, v_r_1767_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0___boxed(lean_object* v_new2old_1769_, lean_object* v_inst_1770_, lean_object* v_m_1771_, lean_object* v_i_1772_, lean_object* v_h_1773_, lean_object* v_____s_1774_){
_start:
{
lean_object* v_res_1775_; 
v_res_1775_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0(v_new2old_1769_, v_inst_1770_, v_m_1771_, v_i_1772_, v_h_1773_, v_____s_1774_);
lean_dec(v_i_1772_);
lean_dec_ref(v_m_1771_);
lean_dec(v_inst_1770_);
lean_dec_ref(v_new2old_1769_);
return v_res_1775_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10(void){
_start:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___x_1795_ = lean_unsigned_to_nat(32u);
v___x_1796_ = lean_mk_empty_array_with_capacity(v___x_1795_);
v___x_1797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1797_, 0, v___x_1796_);
return v___x_1797_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11(void){
_start:
{
size_t v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v_r_1803_; 
v___x_1798_ = ((size_t)5ULL);
v___x_1799_ = lean_unsigned_to_nat(0u);
v___x_1800_ = lean_unsigned_to_nat(32u);
v___x_1801_ = lean_mk_empty_array_with_capacity(v___x_1800_);
v___x_1802_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__10);
v_r_1803_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_r_1803_, 0, v___x_1802_);
lean_ctor_set(v_r_1803_, 1, v___x_1801_);
lean_ctor_set(v_r_1803_, 2, v___x_1799_);
lean_ctor_set(v_r_1803_, 3, v___x_1799_);
lean_ctor_set_usize(v_r_1803_, 4, v___x_1798_);
return v_r_1803_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(lean_object* v_inst_1804_, lean_object* v_m_1805_, lean_object* v_new2old_1806_){
_start:
{
lean_object* v___f_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v_r_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; 
lean_inc_ref(v_new2old_1806_);
v___f_1807_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1807_, 0, v_new2old_1806_);
lean_closure_set(v___f_1807_, 1, v_inst_1804_);
lean_closure_set(v___f_1807_, 2, v_m_1805_);
v___x_1808_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__9));
v___x_1809_ = lean_unsigned_to_nat(0u);
v_r_1810_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg___closed__11);
v___x_1811_ = lean_array_get_size(v_new2old_1806_);
lean_dec_ref(v_new2old_1806_);
v___x_1812_ = lean_unsigned_to_nat(1u);
v___x_1813_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1809_);
lean_ctor_set(v___x_1813_, 1, v___x_1811_);
lean_ctor_set(v___x_1813_, 2, v___x_1812_);
v___x_1814_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v___x_1808_, v___x_1813_, v___f_1807_, v_r_1810_, v___x_1809_, lean_box(0), lean_box(0));
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap(lean_object* v_00_u03b1_1815_, lean_object* v_inst_1816_, lean_object* v_m_1817_, lean_object* v_new2old_1818_){
_start:
{
lean_object* v___x_1819_; 
v___x_1819_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v_inst_1816_, v_m_1817_, v_new2old_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_1820_, lean_object* v_x_1821_, lean_object* v_x_1822_, lean_object* v_x_1823_){
_start:
{
lean_object* v_ks_1824_; lean_object* v_vs_1825_; lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1849_; 
v_ks_1824_ = lean_ctor_get(v_x_1820_, 0);
v_vs_1825_ = lean_ctor_get(v_x_1820_, 1);
v_isSharedCheck_1849_ = !lean_is_exclusive(v_x_1820_);
if (v_isSharedCheck_1849_ == 0)
{
v___x_1827_ = v_x_1820_;
v_isShared_1828_ = v_isSharedCheck_1849_;
goto v_resetjp_1826_;
}
else
{
lean_inc(v_vs_1825_);
lean_inc(v_ks_1824_);
lean_dec(v_x_1820_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1849_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1829_ = lean_array_get_size(v_ks_1824_);
v___x_1830_ = lean_nat_dec_lt(v_x_1821_, v___x_1829_);
if (v___x_1830_ == 0)
{
lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1834_; 
lean_dec(v_x_1821_);
v___x_1831_ = lean_array_push(v_ks_1824_, v_x_1822_);
v___x_1832_ = lean_array_push(v_vs_1825_, v_x_1823_);
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 1, v___x_1832_);
lean_ctor_set(v___x_1827_, 0, v___x_1831_);
v___x_1834_ = v___x_1827_;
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
else
{
lean_object* v_k_x27_1836_; uint8_t v___x_1837_; 
v_k_x27_1836_ = lean_array_fget_borrowed(v_ks_1824_, v_x_1821_);
v___x_1837_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_1822_, v_k_x27_1836_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1839_; 
if (v_isShared_1828_ == 0)
{
v___x_1839_ = v___x_1827_;
goto v_reusejp_1838_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_ks_1824_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v_vs_1825_);
v___x_1839_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1838_;
}
v_reusejp_1838_:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = lean_unsigned_to_nat(1u);
v___x_1841_ = lean_nat_add(v_x_1821_, v___x_1840_);
lean_dec(v_x_1821_);
v_x_1820_ = v___x_1839_;
v_x_1821_ = v___x_1841_;
goto _start;
}
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1847_; 
v___x_1844_ = lean_array_fset(v_ks_1824_, v_x_1821_, v_x_1822_);
v___x_1845_ = lean_array_fset(v_vs_1825_, v_x_1821_, v_x_1823_);
lean_dec(v_x_1821_);
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 1, v___x_1845_);
lean_ctor_set(v___x_1827_, 0, v___x_1844_);
v___x_1847_ = v___x_1827_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1848_; 
v_reuseFailAlloc_1848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1848_, 0, v___x_1844_);
lean_ctor_set(v_reuseFailAlloc_1848_, 1, v___x_1845_);
v___x_1847_ = v_reuseFailAlloc_1848_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
return v___x_1847_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(lean_object* v_n_1850_, lean_object* v_k_1851_, lean_object* v_v_1852_){
_start:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; 
v___x_1853_ = lean_unsigned_to_nat(0u);
v___x_1854_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(v_n_1850_, v___x_1853_, v_k_1851_, v_v_1852_);
return v___x_1854_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1855_; 
v___x_1855_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(lean_object* v_x_1856_, size_t v_x_1857_, size_t v_x_1858_, lean_object* v_x_1859_, lean_object* v_x_1860_){
_start:
{
if (lean_ptr_tag(v_x_1856_) == 0)
{
lean_object* v_es_1861_; size_t v___x_1862_; size_t v___x_1863_; lean_object* v_j_1864_; lean_object* v___x_1865_; uint8_t v___x_1866_; 
v_es_1861_ = lean_ctor_get(v_x_1856_, 0);
v___x_1862_ = ((size_t)31ULL);
v___x_1863_ = lean_usize_land(v_x_1857_, v___x_1862_);
v_j_1864_ = lean_usize_to_nat(v___x_1863_);
v___x_1865_ = lean_array_get_size(v_es_1861_);
v___x_1866_ = lean_nat_dec_lt(v_j_1864_, v___x_1865_);
if (v___x_1866_ == 0)
{
lean_dec(v_j_1864_);
lean_dec(v_x_1860_);
lean_dec_ref(v_x_1859_);
return v_x_1856_;
}
else
{
lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1906_; 
lean_inc_ref(v_es_1861_);
v_isSharedCheck_1906_ = !lean_is_exclusive(v_x_1856_);
if (v_isSharedCheck_1906_ == 0)
{
lean_object* v_unused_1907_; 
v_unused_1907_ = lean_ctor_get(v_x_1856_, 0);
lean_dec(v_unused_1907_);
v___x_1868_ = v_x_1856_;
v_isShared_1869_ = v_isSharedCheck_1906_;
goto v_resetjp_1867_;
}
else
{
lean_dec(v_x_1856_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1906_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
lean_object* v_xs_1870_; lean_object* v_v_1871_; lean_object* v___x_1872_; lean_object* v_xs_x27_1873_; lean_object* v___y_1875_; 
v_xs_1870_ = lean_ensure_exclusive_array(v_es_1861_);
v_v_1871_ = lean_array_fget_borrowed(v_xs_1870_, v_j_1864_);
v___x_1872_ = lean_box(0);
v_xs_x27_1873_ = lean_array_fset_exclusive_no_dec(v_xs_1870_, v_j_1864_, v___x_1872_);
switch(lean_obj_tag(v_v_1871_))
{
case 0:
{
lean_object* v_key_1880_; lean_object* v_val_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1891_; 
v_key_1880_ = lean_ctor_get(v_v_1871_, 0);
v_val_1881_ = lean_ctor_get(v_v_1871_, 1);
v_isSharedCheck_1891_ = !lean_is_exclusive(v_v_1871_);
if (v_isSharedCheck_1891_ == 0)
{
v___x_1883_ = v_v_1871_;
v_isShared_1884_ = v_isSharedCheck_1891_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_val_1881_);
lean_inc(v_key_1880_);
lean_dec(v_v_1871_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1891_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
uint8_t v___x_1885_; 
v___x_1885_ = l_Int_Internal_Linear_instBEqPoly_beq(v_x_1859_, v_key_1880_);
if (v___x_1885_ == 0)
{
lean_object* v___x_1886_; lean_object* v___x_1887_; 
lean_del_object(v___x_1883_);
v___x_1886_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1880_, v_val_1881_, v_x_1859_, v_x_1860_);
v___x_1887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1886_);
v___y_1875_ = v___x_1887_;
goto v___jp_1874_;
}
else
{
lean_object* v___x_1889_; 
lean_dec(v_val_1881_);
lean_dec(v_key_1880_);
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 1, v_x_1860_);
lean_ctor_set(v___x_1883_, 0, v_x_1859_);
v___x_1889_ = v___x_1883_;
goto v_reusejp_1888_;
}
else
{
lean_object* v_reuseFailAlloc_1890_; 
v_reuseFailAlloc_1890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1890_, 0, v_x_1859_);
lean_ctor_set(v_reuseFailAlloc_1890_, 1, v_x_1860_);
v___x_1889_ = v_reuseFailAlloc_1890_;
goto v_reusejp_1888_;
}
v_reusejp_1888_:
{
v___y_1875_ = v___x_1889_;
goto v___jp_1874_;
}
}
}
}
case 1:
{
lean_object* v_node_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1904_; 
v_node_1892_ = lean_ctor_get(v_v_1871_, 0);
v_isSharedCheck_1904_ = !lean_is_exclusive(v_v_1871_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1894_ = v_v_1871_;
v_isShared_1895_ = v_isSharedCheck_1904_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_node_1892_);
lean_dec(v_v_1871_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1904_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
size_t v___x_1896_; size_t v___x_1897_; size_t v___x_1898_; size_t v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1902_; 
v___x_1896_ = ((size_t)5ULL);
v___x_1897_ = lean_usize_shift_right(v_x_1857_, v___x_1896_);
v___x_1898_ = ((size_t)1ULL);
v___x_1899_ = lean_usize_add(v_x_1858_, v___x_1898_);
v___x_1900_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_node_1892_, v___x_1897_, v___x_1899_, v_x_1859_, v_x_1860_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1900_);
v___x_1902_ = v___x_1894_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v___x_1900_);
v___x_1902_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
v___y_1875_ = v___x_1902_;
goto v___jp_1874_;
}
}
}
default: 
{
lean_object* v___x_1905_; 
v___x_1905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1905_, 0, v_x_1859_);
lean_ctor_set(v___x_1905_, 1, v_x_1860_);
v___y_1875_ = v___x_1905_;
goto v___jp_1874_;
}
}
v___jp_1874_:
{
lean_object* v___x_1876_; lean_object* v___x_1878_; 
v___x_1876_ = lean_array_fset(v_xs_x27_1873_, v_j_1864_, v___y_1875_);
lean_dec(v_j_1864_);
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 0, v___x_1876_);
v___x_1878_ = v___x_1868_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___x_1876_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
return v___x_1878_;
}
}
}
}
}
else
{
lean_object* v_ks_1908_; lean_object* v_vs_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1927_; 
v_ks_1908_ = lean_ctor_get(v_x_1856_, 0);
v_vs_1909_ = lean_ctor_get(v_x_1856_, 1);
v_isSharedCheck_1927_ = !lean_is_exclusive(v_x_1856_);
if (v_isSharedCheck_1927_ == 0)
{
v___x_1911_ = v_x_1856_;
v_isShared_1912_ = v_isSharedCheck_1927_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_vs_1909_);
lean_inc(v_ks_1908_);
lean_dec(v_x_1856_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1927_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1914_; 
if (v_isShared_1912_ == 0)
{
v___x_1914_ = v___x_1911_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_ks_1908_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_vs_1909_);
v___x_1914_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
lean_object* v_newNode_1915_; size_t v___x_1916_; uint8_t v___x_1917_; 
v_newNode_1915_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(v___x_1914_, v_x_1859_, v_x_1860_);
v___x_1916_ = ((size_t)7ULL);
v___x_1917_ = lean_usize_dec_le(v___x_1916_, v_x_1858_);
if (v___x_1917_ == 0)
{
lean_object* v___x_1918_; lean_object* v___x_1919_; uint8_t v___x_1920_; 
v___x_1918_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1915_);
v___x_1919_ = lean_unsigned_to_nat(4u);
v___x_1920_ = lean_nat_dec_lt(v___x_1918_, v___x_1919_);
lean_dec(v___x_1918_);
if (v___x_1920_ == 0)
{
lean_object* v_ks_1921_; lean_object* v_vs_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; 
v_ks_1921_ = lean_ctor_get(v_newNode_1915_, 0);
lean_inc_ref(v_ks_1921_);
v_vs_1922_ = lean_ctor_get(v_newNode_1915_, 1);
lean_inc_ref(v_vs_1922_);
lean_dec_ref(v_newNode_1915_);
v___x_1923_ = lean_unsigned_to_nat(0u);
v___x_1924_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___closed__0);
v___x_1925_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_x_1858_, v_ks_1921_, v_vs_1922_, v___x_1923_, v___x_1924_);
lean_dec_ref(v_vs_1922_);
lean_dec_ref(v_ks_1921_);
return v___x_1925_;
}
else
{
return v_newNode_1915_;
}
}
else
{
return v_newNode_1915_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(size_t v_depth_1928_, lean_object* v_keys_1929_, lean_object* v_vals_1930_, lean_object* v_i_1931_, lean_object* v_entries_1932_){
_start:
{
lean_object* v___x_1933_; uint8_t v___x_1934_; 
v___x_1933_ = lean_array_get_size(v_keys_1929_);
v___x_1934_ = lean_nat_dec_lt(v_i_1931_, v___x_1933_);
if (v___x_1934_ == 0)
{
lean_dec(v_i_1931_);
return v_entries_1932_;
}
else
{
lean_object* v_k_1935_; lean_object* v_v_1936_; uint64_t v___x_1937_; size_t v_h_1938_; size_t v___x_1939_; lean_object* v___x_1940_; size_t v___x_1941_; size_t v___x_1942_; size_t v___x_1943_; size_t v_h_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; 
v_k_1935_ = lean_array_fget_borrowed(v_keys_1929_, v_i_1931_);
v_v_1936_ = lean_array_fget_borrowed(v_vals_1930_, v_i_1931_);
v___x_1937_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_k_1935_);
v_h_1938_ = lean_uint64_to_usize(v___x_1937_);
v___x_1939_ = ((size_t)5ULL);
v___x_1940_ = lean_unsigned_to_nat(1u);
v___x_1941_ = ((size_t)1ULL);
v___x_1942_ = lean_usize_sub(v_depth_1928_, v___x_1941_);
v___x_1943_ = lean_usize_mul(v___x_1939_, v___x_1942_);
v_h_1944_ = lean_usize_shift_right(v_h_1938_, v___x_1943_);
v___x_1945_ = lean_nat_add(v_i_1931_, v___x_1940_);
lean_dec(v_i_1931_);
lean_inc(v_v_1936_);
lean_inc(v_k_1935_);
v___x_1946_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_entries_1932_, v_h_1944_, v_depth_1928_, v_k_1935_, v_v_1936_);
v_i_1931_ = v___x_1945_;
v_entries_1932_ = v___x_1946_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_1948_, lean_object* v_keys_1949_, lean_object* v_vals_1950_, lean_object* v_i_1951_, lean_object* v_entries_1952_){
_start:
{
size_t v_depth_boxed_1953_; lean_object* v_res_1954_; 
v_depth_boxed_1953_ = lean_unbox_usize(v_depth_1948_);
lean_dec(v_depth_1948_);
v_res_1954_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_depth_boxed_1953_, v_keys_1949_, v_vals_1950_, v_i_1951_, v_entries_1952_);
lean_dec_ref(v_vals_1950_);
lean_dec_ref(v_keys_1949_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg___boxed(lean_object* v_x_1955_, lean_object* v_x_1956_, lean_object* v_x_1957_, lean_object* v_x_1958_, lean_object* v_x_1959_){
_start:
{
size_t v_x_818__boxed_1960_; size_t v_x_819__boxed_1961_; lean_object* v_res_1962_; 
v_x_818__boxed_1960_ = lean_unbox_usize(v_x_1956_);
lean_dec(v_x_1956_);
v_x_819__boxed_1961_ = lean_unbox_usize(v_x_1957_);
lean_dec(v_x_1957_);
v_res_1962_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_1955_, v_x_818__boxed_1960_, v_x_819__boxed_1961_, v_x_1958_, v_x_1959_);
return v_res_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(lean_object* v_x_1963_, lean_object* v_x_1964_, lean_object* v_x_1965_){
_start:
{
uint64_t v___x_1966_; size_t v___x_1967_; size_t v___x_1968_; lean_object* v___x_1969_; 
v___x_1966_ = l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean_hash(v_x_1964_);
v___x_1967_ = lean_uint64_to_usize(v___x_1966_);
v___x_1968_ = ((size_t)1ULL);
v___x_1969_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_1963_, v___x_1967_, v___x_1968_, v_x_1964_, v_x_1965_);
return v___x_1969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0(lean_object* v_old2new_1970_, lean_object* v_x_1971_, lean_object* v_____s_1972_){
_start:
{
lean_object* v_fst_1973_; lean_object* v_snd_1974_; lean_object* v___x_1975_; lean_object* v_m_x27_1976_; lean_object* v___x_1977_; 
v_fst_1973_ = lean_ctor_get(v_x_1971_, 0);
lean_inc(v_fst_1973_);
v_snd_1974_ = lean_ctor_get(v_x_1971_, 1);
lean_inc(v_snd_1974_);
lean_dec_ref(v_x_1971_);
v___x_1975_ = l_Int_Internal_Linear_Poly_reorder(v_fst_1973_, v_old2new_1970_);
v_m_x27_1976_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(v_____s_1972_, v___x_1975_, v_snd_1974_);
v___x_1977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1977_, 0, v_m_x27_1976_);
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0___boxed(lean_object* v_old2new_1978_, lean_object* v_x_1979_, lean_object* v_____s_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0(v_old2new_1978_, v_x_1979_, v_____s_1980_);
lean_dec_ref(v_old2new_1978_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(lean_object* v_f_1982_, lean_object* v_keys_1983_, lean_object* v_vals_1984_, lean_object* v_i_1985_, lean_object* v_acc_1986_){
_start:
{
lean_object* v___x_1987_; uint8_t v___x_1988_; 
v___x_1987_ = lean_array_get_size(v_keys_1983_);
v___x_1988_ = lean_nat_dec_lt(v_i_1985_, v___x_1987_);
if (v___x_1988_ == 0)
{
lean_object* v___x_1989_; 
lean_dec(v_i_1985_);
lean_dec_ref(v_f_1982_);
v___x_1989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1989_, 0, v_acc_1986_);
return v___x_1989_;
}
else
{
lean_object* v_k_1990_; lean_object* v_v_1991_; lean_object* v___x_1992_; 
v_k_1990_ = lean_array_fget_borrowed(v_keys_1983_, v_i_1985_);
v_v_1991_ = lean_array_fget_borrowed(v_vals_1984_, v_i_1985_);
lean_inc_ref(v_f_1982_);
lean_inc(v_v_1991_);
lean_inc(v_k_1990_);
v___x_1992_ = lean_apply_3(v_f_1982_, v_acc_1986_, v_k_1990_, v_v_1991_);
if (lean_ptr_tag(v___x_1992_) == 0)
{
lean_dec(v_i_1985_);
lean_dec_ref(v_f_1982_);
return v___x_1992_;
}
else
{
lean_object* v_a_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v_a_1993_ = lean_ctor_get(v___x_1992_, 0);
lean_inc(v_a_1993_);
lean_dec_ref_known(v___x_1992_, 1);
v___x_1994_ = lean_unsigned_to_nat(1u);
v___x_1995_ = lean_nat_add(v_i_1985_, v___x_1994_);
lean_dec(v_i_1985_);
v_i_1985_ = v___x_1995_;
v_acc_1986_ = v_a_1993_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg___boxed(lean_object* v_f_1997_, lean_object* v_keys_1998_, lean_object* v_vals_1999_, lean_object* v_i_2000_, lean_object* v_acc_2001_){
_start:
{
lean_object* v_res_2002_; 
v_res_2002_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_1997_, v_keys_1998_, v_vals_1999_, v_i_2000_, v_acc_2001_);
lean_dec_ref(v_vals_1999_);
lean_dec_ref(v_keys_1998_);
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(lean_object* v_f_2003_, lean_object* v_as_2004_, size_t v_i_2005_, size_t v_stop_2006_, lean_object* v_b_2007_){
_start:
{
lean_object* v_a_2009_; lean_object* v___y_2014_; uint8_t v___x_2016_; 
v___x_2016_ = lean_usize_dec_eq(v_i_2005_, v_stop_2006_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2017_; 
v___x_2017_ = lean_array_uget_borrowed(v_as_2004_, v_i_2005_);
switch(lean_obj_tag(v___x_2017_))
{
case 0:
{
lean_object* v_key_2018_; lean_object* v_val_2019_; lean_object* v___x_2020_; 
v_key_2018_ = lean_ctor_get(v___x_2017_, 0);
v_val_2019_ = lean_ctor_get(v___x_2017_, 1);
lean_inc_ref(v_f_2003_);
lean_inc(v_val_2019_);
lean_inc(v_key_2018_);
v___x_2020_ = lean_apply_3(v_f_2003_, v_b_2007_, v_key_2018_, v_val_2019_);
v___y_2014_ = v___x_2020_;
goto v___jp_2013_;
}
case 1:
{
lean_object* v_node_2021_; lean_object* v___x_2022_; 
v_node_2021_ = lean_ctor_get(v___x_2017_, 0);
lean_inc(v_node_2021_);
lean_inc_ref(v_f_2003_);
v___x_2022_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2003_, v_node_2021_, v_b_2007_);
v___y_2014_ = v___x_2022_;
goto v___jp_2013_;
}
default: 
{
v_a_2009_ = v_b_2007_;
goto v___jp_2008_;
}
}
}
else
{
lean_object* v___x_2023_; 
lean_dec_ref(v_f_2003_);
v___x_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2023_, 0, v_b_2007_);
return v___x_2023_;
}
v___jp_2008_:
{
size_t v___x_2010_; size_t v___x_2011_; 
v___x_2010_ = ((size_t)1ULL);
v___x_2011_ = lean_usize_add(v_i_2005_, v___x_2010_);
v_i_2005_ = v___x_2011_;
v_b_2007_ = v_a_2009_;
goto _start;
}
v___jp_2013_:
{
if (lean_ptr_tag(v___y_2014_) == 0)
{
lean_dec_ref(v_f_2003_);
return v___y_2014_;
}
else
{
lean_object* v_a_2015_; 
v_a_2015_ = lean_ctor_get(v___y_2014_, 0);
lean_inc(v_a_2015_);
lean_dec_ref_known(v___y_2014_, 1);
v_a_2009_ = v_a_2015_;
goto v___jp_2008_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(lean_object* v_f_2024_, lean_object* v_x_2025_, lean_object* v_x_2026_){
_start:
{
if (lean_ptr_tag(v_x_2025_) == 0)
{
lean_object* v_es_2027_; lean_object* v___x_2029_; uint8_t v_isShared_2030_; uint8_t v_isSharedCheck_2040_; 
v_es_2027_ = lean_ctor_get(v_x_2025_, 0);
v_isSharedCheck_2040_ = !lean_is_exclusive(v_x_2025_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2029_ = v_x_2025_;
v_isShared_2030_ = v_isSharedCheck_2040_;
goto v_resetjp_2028_;
}
else
{
lean_inc(v_es_2027_);
lean_dec(v_x_2025_);
v___x_2029_ = lean_box(0);
v_isShared_2030_ = v_isSharedCheck_2040_;
goto v_resetjp_2028_;
}
v_resetjp_2028_:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; uint8_t v___x_2033_; 
v___x_2031_ = lean_unsigned_to_nat(0u);
v___x_2032_ = lean_array_get_size(v_es_2027_);
v___x_2033_ = lean_nat_dec_lt(v___x_2031_, v___x_2032_);
if (v___x_2033_ == 0)
{
lean_object* v___x_2035_; 
lean_dec_ref(v_es_2027_);
lean_dec_ref(v_f_2024_);
if (v_isShared_2030_ == 0)
{
lean_ctor_set_tag(v___x_2029_, 1);
lean_ctor_set(v___x_2029_, 0, v_x_2026_);
v___x_2035_ = v___x_2029_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2036_; 
v_reuseFailAlloc_2036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2036_, 0, v_x_2026_);
v___x_2035_ = v_reuseFailAlloc_2036_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
return v___x_2035_;
}
}
else
{
size_t v___x_2037_; size_t v___x_2038_; lean_object* v___x_2039_; 
lean_del_object(v___x_2029_);
v___x_2037_ = ((size_t)0ULL);
v___x_2038_ = lean_usize_of_nat(v___x_2032_);
v___x_2039_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_2024_, v_es_2027_, v___x_2037_, v___x_2038_, v_x_2026_);
lean_dec_ref(v_es_2027_);
return v___x_2039_;
}
}
}
else
{
lean_object* v_ks_2041_; lean_object* v_vs_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v_ks_2041_ = lean_ctor_get(v_x_2025_, 0);
lean_inc_ref(v_ks_2041_);
v_vs_2042_ = lean_ctor_get(v_x_2025_, 1);
lean_inc_ref(v_vs_2042_);
lean_dec_ref_known(v_x_2025_, 2);
v___x_2043_ = lean_unsigned_to_nat(0u);
v___x_2044_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_2024_, v_ks_2041_, v_vs_2042_, v___x_2043_, v_x_2026_);
lean_dec_ref(v_vs_2042_);
lean_dec_ref(v_ks_2041_);
return v___x_2044_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object* v_f_2045_, lean_object* v_as_2046_, lean_object* v_i_2047_, lean_object* v_stop_2048_, lean_object* v_b_2049_){
_start:
{
size_t v_i_boxed_2050_; size_t v_stop_boxed_2051_; lean_object* v_res_2052_; 
v_i_boxed_2050_ = lean_unbox_usize(v_i_2047_);
lean_dec(v_i_2047_);
v_stop_boxed_2051_ = lean_unbox_usize(v_stop_2048_);
lean_dec(v_stop_2048_);
v_res_2052_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_2045_, v_as_2046_, v_i_boxed_2050_, v_stop_boxed_2051_, v_b_2049_);
lean_dec_ref(v_as_2046_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0(lean_object* v_f_2053_, lean_object* v_s_2054_, lean_object* v_a_2055_, lean_object* v_b_2056_){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2057_, 0, v_a_2055_);
lean_ctor_set(v___x_2057_, 1, v_b_2056_);
v___x_2058_ = lean_apply_2(v_f_2053_, v___x_2057_, v_s_2054_);
if (lean_ptr_tag(v___x_2058_) == 0)
{
lean_object* v_a_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2066_; 
v_a_2059_ = lean_ctor_get(v___x_2058_, 0);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_2058_);
if (v_isSharedCheck_2066_ == 0)
{
v___x_2061_ = v___x_2058_;
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_a_2059_);
lean_dec(v___x_2058_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2066_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2064_; 
if (v_isShared_2062_ == 0)
{
v___x_2064_ = v___x_2061_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v_a_2059_);
v___x_2064_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
return v___x_2064_;
}
}
}
else
{
lean_object* v_a_2067_; lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2074_; 
v_a_2067_ = lean_ctor_get(v___x_2058_, 0);
v_isSharedCheck_2074_ = !lean_is_exclusive(v___x_2058_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2069_ = v___x_2058_;
v_isShared_2070_ = v_isSharedCheck_2074_;
goto v_resetjp_2068_;
}
else
{
lean_inc(v_a_2067_);
lean_dec(v___x_2058_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2074_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
lean_object* v___x_2072_; 
if (v_isShared_2070_ == 0)
{
v___x_2072_ = v___x_2069_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v_a_2067_);
v___x_2072_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
return v___x_2072_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(lean_object* v_map_2075_, lean_object* v_init_2076_, lean_object* v_f_2077_){
_start:
{
lean_object* v___f_2078_; lean_object* v___x_2079_; lean_object* v_a_2080_; 
v___f_2078_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2078_, 0, v_f_2077_);
lean_inc_ref(v_map_2075_);
v___x_2079_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v___f_2078_, v_map_2075_, v_init_2076_);
v_a_2080_ = lean_ctor_get(v___x_2079_, 0);
lean_inc(v_a_2080_);
lean_dec_ref(v___x_2079_);
return v_a_2080_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg___boxed(lean_object* v_map_2081_, lean_object* v_init_2082_, lean_object* v_f_2083_){
_start:
{
lean_object* v_res_2084_; 
v_res_2084_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_map_2081_, v_init_2082_, v_f_2083_);
lean_dec_ref(v_map_2081_);
return v_res_2084_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0(void){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2085_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1(void){
_start:
{
lean_object* v___x_2086_; lean_object* v_m_x27_2087_; 
v___x_2086_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__0);
v_m_x27_2087_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_m_x27_2087_, 0, v___x_2086_);
return v_m_x27_2087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits(lean_object* v_m_2088_, lean_object* v_old2new_2089_){
_start:
{
lean_object* v___f_2090_; lean_object* v_m_x27_2091_; lean_object* v___x_2092_; 
v___f_2090_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2090_, 0, v_old2new_2089_);
v_m_x27_2091_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1);
v___x_2092_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_m_2088_, v_m_x27_2091_, v___f_2090_);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___boxed(lean_object* v_m_2093_, lean_object* v_old2new_2094_){
_start:
{
lean_object* v_res_2095_; 
v_res_2095_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits(v_m_2093_, v_old2new_2094_);
lean_dec_ref(v_m_2093_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0(lean_object* v_00_u03b2_2096_, lean_object* v_x_2097_, lean_object* v_x_2098_, lean_object* v_x_2099_){
_start:
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0___redArg(v_x_2097_, v_x_2098_, v_x_2099_);
return v___x_2100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1(lean_object* v_00_u03c3_2101_, lean_object* v_00_u03b2_2102_, lean_object* v_map_2103_, lean_object* v_init_2104_, lean_object* v_f_2105_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___redArg(v_map_2103_, v_init_2104_, v_f_2105_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1___boxed(lean_object* v_00_u03c3_2107_, lean_object* v_00_u03b2_2108_, lean_object* v_map_2109_, lean_object* v_init_2110_, lean_object* v_f_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1(v_00_u03c3_2107_, v_00_u03b2_2108_, v_map_2109_, v_init_2110_, v_f_2111_);
lean_dec_ref(v_map_2109_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0(lean_object* v_00_u03b2_2113_, lean_object* v_x_2114_, size_t v_x_2115_, size_t v_x_2116_, lean_object* v_x_2117_, lean_object* v_x_2118_){
_start:
{
lean_object* v___x_2119_; 
v___x_2119_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___redArg(v_x_2114_, v_x_2115_, v_x_2116_, v_x_2117_, v_x_2118_);
return v___x_2119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2120_, lean_object* v_x_2121_, lean_object* v_x_2122_, lean_object* v_x_2123_, lean_object* v_x_2124_, lean_object* v_x_2125_){
_start:
{
size_t v_x_1153__boxed_2126_; size_t v_x_1154__boxed_2127_; lean_object* v_res_2128_; 
v_x_1153__boxed_2126_ = lean_unbox_usize(v_x_2122_);
lean_dec(v_x_2122_);
v_x_1154__boxed_2127_ = lean_unbox_usize(v_x_2123_);
lean_dec(v_x_2123_);
v_res_2128_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0(v_00_u03b2_2120_, v_x_2121_, v_x_1153__boxed_2126_, v_x_1154__boxed_2127_, v_x_2124_, v_x_2125_);
return v_res_2128_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2___redArg(lean_object* v_map_2129_, lean_object* v_f_2130_, lean_object* v_init_2131_){
_start:
{
lean_object* v___x_2132_; 
v___x_2132_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2130_, v_map_2129_, v_init_2131_);
return v___x_2132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2(lean_object* v_00_u03c3_2133_, lean_object* v_00_u03c3_2134_, lean_object* v_00_u03b2_2135_, lean_object* v_map_2136_, lean_object* v_f_2137_, lean_object* v_init_2138_){
_start:
{
lean_object* v___x_2139_; 
v___x_2139_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2137_, v_map_2136_, v_init_2138_);
return v___x_2139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2140_, lean_object* v_n_2141_, lean_object* v_k_2142_, lean_object* v_v_2143_){
_start:
{
lean_object* v___x_2144_; 
v___x_2144_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1___redArg(v_n_2141_, v_k_2142_, v_v_2143_);
return v___x_2144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2145_, size_t v_depth_2146_, lean_object* v_keys_2147_, lean_object* v_vals_2148_, lean_object* v_heq_2149_, lean_object* v_i_2150_, lean_object* v_entries_2151_){
_start:
{
lean_object* v___x_2152_; 
v___x_2152_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___redArg(v_depth_2146_, v_keys_2147_, v_vals_2148_, v_i_2150_, v_entries_2151_);
return v___x_2152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2153_, lean_object* v_depth_2154_, lean_object* v_keys_2155_, lean_object* v_vals_2156_, lean_object* v_heq_2157_, lean_object* v_i_2158_, lean_object* v_entries_2159_){
_start:
{
size_t v_depth_boxed_2160_; lean_object* v_res_2161_; 
v_depth_boxed_2160_ = lean_unbox_usize(v_depth_2154_);
lean_dec(v_depth_2154_);
v_res_2161_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__2(v_00_u03b2_2153_, v_depth_boxed_2160_, v_keys_2155_, v_vals_2156_, v_heq_2157_, v_i_2158_, v_entries_2159_);
lean_dec_ref(v_vals_2156_);
lean_dec_ref(v_keys_2155_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5(lean_object* v_00_u03c3_2162_, lean_object* v_00_u03c3_2163_, lean_object* v_00_u03b1_2164_, lean_object* v_00_u03b2_2165_, lean_object* v_f_2166_, lean_object* v_x_2167_, lean_object* v_x_2168_){
_start:
{
lean_object* v___x_2169_; 
v___x_2169_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5___redArg(v_f_2166_, v_x_2167_, v_x_2168_);
return v___x_2169_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2170_, lean_object* v_x_2171_, lean_object* v_x_2172_, lean_object* v_x_2173_, lean_object* v_x_2174_){
_start:
{
lean_object* v___x_2175_; 
v___x_2175_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__0_spec__0_spec__1_spec__3___redArg(v_x_2171_, v_x_2172_, v_x_2173_, v_x_2174_);
return v___x_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(lean_object* v_00_u03b1_2176_, lean_object* v_00_u03b2_2177_, lean_object* v_00_u03c3_2178_, lean_object* v_00_u03c3_2179_, lean_object* v_f_2180_, lean_object* v_as_2181_, size_t v_i_2182_, size_t v_stop_2183_, lean_object* v_b_2184_){
_start:
{
lean_object* v___x_2185_; 
v___x_2185_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___redArg(v_f_2180_, v_as_2181_, v_i_2182_, v_stop_2183_, v_b_2184_);
return v___x_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2186_, lean_object* v_00_u03b2_2187_, lean_object* v_00_u03c3_2188_, lean_object* v_00_u03c3_2189_, lean_object* v_f_2190_, lean_object* v_as_2191_, lean_object* v_i_2192_, lean_object* v_stop_2193_, lean_object* v_b_2194_){
_start:
{
size_t v_i_boxed_2195_; size_t v_stop_boxed_2196_; lean_object* v_res_2197_; 
v_i_boxed_2195_ = lean_unbox_usize(v_i_2192_);
lean_dec(v_i_2192_);
v_stop_boxed_2196_ = lean_unbox_usize(v_stop_2193_);
lean_dec(v_stop_2193_);
v_res_2197_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__7(v_00_u03b1_2186_, v_00_u03b2_2187_, v_00_u03c3_2188_, v_00_u03c3_2189_, v_f_2190_, v_as_2191_, v_i_boxed_2195_, v_stop_boxed_2196_, v_b_2194_);
lean_dec_ref(v_as_2191_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(lean_object* v_00_u03c3_2198_, lean_object* v_00_u03c3_2199_, lean_object* v_00_u03b1_2200_, lean_object* v_00_u03b2_2201_, lean_object* v_f_2202_, lean_object* v_keys_2203_, lean_object* v_vals_2204_, lean_object* v_heq_2205_, lean_object* v_i_2206_, lean_object* v_acc_2207_){
_start:
{
lean_object* v___x_2208_; 
v___x_2208_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___redArg(v_f_2202_, v_keys_2203_, v_vals_2204_, v_i_2206_, v_acc_2207_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8___boxed(lean_object* v_00_u03c3_2209_, lean_object* v_00_u03c3_2210_, lean_object* v_00_u03b1_2211_, lean_object* v_00_u03b2_2212_, lean_object* v_f_2213_, lean_object* v_keys_2214_, lean_object* v_vals_2215_, lean_object* v_heq_2216_, lean_object* v_i_2217_, lean_object* v_acc_2218_){
_start:
{
lean_object* v_res_2219_; 
v_res_2219_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits_spec__1_spec__2_spec__5_spec__8(v_00_u03c3_2209_, v_00_u03c3_2210_, v_00_u03b1_2211_, v_00_u03b2_2212_, v_f_2213_, v_keys_2214_, v_vals_2215_, v_heq_2216_, v_i_2217_, v_acc_2218_);
lean_dec_ref(v_vals_2215_);
lean_dec_ref(v_keys_2214_);
return v_res_2219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0(lean_object* v___x_2220_, lean_object* v___x_2221_, lean_object* v_x_2222_){
_start:
{
lean_object* v___x_2223_; 
v___x_2223_ = lean_array_get_borrowed(v___x_2220_, v___x_2221_, v_x_2222_);
lean_inc(v___x_2223_);
return v___x_2223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0___boxed(lean_object* v___x_2224_, lean_object* v___x_2225_, lean_object* v_x_2226_){
_start:
{
lean_object* v_res_2227_; 
v_res_2227_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0(v___x_2224_, v___x_2225_, v_x_2226_);
lean_dec(v_x_2226_);
lean_dec_ref(v___x_2225_);
lean_dec(v___x_2224_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__32(size_t v_sz_2228_, size_t v_i_2229_, lean_object* v_bs_2230_){
_start:
{
uint8_t v___x_2231_; 
v___x_2231_ = lean_usize_dec_lt(v_i_2229_, v_sz_2228_);
if (v___x_2231_ == 0)
{
return v_bs_2230_;
}
else
{
lean_object* v___x_2232_; lean_object* v_bs_x27_2233_; lean_object* v___x_2234_; size_t v___x_2235_; size_t v___x_2236_; lean_object* v___x_2237_; 
v___x_2232_ = lean_unsigned_to_nat(0u);
v_bs_x27_2233_ = lean_array_uset(v_bs_2230_, v_i_2229_, v___x_2232_);
v___x_2234_ = lean_box(1);
v___x_2235_ = ((size_t)1ULL);
v___x_2236_ = lean_usize_add(v_i_2229_, v___x_2235_);
v___x_2237_ = lean_array_uset(v_bs_x27_2233_, v_i_2229_, v___x_2234_);
v_i_2229_ = v___x_2236_;
v_bs_2230_ = v___x_2237_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__32___boxed(lean_object* v_sz_2239_, lean_object* v_i_2240_, lean_object* v_bs_2241_){
_start:
{
size_t v_sz_boxed_2242_; size_t v_i_boxed_2243_; lean_object* v_res_2244_; 
v_sz_boxed_2242_ = lean_unbox_usize(v_sz_2239_);
lean_dec(v_sz_2239_);
v_i_boxed_2243_ = lean_unbox_usize(v_i_2240_);
lean_dec(v_i_2240_);
v_res_2244_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__32(v_sz_boxed_2242_, v_i_boxed_2243_, v_bs_2241_);
return v_res_2244_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31_spec__40(size_t v_sz_2245_, size_t v_i_2246_, lean_object* v_bs_2247_){
_start:
{
uint8_t v___x_2248_; 
v___x_2248_ = lean_usize_dec_lt(v_i_2246_, v_sz_2245_);
if (v___x_2248_ == 0)
{
return v_bs_2247_;
}
else
{
lean_object* v_v_2249_; lean_object* v___x_2250_; lean_object* v_bs_x27_2251_; lean_object* v___x_2252_; size_t v___x_2253_; size_t v___x_2254_; lean_object* v___x_2255_; 
v_v_2249_ = lean_array_uget(v_bs_2247_, v_i_2246_);
v___x_2250_ = lean_unsigned_to_nat(0u);
v_bs_x27_2251_ = lean_array_uset(v_bs_2247_, v_i_2246_, v___x_2250_);
v___x_2252_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31(v_v_2249_);
v___x_2253_ = ((size_t)1ULL);
v___x_2254_ = lean_usize_add(v_i_2246_, v___x_2253_);
v___x_2255_ = lean_array_uset(v_bs_x27_2251_, v_i_2246_, v___x_2252_);
v_i_2246_ = v___x_2254_;
v_bs_2247_ = v___x_2255_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31(lean_object* v_x_2257_){
_start:
{
if (lean_ptr_tag(v_x_2257_) == 0)
{
lean_object* v_cs_2258_; lean_object* v___x_2260_; uint8_t v_isShared_2261_; uint8_t v_isSharedCheck_2268_; 
v_cs_2258_ = lean_ctor_get(v_x_2257_, 0);
v_isSharedCheck_2268_ = !lean_is_exclusive(v_x_2257_);
if (v_isSharedCheck_2268_ == 0)
{
v___x_2260_ = v_x_2257_;
v_isShared_2261_ = v_isSharedCheck_2268_;
goto v_resetjp_2259_;
}
else
{
lean_inc(v_cs_2258_);
lean_dec(v_x_2257_);
v___x_2260_ = lean_box(0);
v_isShared_2261_ = v_isSharedCheck_2268_;
goto v_resetjp_2259_;
}
v_resetjp_2259_:
{
size_t v_sz_2262_; size_t v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2266_; 
v_sz_2262_ = lean_array_size(v_cs_2258_);
v___x_2263_ = ((size_t)0ULL);
v___x_2264_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31_spec__40(v_sz_2262_, v___x_2263_, v_cs_2258_);
if (v_isShared_2261_ == 0)
{
lean_ctor_set(v___x_2260_, 0, v___x_2264_);
v___x_2266_ = v___x_2260_;
goto v_reusejp_2265_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v___x_2264_);
v___x_2266_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2265_;
}
v_reusejp_2265_:
{
return v___x_2266_;
}
}
}
else
{
lean_object* v_vs_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2279_; 
v_vs_2269_ = lean_ctor_get(v_x_2257_, 0);
v_isSharedCheck_2279_ = !lean_is_exclusive(v_x_2257_);
if (v_isSharedCheck_2279_ == 0)
{
v___x_2271_ = v_x_2257_;
v_isShared_2272_ = v_isSharedCheck_2279_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_vs_2269_);
lean_dec(v_x_2257_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2279_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
size_t v_sz_2273_; size_t v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2277_; 
v_sz_2273_ = lean_array_size(v_vs_2269_);
v___x_2274_ = ((size_t)0ULL);
v___x_2275_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__32(v_sz_2273_, v___x_2274_, v_vs_2269_);
if (v_isShared_2272_ == 0)
{
lean_ctor_set(v___x_2271_, 0, v___x_2275_);
v___x_2277_ = v___x_2271_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v___x_2275_);
v___x_2277_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
return v___x_2277_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31_spec__40___boxed(lean_object* v_sz_2280_, lean_object* v_i_2281_, lean_object* v_bs_2282_){
_start:
{
size_t v_sz_boxed_2283_; size_t v_i_boxed_2284_; lean_object* v_res_2285_; 
v_sz_boxed_2283_ = lean_unbox_usize(v_sz_2280_);
lean_dec(v_sz_2280_);
v_i_boxed_2284_ = lean_unbox_usize(v_i_2281_);
lean_dec(v_i_2281_);
v_res_2285_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31_spec__40(v_sz_boxed_2283_, v_i_boxed_2284_, v_bs_2282_);
return v_res_2285_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(lean_object* v_t_2286_){
_start:
{
lean_object* v_root_2287_; lean_object* v_tail_2288_; lean_object* v_size_2289_; size_t v_shift_2290_; lean_object* v_tailOff_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2302_; 
v_root_2287_ = lean_ctor_get(v_t_2286_, 0);
v_tail_2288_ = lean_ctor_get(v_t_2286_, 1);
v_size_2289_ = lean_ctor_get(v_t_2286_, 2);
v_shift_2290_ = lean_ctor_get_usize(v_t_2286_, 4);
v_tailOff_2291_ = lean_ctor_get(v_t_2286_, 3);
v_isSharedCheck_2302_ = !lean_is_exclusive(v_t_2286_);
if (v_isSharedCheck_2302_ == 0)
{
v___x_2293_ = v_t_2286_;
v_isShared_2294_ = v_isSharedCheck_2302_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_tailOff_2291_);
lean_inc(v_size_2289_);
lean_inc(v_tail_2288_);
lean_inc(v_root_2287_);
lean_dec(v_t_2286_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2302_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___x_2295_; size_t v_sz_2296_; size_t v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2300_; 
v___x_2295_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__31(v_root_2287_);
v_sz_2296_ = lean_array_size(v_tail_2288_);
v___x_2297_ = ((size_t)0ULL);
v___x_2298_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13_spec__32(v_sz_2296_, v___x_2297_, v_tail_2288_);
if (v_isShared_2294_ == 0)
{
lean_ctor_set(v___x_2293_, 1, v___x_2298_);
lean_ctor_set(v___x_2293_, 0, v___x_2295_);
v___x_2300_ = v___x_2293_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2301_; 
v_reuseFailAlloc_2301_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2301_, 0, v___x_2295_);
lean_ctor_set(v_reuseFailAlloc_2301_, 1, v___x_2298_);
lean_ctor_set(v_reuseFailAlloc_2301_, 2, v_size_2289_);
lean_ctor_set(v_reuseFailAlloc_2301_, 3, v_tailOff_2291_);
lean_ctor_set_usize(v_reuseFailAlloc_2301_, 4, v_shift_2290_);
v___x_2300_ = v_reuseFailAlloc_2301_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
return v___x_2300_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(lean_object* v___x_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_){
_start:
{
if (!lean_is_scalar(v_a_2304_))
{
lean_object* v_head_2307_; lean_object* v_tail_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2318_; 
v_head_2307_ = lean_ctor_get(v_a_2304_, 0);
v_tail_2308_ = lean_ctor_get(v_a_2304_, 1);
v_isSharedCheck_2318_ = !lean_is_exclusive(v_a_2304_);
if (v_isSharedCheck_2318_ == 0)
{
v___x_2310_ = v_a_2304_;
v_isShared_2311_ = v_isSharedCheck_2318_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_tail_2308_);
lean_inc(v_head_2307_);
lean_dec(v_a_2304_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2318_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2315_; 
v___x_2312_ = lean_unsigned_to_nat(0u);
v___x_2313_ = lean_array_get_borrowed(v___x_2312_, v___x_2303_, v_head_2307_);
lean_dec(v_head_2307_);
lean_inc(v___x_2313_);
if (v_isShared_2311_ == 0)
{
lean_ctor_set(v___x_2310_, 1, v_a_2305_);
lean_ctor_set(v___x_2310_, 0, v___x_2313_);
v___x_2315_ = v___x_2310_;
goto v_reusejp_2314_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v___x_2313_);
lean_ctor_set(v_reuseFailAlloc_2317_, 1, v_a_2305_);
v___x_2315_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2314_;
}
v_reusejp_2314_:
{
v_a_2304_ = v_tail_2308_;
v_a_2305_ = v___x_2315_;
goto _start;
}
}
}
else
{
lean_object* v___x_2306_; 
v___x_2306_ = l_List_reverse___redArg(v_a_2305_);
return v___x_2306_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12___boxed(lean_object* v___x_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_){
_start:
{
lean_object* v_res_2322_; 
v_res_2322_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(v___x_2319_, v_a_2320_, v_a_2321_);
lean_dec_ref(v___x_2319_);
return v_res_2322_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__0(void){
_start:
{
lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; 
v___x_2323_ = lean_unsigned_to_nat(32u);
v___x_2324_ = lean_mk_empty_array_with_capacity(v___x_2323_);
v___x_2325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2325_, 0, v___x_2324_);
return v___x_2325_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__1(void){
_start:
{
size_t v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; 
v___x_2326_ = ((size_t)5ULL);
v___x_2327_ = lean_unsigned_to_nat(0u);
v___x_2328_ = lean_unsigned_to_nat(32u);
v___x_2329_ = lean_mk_empty_array_with_capacity(v___x_2328_);
v___x_2330_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__0);
v___x_2331_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2331_, 0, v___x_2330_);
lean_ctor_set(v___x_2331_, 1, v___x_2329_);
lean_ctor_set(v___x_2331_, 2, v___x_2327_);
lean_ctor_set(v___x_2331_, 3, v___x_2327_);
lean_ctor_set_usize(v___x_2331_, 4, v___x_2326_);
return v___x_2331_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25(size_t v_sz_2332_, size_t v_i_2333_, lean_object* v_bs_2334_){
_start:
{
uint8_t v___x_2335_; 
v___x_2335_ = lean_usize_dec_lt(v_i_2333_, v_sz_2332_);
if (v___x_2335_ == 0)
{
return v_bs_2334_;
}
else
{
lean_object* v___x_2336_; lean_object* v_bs_x27_2337_; lean_object* v___x_2338_; size_t v___x_2339_; size_t v___x_2340_; lean_object* v___x_2341_; 
v___x_2336_ = lean_unsigned_to_nat(0u);
v_bs_x27_2337_ = lean_array_uset(v_bs_2334_, v_i_2333_, v___x_2336_);
v___x_2338_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___closed__1);
v___x_2339_ = ((size_t)1ULL);
v___x_2340_ = lean_usize_add(v_i_2333_, v___x_2339_);
v___x_2341_ = lean_array_uset(v_bs_x27_2337_, v_i_2333_, v___x_2338_);
v_i_2333_ = v___x_2340_;
v_bs_2334_ = v___x_2341_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25___boxed(lean_object* v_sz_2343_, lean_object* v_i_2344_, lean_object* v_bs_2345_){
_start:
{
size_t v_sz_boxed_2346_; size_t v_i_boxed_2347_; lean_object* v_res_2348_; 
v_sz_boxed_2346_ = lean_unbox_usize(v_sz_2343_);
lean_dec(v_sz_2343_);
v_i_boxed_2347_ = lean_unbox_usize(v_i_2344_);
lean_dec(v_i_2344_);
v_res_2348_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25(v_sz_boxed_2346_, v_i_boxed_2347_, v_bs_2345_);
return v_res_2348_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24_spec__31(size_t v_sz_2349_, size_t v_i_2350_, lean_object* v_bs_2351_){
_start:
{
uint8_t v___x_2352_; 
v___x_2352_ = lean_usize_dec_lt(v_i_2350_, v_sz_2349_);
if (v___x_2352_ == 0)
{
return v_bs_2351_;
}
else
{
lean_object* v_v_2353_; lean_object* v___x_2354_; lean_object* v_bs_x27_2355_; lean_object* v___x_2356_; size_t v___x_2357_; size_t v___x_2358_; lean_object* v___x_2359_; 
v_v_2353_ = lean_array_uget(v_bs_2351_, v_i_2350_);
v___x_2354_ = lean_unsigned_to_nat(0u);
v_bs_x27_2355_ = lean_array_uset(v_bs_2351_, v_i_2350_, v___x_2354_);
v___x_2356_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24(v_v_2353_);
v___x_2357_ = ((size_t)1ULL);
v___x_2358_ = lean_usize_add(v_i_2350_, v___x_2357_);
v___x_2359_ = lean_array_uset(v_bs_x27_2355_, v_i_2350_, v___x_2356_);
v_i_2350_ = v___x_2358_;
v_bs_2351_ = v___x_2359_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24(lean_object* v_x_2361_){
_start:
{
if (lean_ptr_tag(v_x_2361_) == 0)
{
lean_object* v_cs_2362_; lean_object* v___x_2364_; uint8_t v_isShared_2365_; uint8_t v_isSharedCheck_2372_; 
v_cs_2362_ = lean_ctor_get(v_x_2361_, 0);
v_isSharedCheck_2372_ = !lean_is_exclusive(v_x_2361_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2364_ = v_x_2361_;
v_isShared_2365_ = v_isSharedCheck_2372_;
goto v_resetjp_2363_;
}
else
{
lean_inc(v_cs_2362_);
lean_dec(v_x_2361_);
v___x_2364_ = lean_box(0);
v_isShared_2365_ = v_isSharedCheck_2372_;
goto v_resetjp_2363_;
}
v_resetjp_2363_:
{
size_t v_sz_2366_; size_t v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2370_; 
v_sz_2366_ = lean_array_size(v_cs_2362_);
v___x_2367_ = ((size_t)0ULL);
v___x_2368_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24_spec__31(v_sz_2366_, v___x_2367_, v_cs_2362_);
if (v_isShared_2365_ == 0)
{
lean_ctor_set(v___x_2364_, 0, v___x_2368_);
v___x_2370_ = v___x_2364_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___x_2368_);
v___x_2370_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
return v___x_2370_;
}
}
}
else
{
lean_object* v_vs_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2383_; 
v_vs_2373_ = lean_ctor_get(v_x_2361_, 0);
v_isSharedCheck_2383_ = !lean_is_exclusive(v_x_2361_);
if (v_isSharedCheck_2383_ == 0)
{
v___x_2375_ = v_x_2361_;
v_isShared_2376_ = v_isSharedCheck_2383_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_vs_2373_);
lean_dec(v_x_2361_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2383_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
size_t v_sz_2377_; size_t v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2381_; 
v_sz_2377_ = lean_array_size(v_vs_2373_);
v___x_2378_ = ((size_t)0ULL);
v___x_2379_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25(v_sz_2377_, v___x_2378_, v_vs_2373_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 0, v___x_2379_);
v___x_2381_ = v___x_2375_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2379_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24_spec__31___boxed(lean_object* v_sz_2384_, lean_object* v_i_2385_, lean_object* v_bs_2386_){
_start:
{
size_t v_sz_boxed_2387_; size_t v_i_boxed_2388_; lean_object* v_res_2389_; 
v_sz_boxed_2387_ = lean_unbox_usize(v_sz_2384_);
lean_dec(v_sz_2384_);
v_i_boxed_2388_ = lean_unbox_usize(v_i_2385_);
lean_dec(v_i_2385_);
v_res_2389_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24_spec__31(v_sz_boxed_2387_, v_i_boxed_2388_, v_bs_2386_);
return v_res_2389_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(lean_object* v_t_2390_){
_start:
{
lean_object* v_root_2391_; lean_object* v_tail_2392_; lean_object* v_size_2393_; size_t v_shift_2394_; lean_object* v_tailOff_2395_; lean_object* v___x_2397_; uint8_t v_isShared_2398_; uint8_t v_isSharedCheck_2406_; 
v_root_2391_ = lean_ctor_get(v_t_2390_, 0);
v_tail_2392_ = lean_ctor_get(v_t_2390_, 1);
v_size_2393_ = lean_ctor_get(v_t_2390_, 2);
v_shift_2394_ = lean_ctor_get_usize(v_t_2390_, 4);
v_tailOff_2395_ = lean_ctor_get(v_t_2390_, 3);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_t_2390_);
if (v_isSharedCheck_2406_ == 0)
{
v___x_2397_ = v_t_2390_;
v_isShared_2398_ = v_isSharedCheck_2406_;
goto v_resetjp_2396_;
}
else
{
lean_inc(v_tailOff_2395_);
lean_inc(v_size_2393_);
lean_inc(v_tail_2392_);
lean_inc(v_root_2391_);
lean_dec(v_t_2390_);
v___x_2397_ = lean_box(0);
v_isShared_2398_ = v_isSharedCheck_2406_;
goto v_resetjp_2396_;
}
v_resetjp_2396_:
{
lean_object* v___x_2399_; size_t v_sz_2400_; size_t v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2399_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__24(v_root_2391_);
v_sz_2400_ = lean_array_size(v_tail_2392_);
v___x_2401_ = ((size_t)0ULL);
v___x_2402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10_spec__25(v_sz_2400_, v___x_2401_, v_tail_2392_);
if (v_isShared_2398_ == 0)
{
lean_ctor_set(v___x_2397_, 1, v___x_2402_);
lean_ctor_set(v___x_2397_, 0, v___x_2399_);
v___x_2404_ = v___x_2397_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2399_);
lean_ctor_set(v_reuseFailAlloc_2405_, 1, v___x_2402_);
lean_ctor_set(v_reuseFailAlloc_2405_, 2, v_size_2393_);
lean_ctor_set(v_reuseFailAlloc_2405_, 3, v_tailOff_2395_);
lean_ctor_set_usize(v_reuseFailAlloc_2405_, 4, v_shift_2394_);
v___x_2404_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
return v___x_2404_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__19(size_t v_sz_2407_, size_t v_i_2408_, lean_object* v_bs_2409_){
_start:
{
uint8_t v___x_2410_; 
v___x_2410_ = lean_usize_dec_lt(v_i_2408_, v_sz_2407_);
if (v___x_2410_ == 0)
{
return v_bs_2409_;
}
else
{
lean_object* v___x_2411_; lean_object* v_bs_x27_2412_; lean_object* v___x_2413_; size_t v___x_2414_; size_t v___x_2415_; lean_object* v___x_2416_; 
v___x_2411_ = lean_unsigned_to_nat(0u);
v_bs_x27_2412_ = lean_array_uset(v_bs_2409_, v_i_2408_, v___x_2411_);
v___x_2413_ = lean_box(0);
v___x_2414_ = ((size_t)1ULL);
v___x_2415_ = lean_usize_add(v_i_2408_, v___x_2414_);
v___x_2416_ = lean_array_uset(v_bs_x27_2412_, v_i_2408_, v___x_2413_);
v_i_2408_ = v___x_2415_;
v_bs_2409_ = v___x_2416_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__19___boxed(lean_object* v_sz_2418_, lean_object* v_i_2419_, lean_object* v_bs_2420_){
_start:
{
size_t v_sz_boxed_2421_; size_t v_i_boxed_2422_; lean_object* v_res_2423_; 
v_sz_boxed_2421_ = lean_unbox_usize(v_sz_2418_);
lean_dec(v_sz_2418_);
v_i_boxed_2422_ = lean_unbox_usize(v_i_2419_);
lean_dec(v_i_2419_);
v_res_2423_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__19(v_sz_boxed_2421_, v_i_boxed_2422_, v_bs_2420_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18_spec__23(size_t v_sz_2424_, size_t v_i_2425_, lean_object* v_bs_2426_){
_start:
{
uint8_t v___x_2427_; 
v___x_2427_ = lean_usize_dec_lt(v_i_2425_, v_sz_2424_);
if (v___x_2427_ == 0)
{
return v_bs_2426_;
}
else
{
lean_object* v_v_2428_; lean_object* v___x_2429_; lean_object* v_bs_x27_2430_; lean_object* v___x_2431_; size_t v___x_2432_; size_t v___x_2433_; lean_object* v___x_2434_; 
v_v_2428_ = lean_array_uget(v_bs_2426_, v_i_2425_);
v___x_2429_ = lean_unsigned_to_nat(0u);
v_bs_x27_2430_ = lean_array_uset(v_bs_2426_, v_i_2425_, v___x_2429_);
v___x_2431_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18(v_v_2428_);
v___x_2432_ = ((size_t)1ULL);
v___x_2433_ = lean_usize_add(v_i_2425_, v___x_2432_);
v___x_2434_ = lean_array_uset(v_bs_x27_2430_, v_i_2425_, v___x_2431_);
v_i_2425_ = v___x_2433_;
v_bs_2426_ = v___x_2434_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18(lean_object* v_x_2436_){
_start:
{
if (lean_ptr_tag(v_x_2436_) == 0)
{
lean_object* v_cs_2437_; lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2447_; 
v_cs_2437_ = lean_ctor_get(v_x_2436_, 0);
v_isSharedCheck_2447_ = !lean_is_exclusive(v_x_2436_);
if (v_isSharedCheck_2447_ == 0)
{
v___x_2439_ = v_x_2436_;
v_isShared_2440_ = v_isSharedCheck_2447_;
goto v_resetjp_2438_;
}
else
{
lean_inc(v_cs_2437_);
lean_dec(v_x_2436_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2447_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
size_t v_sz_2441_; size_t v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2445_; 
v_sz_2441_ = lean_array_size(v_cs_2437_);
v___x_2442_ = ((size_t)0ULL);
v___x_2443_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18_spec__23(v_sz_2441_, v___x_2442_, v_cs_2437_);
if (v_isShared_2440_ == 0)
{
lean_ctor_set(v___x_2439_, 0, v___x_2443_);
v___x_2445_ = v___x_2439_;
goto v_reusejp_2444_;
}
else
{
lean_object* v_reuseFailAlloc_2446_; 
v_reuseFailAlloc_2446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2446_, 0, v___x_2443_);
v___x_2445_ = v_reuseFailAlloc_2446_;
goto v_reusejp_2444_;
}
v_reusejp_2444_:
{
return v___x_2445_;
}
}
}
else
{
lean_object* v_vs_2448_; lean_object* v___x_2450_; uint8_t v_isShared_2451_; uint8_t v_isSharedCheck_2458_; 
v_vs_2448_ = lean_ctor_get(v_x_2436_, 0);
v_isSharedCheck_2458_ = !lean_is_exclusive(v_x_2436_);
if (v_isSharedCheck_2458_ == 0)
{
v___x_2450_ = v_x_2436_;
v_isShared_2451_ = v_isSharedCheck_2458_;
goto v_resetjp_2449_;
}
else
{
lean_inc(v_vs_2448_);
lean_dec(v_x_2436_);
v___x_2450_ = lean_box(0);
v_isShared_2451_ = v_isSharedCheck_2458_;
goto v_resetjp_2449_;
}
v_resetjp_2449_:
{
size_t v_sz_2452_; size_t v___x_2453_; lean_object* v___x_2454_; lean_object* v___x_2456_; 
v_sz_2452_ = lean_array_size(v_vs_2448_);
v___x_2453_ = ((size_t)0ULL);
v___x_2454_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__19(v_sz_2452_, v___x_2453_, v_vs_2448_);
if (v_isShared_2451_ == 0)
{
lean_ctor_set(v___x_2450_, 0, v___x_2454_);
v___x_2456_ = v___x_2450_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2454_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18_spec__23___boxed(lean_object* v_sz_2459_, lean_object* v_i_2460_, lean_object* v_bs_2461_){
_start:
{
size_t v_sz_boxed_2462_; size_t v_i_boxed_2463_; lean_object* v_res_2464_; 
v_sz_boxed_2462_ = lean_unbox_usize(v_sz_2459_);
lean_dec(v_sz_2459_);
v_i_boxed_2463_ = lean_unbox_usize(v_i_2460_);
lean_dec(v_i_2460_);
v_res_2464_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18_spec__23(v_sz_boxed_2462_, v_i_boxed_2463_, v_bs_2461_);
return v_res_2464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(lean_object* v_t_2465_){
_start:
{
lean_object* v_root_2466_; lean_object* v_tail_2467_; lean_object* v_size_2468_; size_t v_shift_2469_; lean_object* v_tailOff_2470_; lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2481_; 
v_root_2466_ = lean_ctor_get(v_t_2465_, 0);
v_tail_2467_ = lean_ctor_get(v_t_2465_, 1);
v_size_2468_ = lean_ctor_get(v_t_2465_, 2);
v_shift_2469_ = lean_ctor_get_usize(v_t_2465_, 4);
v_tailOff_2470_ = lean_ctor_get(v_t_2465_, 3);
v_isSharedCheck_2481_ = !lean_is_exclusive(v_t_2465_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2472_ = v_t_2465_;
v_isShared_2473_ = v_isSharedCheck_2481_;
goto v_resetjp_2471_;
}
else
{
lean_inc(v_tailOff_2470_);
lean_inc(v_size_2468_);
lean_inc(v_tail_2467_);
lean_inc(v_root_2466_);
lean_dec(v_t_2465_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2481_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v___x_2474_; size_t v_sz_2475_; size_t v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2479_; 
v___x_2474_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__18(v_root_2466_);
v_sz_2475_ = lean_array_size(v_tail_2467_);
v___x_2476_ = ((size_t)0ULL);
v___x_2477_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8_spec__19(v_sz_2475_, v___x_2476_, v_tail_2467_);
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 1, v___x_2477_);
lean_ctor_set(v___x_2472_, 0, v___x_2474_);
v___x_2479_ = v___x_2472_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v___x_2474_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v___x_2477_);
lean_ctor_set(v_reuseFailAlloc_2480_, 2, v_size_2468_);
lean_ctor_set(v_reuseFailAlloc_2480_, 3, v_tailOff_2470_);
lean_ctor_set_usize(v_reuseFailAlloc_2480_, 4, v_shift_2469_);
v___x_2479_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
return v___x_2479_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__28(lean_object* v___x_2482_, lean_object* v_a_2483_, size_t v_sz_2484_, size_t v_i_2485_, lean_object* v_bs_2486_){
_start:
{
uint8_t v___x_2487_; 
v___x_2487_ = lean_usize_dec_lt(v_i_2485_, v_sz_2484_);
if (v___x_2487_ == 0)
{
lean_dec(v_a_2483_);
return v_bs_2486_;
}
else
{
lean_object* v_v_2488_; lean_object* v___x_2489_; lean_object* v_bs_x27_2490_; lean_object* v___y_2492_; 
v_v_2488_ = lean_array_uget(v_bs_2486_, v_i_2485_);
v___x_2489_ = lean_unsigned_to_nat(0u);
v_bs_x27_2490_ = lean_array_uset(v_bs_2486_, v_i_2485_, v___x_2489_);
if (!lean_is_scalar(v_v_2488_))
{
lean_object* v_val_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2516_; 
v_val_2497_ = lean_ctor_get(v_v_2488_, 0);
v_isSharedCheck_2516_ = !lean_is_exclusive(v_v_2488_);
if (v_isSharedCheck_2516_ == 0)
{
v___x_2499_ = v_v_2488_;
v_isShared_2500_ = v_isSharedCheck_2516_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_val_2497_);
lean_dec(v_v_2488_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2516_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v___x_2501_; lean_object* v_p_2502_; lean_object* v_h_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2514_; 
v___x_2501_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_reorder(v_val_2497_, v___x_2482_);
v_p_2502_ = lean_ctor_get(v___x_2501_, 0);
v_h_2503_ = lean_ctor_get(v___x_2501_, 1);
v_isSharedCheck_2514_ = !lean_is_exclusive(v___x_2501_);
if (v_isSharedCheck_2514_ == 0)
{
lean_object* v_unused_2515_; 
v_unused_2515_ = lean_ctor_get(v___x_2501_, 2);
lean_dec(v_unused_2515_);
v___x_2505_ = v___x_2501_;
v_isShared_2506_ = v_isSharedCheck_2514_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_h_2503_);
lean_inc(v_p_2502_);
lean_dec(v___x_2501_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2514_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v___x_2508_; 
lean_inc(v_a_2483_);
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 0, v_a_2483_);
v___x_2508_ = v___x_2499_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_a_2483_);
v___x_2508_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
lean_object* v___x_2510_; 
if (v_isShared_2506_ == 0)
{
lean_ctor_set(v___x_2505_, 2, v___x_2508_);
v___x_2510_ = v___x_2505_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2512_; 
v_reuseFailAlloc_2512_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2512_, 0, v_p_2502_);
lean_ctor_set(v_reuseFailAlloc_2512_, 1, v_h_2503_);
lean_ctor_set(v_reuseFailAlloc_2512_, 2, v___x_2508_);
v___x_2510_ = v_reuseFailAlloc_2512_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
lean_object* v___x_2511_; 
v___x_2511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2511_, 0, v___x_2510_);
v___y_2492_ = v___x_2511_;
goto v___jp_2491_;
}
}
}
}
}
else
{
v___y_2492_ = v_v_2488_;
goto v___jp_2491_;
}
v___jp_2491_:
{
size_t v___x_2493_; size_t v___x_2494_; lean_object* v___x_2495_; 
v___x_2493_ = ((size_t)1ULL);
v___x_2494_ = lean_usize_add(v_i_2485_, v___x_2493_);
v___x_2495_ = lean_array_uset(v_bs_x27_2490_, v_i_2485_, v___y_2492_);
v_i_2485_ = v___x_2494_;
v_bs_2486_ = v___x_2495_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__28___boxed(lean_object* v___x_2517_, lean_object* v_a_2518_, lean_object* v_sz_2519_, lean_object* v_i_2520_, lean_object* v_bs_2521_){
_start:
{
size_t v_sz_boxed_2522_; size_t v_i_boxed_2523_; lean_object* v_res_2524_; 
v_sz_boxed_2522_ = lean_unbox_usize(v_sz_2519_);
lean_dec(v_sz_2519_);
v_i_boxed_2523_ = lean_unbox_usize(v_i_2520_);
lean_dec(v_i_2520_);
v_res_2524_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__28(v___x_2517_, v_a_2518_, v_sz_boxed_2522_, v_i_boxed_2523_, v_bs_2521_);
lean_dec_ref(v___x_2517_);
return v_res_2524_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27_spec__35(lean_object* v___x_2525_, lean_object* v_a_2526_, size_t v_sz_2527_, size_t v_i_2528_, lean_object* v_bs_2529_){
_start:
{
uint8_t v___x_2530_; 
v___x_2530_ = lean_usize_dec_lt(v_i_2528_, v_sz_2527_);
if (v___x_2530_ == 0)
{
lean_dec(v_a_2526_);
return v_bs_2529_;
}
else
{
lean_object* v_v_2531_; lean_object* v___x_2532_; lean_object* v_bs_x27_2533_; lean_object* v___x_2534_; size_t v___x_2535_; size_t v___x_2536_; lean_object* v___x_2537_; 
v_v_2531_ = lean_array_uget(v_bs_2529_, v_i_2528_);
v___x_2532_ = lean_unsigned_to_nat(0u);
v_bs_x27_2533_ = lean_array_uset(v_bs_2529_, v_i_2528_, v___x_2532_);
lean_inc(v_a_2526_);
v___x_2534_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27(v___x_2525_, v_a_2526_, v_v_2531_);
v___x_2535_ = ((size_t)1ULL);
v___x_2536_ = lean_usize_add(v_i_2528_, v___x_2535_);
v___x_2537_ = lean_array_uset(v_bs_x27_2533_, v_i_2528_, v___x_2534_);
v_i_2528_ = v___x_2536_;
v_bs_2529_ = v___x_2537_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27(lean_object* v___x_2539_, lean_object* v_a_2540_, lean_object* v_x_2541_){
_start:
{
if (lean_ptr_tag(v_x_2541_) == 0)
{
lean_object* v_cs_2542_; lean_object* v___x_2544_; uint8_t v_isShared_2545_; uint8_t v_isSharedCheck_2552_; 
v_cs_2542_ = lean_ctor_get(v_x_2541_, 0);
v_isSharedCheck_2552_ = !lean_is_exclusive(v_x_2541_);
if (v_isSharedCheck_2552_ == 0)
{
v___x_2544_ = v_x_2541_;
v_isShared_2545_ = v_isSharedCheck_2552_;
goto v_resetjp_2543_;
}
else
{
lean_inc(v_cs_2542_);
lean_dec(v_x_2541_);
v___x_2544_ = lean_box(0);
v_isShared_2545_ = v_isSharedCheck_2552_;
goto v_resetjp_2543_;
}
v_resetjp_2543_:
{
size_t v_sz_2546_; size_t v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2550_; 
v_sz_2546_ = lean_array_size(v_cs_2542_);
v___x_2547_ = ((size_t)0ULL);
v___x_2548_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27_spec__35(v___x_2539_, v_a_2540_, v_sz_2546_, v___x_2547_, v_cs_2542_);
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 0, v___x_2548_);
v___x_2550_ = v___x_2544_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v___x_2548_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
}
else
{
lean_object* v_vs_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2563_; 
v_vs_2553_ = lean_ctor_get(v_x_2541_, 0);
v_isSharedCheck_2563_ = !lean_is_exclusive(v_x_2541_);
if (v_isSharedCheck_2563_ == 0)
{
v___x_2555_ = v_x_2541_;
v_isShared_2556_ = v_isSharedCheck_2563_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_vs_2553_);
lean_dec(v_x_2541_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2563_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
size_t v_sz_2557_; size_t v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2561_; 
v_sz_2557_ = lean_array_size(v_vs_2553_);
v___x_2558_ = ((size_t)0ULL);
v___x_2559_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__28(v___x_2539_, v_a_2540_, v_sz_2557_, v___x_2558_, v_vs_2553_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set(v___x_2555_, 0, v___x_2559_);
v___x_2561_ = v___x_2555_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2562_; 
v_reuseFailAlloc_2562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2562_, 0, v___x_2559_);
v___x_2561_ = v_reuseFailAlloc_2562_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
return v___x_2561_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27___boxed(lean_object* v___x_2564_, lean_object* v_a_2565_, lean_object* v_x_2566_){
_start:
{
lean_object* v_res_2567_; 
v_res_2567_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27(v___x_2564_, v_a_2565_, v_x_2566_);
lean_dec_ref(v___x_2564_);
return v_res_2567_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27_spec__35___boxed(lean_object* v___x_2568_, lean_object* v_a_2569_, lean_object* v_sz_2570_, lean_object* v_i_2571_, lean_object* v_bs_2572_){
_start:
{
size_t v_sz_boxed_2573_; size_t v_i_boxed_2574_; lean_object* v_res_2575_; 
v_sz_boxed_2573_ = lean_unbox_usize(v_sz_2570_);
lean_dec(v_sz_2570_);
v_i_boxed_2574_ = lean_unbox_usize(v_i_2571_);
lean_dec(v_i_2571_);
v_res_2575_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27_spec__35(v___x_2568_, v_a_2569_, v_sz_boxed_2573_, v_i_boxed_2574_, v_bs_2572_);
lean_dec_ref(v___x_2568_);
return v_res_2575_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(lean_object* v___x_2576_, lean_object* v_a_2577_, lean_object* v_t_2578_){
_start:
{
lean_object* v_root_2579_; lean_object* v_tail_2580_; lean_object* v_size_2581_; size_t v_shift_2582_; lean_object* v_tailOff_2583_; lean_object* v___x_2585_; uint8_t v_isShared_2586_; uint8_t v_isSharedCheck_2594_; 
v_root_2579_ = lean_ctor_get(v_t_2578_, 0);
v_tail_2580_ = lean_ctor_get(v_t_2578_, 1);
v_size_2581_ = lean_ctor_get(v_t_2578_, 2);
v_shift_2582_ = lean_ctor_get_usize(v_t_2578_, 4);
v_tailOff_2583_ = lean_ctor_get(v_t_2578_, 3);
v_isSharedCheck_2594_ = !lean_is_exclusive(v_t_2578_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2585_ = v_t_2578_;
v_isShared_2586_ = v_isSharedCheck_2594_;
goto v_resetjp_2584_;
}
else
{
lean_inc(v_tailOff_2583_);
lean_inc(v_size_2581_);
lean_inc(v_tail_2580_);
lean_inc(v_root_2579_);
lean_dec(v_t_2578_);
v___x_2585_ = lean_box(0);
v_isShared_2586_ = v_isSharedCheck_2594_;
goto v_resetjp_2584_;
}
v_resetjp_2584_:
{
lean_object* v___x_2587_; size_t v_sz_2588_; size_t v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2592_; 
lean_inc(v_a_2577_);
v___x_2587_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__27(v___x_2576_, v_a_2577_, v_root_2579_);
v_sz_2588_ = lean_array_size(v_tail_2580_);
v___x_2589_ = ((size_t)0ULL);
v___x_2590_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11_spec__28(v___x_2576_, v_a_2577_, v_sz_2588_, v___x_2589_, v_tail_2580_);
if (v_isShared_2586_ == 0)
{
lean_ctor_set(v___x_2585_, 1, v___x_2590_);
lean_ctor_set(v___x_2585_, 0, v___x_2587_);
v___x_2592_ = v___x_2585_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v___x_2587_);
lean_ctor_set(v_reuseFailAlloc_2593_, 1, v___x_2590_);
lean_ctor_set(v_reuseFailAlloc_2593_, 2, v_size_2581_);
lean_ctor_set(v_reuseFailAlloc_2593_, 3, v_tailOff_2583_);
lean_ctor_set_usize(v_reuseFailAlloc_2593_, 4, v_shift_2582_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11___boxed(lean_object* v___x_2595_, lean_object* v_a_2596_, lean_object* v_t_2597_){
_start:
{
lean_object* v_res_2598_; 
v_res_2598_ = l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(v___x_2595_, v_a_2596_, v_t_2597_);
lean_dec_ref(v___x_2595_);
return v_res_2598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___redArg(lean_object* v_f_2599_, lean_object* v_as_2600_, lean_object* v_i_2601_, lean_object* v_acc_2602_){
_start:
{
lean_object* v___x_2603_; uint8_t v___x_2604_; 
v___x_2603_ = lean_array_get_size(v_as_2600_);
v___x_2604_ = lean_nat_dec_eq(v_i_2601_, v___x_2603_);
if (v___x_2604_ == 0)
{
lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; 
v___x_2605_ = lean_array_fget_borrowed(v_as_2600_, v_i_2601_);
lean_inc(v_f_2599_);
lean_inc(v___x_2605_);
v___x_2606_ = lean_apply_1(v_f_2599_, v___x_2605_);
v___x_2607_ = lean_unsigned_to_nat(1u);
v___x_2608_ = lean_nat_add(v_i_2601_, v___x_2607_);
lean_dec(v_i_2601_);
v___x_2609_ = lean_array_push(v_acc_2602_, v___x_2606_);
v_i_2601_ = v___x_2608_;
v_acc_2602_ = v___x_2609_;
goto _start;
}
else
{
lean_dec(v_i_2601_);
lean_dec(v_f_2599_);
return v_acc_2602_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___redArg___boxed(lean_object* v_f_2611_, lean_object* v_as_2612_, lean_object* v_i_2613_, lean_object* v_acc_2614_){
_start:
{
lean_object* v_res_2615_; 
v_res_2615_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___redArg(v_f_2611_, v_as_2612_, v_i_2613_, v_acc_2614_);
lean_dec_ref(v_as_2612_);
return v_res_2615_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___redArg(lean_object* v_f_2616_, lean_object* v_as_2617_){
_start:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2618_ = lean_unsigned_to_nat(0u);
v___x_2619_ = lean_array_get_size(v_as_2617_);
v___x_2620_ = lean_mk_empty_array_with_capacity(v___x_2619_);
v___x_2621_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___redArg(v_f_2616_, v_as_2617_, v___x_2618_, v___x_2620_);
return v___x_2621_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___redArg___boxed(lean_object* v_f_2622_, lean_object* v_as_2623_){
_start:
{
lean_object* v_res_2624_; 
v_res_2624_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___redArg(v_f_2622_, v_as_2623_);
lean_dec_ref(v_as_2623_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___redArg(lean_object* v_f_2625_, size_t v_sz_2626_, size_t v_i_2627_, lean_object* v_bs_2628_){
_start:
{
uint8_t v___x_2629_; 
v___x_2629_ = lean_usize_dec_lt(v_i_2627_, v_sz_2626_);
if (v___x_2629_ == 0)
{
lean_dec(v_f_2625_);
return v_bs_2628_;
}
else
{
lean_object* v_v_2630_; lean_object* v___x_2631_; lean_object* v_bs_x27_2632_; lean_object* v___y_2634_; 
v_v_2630_ = lean_array_uget(v_bs_2628_, v_i_2627_);
v___x_2631_ = lean_unsigned_to_nat(0u);
v_bs_x27_2632_ = lean_array_uset(v_bs_2628_, v_i_2627_, v___x_2631_);
switch(lean_obj_tag(v_v_2630_))
{
case 0:
{
lean_object* v_key_2639_; lean_object* v_val_2640_; lean_object* v___x_2642_; uint8_t v_isShared_2643_; uint8_t v_isSharedCheck_2648_; 
v_key_2639_ = lean_ctor_get(v_v_2630_, 0);
v_val_2640_ = lean_ctor_get(v_v_2630_, 1);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_v_2630_);
if (v_isSharedCheck_2648_ == 0)
{
v___x_2642_ = v_v_2630_;
v_isShared_2643_ = v_isSharedCheck_2648_;
goto v_resetjp_2641_;
}
else
{
lean_inc(v_val_2640_);
lean_inc(v_key_2639_);
lean_dec(v_v_2630_);
v___x_2642_ = lean_box(0);
v_isShared_2643_ = v_isSharedCheck_2648_;
goto v_resetjp_2641_;
}
v_resetjp_2641_:
{
lean_object* v___x_2644_; lean_object* v___x_2646_; 
lean_inc(v_f_2625_);
v___x_2644_ = lean_apply_1(v_f_2625_, v_val_2640_);
if (v_isShared_2643_ == 0)
{
lean_ctor_set(v___x_2642_, 1, v___x_2644_);
v___x_2646_ = v___x_2642_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v_key_2639_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v___x_2644_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
v___y_2634_ = v___x_2646_;
goto v___jp_2633_;
}
}
}
case 1:
{
lean_object* v_node_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2657_; 
v_node_2649_ = lean_ctor_get(v_v_2630_, 0);
v_isSharedCheck_2657_ = !lean_is_exclusive(v_v_2630_);
if (v_isSharedCheck_2657_ == 0)
{
v___x_2651_ = v_v_2630_;
v_isShared_2652_ = v_isSharedCheck_2657_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_node_2649_);
lean_dec(v_v_2630_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2657_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v___x_2653_; lean_object* v___x_2655_; 
lean_inc(v_f_2625_);
v___x_2653_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_2625_, v_node_2649_);
if (v_isShared_2652_ == 0)
{
lean_ctor_set(v___x_2651_, 0, v___x_2653_);
v___x_2655_ = v___x_2651_;
goto v_reusejp_2654_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2653_);
v___x_2655_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2654_;
}
v_reusejp_2654_:
{
v___y_2634_ = v___x_2655_;
goto v___jp_2633_;
}
}
}
default: 
{
lean_object* v___x_2658_; 
v___x_2658_ = lean_box(2);
v___y_2634_ = v___x_2658_;
goto v___jp_2633_;
}
}
v___jp_2633_:
{
size_t v___x_2635_; size_t v___x_2636_; lean_object* v___x_2637_; 
v___x_2635_ = ((size_t)1ULL);
v___x_2636_ = lean_usize_add(v_i_2627_, v___x_2635_);
v___x_2637_ = lean_array_uset(v_bs_x27_2632_, v_i_2627_, v___y_2634_);
v_i_2627_ = v___x_2636_;
v_bs_2628_ = v___x_2637_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(lean_object* v_f_2659_, lean_object* v_n_2660_){
_start:
{
if (lean_ptr_tag(v_n_2660_) == 0)
{
lean_object* v_es_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2671_; 
v_es_2661_ = lean_ctor_get(v_n_2660_, 0);
v_isSharedCheck_2671_ = !lean_is_exclusive(v_n_2660_);
if (v_isSharedCheck_2671_ == 0)
{
v___x_2663_ = v_n_2660_;
v_isShared_2664_ = v_isSharedCheck_2671_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_es_2661_);
lean_dec(v_n_2660_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2671_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
size_t v_sz_2665_; size_t v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2669_; 
v_sz_2665_ = lean_array_size(v_es_2661_);
v___x_2666_ = ((size_t)0ULL);
v___x_2667_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___redArg(v_f_2659_, v_sz_2665_, v___x_2666_, v_es_2661_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set(v___x_2663_, 0, v___x_2667_);
v___x_2669_ = v___x_2663_;
goto v_reusejp_2668_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v___x_2667_);
v___x_2669_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2668_;
}
v_reusejp_2668_:
{
return v___x_2669_;
}
}
}
else
{
lean_object* v_ks_2672_; lean_object* v_vs_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2681_; 
v_ks_2672_ = lean_ctor_get(v_n_2660_, 0);
v_vs_2673_ = lean_ctor_get(v_n_2660_, 1);
v_isSharedCheck_2681_ = !lean_is_exclusive(v_n_2660_);
if (v_isSharedCheck_2681_ == 0)
{
v___x_2675_ = v_n_2660_;
v_isShared_2676_ = v_isSharedCheck_2681_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_vs_2673_);
lean_inc(v_ks_2672_);
lean_dec(v_n_2660_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2681_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v_val_2677_; lean_object* v___x_2679_; 
v_val_2677_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___redArg(v_f_2659_, v_vs_2673_);
lean_dec_ref(v_vs_2673_);
if (v_isShared_2676_ == 0)
{
lean_ctor_set(v___x_2675_, 1, v_val_2677_);
v___x_2679_ = v___x_2675_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2680_; 
v_reuseFailAlloc_2680_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2680_, 0, v_ks_2672_);
lean_ctor_set(v_reuseFailAlloc_2680_, 1, v_val_2677_);
v___x_2679_ = v_reuseFailAlloc_2680_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
return v___x_2679_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___redArg___boxed(lean_object* v_f_2682_, lean_object* v_sz_2683_, lean_object* v_i_2684_, lean_object* v_bs_2685_){
_start:
{
size_t v_sz_boxed_2686_; size_t v_i_boxed_2687_; lean_object* v_res_2688_; 
v_sz_boxed_2686_ = lean_unbox_usize(v_sz_2683_);
lean_dec(v_sz_2683_);
v_i_boxed_2687_ = lean_unbox_usize(v_i_2684_);
lean_dec(v_i_2684_);
v_res_2688_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___redArg(v_f_2682_, v_sz_boxed_2686_, v_i_boxed_2687_, v_bs_2685_);
return v_res_2688_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0(lean_object* v_f_2689_, lean_object* v_x_2690_){
_start:
{
lean_object* v___x_2691_; 
v___x_2691_ = lean_apply_1(v_f_2689_, v_x_2690_);
return v___x_2691_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(lean_object* v_pm_2692_, lean_object* v_f_2693_){
_start:
{
lean_object* v___f_2694_; lean_object* v___x_2695_; 
v___f_2694_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2694_, 0, v_f_2693_);
v___x_2695_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v___f_2694_, v_pm_2692_);
return v___x_2695_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__0(void){
_start:
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; 
v___x_2696_ = lean_unsigned_to_nat(32u);
v___x_2697_ = lean_mk_empty_array_with_capacity(v___x_2696_);
v___x_2698_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2697_);
return v___x_2698_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__1(void){
_start:
{
size_t v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v___x_2699_ = ((size_t)5ULL);
v___x_2700_ = lean_unsigned_to_nat(0u);
v___x_2701_ = lean_unsigned_to_nat(32u);
v___x_2702_ = lean_mk_empty_array_with_capacity(v___x_2701_);
v___x_2703_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__0);
v___x_2704_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2704_, 0, v___x_2703_);
lean_ctor_set(v___x_2704_, 1, v___x_2702_);
lean_ctor_set(v___x_2704_, 2, v___x_2700_);
lean_ctor_set(v___x_2704_, 3, v___x_2700_);
lean_ctor_set_usize(v___x_2704_, 4, v___x_2699_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22(size_t v_sz_2705_, size_t v_i_2706_, lean_object* v_bs_2707_){
_start:
{
uint8_t v___x_2708_; 
v___x_2708_ = lean_usize_dec_lt(v_i_2706_, v_sz_2705_);
if (v___x_2708_ == 0)
{
return v_bs_2707_;
}
else
{
lean_object* v___x_2709_; lean_object* v_bs_x27_2710_; lean_object* v___x_2711_; size_t v___x_2712_; size_t v___x_2713_; lean_object* v___x_2714_; 
v___x_2709_ = lean_unsigned_to_nat(0u);
v_bs_x27_2710_ = lean_array_uset(v_bs_2707_, v_i_2706_, v___x_2709_);
v___x_2711_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___closed__1);
v___x_2712_ = ((size_t)1ULL);
v___x_2713_ = lean_usize_add(v_i_2706_, v___x_2712_);
v___x_2714_ = lean_array_uset(v_bs_x27_2710_, v_i_2706_, v___x_2711_);
v_i_2706_ = v___x_2713_;
v_bs_2707_ = v___x_2714_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22___boxed(lean_object* v_sz_2716_, lean_object* v_i_2717_, lean_object* v_bs_2718_){
_start:
{
size_t v_sz_boxed_2719_; size_t v_i_boxed_2720_; lean_object* v_res_2721_; 
v_sz_boxed_2719_ = lean_unbox_usize(v_sz_2716_);
lean_dec(v_sz_2716_);
v_i_boxed_2720_ = lean_unbox_usize(v_i_2717_);
lean_dec(v_i_2717_);
v_res_2721_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22(v_sz_boxed_2719_, v_i_boxed_2720_, v_bs_2718_);
return v_res_2721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21_spec__27(size_t v_sz_2722_, size_t v_i_2723_, lean_object* v_bs_2724_){
_start:
{
uint8_t v___x_2725_; 
v___x_2725_ = lean_usize_dec_lt(v_i_2723_, v_sz_2722_);
if (v___x_2725_ == 0)
{
return v_bs_2724_;
}
else
{
lean_object* v_v_2726_; lean_object* v___x_2727_; lean_object* v_bs_x27_2728_; lean_object* v___x_2729_; size_t v___x_2730_; size_t v___x_2731_; lean_object* v___x_2732_; 
v_v_2726_ = lean_array_uget(v_bs_2724_, v_i_2723_);
v___x_2727_ = lean_unsigned_to_nat(0u);
v_bs_x27_2728_ = lean_array_uset(v_bs_2724_, v_i_2723_, v___x_2727_);
v___x_2729_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21(v_v_2726_);
v___x_2730_ = ((size_t)1ULL);
v___x_2731_ = lean_usize_add(v_i_2723_, v___x_2730_);
v___x_2732_ = lean_array_uset(v_bs_x27_2728_, v_i_2723_, v___x_2729_);
v_i_2723_ = v___x_2731_;
v_bs_2724_ = v___x_2732_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21(lean_object* v_x_2734_){
_start:
{
if (lean_ptr_tag(v_x_2734_) == 0)
{
lean_object* v_cs_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2745_; 
v_cs_2735_ = lean_ctor_get(v_x_2734_, 0);
v_isSharedCheck_2745_ = !lean_is_exclusive(v_x_2734_);
if (v_isSharedCheck_2745_ == 0)
{
v___x_2737_ = v_x_2734_;
v_isShared_2738_ = v_isSharedCheck_2745_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_cs_2735_);
lean_dec(v_x_2734_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2745_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
size_t v_sz_2739_; size_t v___x_2740_; lean_object* v___x_2741_; lean_object* v___x_2743_; 
v_sz_2739_ = lean_array_size(v_cs_2735_);
v___x_2740_ = ((size_t)0ULL);
v___x_2741_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21_spec__27(v_sz_2739_, v___x_2740_, v_cs_2735_);
if (v_isShared_2738_ == 0)
{
lean_ctor_set(v___x_2737_, 0, v___x_2741_);
v___x_2743_ = v___x_2737_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2744_; 
v_reuseFailAlloc_2744_ = lean_alloc_ctor(0, 1, 0);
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
else
{
lean_object* v_vs_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2756_; 
v_vs_2746_ = lean_ctor_get(v_x_2734_, 0);
v_isSharedCheck_2756_ = !lean_is_exclusive(v_x_2734_);
if (v_isSharedCheck_2756_ == 0)
{
v___x_2748_ = v_x_2734_;
v_isShared_2749_ = v_isSharedCheck_2756_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_vs_2746_);
lean_dec(v_x_2734_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2756_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
size_t v_sz_2750_; size_t v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2754_; 
v_sz_2750_ = lean_array_size(v_vs_2746_);
v___x_2751_ = ((size_t)0ULL);
v___x_2752_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22(v_sz_2750_, v___x_2751_, v_vs_2746_);
if (v_isShared_2749_ == 0)
{
lean_ctor_set(v___x_2748_, 0, v___x_2752_);
v___x_2754_ = v___x_2748_;
goto v_reusejp_2753_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v___x_2752_);
v___x_2754_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2753_;
}
v_reusejp_2753_:
{
return v___x_2754_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21_spec__27___boxed(lean_object* v_sz_2757_, lean_object* v_i_2758_, lean_object* v_bs_2759_){
_start:
{
size_t v_sz_boxed_2760_; size_t v_i_boxed_2761_; lean_object* v_res_2762_; 
v_sz_boxed_2760_ = lean_unbox_usize(v_sz_2757_);
lean_dec(v_sz_2757_);
v_i_boxed_2761_ = lean_unbox_usize(v_i_2758_);
lean_dec(v_i_2758_);
v_res_2762_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21_spec__27(v_sz_boxed_2760_, v_i_boxed_2761_, v_bs_2759_);
return v_res_2762_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(lean_object* v_t_2763_){
_start:
{
lean_object* v_root_2764_; lean_object* v_tail_2765_; lean_object* v_size_2766_; size_t v_shift_2767_; lean_object* v_tailOff_2768_; lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2779_; 
v_root_2764_ = lean_ctor_get(v_t_2763_, 0);
v_tail_2765_ = lean_ctor_get(v_t_2763_, 1);
v_size_2766_ = lean_ctor_get(v_t_2763_, 2);
v_shift_2767_ = lean_ctor_get_usize(v_t_2763_, 4);
v_tailOff_2768_ = lean_ctor_get(v_t_2763_, 3);
v_isSharedCheck_2779_ = !lean_is_exclusive(v_t_2763_);
if (v_isSharedCheck_2779_ == 0)
{
v___x_2770_ = v_t_2763_;
v_isShared_2771_ = v_isSharedCheck_2779_;
goto v_resetjp_2769_;
}
else
{
lean_inc(v_tailOff_2768_);
lean_inc(v_size_2766_);
lean_inc(v_tail_2765_);
lean_inc(v_root_2764_);
lean_dec(v_t_2763_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2779_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v___x_2772_; size_t v_sz_2773_; size_t v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2777_; 
v___x_2772_ = l_Lean_PersistentArray_mapMAux___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__21(v_root_2764_);
v_sz_2773_ = lean_array_size(v_tail_2765_);
v___x_2774_ = ((size_t)0ULL);
v___x_2775_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9_spec__22(v_sz_2773_, v___x_2774_, v_tail_2765_);
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 1, v___x_2775_);
lean_ctor_set(v___x_2770_, 0, v___x_2772_);
v___x_2777_ = v___x_2770_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2778_; 
v_reuseFailAlloc_2778_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2778_, 0, v___x_2772_);
lean_ctor_set(v_reuseFailAlloc_2778_, 1, v___x_2775_);
lean_ctor_set(v_reuseFailAlloc_2778_, 2, v_size_2766_);
lean_ctor_set(v_reuseFailAlloc_2778_, 3, v_tailOff_2768_);
lean_ctor_set_usize(v_reuseFailAlloc_2778_, 4, v_shift_2767_);
v___x_2777_ = v_reuseFailAlloc_2778_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
return v___x_2777_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(lean_object* v___x_2780_, lean_object* v_a_2781_, lean_object* v___f_2782_, lean_object* v___x_2783_, lean_object* v___x_2784_, lean_object* v_a_2785_, uint8_t v___x_2786_, lean_object* v_s_2787_){
_start:
{
lean_object* v_vars_2788_; lean_object* v_varMap_2789_; lean_object* v_varsHistory_2790_; lean_object* v_natToIntMap_2791_; lean_object* v_natDef_2792_; lean_object* v_dvds_2793_; lean_object* v_lowers_2794_; lean_object* v_uppers_2795_; lean_object* v_diseqs_2796_; lean_object* v_elimEqs_2797_; lean_object* v_active_2798_; lean_object* v_elimStack_2799_; lean_object* v_occurs_2800_; lean_object* v_assignment_2801_; lean_object* v_nextCnstrId_2802_; uint8_t v_caseSplits_2803_; lean_object* v_steps_2804_; lean_object* v_penalties_2805_; lean_object* v_numReorderRequests_2806_; lean_object* v_conflict_x3f_2807_; lean_object* v_divMod_2808_; uint8_t v_usedCommRing_2809_; lean_object* v_nonlinearOccs_2810_; lean_object* v___x_2812_; uint8_t v_isShared_2813_; uint8_t v_isSharedCheck_2834_; 
v_vars_2788_ = lean_ctor_get(v_s_2787_, 0);
v_varMap_2789_ = lean_ctor_get(v_s_2787_, 1);
v_varsHistory_2790_ = lean_ctor_get(v_s_2787_, 2);
v_natToIntMap_2791_ = lean_ctor_get(v_s_2787_, 3);
v_natDef_2792_ = lean_ctor_get(v_s_2787_, 4);
v_dvds_2793_ = lean_ctor_get(v_s_2787_, 5);
v_lowers_2794_ = lean_ctor_get(v_s_2787_, 6);
v_uppers_2795_ = lean_ctor_get(v_s_2787_, 7);
v_diseqs_2796_ = lean_ctor_get(v_s_2787_, 8);
v_elimEqs_2797_ = lean_ctor_get(v_s_2787_, 9);
v_active_2798_ = lean_ctor_get(v_s_2787_, 10);
v_elimStack_2799_ = lean_ctor_get(v_s_2787_, 11);
v_occurs_2800_ = lean_ctor_get(v_s_2787_, 12);
v_assignment_2801_ = lean_ctor_get(v_s_2787_, 13);
v_nextCnstrId_2802_ = lean_ctor_get(v_s_2787_, 14);
v_caseSplits_2803_ = lean_ctor_get_uint8(v_s_2787_, sizeof(void*)*22);
v_steps_2804_ = lean_ctor_get(v_s_2787_, 15);
v_penalties_2805_ = lean_ctor_get(v_s_2787_, 16);
v_numReorderRequests_2806_ = lean_ctor_get(v_s_2787_, 17);
v_conflict_x3f_2807_ = lean_ctor_get(v_s_2787_, 18);
v_divMod_2808_ = lean_ctor_get(v_s_2787_, 20);
v_usedCommRing_2809_ = lean_ctor_get_uint8(v_s_2787_, sizeof(void*)*22 + 1);
v_nonlinearOccs_2810_ = lean_ctor_get(v_s_2787_, 21);
v_isSharedCheck_2834_ = !lean_is_exclusive(v_s_2787_);
if (v_isSharedCheck_2834_ == 0)
{
lean_object* v_unused_2835_; 
v_unused_2835_ = lean_ctor_get(v_s_2787_, 19);
lean_dec(v_unused_2835_);
v___x_2812_ = v_s_2787_;
v_isShared_2813_ = v_isSharedCheck_2834_;
goto v_resetjp_2811_;
}
else
{
lean_inc(v_nonlinearOccs_2810_);
lean_inc(v_divMod_2808_);
lean_inc(v_conflict_x3f_2807_);
lean_inc(v_numReorderRequests_2806_);
lean_inc(v_penalties_2805_);
lean_inc(v_steps_2804_);
lean_inc(v_nextCnstrId_2802_);
lean_inc(v_assignment_2801_);
lean_inc(v_occurs_2800_);
lean_inc(v_elimStack_2799_);
lean_inc(v_active_2798_);
lean_inc(v_elimEqs_2797_);
lean_inc(v_diseqs_2796_);
lean_inc(v_uppers_2795_);
lean_inc(v_lowers_2794_);
lean_inc(v_dvds_2793_);
lean_inc(v_natDef_2792_);
lean_inc(v_natToIntMap_2791_);
lean_inc(v_varsHistory_2790_);
lean_inc(v_varMap_2789_);
lean_inc(v_vars_2788_);
lean_dec(v_s_2787_);
v___x_2812_ = lean_box(0);
v_isShared_2813_ = v_isSharedCheck_2834_;
goto v_resetjp_2811_;
}
v_resetjp_2811_:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2832_; 
lean_inc_ref_n(v_a_2781_, 2);
lean_inc_ref(v_vars_2788_);
v___x_2814_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2780_, v_vars_2788_, v_a_2781_);
lean_inc_ref(v___f_2782_);
lean_inc_ref(v_varMap_2789_);
v___x_2815_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_varMap_2789_, v___f_2782_);
v___x_2816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2816_, 0, v_vars_2788_);
lean_ctor_set(v___x_2816_, 1, v_varMap_2789_);
v___x_2817_ = l_Lean_PersistentArray_push___redArg(v_varsHistory_2790_, v___x_2816_);
v___x_2818_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_natDef_2792_, v___f_2782_);
v___x_2819_ = l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__8(v_dvds_2793_);
v___x_2820_ = l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_lowers_2794_);
v___x_2821_ = l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__9(v_uppers_2795_);
v___x_2822_ = l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__10(v_diseqs_2796_);
v___x_2823_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2783_, v_elimEqs_2797_, v_a_2781_);
v___x_2824_ = l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__11(v___x_2784_, v_a_2785_, v___x_2823_);
v___x_2825_ = lean_box(v___x_2786_);
v___x_2826_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVarMap___redArg(v___x_2825_, v_active_2798_, v_a_2781_);
v___x_2827_ = lean_box(0);
v___x_2828_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__12(v___x_2784_, v_elimStack_2799_, v___x_2827_);
v___x_2829_ = l_Lean_PersistentArray_mapM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__13(v_occurs_2800_);
v___x_2830_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderDiseqSplits___closed__1);
if (v_isShared_2813_ == 0)
{
lean_ctor_set(v___x_2812_, 19, v___x_2830_);
lean_ctor_set(v___x_2812_, 12, v___x_2829_);
lean_ctor_set(v___x_2812_, 11, v___x_2828_);
lean_ctor_set(v___x_2812_, 10, v___x_2826_);
lean_ctor_set(v___x_2812_, 9, v___x_2824_);
lean_ctor_set(v___x_2812_, 8, v___x_2822_);
lean_ctor_set(v___x_2812_, 7, v___x_2821_);
lean_ctor_set(v___x_2812_, 6, v___x_2820_);
lean_ctor_set(v___x_2812_, 5, v___x_2819_);
lean_ctor_set(v___x_2812_, 4, v___x_2818_);
lean_ctor_set(v___x_2812_, 2, v___x_2817_);
lean_ctor_set(v___x_2812_, 1, v___x_2815_);
lean_ctor_set(v___x_2812_, 0, v___x_2814_);
v___x_2832_ = v___x_2812_;
goto v_reusejp_2831_;
}
else
{
lean_object* v_reuseFailAlloc_2833_; 
v_reuseFailAlloc_2833_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_2833_, 0, v___x_2814_);
lean_ctor_set(v_reuseFailAlloc_2833_, 1, v___x_2815_);
lean_ctor_set(v_reuseFailAlloc_2833_, 2, v___x_2817_);
lean_ctor_set(v_reuseFailAlloc_2833_, 3, v_natToIntMap_2791_);
lean_ctor_set(v_reuseFailAlloc_2833_, 4, v___x_2818_);
lean_ctor_set(v_reuseFailAlloc_2833_, 5, v___x_2819_);
lean_ctor_set(v_reuseFailAlloc_2833_, 6, v___x_2820_);
lean_ctor_set(v_reuseFailAlloc_2833_, 7, v___x_2821_);
lean_ctor_set(v_reuseFailAlloc_2833_, 8, v___x_2822_);
lean_ctor_set(v_reuseFailAlloc_2833_, 9, v___x_2824_);
lean_ctor_set(v_reuseFailAlloc_2833_, 10, v___x_2826_);
lean_ctor_set(v_reuseFailAlloc_2833_, 11, v___x_2828_);
lean_ctor_set(v_reuseFailAlloc_2833_, 12, v___x_2829_);
lean_ctor_set(v_reuseFailAlloc_2833_, 13, v_assignment_2801_);
lean_ctor_set(v_reuseFailAlloc_2833_, 14, v_nextCnstrId_2802_);
lean_ctor_set(v_reuseFailAlloc_2833_, 15, v_steps_2804_);
lean_ctor_set(v_reuseFailAlloc_2833_, 16, v_penalties_2805_);
lean_ctor_set(v_reuseFailAlloc_2833_, 17, v_numReorderRequests_2806_);
lean_ctor_set(v_reuseFailAlloc_2833_, 18, v_conflict_x3f_2807_);
lean_ctor_set(v_reuseFailAlloc_2833_, 19, v___x_2830_);
lean_ctor_set(v_reuseFailAlloc_2833_, 20, v_divMod_2808_);
lean_ctor_set(v_reuseFailAlloc_2833_, 21, v_nonlinearOccs_2810_);
lean_ctor_set_uint8(v_reuseFailAlloc_2833_, sizeof(void*)*22, v_caseSplits_2803_);
lean_ctor_set_uint8(v_reuseFailAlloc_2833_, sizeof(void*)*22 + 1, v_usedCommRing_2809_);
v___x_2832_ = v_reuseFailAlloc_2833_;
goto v_reusejp_2831_;
}
v_reusejp_2831_:
{
return v___x_2832_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed(lean_object* v___x_2836_, lean_object* v_a_2837_, lean_object* v___f_2838_, lean_object* v___x_2839_, lean_object* v___x_2840_, lean_object* v_a_2841_, lean_object* v___x_2842_, lean_object* v_s_2843_){
_start:
{
uint8_t v___x_97903__boxed_2844_; lean_object* v_res_2845_; 
v___x_97903__boxed_2844_ = lean_unbox(v___x_2842_);
v_res_2845_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1(v___x_2836_, v_a_2837_, v___f_2838_, v___x_2839_, v___x_2840_, v_a_2841_, v___x_97903__boxed_2844_, v_s_2843_);
lean_dec_ref(v___x_2840_);
return v_res_2845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(lean_object* v___x_2846_, size_t v_sz_2847_, size_t v_i_2848_, lean_object* v_bs_2849_){
_start:
{
uint8_t v___x_2850_; 
v___x_2850_ = lean_usize_dec_lt(v_i_2848_, v_sz_2847_);
if (v___x_2850_ == 0)
{
return v_bs_2849_;
}
else
{
lean_object* v_v_2851_; lean_object* v___x_2852_; lean_object* v_bs_x27_2853_; lean_object* v___x_2854_; size_t v___x_2855_; size_t v___x_2856_; lean_object* v___x_2857_; 
v_v_2851_ = lean_array_uget(v_bs_2849_, v_i_2848_);
v___x_2852_ = lean_unsigned_to_nat(0u);
v_bs_x27_2853_ = lean_array_uset(v_bs_2849_, v_i_2848_, v___x_2852_);
v___x_2854_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_reorder(v_v_2851_, v___x_2846_);
v___x_2855_ = ((size_t)1ULL);
v___x_2856_ = lean_usize_add(v_i_2848_, v___x_2855_);
v___x_2857_ = lean_array_uset(v_bs_x27_2853_, v_i_2848_, v___x_2854_);
v_i_2848_ = v___x_2856_;
v_bs_2849_ = v___x_2857_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4___boxed(lean_object* v___x_2859_, lean_object* v_sz_2860_, lean_object* v_i_2861_, lean_object* v_bs_2862_){
_start:
{
size_t v_sz_boxed_2863_; size_t v_i_boxed_2864_; lean_object* v_res_2865_; 
v_sz_boxed_2863_ = lean_unbox_usize(v_sz_2860_);
lean_dec(v_sz_2860_);
v_i_boxed_2864_ = lean_unbox_usize(v_i_2861_);
lean_dec(v_i_2861_);
v_res_2865_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(v___x_2859_, v_sz_boxed_2863_, v_i_boxed_2864_, v_bs_2862_);
lean_dec_ref(v___x_2859_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(lean_object* v___x_2866_, size_t v_sz_2867_, size_t v_i_2868_, lean_object* v_bs_2869_){
_start:
{
uint8_t v___x_2870_; 
v___x_2870_ = lean_usize_dec_lt(v_i_2868_, v_sz_2867_);
if (v___x_2870_ == 0)
{
return v_bs_2869_;
}
else
{
lean_object* v_v_2871_; lean_object* v___x_2872_; lean_object* v_bs_x27_2873_; lean_object* v___x_2874_; size_t v___x_2875_; size_t v___x_2876_; lean_object* v___x_2877_; 
v_v_2871_ = lean_array_uget(v_bs_2869_, v_i_2868_);
v___x_2872_ = lean_unsigned_to_nat(0u);
v_bs_x27_2873_ = lean_array_uset(v_bs_2869_, v_i_2868_, v___x_2872_);
v___x_2874_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_reorder(v_v_2871_, v___x_2866_);
v___x_2875_ = ((size_t)1ULL);
v___x_2876_ = lean_usize_add(v_i_2868_, v___x_2875_);
v___x_2877_ = lean_array_uset(v_bs_x27_2873_, v_i_2868_, v___x_2874_);
v_i_2868_ = v___x_2876_;
v_bs_2869_ = v___x_2877_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2___boxed(lean_object* v___x_2879_, lean_object* v_sz_2880_, lean_object* v_i_2881_, lean_object* v_bs_2882_){
_start:
{
size_t v_sz_boxed_2883_; size_t v_i_boxed_2884_; lean_object* v_res_2885_; 
v_sz_boxed_2883_ = lean_unbox_usize(v_sz_2880_);
lean_dec(v_sz_2880_);
v_i_boxed_2884_ = lean_unbox_usize(v_i_2881_);
lean_dec(v_i_2881_);
v_res_2885_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(v___x_2879_, v_sz_boxed_2883_, v_i_boxed_2884_, v_bs_2882_);
lean_dec_ref(v___x_2879_);
return v_res_2885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(lean_object* v___x_2886_, size_t v_sz_2887_, size_t v_i_2888_, lean_object* v_bs_2889_){
_start:
{
uint8_t v___x_2890_; 
v___x_2890_ = lean_usize_dec_lt(v_i_2888_, v_sz_2887_);
if (v___x_2890_ == 0)
{
return v_bs_2889_;
}
else
{
lean_object* v_v_2891_; lean_object* v___x_2892_; lean_object* v_bs_x27_2893_; lean_object* v___x_2894_; size_t v___x_2895_; size_t v___x_2896_; lean_object* v___x_2897_; 
v_v_2891_ = lean_array_uget(v_bs_2889_, v_i_2888_);
v___x_2892_ = lean_unsigned_to_nat(0u);
v_bs_x27_2893_ = lean_array_uset(v_bs_2889_, v_i_2888_, v___x_2892_);
v___x_2894_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_reorder(v_v_2891_, v___x_2886_);
v___x_2895_ = ((size_t)1ULL);
v___x_2896_ = lean_usize_add(v_i_2888_, v___x_2895_);
v___x_2897_ = lean_array_uset(v_bs_x27_2893_, v_i_2888_, v___x_2894_);
v_i_2888_ = v___x_2896_;
v_bs_2889_ = v___x_2897_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6___boxed(lean_object* v___x_2899_, lean_object* v_sz_2900_, lean_object* v_i_2901_, lean_object* v_bs_2902_){
_start:
{
size_t v_sz_boxed_2903_; size_t v_i_boxed_2904_; lean_object* v_res_2905_; 
v_sz_boxed_2903_ = lean_unbox_usize(v_sz_2900_);
lean_dec(v_sz_2900_);
v_i_boxed_2904_ = lean_unbox_usize(v_i_2901_);
lean_dec(v_i_2901_);
v_res_2905_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(v___x_2899_, v_sz_boxed_2903_, v_i_boxed_2904_, v_bs_2902_);
lean_dec_ref(v___x_2899_);
return v_res_2905_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(lean_object* v_as_2906_, size_t v_i_2907_, size_t v_stop_2908_, lean_object* v_b_2909_){
_start:
{
lean_object* v___y_2911_; uint8_t v___x_2915_; 
v___x_2915_ = lean_usize_dec_eq(v_i_2907_, v_stop_2908_);
if (v___x_2915_ == 0)
{
lean_object* v___x_2916_; 
v___x_2916_ = lean_array_uget_borrowed(v_as_2906_, v_i_2907_);
if (!lean_is_scalar(v___x_2916_))
{
lean_object* v_val_2917_; lean_object* v___x_2918_; 
v_val_2917_ = lean_ctor_get(v___x_2916_, 0);
lean_inc(v_val_2917_);
v___x_2918_ = lean_array_push(v_b_2909_, v_val_2917_);
v___y_2911_ = v___x_2918_;
goto v___jp_2910_;
}
else
{
v___y_2911_ = v_b_2909_;
goto v___jp_2910_;
}
}
else
{
return v_b_2909_;
}
v___jp_2910_:
{
size_t v___x_2912_; size_t v___x_2913_; 
v___x_2912_ = ((size_t)1ULL);
v___x_2913_ = lean_usize_add(v_i_2907_, v___x_2912_);
v_i_2907_ = v___x_2913_;
v_b_2909_ = v___y_2911_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2___boxed(lean_object* v_as_2919_, lean_object* v_i_2920_, lean_object* v_stop_2921_, lean_object* v_b_2922_){
_start:
{
size_t v_i_boxed_2923_; size_t v_stop_boxed_2924_; lean_object* v_res_2925_; 
v_i_boxed_2923_ = lean_unbox_usize(v_i_2920_);
lean_dec(v_i_2920_);
v_stop_boxed_2924_ = lean_unbox_usize(v_stop_2921_);
lean_dec(v_stop_2921_);
v_res_2925_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_as_2919_, v_i_boxed_2923_, v_stop_boxed_2924_, v_b_2922_);
lean_dec_ref(v_as_2919_);
return v_res_2925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(lean_object* v_x_2926_, lean_object* v_x_2927_){
_start:
{
if (lean_ptr_tag(v_x_2926_) == 0)
{
lean_object* v_cs_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; uint8_t v___x_2931_; 
v_cs_2928_ = lean_ctor_get(v_x_2926_, 0);
v___x_2929_ = lean_unsigned_to_nat(0u);
v___x_2930_ = lean_array_get_size(v_cs_2928_);
v___x_2931_ = lean_nat_dec_lt(v___x_2929_, v___x_2930_);
if (v___x_2931_ == 0)
{
return v_x_2927_;
}
else
{
size_t v___x_2932_; size_t v___x_2933_; lean_object* v___x_2934_; 
v___x_2932_ = ((size_t)0ULL);
v___x_2933_ = lean_usize_of_nat(v___x_2930_);
v___x_2934_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_cs_2928_, v___x_2932_, v___x_2933_, v_x_2927_);
return v___x_2934_;
}
}
else
{
lean_object* v_vs_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; uint8_t v___x_2938_; 
v_vs_2935_ = lean_ctor_get(v_x_2926_, 0);
v___x_2936_ = lean_unsigned_to_nat(0u);
v___x_2937_ = lean_array_get_size(v_vs_2935_);
v___x_2938_ = lean_nat_dec_lt(v___x_2936_, v___x_2937_);
if (v___x_2938_ == 0)
{
return v_x_2927_;
}
else
{
size_t v___x_2939_; size_t v___x_2940_; lean_object* v___x_2941_; 
v___x_2939_ = ((size_t)0ULL);
v___x_2940_ = lean_usize_of_nat(v___x_2937_);
v___x_2941_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_vs_2935_, v___x_2939_, v___x_2940_, v_x_2927_);
return v___x_2941_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(lean_object* v_as_2942_, size_t v_i_2943_, size_t v_stop_2944_, lean_object* v_b_2945_){
_start:
{
uint8_t v___x_2946_; 
v___x_2946_ = lean_usize_dec_eq(v_i_2943_, v_stop_2944_);
if (v___x_2946_ == 0)
{
lean_object* v___x_2947_; lean_object* v___x_2948_; size_t v___x_2949_; size_t v___x_2950_; 
v___x_2947_ = lean_array_uget_borrowed(v_as_2942_, v_i_2943_);
v___x_2948_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v___x_2947_, v_b_2945_);
v___x_2949_ = ((size_t)1ULL);
v___x_2950_ = lean_usize_add(v_i_2943_, v___x_2949_);
v_i_2943_ = v___x_2950_;
v_b_2945_ = v___x_2948_;
goto _start;
}
else
{
return v_b_2945_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2___boxed(lean_object* v_as_2952_, lean_object* v_i_2953_, lean_object* v_stop_2954_, lean_object* v_b_2955_){
_start:
{
size_t v_i_boxed_2956_; size_t v_stop_boxed_2957_; lean_object* v_res_2958_; 
v_i_boxed_2956_ = lean_unbox_usize(v_i_2953_);
lean_dec(v_i_2953_);
v_stop_boxed_2957_ = lean_unbox_usize(v_stop_2954_);
lean_dec(v_stop_2954_);
v_res_2958_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_as_2952_, v_i_boxed_2956_, v_stop_boxed_2957_, v_b_2955_);
lean_dec_ref(v_as_2952_);
return v_res_2958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3___boxed(lean_object* v_x_2959_, lean_object* v_x_2960_){
_start:
{
lean_object* v_res_2961_; 
v_res_2961_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v_x_2959_, v_x_2960_);
lean_dec_ref(v_x_2959_);
return v_res_2961_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_2962_; 
v___x_2962_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_2962_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(lean_object* v_x_2963_, size_t v_x_2964_, size_t v_x_2965_, lean_object* v_x_2966_){
_start:
{
if (lean_ptr_tag(v_x_2963_) == 0)
{
lean_object* v_cs_2967_; lean_object* v___x_2968_; size_t v___x_2969_; lean_object* v_j_2970_; lean_object* v___x_2971_; size_t v___x_2972_; size_t v___x_2973_; size_t v___x_2974_; size_t v___x_2975_; size_t v___x_2976_; size_t v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; uint8_t v___x_2982_; 
v_cs_2967_ = lean_ctor_get(v_x_2963_, 0);
v___x_2968_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_2969_ = lean_usize_shift_right(v_x_2964_, v_x_2965_);
v_j_2970_ = lean_usize_to_nat(v___x_2969_);
v___x_2971_ = lean_array_get_borrowed(v___x_2968_, v_cs_2967_, v_j_2970_);
v___x_2972_ = ((size_t)1ULL);
v___x_2973_ = lean_usize_shift_left(v___x_2972_, v_x_2965_);
v___x_2974_ = lean_usize_sub(v___x_2973_, v___x_2972_);
v___x_2975_ = lean_usize_land(v_x_2964_, v___x_2974_);
v___x_2976_ = ((size_t)5ULL);
v___x_2977_ = lean_usize_sub(v_x_2965_, v___x_2976_);
v___x_2978_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v___x_2971_, v___x_2975_, v___x_2977_, v_x_2966_);
v___x_2979_ = lean_unsigned_to_nat(1u);
v___x_2980_ = lean_nat_add(v_j_2970_, v___x_2979_);
lean_dec(v_j_2970_);
v___x_2981_ = lean_array_get_size(v_cs_2967_);
v___x_2982_ = lean_nat_dec_lt(v___x_2980_, v___x_2981_);
if (v___x_2982_ == 0)
{
lean_dec(v___x_2980_);
return v___x_2978_;
}
else
{
size_t v___x_2983_; size_t v___x_2984_; lean_object* v___x_2985_; 
v___x_2983_ = lean_usize_of_nat(v___x_2980_);
lean_dec(v___x_2980_);
v___x_2984_ = lean_usize_of_nat(v___x_2981_);
v___x_2985_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1_spec__2(v_cs_2967_, v___x_2983_, v___x_2984_, v___x_2978_);
return v___x_2985_;
}
}
else
{
lean_object* v_vs_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; uint8_t v___x_2989_; 
v_vs_2986_ = lean_ctor_get(v_x_2963_, 0);
v___x_2987_ = lean_usize_to_nat(v_x_2964_);
v___x_2988_ = lean_array_get_size(v_vs_2986_);
v___x_2989_ = lean_nat_dec_lt(v___x_2987_, v___x_2988_);
if (v___x_2989_ == 0)
{
lean_dec(v___x_2987_);
return v_x_2966_;
}
else
{
size_t v___x_2990_; size_t v___x_2991_; lean_object* v___x_2992_; 
v___x_2990_ = lean_usize_of_nat(v___x_2987_);
lean_dec(v___x_2987_);
v___x_2991_ = lean_usize_of_nat(v___x_2988_);
v___x_2992_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_vs_2986_, v___x_2990_, v___x_2991_, v_x_2966_);
return v___x_2992_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___boxed(lean_object* v_x_2993_, lean_object* v_x_2994_, lean_object* v_x_2995_, lean_object* v_x_2996_){
_start:
{
size_t v_x_98087__boxed_2997_; size_t v_x_98088__boxed_2998_; lean_object* v_res_2999_; 
v_x_98087__boxed_2997_ = lean_unbox_usize(v_x_2994_);
lean_dec(v_x_2994_);
v_x_98088__boxed_2998_ = lean_unbox_usize(v_x_2995_);
lean_dec(v_x_2995_);
v_res_2999_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v_x_2993_, v_x_98087__boxed_2997_, v_x_98088__boxed_2998_, v_x_2996_);
lean_dec_ref(v_x_2993_);
return v_res_2999_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(lean_object* v_t_3000_, lean_object* v_init_3001_, lean_object* v_start_3002_){
_start:
{
lean_object* v___x_3003_; uint8_t v___x_3004_; 
v___x_3003_ = lean_unsigned_to_nat(0u);
v___x_3004_ = lean_nat_dec_eq(v_start_3002_, v___x_3003_);
if (v___x_3004_ == 0)
{
lean_object* v_root_3005_; lean_object* v_tail_3006_; size_t v_shift_3007_; lean_object* v_tailOff_3008_; uint8_t v___x_3009_; 
v_root_3005_ = lean_ctor_get(v_t_3000_, 0);
v_tail_3006_ = lean_ctor_get(v_t_3000_, 1);
v_shift_3007_ = lean_ctor_get_usize(v_t_3000_, 4);
v_tailOff_3008_ = lean_ctor_get(v_t_3000_, 3);
v___x_3009_ = lean_nat_dec_le(v_tailOff_3008_, v_start_3002_);
if (v___x_3009_ == 0)
{
size_t v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; uint8_t v___x_3013_; 
v___x_3010_ = lean_usize_of_nat(v_start_3002_);
v___x_3011_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1(v_root_3005_, v___x_3010_, v_shift_3007_, v_init_3001_);
v___x_3012_ = lean_array_get_size(v_tail_3006_);
v___x_3013_ = lean_nat_dec_lt(v___x_3003_, v___x_3012_);
if (v___x_3013_ == 0)
{
return v___x_3011_;
}
else
{
size_t v___x_3014_; size_t v___x_3015_; lean_object* v___x_3016_; 
v___x_3014_ = ((size_t)0ULL);
v___x_3015_ = lean_usize_of_nat(v___x_3012_);
v___x_3016_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3006_, v___x_3014_, v___x_3015_, v___x_3011_);
return v___x_3016_;
}
}
else
{
lean_object* v___x_3017_; lean_object* v___x_3018_; uint8_t v___x_3019_; 
v___x_3017_ = lean_nat_sub(v_start_3002_, v_tailOff_3008_);
v___x_3018_ = lean_array_get_size(v_tail_3006_);
v___x_3019_ = lean_nat_dec_lt(v___x_3017_, v___x_3018_);
if (v___x_3019_ == 0)
{
lean_dec(v___x_3017_);
return v_init_3001_;
}
else
{
size_t v___x_3020_; size_t v___x_3021_; lean_object* v___x_3022_; 
v___x_3020_ = lean_usize_of_nat(v___x_3017_);
lean_dec(v___x_3017_);
v___x_3021_ = lean_usize_of_nat(v___x_3018_);
v___x_3022_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3006_, v___x_3020_, v___x_3021_, v_init_3001_);
return v___x_3022_;
}
}
}
else
{
lean_object* v_root_3023_; lean_object* v_tail_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; uint8_t v___x_3027_; 
v_root_3023_ = lean_ctor_get(v_t_3000_, 0);
v_tail_3024_ = lean_ctor_get(v_t_3000_, 1);
v___x_3025_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__3(v_root_3023_, v_init_3001_);
v___x_3026_ = lean_array_get_size(v_tail_3024_);
v___x_3027_ = lean_nat_dec_lt(v___x_3003_, v___x_3026_);
if (v___x_3027_ == 0)
{
return v___x_3025_;
}
else
{
size_t v___x_3028_; size_t v___x_3029_; lean_object* v___x_3030_; 
v___x_3028_ = ((size_t)0ULL);
v___x_3029_ = lean_usize_of_nat(v___x_3026_);
v___x_3030_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__2(v_tail_3024_, v___x_3028_, v___x_3029_, v___x_3025_);
return v___x_3030_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1___boxed(lean_object* v_t_3031_, lean_object* v_init_3032_, lean_object* v_start_3033_){
_start:
{
lean_object* v_res_3034_; 
v_res_3034_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(v_t_3031_, v_init_3032_, v_start_3033_);
lean_dec(v_start_3033_);
lean_dec_ref(v_t_3031_);
return v_res_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(lean_object* v_as_3035_, size_t v_i_3036_, size_t v_stop_3037_, lean_object* v_b_3038_){
_start:
{
uint8_t v___x_3039_; 
v___x_3039_ = lean_usize_dec_eq(v_i_3036_, v_stop_3037_);
if (v___x_3039_ == 0)
{
lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; size_t v___x_3043_; size_t v___x_3044_; 
v___x_3040_ = lean_array_uget_borrowed(v_as_3035_, v_i_3036_);
v___x_3041_ = l_Lean_PersistentArray_toArray___redArg(v___x_3040_);
v___x_3042_ = l_Array_append___redArg(v_b_3038_, v___x_3041_);
lean_dec_ref(v___x_3041_);
v___x_3043_ = ((size_t)1ULL);
v___x_3044_ = lean_usize_add(v_i_3036_, v___x_3043_);
v_i_3036_ = v___x_3044_;
v_b_3038_ = v___x_3042_;
goto _start;
}
else
{
return v_b_3038_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12___boxed(lean_object* v_as_3046_, lean_object* v_i_3047_, lean_object* v_stop_3048_, lean_object* v_b_3049_){
_start:
{
size_t v_i_boxed_3050_; size_t v_stop_boxed_3051_; lean_object* v_res_3052_; 
v_i_boxed_3050_ = lean_unbox_usize(v_i_3047_);
lean_dec(v_i_3047_);
v_stop_boxed_3051_ = lean_unbox_usize(v_stop_3048_);
lean_dec(v_stop_3048_);
v_res_3052_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_as_3046_, v_i_boxed_3050_, v_stop_boxed_3051_, v_b_3049_);
lean_dec_ref(v_as_3046_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(lean_object* v_x_3053_, lean_object* v_x_3054_){
_start:
{
if (lean_ptr_tag(v_x_3053_) == 0)
{
lean_object* v_cs_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; uint8_t v___x_3058_; 
v_cs_3055_ = lean_ctor_get(v_x_3053_, 0);
v___x_3056_ = lean_unsigned_to_nat(0u);
v___x_3057_ = lean_array_get_size(v_cs_3055_);
v___x_3058_ = lean_nat_dec_lt(v___x_3056_, v___x_3057_);
if (v___x_3058_ == 0)
{
return v_x_3054_;
}
else
{
size_t v___x_3059_; size_t v___x_3060_; lean_object* v___x_3061_; 
v___x_3059_ = ((size_t)0ULL);
v___x_3060_ = lean_usize_of_nat(v___x_3057_);
v___x_3061_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_cs_3055_, v___x_3059_, v___x_3060_, v_x_3054_);
return v___x_3061_;
}
}
else
{
lean_object* v_vs_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; uint8_t v___x_3065_; 
v_vs_3062_ = lean_ctor_get(v_x_3053_, 0);
v___x_3063_ = lean_unsigned_to_nat(0u);
v___x_3064_ = lean_array_get_size(v_vs_3062_);
v___x_3065_ = lean_nat_dec_lt(v___x_3063_, v___x_3064_);
if (v___x_3065_ == 0)
{
return v_x_3054_;
}
else
{
size_t v___x_3066_; size_t v___x_3067_; lean_object* v___x_3068_; 
v___x_3066_ = ((size_t)0ULL);
v___x_3067_ = lean_usize_of_nat(v___x_3064_);
v___x_3068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_vs_3062_, v___x_3066_, v___x_3067_, v_x_3054_);
return v___x_3068_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(lean_object* v_as_3069_, size_t v_i_3070_, size_t v_stop_3071_, lean_object* v_b_3072_){
_start:
{
uint8_t v___x_3073_; 
v___x_3073_ = lean_usize_dec_eq(v_i_3070_, v_stop_3071_);
if (v___x_3073_ == 0)
{
lean_object* v___x_3074_; lean_object* v___x_3075_; size_t v___x_3076_; size_t v___x_3077_; 
v___x_3074_ = lean_array_uget_borrowed(v_as_3069_, v_i_3070_);
v___x_3075_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v___x_3074_, v_b_3072_);
v___x_3076_ = ((size_t)1ULL);
v___x_3077_ = lean_usize_add(v_i_3070_, v___x_3076_);
v_i_3070_ = v___x_3077_;
v_b_3072_ = v___x_3075_;
goto _start;
}
else
{
return v_b_3072_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14___boxed(lean_object* v_as_3079_, lean_object* v_i_3080_, lean_object* v_stop_3081_, lean_object* v_b_3082_){
_start:
{
size_t v_i_boxed_3083_; size_t v_stop_boxed_3084_; lean_object* v_res_3085_; 
v_i_boxed_3083_ = lean_unbox_usize(v_i_3080_);
lean_dec(v_i_3080_);
v_stop_boxed_3084_ = lean_unbox_usize(v_stop_3081_);
lean_dec(v_stop_3081_);
v_res_3085_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_as_3079_, v_i_boxed_3083_, v_stop_boxed_3084_, v_b_3082_);
lean_dec_ref(v_as_3079_);
return v_res_3085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13___boxed(lean_object* v_x_3086_, lean_object* v_x_3087_){
_start:
{
lean_object* v_res_3088_; 
v_res_3088_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v_x_3086_, v_x_3087_);
lean_dec_ref(v_x_3086_);
return v_res_3088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(lean_object* v_x_3089_, size_t v_x_3090_, size_t v_x_3091_, lean_object* v_x_3092_){
_start:
{
if (lean_ptr_tag(v_x_3089_) == 0)
{
lean_object* v_cs_3093_; lean_object* v___x_3094_; size_t v___x_3095_; lean_object* v_j_3096_; lean_object* v___x_3097_; size_t v___x_3098_; size_t v___x_3099_; size_t v___x_3100_; size_t v___x_3101_; size_t v___x_3102_; size_t v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; uint8_t v___x_3108_; 
v_cs_3093_ = lean_ctor_get(v_x_3089_, 0);
v___x_3094_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3095_ = lean_usize_shift_right(v_x_3090_, v_x_3091_);
v_j_3096_ = lean_usize_to_nat(v___x_3095_);
v___x_3097_ = lean_array_get_borrowed(v___x_3094_, v_cs_3093_, v_j_3096_);
v___x_3098_ = ((size_t)1ULL);
v___x_3099_ = lean_usize_shift_left(v___x_3098_, v_x_3091_);
v___x_3100_ = lean_usize_sub(v___x_3099_, v___x_3098_);
v___x_3101_ = lean_usize_land(v_x_3090_, v___x_3100_);
v___x_3102_ = ((size_t)5ULL);
v___x_3103_ = lean_usize_sub(v_x_3091_, v___x_3102_);
v___x_3104_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v___x_3097_, v___x_3101_, v___x_3103_, v_x_3092_);
v___x_3105_ = lean_unsigned_to_nat(1u);
v___x_3106_ = lean_nat_add(v_j_3096_, v___x_3105_);
lean_dec(v_j_3096_);
v___x_3107_ = lean_array_get_size(v_cs_3093_);
v___x_3108_ = lean_nat_dec_lt(v___x_3106_, v___x_3107_);
if (v___x_3108_ == 0)
{
lean_dec(v___x_3106_);
return v___x_3104_;
}
else
{
size_t v___x_3109_; size_t v___x_3110_; lean_object* v___x_3111_; 
v___x_3109_ = lean_usize_of_nat(v___x_3106_);
lean_dec(v___x_3106_);
v___x_3110_ = lean_usize_of_nat(v___x_3107_);
v___x_3111_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11_spec__14(v_cs_3093_, v___x_3109_, v___x_3110_, v___x_3104_);
return v___x_3111_;
}
}
else
{
lean_object* v_vs_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; uint8_t v___x_3115_; 
v_vs_3112_ = lean_ctor_get(v_x_3089_, 0);
v___x_3113_ = lean_usize_to_nat(v_x_3090_);
v___x_3114_ = lean_array_get_size(v_vs_3112_);
v___x_3115_ = lean_nat_dec_lt(v___x_3113_, v___x_3114_);
if (v___x_3115_ == 0)
{
lean_dec(v___x_3113_);
return v_x_3092_;
}
else
{
size_t v___x_3116_; size_t v___x_3117_; lean_object* v___x_3118_; 
v___x_3116_ = lean_usize_of_nat(v___x_3113_);
lean_dec(v___x_3113_);
v___x_3117_ = lean_usize_of_nat(v___x_3114_);
v___x_3118_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_vs_3112_, v___x_3116_, v___x_3117_, v_x_3092_);
return v___x_3118_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11___boxed(lean_object* v_x_3119_, lean_object* v_x_3120_, lean_object* v_x_3121_, lean_object* v_x_3122_){
_start:
{
size_t v_x_98255__boxed_3123_; size_t v_x_98256__boxed_3124_; lean_object* v_res_3125_; 
v_x_98255__boxed_3123_ = lean_unbox_usize(v_x_3120_);
lean_dec(v_x_3120_);
v_x_98256__boxed_3124_ = lean_unbox_usize(v_x_3121_);
lean_dec(v_x_3121_);
v_res_3125_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v_x_3119_, v_x_98255__boxed_3123_, v_x_98256__boxed_3124_, v_x_3122_);
lean_dec_ref(v_x_3119_);
return v_res_3125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(lean_object* v_t_3126_, lean_object* v_init_3127_, lean_object* v_start_3128_){
_start:
{
lean_object* v___x_3129_; uint8_t v___x_3130_; 
v___x_3129_ = lean_unsigned_to_nat(0u);
v___x_3130_ = lean_nat_dec_eq(v_start_3128_, v___x_3129_);
if (v___x_3130_ == 0)
{
lean_object* v_root_3131_; lean_object* v_tail_3132_; size_t v_shift_3133_; lean_object* v_tailOff_3134_; uint8_t v___x_3135_; 
v_root_3131_ = lean_ctor_get(v_t_3126_, 0);
v_tail_3132_ = lean_ctor_get(v_t_3126_, 1);
v_shift_3133_ = lean_ctor_get_usize(v_t_3126_, 4);
v_tailOff_3134_ = lean_ctor_get(v_t_3126_, 3);
v___x_3135_ = lean_nat_dec_le(v_tailOff_3134_, v_start_3128_);
if (v___x_3135_ == 0)
{
size_t v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; uint8_t v___x_3139_; 
v___x_3136_ = lean_usize_of_nat(v_start_3128_);
v___x_3137_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__11(v_root_3131_, v___x_3136_, v_shift_3133_, v_init_3127_);
v___x_3138_ = lean_array_get_size(v_tail_3132_);
v___x_3139_ = lean_nat_dec_lt(v___x_3129_, v___x_3138_);
if (v___x_3139_ == 0)
{
return v___x_3137_;
}
else
{
size_t v___x_3140_; size_t v___x_3141_; lean_object* v___x_3142_; 
v___x_3140_ = ((size_t)0ULL);
v___x_3141_ = lean_usize_of_nat(v___x_3138_);
v___x_3142_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3132_, v___x_3140_, v___x_3141_, v___x_3137_);
return v___x_3142_;
}
}
else
{
lean_object* v___x_3143_; lean_object* v___x_3144_; uint8_t v___x_3145_; 
v___x_3143_ = lean_nat_sub(v_start_3128_, v_tailOff_3134_);
v___x_3144_ = lean_array_get_size(v_tail_3132_);
v___x_3145_ = lean_nat_dec_lt(v___x_3143_, v___x_3144_);
if (v___x_3145_ == 0)
{
lean_dec(v___x_3143_);
return v_init_3127_;
}
else
{
size_t v___x_3146_; size_t v___x_3147_; lean_object* v___x_3148_; 
v___x_3146_ = lean_usize_of_nat(v___x_3143_);
lean_dec(v___x_3143_);
v___x_3147_ = lean_usize_of_nat(v___x_3144_);
v___x_3148_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3132_, v___x_3146_, v___x_3147_, v_init_3127_);
return v___x_3148_;
}
}
}
else
{
lean_object* v_root_3149_; lean_object* v_tail_3150_; lean_object* v___x_3151_; lean_object* v___x_3152_; uint8_t v___x_3153_; 
v_root_3149_ = lean_ctor_get(v_t_3126_, 0);
v_tail_3150_ = lean_ctor_get(v_t_3126_, 1);
v___x_3151_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__13(v_root_3149_, v_init_3127_);
v___x_3152_ = lean_array_get_size(v_tail_3150_);
v___x_3153_ = lean_nat_dec_lt(v___x_3129_, v___x_3152_);
if (v___x_3153_ == 0)
{
return v___x_3151_;
}
else
{
size_t v___x_3154_; size_t v___x_3155_; lean_object* v___x_3156_; 
v___x_3154_ = ((size_t)0ULL);
v___x_3155_ = lean_usize_of_nat(v___x_3152_);
v___x_3156_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5_spec__12(v_tail_3150_, v___x_3154_, v___x_3155_, v___x_3151_);
return v___x_3156_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5___boxed(lean_object* v_t_3157_, lean_object* v_init_3158_, lean_object* v_start_3159_){
_start:
{
lean_object* v_res_3160_; 
v_res_3160_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(v_t_3157_, v_init_3158_, v_start_3159_);
lean_dec(v_start_3159_);
lean_dec_ref(v_t_3157_);
return v_res_3160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(lean_object* v_as_3161_, size_t v_sz_3162_, size_t v_i_3163_, lean_object* v_b_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_){
_start:
{
uint8_t v___x_3176_; 
v___x_3176_ = lean_usize_dec_lt(v_i_3163_, v_sz_3162_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; 
v___x_3177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3177_, 0, v_b_3164_);
return v___x_3177_;
}
else
{
lean_object* v___x_3178_; lean_object* v_a_3179_; lean_object* v___x_3180_; 
v___x_3178_ = lean_box(0);
v_a_3179_ = lean_array_uget_borrowed(v_as_3161_, v_i_3163_);
lean_inc_ref(v___y_3173_);
lean_inc(v_a_3179_);
v___x_3180_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_assert(v_a_3179_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_);
if (lean_ptr_tag(v___x_3180_) == 0)
{
size_t v___x_3181_; size_t v___x_3182_; 
lean_dec_ref_known(v___x_3180_, 1);
v___x_3181_ = ((size_t)1ULL);
v___x_3182_ = lean_usize_add(v_i_3163_, v___x_3181_);
v_i_3163_ = v___x_3182_;
v_b_3164_ = v___x_3178_;
goto _start;
}
else
{
return v___x_3180_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14___boxed(lean_object* v_as_3184_, lean_object* v_sz_3185_, lean_object* v_i_3186_, lean_object* v_b_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_){
_start:
{
size_t v_sz_boxed_3199_; size_t v_i_boxed_3200_; lean_object* v_res_3201_; 
v_sz_boxed_3199_ = lean_unbox_usize(v_sz_3185_);
lean_dec(v_sz_3185_);
v_i_boxed_3200_ = lean_unbox_usize(v_i_3186_);
lean_dec(v_i_3186_);
v_res_3201_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(v_as_3184_, v_sz_boxed_3199_, v_i_boxed_3200_, v_b_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_3197_);
lean_dec(v___y_3197_);
lean_dec_ref(v___y_3196_);
lean_dec(v___y_3195_);
lean_dec_ref(v___y_3194_);
lean_dec(v___y_3193_);
lean_dec_ref(v___y_3192_);
lean_dec(v___y_3191_);
lean_dec_ref(v___y_3190_);
lean_dec(v___y_3189_);
lean_dec(v___y_3188_);
lean_dec_ref(v_as_3184_);
return v_res_3201_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(lean_object* v___x_3202_, uint8_t v_force_3203_, uint8_t v___x_3204_, lean_object* v_a_3205_, uint8_t v___x_3206_, lean_object* v_x_3207_){
_start:
{
if (!lean_is_scalar(v_x_3207_))
{
lean_object* v_head_3209_; lean_object* v_tail_3210_; uint8_t v___y_3212_; lean_object* v___x_3214_; lean_object* v___x_3215_; uint8_t v___x_3216_; 
v_head_3209_ = lean_ctor_get(v_x_3207_, 0);
v_tail_3210_ = lean_ctor_get(v_x_3207_, 1);
v___x_3214_ = lean_unsigned_to_nat(0u);
v___x_3215_ = lean_array_get_borrowed(v___x_3214_, v___x_3202_, v_head_3209_);
v___x_3216_ = lean_nat_dec_eq(v___x_3215_, v_head_3209_);
if (v___x_3216_ == 0)
{
uint8_t v___x_3217_; 
v___x_3217_ = 1;
if (v_force_3203_ == 0)
{
if (v___x_3204_ == 0)
{
lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; uint8_t v___x_3222_; 
v___x_3218_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedVarInfo_default));
v___x_3219_ = lean_unsigned_to_nat(1u);
v___x_3220_ = lean_array_get_borrowed(v___x_3218_, v_a_3205_, v_head_3209_);
v___x_3221_ = l_Lean_Meta_Grind_Arith_Cutsat_cost_u2081(v___x_3220_);
v___x_3222_ = lean_nat_dec_lt(v___x_3219_, v___x_3221_);
lean_dec(v___x_3221_);
v___y_3212_ = v___x_3222_;
goto v___jp_3211_;
}
else
{
return v___x_3217_;
}
}
else
{
return v___x_3217_;
}
}
else
{
v___y_3212_ = v___x_3206_;
goto v___jp_3211_;
}
v___jp_3211_:
{
if (v___y_3212_ == 0)
{
v_x_3207_ = v_tail_3210_;
goto _start;
}
else
{
return v___y_3212_;
}
}
}
else
{
uint8_t v___x_3208_; 
v___x_3208_ = 0;
return v___x_3208_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0___boxed(lean_object* v___x_3223_, lean_object* v_force_3224_, lean_object* v___x_3225_, lean_object* v_a_3226_, lean_object* v___x_3227_, lean_object* v_x_3228_){
_start:
{
uint8_t v_force_boxed_3229_; uint8_t v___x_98410__boxed_3230_; uint8_t v___x_98412__boxed_3231_; uint8_t v_res_3232_; lean_object* v_r_3233_; 
v_force_boxed_3229_ = lean_unbox(v_force_3224_);
v___x_98410__boxed_3230_ = lean_unbox(v___x_3225_);
v___x_98412__boxed_3231_ = lean_unbox(v___x_3227_);
v_res_3232_ = l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(v___x_3223_, v_force_boxed_3229_, v___x_98410__boxed_3230_, v_a_3226_, v___x_98412__boxed_3231_, v_x_3228_);
lean_dec(v_x_3228_);
lean_dec_ref(v_a_3226_);
lean_dec_ref(v___x_3223_);
v_r_3233_ = lean_box(v_res_3232_);
return v_r_3233_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(lean_object* v_a_3234_, lean_object* v_a_3235_){
_start:
{
if (!lean_is_scalar(v_a_3234_))
{
lean_object* v_head_3237_; lean_object* v_tail_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3249_; 
v_head_3237_ = lean_ctor_get(v_a_3234_, 0);
v_tail_3238_ = lean_ctor_get(v_a_3234_, 1);
v_isSharedCheck_3249_ = !lean_is_exclusive(v_a_3234_);
if (v_isSharedCheck_3249_ == 0)
{
v___x_3240_ = v_a_3234_;
v_isShared_3241_ = v_isSharedCheck_3249_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_tail_3238_);
lean_inc(v_head_3237_);
lean_dec(v_a_3234_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3249_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3246_; 
v___x_3242_ = l_Nat_reprFast(v_head_3237_);
lean_dec(v_head_3237_);
v___x_3243_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3243_, 0, v___x_3242_);
v___x_3244_ = l_Lean_MessageData_ofFormat(v___x_3243_);
if (v_isShared_3241_ == 0)
{
lean_ctor_set(v___x_3240_, 1, v_a_3235_);
lean_ctor_set(v___x_3240_, 0, v___x_3244_);
v___x_3246_ = v___x_3240_;
goto v_reusejp_3245_;
}
else
{
lean_object* v_reuseFailAlloc_3248_; 
v_reuseFailAlloc_3248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3248_, 0, v___x_3244_);
lean_ctor_set(v_reuseFailAlloc_3248_, 1, v_a_3235_);
v___x_3246_ = v_reuseFailAlloc_3248_;
goto v_reusejp_3245_;
}
v_reusejp_3245_:
{
v_a_3234_ = v_tail_3238_;
v_a_3235_ = v___x_3246_;
goto _start;
}
}
}
else
{
lean_object* v___x_3236_; 
v___x_3236_ = l_List_reverse___redArg(v_a_3235_);
return v___x_3236_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(lean_object* v_as_3250_, size_t v_sz_3251_, size_t v_i_3252_, lean_object* v_b_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_){
_start:
{
uint8_t v___x_3265_; 
v___x_3265_ = lean_usize_dec_lt(v_i_3252_, v_sz_3251_);
if (v___x_3265_ == 0)
{
lean_object* v___x_3266_; 
v___x_3266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3266_, 0, v_b_3253_);
return v___x_3266_;
}
else
{
lean_object* v___x_3267_; lean_object* v_a_3268_; lean_object* v___x_3269_; 
v___x_3267_ = lean_box(0);
v_a_3268_ = lean_array_uget_borrowed(v_as_3250_, v_i_3252_);
lean_inc(v_a_3268_);
v___x_3269_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_assert(v_a_3268_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_);
if (lean_ptr_tag(v___x_3269_) == 0)
{
size_t v___x_3270_; size_t v___x_3271_; 
lean_dec_ref_known(v___x_3269_, 1);
v___x_3270_ = ((size_t)1ULL);
v___x_3271_ = lean_usize_add(v_i_3252_, v___x_3270_);
v_i_3252_ = v___x_3271_;
v_b_3253_ = v___x_3267_;
goto _start;
}
else
{
return v___x_3269_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16___boxed(lean_object* v_as_3273_, lean_object* v_sz_3274_, lean_object* v_i_3275_, lean_object* v_b_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_){
_start:
{
size_t v_sz_boxed_3288_; size_t v_i_boxed_3289_; lean_object* v_res_3290_; 
v_sz_boxed_3288_ = lean_unbox_usize(v_sz_3274_);
lean_dec(v_sz_3274_);
v_i_boxed_3289_ = lean_unbox_usize(v_i_3275_);
lean_dec(v_i_3275_);
v_res_3290_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(v_as_3273_, v_sz_boxed_3288_, v_i_boxed_3289_, v_b_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_);
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___y_3279_);
lean_dec(v___y_3278_);
lean_dec(v___y_3277_);
lean_dec_ref(v_as_3273_);
return v_res_3290_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(lean_object* v_as_3291_, size_t v_sz_3292_, size_t v_i_3293_, lean_object* v_b_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_){
_start:
{
uint8_t v___x_3306_; 
v___x_3306_ = lean_usize_dec_lt(v_i_3293_, v_sz_3292_);
if (v___x_3306_ == 0)
{
lean_object* v___x_3307_; 
v___x_3307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3307_, 0, v_b_3294_);
return v___x_3307_;
}
else
{
lean_object* v___x_3308_; lean_object* v_a_3309_; lean_object* v___x_3310_; 
v___x_3308_ = lean_box(0);
v_a_3309_ = lean_array_uget_borrowed(v_as_3291_, v_i_3293_);
lean_inc(v_a_3309_);
v___x_3310_ = lean_grind_cutsat_assert_le(v_a_3309_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_, v___y_3303_, v___y_3304_);
if (lean_ptr_tag(v___x_3310_) == 0)
{
size_t v___x_3311_; size_t v___x_3312_; 
lean_dec_ref_known(v___x_3310_, 1);
v___x_3311_ = ((size_t)1ULL);
v___x_3312_ = lean_usize_add(v_i_3293_, v___x_3311_);
v_i_3293_ = v___x_3312_;
v_b_3294_ = v___x_3308_;
goto _start;
}
else
{
return v___x_3310_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15___boxed(lean_object* v_as_3314_, lean_object* v_sz_3315_, lean_object* v_i_3316_, lean_object* v_b_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_){
_start:
{
size_t v_sz_boxed_3329_; size_t v_i_boxed_3330_; lean_object* v_res_3331_; 
v_sz_boxed_3329_ = lean_unbox_usize(v_sz_3315_);
lean_dec(v_sz_3315_);
v_i_boxed_3330_ = lean_unbox_usize(v_i_3316_);
lean_dec(v_i_3316_);
v_res_3331_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(v_as_3314_, v_sz_boxed_3329_, v_i_boxed_3330_, v_b_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3324_);
lean_dec(v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec(v___y_3319_);
lean_dec(v___y_3318_);
lean_dec_ref(v_as_3314_);
return v_res_3331_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__38(lean_object* v_msgData_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_){
_start:
{
lean_object* v___x_3338_; lean_object* v_env_3339_; uint8_t v___x_3340_; lean_object* v_env_3341_; lean_object* v___x_3342_; lean_object* v_toCold_3343_; lean_object* v_mctx_3344_; lean_object* v_lctx_3345_; lean_object* v_options_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; 
v___x_3338_ = lean_st_ref_get(v___y_3336_);
v_env_3339_ = lean_ctor_get(v___x_3338_, 0);
lean_inc_ref(v_env_3339_);
lean_dec(v___x_3338_);
v___x_3340_ = 0;
v_env_3341_ = l_Lean_Environment_setRecordingDeps(v_env_3339_, v___x_3340_);
v___x_3342_ = lean_st_ref_get(v___y_3334_);
v_toCold_3343_ = lean_ctor_get(v___y_3335_, 0);
v_mctx_3344_ = lean_ctor_get(v___x_3342_, 0);
lean_inc_ref(v_mctx_3344_);
lean_dec(v___x_3342_);
v_lctx_3345_ = lean_ctor_get(v___y_3333_, 2);
v_options_3346_ = lean_ctor_get(v_toCold_3343_, 2);
lean_inc_ref(v_options_3346_);
lean_inc_ref(v_lctx_3345_);
v___x_3347_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3347_, 0, v_env_3341_);
lean_ctor_set(v___x_3347_, 1, v_mctx_3344_);
lean_ctor_set(v___x_3347_, 2, v_lctx_3345_);
lean_ctor_set(v___x_3347_, 3, v_options_3346_);
v___x_3348_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3347_);
lean_ctor_set(v___x_3348_, 1, v_msgData_3332_);
v___x_3349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3349_, 0, v___x_3348_);
return v___x_3349_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__38___boxed(lean_object* v_msgData_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_){
_start:
{
lean_object* v_res_3356_; 
v_res_3356_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__38(v_msgData_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_);
lean_dec(v___y_3354_);
lean_dec_ref(v___y_3353_);
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
return v_res_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg(lean_object* v_cls_3360_, lean_object* v_msg_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_){
_start:
{
lean_object* v_ref_3367_; lean_object* v___x_3368_; lean_object* v_a_3369_; lean_object* v___x_3371_; uint8_t v_isShared_3372_; uint8_t v_isSharedCheck_3414_; 
v_ref_3367_ = lean_ctor_get(v___y_3364_, 2);
v___x_3368_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18_spec__38(v_msg_3361_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_);
v_a_3369_ = lean_ctor_get(v___x_3368_, 0);
v_isSharedCheck_3414_ = !lean_is_exclusive(v___x_3368_);
if (v_isSharedCheck_3414_ == 0)
{
v___x_3371_ = v___x_3368_;
v_isShared_3372_ = v_isSharedCheck_3414_;
goto v_resetjp_3370_;
}
else
{
lean_inc(v_a_3369_);
lean_dec(v___x_3368_);
v___x_3371_ = lean_box(0);
v_isShared_3372_ = v_isSharedCheck_3414_;
goto v_resetjp_3370_;
}
v_resetjp_3370_:
{
lean_object* v___x_3373_; lean_object* v_traceState_3374_; lean_object* v_env_3375_; lean_object* v_nextMacroScope_3376_; lean_object* v_ngen_3377_; lean_object* v_auxDeclNGen_3378_; lean_object* v_cache_3379_; lean_object* v_recordedDeps_3380_; lean_object* v_messages_3381_; lean_object* v_infoState_3382_; lean_object* v_snapshotTasks_3383_; lean_object* v___x_3385_; uint8_t v_isShared_3386_; uint8_t v_isSharedCheck_3413_; 
v___x_3373_ = lean_st_ref_take(v___y_3365_);
v_traceState_3374_ = lean_ctor_get(v___x_3373_, 4);
v_env_3375_ = lean_ctor_get(v___x_3373_, 0);
v_nextMacroScope_3376_ = lean_ctor_get(v___x_3373_, 1);
v_ngen_3377_ = lean_ctor_get(v___x_3373_, 2);
v_auxDeclNGen_3378_ = lean_ctor_get(v___x_3373_, 3);
v_cache_3379_ = lean_ctor_get(v___x_3373_, 5);
v_recordedDeps_3380_ = lean_ctor_get(v___x_3373_, 6);
v_messages_3381_ = lean_ctor_get(v___x_3373_, 7);
v_infoState_3382_ = lean_ctor_get(v___x_3373_, 8);
v_snapshotTasks_3383_ = lean_ctor_get(v___x_3373_, 9);
v_isSharedCheck_3413_ = !lean_is_exclusive(v___x_3373_);
if (v_isSharedCheck_3413_ == 0)
{
v___x_3385_ = v___x_3373_;
v_isShared_3386_ = v_isSharedCheck_3413_;
goto v_resetjp_3384_;
}
else
{
lean_inc(v_snapshotTasks_3383_);
lean_inc(v_infoState_3382_);
lean_inc(v_messages_3381_);
lean_inc(v_recordedDeps_3380_);
lean_inc(v_cache_3379_);
lean_inc(v_traceState_3374_);
lean_inc(v_auxDeclNGen_3378_);
lean_inc(v_ngen_3377_);
lean_inc(v_nextMacroScope_3376_);
lean_inc(v_env_3375_);
lean_dec(v___x_3373_);
v___x_3385_ = lean_box(0);
v_isShared_3386_ = v_isSharedCheck_3413_;
goto v_resetjp_3384_;
}
v_resetjp_3384_:
{
uint64_t v_tid_3387_; lean_object* v_traces_3388_; lean_object* v___x_3390_; uint8_t v_isShared_3391_; uint8_t v_isSharedCheck_3412_; 
v_tid_3387_ = lean_ctor_get_uint64(v_traceState_3374_, sizeof(void*)*1);
v_traces_3388_ = lean_ctor_get(v_traceState_3374_, 0);
v_isSharedCheck_3412_ = !lean_is_exclusive(v_traceState_3374_);
if (v_isSharedCheck_3412_ == 0)
{
v___x_3390_ = v_traceState_3374_;
v_isShared_3391_ = v_isSharedCheck_3412_;
goto v_resetjp_3389_;
}
else
{
lean_inc(v_traces_3388_);
lean_dec(v_traceState_3374_);
v___x_3390_ = lean_box(0);
v_isShared_3391_ = v_isSharedCheck_3412_;
goto v_resetjp_3389_;
}
v_resetjp_3389_:
{
lean_object* v___x_3392_; lean_object* v___x_3393_; double v___x_3394_; uint8_t v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3403_; 
v___x_3392_ = lean_box(0);
v___x_3393_ = lean_box(0);
v___x_3394_ = lean_float_of_bits(0ULL);
v___x_3395_ = 0;
v___x_3396_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__0));
v___x_3397_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3397_, 0, v_cls_3360_);
lean_ctor_set(v___x_3397_, 1, v___x_3393_);
lean_ctor_set(v___x_3397_, 2, v___x_3396_);
lean_ctor_set_float(v___x_3397_, sizeof(void*)*3, v___x_3394_);
lean_ctor_set_float(v___x_3397_, sizeof(void*)*3 + 8, v___x_3394_);
lean_ctor_set_uint8(v___x_3397_, sizeof(void*)*3 + 16, v___x_3395_);
v___x_3398_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___closed__1));
v___x_3399_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_3399_, 0, v___x_3397_);
lean_ctor_set(v___x_3399_, 1, v_a_3369_);
lean_ctor_set(v___x_3399_, 2, v___x_3398_);
lean_inc(v_ref_3367_);
v___x_3400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3400_, 0, v_ref_3367_);
lean_ctor_set(v___x_3400_, 1, v___x_3399_);
v___x_3401_ = l_Lean_PersistentArray_push___redArg(v_traces_3388_, v___x_3400_);
if (v_isShared_3391_ == 0)
{
lean_ctor_set(v___x_3390_, 0, v___x_3401_);
v___x_3403_ = v___x_3390_;
goto v_reusejp_3402_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v___x_3401_);
lean_ctor_set_uint64(v_reuseFailAlloc_3411_, sizeof(void*)*1, v_tid_3387_);
v___x_3403_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3402_;
}
v_reusejp_3402_:
{
lean_object* v___x_3405_; 
if (v_isShared_3386_ == 0)
{
lean_ctor_set(v___x_3385_, 4, v___x_3403_);
v___x_3405_ = v___x_3385_;
goto v_reusejp_3404_;
}
else
{
lean_object* v_reuseFailAlloc_3410_; 
v_reuseFailAlloc_3410_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3410_, 0, v_env_3375_);
lean_ctor_set(v_reuseFailAlloc_3410_, 1, v_nextMacroScope_3376_);
lean_ctor_set(v_reuseFailAlloc_3410_, 2, v_ngen_3377_);
lean_ctor_set(v_reuseFailAlloc_3410_, 3, v_auxDeclNGen_3378_);
lean_ctor_set(v_reuseFailAlloc_3410_, 4, v___x_3403_);
lean_ctor_set(v_reuseFailAlloc_3410_, 5, v_cache_3379_);
lean_ctor_set(v_reuseFailAlloc_3410_, 6, v_recordedDeps_3380_);
lean_ctor_set(v_reuseFailAlloc_3410_, 7, v_messages_3381_);
lean_ctor_set(v_reuseFailAlloc_3410_, 8, v_infoState_3382_);
lean_ctor_set(v_reuseFailAlloc_3410_, 9, v_snapshotTasks_3383_);
v___x_3405_ = v_reuseFailAlloc_3410_;
goto v_reusejp_3404_;
}
v_reusejp_3404_:
{
lean_object* v___x_3406_; lean_object* v___x_3408_; 
v___x_3406_ = lean_st_ref_put(v___y_3365_, v___x_3405_);
if (v_isShared_3372_ == 0)
{
lean_ctor_set(v___x_3371_, 0, v___x_3392_);
v___x_3408_ = v___x_3371_;
goto v_reusejp_3407_;
}
else
{
lean_object* v_reuseFailAlloc_3409_; 
v_reuseFailAlloc_3409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3409_, 0, v___x_3392_);
v___x_3408_ = v_reuseFailAlloc_3409_;
goto v_reusejp_3407_;
}
v_reusejp_3407_:
{
return v___x_3408_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg___boxed(lean_object* v_cls_3415_, lean_object* v_msg_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_){
_start:
{
lean_object* v_res_3422_; 
v_res_3422_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg(v_cls_3415_, v_msg_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_);
lean_dec(v___y_3420_);
lean_dec_ref(v___y_3419_);
lean_dec(v___y_3418_);
lean_dec_ref(v___y_3417_);
return v_res_3422_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(lean_object* v_as_3423_, size_t v_i_3424_, size_t v_stop_3425_, lean_object* v_b_3426_){
_start:
{
uint8_t v___x_3427_; 
v___x_3427_ = lean_usize_dec_eq(v_i_3424_, v_stop_3425_);
if (v___x_3427_ == 0)
{
lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; size_t v___x_3431_; size_t v___x_3432_; 
v___x_3428_ = lean_array_uget_borrowed(v_as_3423_, v_i_3424_);
v___x_3429_ = l_Lean_PersistentArray_toArray___redArg(v___x_3428_);
v___x_3430_ = l_Array_append___redArg(v_b_3426_, v___x_3429_);
lean_dec_ref(v___x_3429_);
v___x_3431_ = ((size_t)1ULL);
v___x_3432_ = lean_usize_add(v_i_3424_, v___x_3431_);
v_i_3424_ = v___x_3432_;
v_b_3426_ = v___x_3430_;
goto _start;
}
else
{
return v_b_3426_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7___boxed(lean_object* v_as_3434_, lean_object* v_i_3435_, lean_object* v_stop_3436_, lean_object* v_b_3437_){
_start:
{
size_t v_i_boxed_3438_; size_t v_stop_boxed_3439_; lean_object* v_res_3440_; 
v_i_boxed_3438_ = lean_unbox_usize(v_i_3435_);
lean_dec(v_i_3435_);
v_stop_boxed_3439_ = lean_unbox_usize(v_stop_3436_);
lean_dec(v_stop_3436_);
v_res_3440_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_as_3434_, v_i_boxed_3438_, v_stop_boxed_3439_, v_b_3437_);
lean_dec_ref(v_as_3434_);
return v_res_3440_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(lean_object* v_x_3441_, lean_object* v_x_3442_){
_start:
{
if (lean_ptr_tag(v_x_3441_) == 0)
{
lean_object* v_cs_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; uint8_t v___x_3446_; 
v_cs_3443_ = lean_ctor_get(v_x_3441_, 0);
v___x_3444_ = lean_unsigned_to_nat(0u);
v___x_3445_ = lean_array_get_size(v_cs_3443_);
v___x_3446_ = lean_nat_dec_lt(v___x_3444_, v___x_3445_);
if (v___x_3446_ == 0)
{
return v_x_3442_;
}
else
{
size_t v___x_3447_; size_t v___x_3448_; lean_object* v___x_3449_; 
v___x_3447_ = ((size_t)0ULL);
v___x_3448_ = lean_usize_of_nat(v___x_3445_);
v___x_3449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_cs_3443_, v___x_3447_, v___x_3448_, v_x_3442_);
return v___x_3449_;
}
}
else
{
lean_object* v_vs_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; uint8_t v___x_3453_; 
v_vs_3450_ = lean_ctor_get(v_x_3441_, 0);
v___x_3451_ = lean_unsigned_to_nat(0u);
v___x_3452_ = lean_array_get_size(v_vs_3450_);
v___x_3453_ = lean_nat_dec_lt(v___x_3451_, v___x_3452_);
if (v___x_3453_ == 0)
{
return v_x_3442_;
}
else
{
size_t v___x_3454_; size_t v___x_3455_; lean_object* v___x_3456_; 
v___x_3454_ = ((size_t)0ULL);
v___x_3455_ = lean_usize_of_nat(v___x_3452_);
v___x_3456_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_vs_3450_, v___x_3454_, v___x_3455_, v_x_3442_);
return v___x_3456_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(lean_object* v_as_3457_, size_t v_i_3458_, size_t v_stop_3459_, lean_object* v_b_3460_){
_start:
{
uint8_t v___x_3461_; 
v___x_3461_ = lean_usize_dec_eq(v_i_3458_, v_stop_3459_);
if (v___x_3461_ == 0)
{
lean_object* v___x_3462_; lean_object* v___x_3463_; size_t v___x_3464_; size_t v___x_3465_; 
v___x_3462_ = lean_array_uget_borrowed(v_as_3457_, v_i_3458_);
v___x_3463_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v___x_3462_, v_b_3460_);
v___x_3464_ = ((size_t)1ULL);
v___x_3465_ = lean_usize_add(v_i_3458_, v___x_3464_);
v_i_3458_ = v___x_3465_;
v_b_3460_ = v___x_3463_;
goto _start;
}
else
{
return v_b_3460_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8___boxed(lean_object* v_as_3467_, lean_object* v_i_3468_, lean_object* v_stop_3469_, lean_object* v_b_3470_){
_start:
{
size_t v_i_boxed_3471_; size_t v_stop_boxed_3472_; lean_object* v_res_3473_; 
v_i_boxed_3471_ = lean_unbox_usize(v_i_3468_);
lean_dec(v_i_3468_);
v_stop_boxed_3472_ = lean_unbox_usize(v_stop_3469_);
lean_dec(v_stop_3469_);
v_res_3473_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_as_3467_, v_i_boxed_3471_, v_stop_boxed_3472_, v_b_3470_);
lean_dec_ref(v_as_3467_);
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8___boxed(lean_object* v_x_3474_, lean_object* v_x_3475_){
_start:
{
lean_object* v_res_3476_; 
v_res_3476_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v_x_3474_, v_x_3475_);
lean_dec_ref(v_x_3474_);
return v_res_3476_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(lean_object* v_x_3477_, size_t v_x_3478_, size_t v_x_3479_, lean_object* v_x_3480_){
_start:
{
if (lean_ptr_tag(v_x_3477_) == 0)
{
lean_object* v_cs_3481_; lean_object* v___x_3482_; size_t v___x_3483_; lean_object* v_j_3484_; lean_object* v___x_3485_; size_t v___x_3486_; size_t v___x_3487_; size_t v___x_3488_; size_t v___x_3489_; size_t v___x_3490_; size_t v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; uint8_t v___x_3496_; 
v_cs_3481_ = lean_ctor_get(v_x_3477_, 0);
v___x_3482_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1_spec__1___closed__0);
v___x_3483_ = lean_usize_shift_right(v_x_3478_, v_x_3479_);
v_j_3484_ = lean_usize_to_nat(v___x_3483_);
v___x_3485_ = lean_array_get_borrowed(v___x_3482_, v_cs_3481_, v_j_3484_);
v___x_3486_ = ((size_t)1ULL);
v___x_3487_ = lean_usize_shift_left(v___x_3486_, v_x_3479_);
v___x_3488_ = lean_usize_sub(v___x_3487_, v___x_3486_);
v___x_3489_ = lean_usize_land(v_x_3478_, v___x_3488_);
v___x_3490_ = ((size_t)5ULL);
v___x_3491_ = lean_usize_sub(v_x_3479_, v___x_3490_);
v___x_3492_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v___x_3485_, v___x_3489_, v___x_3491_, v_x_3480_);
v___x_3493_ = lean_unsigned_to_nat(1u);
v___x_3494_ = lean_nat_add(v_j_3484_, v___x_3493_);
lean_dec(v_j_3484_);
v___x_3495_ = lean_array_get_size(v_cs_3481_);
v___x_3496_ = lean_nat_dec_lt(v___x_3494_, v___x_3495_);
if (v___x_3496_ == 0)
{
lean_dec(v___x_3494_);
return v___x_3492_;
}
else
{
size_t v___x_3497_; size_t v___x_3498_; lean_object* v___x_3499_; 
v___x_3497_ = lean_usize_of_nat(v___x_3494_);
lean_dec(v___x_3494_);
v___x_3498_ = lean_usize_of_nat(v___x_3495_);
v___x_3499_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6_spec__8(v_cs_3481_, v___x_3497_, v___x_3498_, v___x_3492_);
return v___x_3499_;
}
}
else
{
lean_object* v_vs_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; uint8_t v___x_3503_; 
v_vs_3500_ = lean_ctor_get(v_x_3477_, 0);
v___x_3501_ = lean_usize_to_nat(v_x_3478_);
v___x_3502_ = lean_array_get_size(v_vs_3500_);
v___x_3503_ = lean_nat_dec_lt(v___x_3501_, v___x_3502_);
if (v___x_3503_ == 0)
{
lean_dec(v___x_3501_);
return v_x_3480_;
}
else
{
size_t v___x_3504_; size_t v___x_3505_; lean_object* v___x_3506_; 
v___x_3504_ = lean_usize_of_nat(v___x_3501_);
lean_dec(v___x_3501_);
v___x_3505_ = lean_usize_of_nat(v___x_3502_);
v___x_3506_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_vs_3500_, v___x_3504_, v___x_3505_, v_x_3480_);
return v___x_3506_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6___boxed(lean_object* v_x_3507_, lean_object* v_x_3508_, lean_object* v_x_3509_, lean_object* v_x_3510_){
_start:
{
size_t v_x_98768__boxed_3511_; size_t v_x_98769__boxed_3512_; lean_object* v_res_3513_; 
v_x_98768__boxed_3511_ = lean_unbox_usize(v_x_3508_);
lean_dec(v_x_3508_);
v_x_98769__boxed_3512_ = lean_unbox_usize(v_x_3509_);
lean_dec(v_x_3509_);
v_res_3513_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v_x_3507_, v_x_98768__boxed_3511_, v_x_98769__boxed_3512_, v_x_3510_);
lean_dec_ref(v_x_3507_);
return v_res_3513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(lean_object* v_t_3514_, lean_object* v_init_3515_, lean_object* v_start_3516_){
_start:
{
lean_object* v___x_3517_; uint8_t v___x_3518_; 
v___x_3517_ = lean_unsigned_to_nat(0u);
v___x_3518_ = lean_nat_dec_eq(v_start_3516_, v___x_3517_);
if (v___x_3518_ == 0)
{
lean_object* v_root_3519_; lean_object* v_tail_3520_; size_t v_shift_3521_; lean_object* v_tailOff_3522_; uint8_t v___x_3523_; 
v_root_3519_ = lean_ctor_get(v_t_3514_, 0);
v_tail_3520_ = lean_ctor_get(v_t_3514_, 1);
v_shift_3521_ = lean_ctor_get_usize(v_t_3514_, 4);
v_tailOff_3522_ = lean_ctor_get(v_t_3514_, 3);
v___x_3523_ = lean_nat_dec_le(v_tailOff_3522_, v_start_3516_);
if (v___x_3523_ == 0)
{
size_t v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; uint8_t v___x_3527_; 
v___x_3524_ = lean_usize_of_nat(v_start_3516_);
v___x_3525_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__6(v_root_3519_, v___x_3524_, v_shift_3521_, v_init_3515_);
v___x_3526_ = lean_array_get_size(v_tail_3520_);
v___x_3527_ = lean_nat_dec_lt(v___x_3517_, v___x_3526_);
if (v___x_3527_ == 0)
{
return v___x_3525_;
}
else
{
size_t v___x_3528_; size_t v___x_3529_; lean_object* v___x_3530_; 
v___x_3528_ = ((size_t)0ULL);
v___x_3529_ = lean_usize_of_nat(v___x_3526_);
v___x_3530_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3520_, v___x_3528_, v___x_3529_, v___x_3525_);
return v___x_3530_;
}
}
else
{
lean_object* v___x_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; 
v___x_3531_ = lean_nat_sub(v_start_3516_, v_tailOff_3522_);
v___x_3532_ = lean_array_get_size(v_tail_3520_);
v___x_3533_ = lean_nat_dec_lt(v___x_3531_, v___x_3532_);
if (v___x_3533_ == 0)
{
lean_dec(v___x_3531_);
return v_init_3515_;
}
else
{
size_t v___x_3534_; size_t v___x_3535_; lean_object* v___x_3536_; 
v___x_3534_ = lean_usize_of_nat(v___x_3531_);
lean_dec(v___x_3531_);
v___x_3535_ = lean_usize_of_nat(v___x_3532_);
v___x_3536_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3520_, v___x_3534_, v___x_3535_, v_init_3515_);
return v___x_3536_;
}
}
}
else
{
lean_object* v_root_3537_; lean_object* v_tail_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; uint8_t v___x_3541_; 
v_root_3537_ = lean_ctor_get(v_t_3514_, 0);
v_tail_3538_ = lean_ctor_get(v_t_3514_, 1);
v___x_3539_ = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__8(v_root_3537_, v_init_3515_);
v___x_3540_ = lean_array_get_size(v_tail_3538_);
v___x_3541_ = lean_nat_dec_lt(v___x_3517_, v___x_3540_);
if (v___x_3541_ == 0)
{
return v___x_3539_;
}
else
{
size_t v___x_3542_; size_t v___x_3543_; lean_object* v___x_3544_; 
v___x_3542_ = ((size_t)0ULL);
v___x_3543_ = lean_usize_of_nat(v___x_3540_);
v___x_3544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3_spec__7(v_tail_3538_, v___x_3542_, v___x_3543_, v___x_3539_);
return v___x_3544_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3___boxed(lean_object* v_t_3545_, lean_object* v_init_3546_, lean_object* v_start_3547_){
_start:
{
lean_object* v_res_3548_; 
v_res_3548_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_t_3545_, v_init_3546_, v_start_3547_);
lean_dec(v_start_3547_);
lean_dec_ref(v_t_3545_);
return v_res_3548_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3(void){
_start:
{
lean_object* v___x_3553_; lean_object* v___x_3554_; 
v___x_3553_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__2));
v___x_3554_ = l_Lean_stringToMessageData(v___x_3553_);
return v___x_3554_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11(void){
_start:
{
lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
v___x_3568_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10));
v___x_3569_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
v___x_3570_ = l_Lean_Name_append(v___x_3569_, v___x_3568_);
return v___x_3570_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13(void){
_start:
{
lean_object* v___x_3572_; lean_object* v___x_3573_; 
v___x_3572_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__12));
v___x_3573_ = l_Lean_stringToMessageData(v___x_3572_);
return v___x_3573_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15(void){
_start:
{
lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; 
v___x_3578_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14));
v___x_3579_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
v___x_3580_ = l_Lean_Name_append(v___x_3579_, v___x_3578_);
return v___x_3580_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17(void){
_start:
{
lean_object* v___x_3582_; lean_object* v___x_3583_; 
v___x_3582_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__16));
v___x_3583_ = l_Lean_stringToMessageData(v___x_3582_);
return v___x_3583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(uint8_t v_force_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_, lean_object* v_a_3589_, lean_object* v_a_3590_, lean_object* v_a_3591_, lean_object* v_a_3592_, lean_object* v_a_3593_, lean_object* v_a_3594_){
_start:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; uint8_t v___x_3599_; lean_object* v___x_3600_; 
v___x_3596_ = lean_unsigned_to_nat(0u);
v___x_3597_ = l_Lean_instInhabitedExpr;
v___x_3598_ = lean_box(0);
v___x_3599_ = 0;
v___x_3600_ = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_3585_, v_a_3593_);
if (lean_ptr_tag(v___x_3600_) == 0)
{
lean_object* v_a_3601_; lean_object* v___x_3603_; uint8_t v_isShared_3604_; uint8_t v_isSharedCheck_3752_; 
v_a_3601_ = lean_ctor_get(v___x_3600_, 0);
v_isSharedCheck_3752_ = !lean_is_exclusive(v___x_3600_);
if (v_isSharedCheck_3752_ == 0)
{
v___x_3603_ = v___x_3600_;
v_isShared_3604_ = v_isSharedCheck_3752_;
goto v_resetjp_3602_;
}
else
{
lean_inc(v_a_3601_);
lean_dec(v___x_3600_);
v___x_3603_ = lean_box(0);
v_isShared_3604_ = v_isSharedCheck_3752_;
goto v_resetjp_3602_;
}
v_resetjp_3602_:
{
lean_object* v_vars_3605_; lean_object* v_varsHistory_3606_; lean_object* v_dvds_3607_; lean_object* v_lowers_3608_; lean_object* v_uppers_3609_; lean_object* v_diseqs_3610_; uint8_t v___x_3611_; 
v_vars_3605_ = lean_ctor_get(v_a_3601_, 0);
lean_inc_ref(v_vars_3605_);
v_varsHistory_3606_ = lean_ctor_get(v_a_3601_, 2);
lean_inc_ref(v_varsHistory_3606_);
v_dvds_3607_ = lean_ctor_get(v_a_3601_, 5);
lean_inc_ref(v_dvds_3607_);
v_lowers_3608_ = lean_ctor_get(v_a_3601_, 6);
lean_inc_ref(v_lowers_3608_);
v_uppers_3609_ = lean_ctor_get(v_a_3601_, 7);
lean_inc_ref(v_uppers_3609_);
v_diseqs_3610_ = lean_ctor_get(v_a_3601_, 8);
lean_inc_ref(v_diseqs_3610_);
lean_dec(v_a_3601_);
v___x_3611_ = l_Lean_PersistentArray_isEmpty___redArg(v_vars_3605_);
if (v___x_3611_ == 0)
{
lean_object* v___x_3612_; 
lean_del_object(v___x_3603_);
v___x_3612_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_collectVarInfo(v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_, v_a_3589_, v_a_3590_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_);
if (lean_ptr_tag(v___x_3612_) == 0)
{
lean_object* v_a_3613_; lean_object* v___x_3614_; 
v_a_3613_ = lean_ctor_get(v___x_3612_, 0);
lean_inc(v_a_3613_);
lean_dec_ref_known(v___x_3612_, 1);
v___x_3614_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_sortVars___redArg(v_a_3613_, v_a_3585_, v_a_3593_);
if (lean_ptr_tag(v___x_3614_) == 0)
{
lean_object* v_a_3615_; lean_object* v___x_3617_; uint8_t v_isShared_3618_; uint8_t v_isSharedCheck_3731_; 
v_a_3615_ = lean_ctor_get(v___x_3614_, 0);
v_isSharedCheck_3731_ = !lean_is_exclusive(v___x_3614_);
if (v_isSharedCheck_3731_ == 0)
{
v___x_3617_ = v___x_3614_;
v_isShared_3618_ = v_isSharedCheck_3731_;
goto v_resetjp_3616_;
}
else
{
lean_inc(v_a_3615_);
lean_dec(v___x_3614_);
v___x_3617_ = lean_box(0);
v_isShared_3618_ = v_isSharedCheck_3731_;
goto v_resetjp_3616_;
}
v_resetjp_3616_:
{
lean_object* v_size_3619_; lean_object* v___x_3620_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___y_3624_; lean_object* v___y_3625_; lean_object* v___y_3626_; lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v_options_3632_; lean_object* v_inheritedTraceOptions_3633_; lean_object* v___y_3634_; uint8_t v___x_3647_; lean_object* v___x_3648_; uint8_t v___x_3649_; 
v_size_3619_ = lean_ctor_get(v_vars_3605_, 2);
lean_inc(v_size_3619_);
lean_dec_ref(v_vars_3605_);
v___x_3620_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_ReorderVars_0__Lean_Meta_Grind_Arith_Cutsat_mkPermInv(v_a_3615_);
v___x_3647_ = l_Lean_PersistentArray_isEmpty___redArg(v_varsHistory_3606_);
v___x_3648_ = l_List_range(v_size_3619_);
v___x_3649_ = l_List_any___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__0(v___x_3620_, v_force_3584_, v___x_3647_, v_a_3613_, v___x_3611_, v___x_3648_);
lean_dec(v___x_3648_);
lean_dec(v_a_3613_);
if (v___x_3649_ == 0)
{
lean_object* v___x_3650_; lean_object* v___x_3652_; 
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
lean_dec_ref(v_diseqs_3610_);
lean_dec_ref(v_uppers_3609_);
lean_dec_ref(v_lowers_3608_);
lean_dec_ref(v_dvds_3607_);
lean_dec_ref(v_varsHistory_3606_);
v___x_3650_ = lean_box(0);
if (v_isShared_3618_ == 0)
{
lean_ctor_set(v___x_3617_, 0, v___x_3650_);
v___x_3652_ = v___x_3617_;
goto v_reusejp_3651_;
}
else
{
lean_object* v_reuseFailAlloc_3653_; 
v_reuseFailAlloc_3653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3653_, 0, v___x_3650_);
v___x_3652_ = v_reuseFailAlloc_3653_;
goto v_reusejp_3651_;
}
v_reusejp_3651_:
{
return v___x_3652_;
}
}
else
{
lean_object* v_toCold_3654_; lean_object* v_options_3655_; lean_object* v_inheritedTraceOptions_3656_; uint8_t v_hasTrace_3657_; lean_object* v___f_3658_; lean_object* v___y_3660_; lean_object* v___y_3661_; lean_object* v___y_3662_; lean_object* v___y_3663_; lean_object* v___y_3664_; lean_object* v___y_3665_; lean_object* v___y_3666_; lean_object* v___y_3667_; lean_object* v___y_3668_; lean_object* v___y_3669_; 
lean_del_object(v___x_3617_);
v_toCold_3654_ = lean_ctor_get(v_a_3593_, 0);
v_options_3655_ = lean_ctor_get(v_toCold_3654_, 2);
v_inheritedTraceOptions_3656_ = lean_ctor_get(v_toCold_3654_, 11);
v_hasTrace_3657_ = lean_ctor_get_uint8(v_options_3655_, sizeof(void*)*1);
lean_inc_ref(v___x_3620_);
v___f_3658_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3658_, 0, v___x_3596_);
lean_closure_set(v___f_3658_, 1, v___x_3620_);
if (v_hasTrace_3657_ == 0)
{
lean_dec_ref(v_varsHistory_3606_);
v___y_3660_ = v_a_3585_;
v___y_3661_ = v_a_3586_;
v___y_3662_ = v_a_3587_;
v___y_3663_ = v_a_3588_;
v___y_3664_ = v_a_3589_;
v___y_3665_ = v_a_3590_;
v___y_3666_ = v_a_3591_;
v___y_3667_ = v_a_3592_;
v___y_3668_ = v_a_3593_;
v___y_3669_ = v_a_3594_;
goto v___jp_3659_;
}
else
{
lean_object* v___x_3719_; lean_object* v___x_3720_; uint8_t v___x_3721_; 
v___x_3719_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__14));
v___x_3720_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__15);
v___x_3721_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3656_, v_options_3655_, v___x_3720_);
if (v___x_3721_ == 0)
{
lean_dec_ref(v_varsHistory_3606_);
v___y_3660_ = v_a_3585_;
v___y_3661_ = v_a_3586_;
v___y_3662_ = v_a_3587_;
v___y_3663_ = v_a_3588_;
v___y_3664_ = v_a_3589_;
v___y_3665_ = v_a_3590_;
v___y_3666_ = v_a_3591_;
v___y_3667_ = v_a_3592_;
v___y_3668_ = v_a_3593_;
v___y_3669_ = v_a_3594_;
goto v___jp_3659_;
}
else
{
lean_object* v_size_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; 
v_size_3722_ = lean_ctor_get(v_varsHistory_3606_, 2);
lean_inc(v_size_3722_);
lean_dec_ref(v_varsHistory_3606_);
v___x_3723_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__17);
v___x_3724_ = lean_unsigned_to_nat(1u);
v___x_3725_ = lean_nat_add(v_size_3722_, v___x_3724_);
lean_dec(v_size_3722_);
v___x_3726_ = l_Nat_reprFast(v___x_3725_);
lean_dec(v___x_3725_);
v___x_3727_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3727_, 0, v___x_3726_);
v___x_3728_ = l_Lean_MessageData_ofFormat(v___x_3727_);
v___x_3729_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3729_, 0, v___x_3723_);
lean_ctor_set(v___x_3729_, 1, v___x_3728_);
v___x_3730_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg(v___x_3719_, v___x_3729_, v_a_3591_, v_a_3592_, v_a_3593_, v_a_3594_);
if (lean_ptr_tag(v___x_3730_) == 0)
{
lean_dec_ref_known(v___x_3730_, 1);
v___y_3660_ = v_a_3585_;
v___y_3661_ = v_a_3586_;
v___y_3662_ = v_a_3587_;
v___y_3663_ = v_a_3588_;
v___y_3664_ = v_a_3589_;
v___y_3665_ = v_a_3590_;
v___y_3666_ = v_a_3591_;
v___y_3667_ = v_a_3592_;
v___y_3668_ = v_a_3593_;
v___y_3669_ = v_a_3594_;
goto v___jp_3659_;
}
else
{
lean_dec_ref(v___f_3658_);
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
lean_dec_ref(v_diseqs_3610_);
lean_dec_ref(v_uppers_3609_);
lean_dec_ref(v_lowers_3608_);
lean_dec_ref(v_dvds_3607_);
return v___x_3730_;
}
}
}
v___jp_3659_:
{
lean_object* v___x_3670_; 
v___x_3670_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
if (lean_ptr_tag(v___x_3670_) == 0)
{
lean_object* v___x_3671_; lean_object* v___x_3672_; size_t v_sz_3673_; size_t v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; size_t v_sz_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; size_t v_sz_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; 
lean_dec_ref_known(v___x_3670_, 1);
v___x_3671_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__7));
v___x_3672_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__1(v_dvds_3607_, v___x_3671_, v___x_3596_);
lean_dec_ref(v_dvds_3607_);
v_sz_3673_ = lean_array_size(v___x_3672_);
v___x_3674_ = ((size_t)0ULL);
v___x_3675_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__2(v___x_3620_, v_sz_3673_, v___x_3674_, v___x_3672_);
v___x_3676_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_lowers_3608_, v___x_3671_, v___x_3596_);
lean_dec_ref(v_lowers_3608_);
v___x_3677_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__3(v_uppers_3609_, v___x_3676_, v___x_3596_);
lean_dec_ref(v_uppers_3609_);
v_sz_3678_ = lean_array_size(v___x_3677_);
v___x_3679_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__4(v___x_3620_, v_sz_3678_, v___x_3674_, v___x_3677_);
v___x_3680_ = l_Lean_PersistentArray_foldlM___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__5(v_diseqs_3610_, v___x_3671_, v___x_3596_);
lean_dec_ref(v_diseqs_3610_);
v_sz_3681_ = lean_array_size(v___x_3680_);
v___x_3682_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__6(v___x_3620_, v_sz_3681_, v___x_3674_, v___x_3680_);
v___x_3683_ = l_Lean_Meta_Grind_getGoalStackDepth___redArg(v___y_3660_);
if (lean_ptr_tag(v___x_3683_) == 0)
{
lean_object* v_a_3684_; lean_object* v___x_3685_; lean_object* v___f_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v_a_3684_ = lean_ctor_get(v___x_3683_, 0);
lean_inc(v_a_3684_);
lean_dec_ref_known(v___x_3683_, 1);
v___x_3685_ = lean_box(v___x_3599_);
lean_inc_ref(v___x_3620_);
lean_inc(v_a_3615_);
v___f_3686_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___lam__1___boxed), 8, 7);
lean_closure_set(v___f_3686_, 0, v___x_3597_);
lean_closure_set(v___f_3686_, 1, v_a_3615_);
lean_closure_set(v___f_3686_, 2, v___f_3658_);
lean_closure_set(v___f_3686_, 3, v___x_3598_);
lean_closure_set(v___f_3686_, 4, v___x_3620_);
lean_closure_set(v___f_3686_, 5, v_a_3684_);
lean_closure_set(v___f_3686_, 6, v___x_3685_);
v___x_3687_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
v___x_3688_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3687_, v___f_3686_, v___y_3660_);
if (lean_ptr_tag(v___x_3688_) == 0)
{
lean_object* v___x_3689_; size_t v_sz_3690_; lean_object* v___x_3691_; 
lean_dec_ref_known(v___x_3688_, 1);
v___x_3689_ = lean_box(0);
v_sz_3690_ = lean_array_size(v___x_3675_);
v___x_3691_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__14(v___x_3675_, v_sz_3690_, v___x_3674_, v___x_3689_, v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
lean_dec_ref(v___x_3675_);
if (lean_ptr_tag(v___x_3691_) == 0)
{
size_t v_sz_3692_; lean_object* v___x_3693_; 
lean_dec_ref_known(v___x_3691_, 1);
v_sz_3692_ = lean_array_size(v___x_3679_);
v___x_3693_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__15(v___x_3679_, v_sz_3692_, v___x_3674_, v___x_3689_, v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
lean_dec_ref(v___x_3679_);
if (lean_ptr_tag(v___x_3693_) == 0)
{
size_t v_sz_3694_; lean_object* v___x_3695_; 
lean_dec_ref_known(v___x_3693_, 1);
v_sz_3694_ = lean_array_size(v___x_3682_);
v___x_3695_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__16(v___x_3682_, v_sz_3694_, v___x_3674_, v___x_3689_, v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
lean_dec_ref(v___x_3682_);
if (lean_ptr_tag(v___x_3695_) == 0)
{
lean_object* v_toCold_3696_; lean_object* v_options_3697_; uint8_t v_hasTrace_3698_; 
lean_dec_ref_known(v___x_3695_, 1);
v_toCold_3696_ = lean_ctor_get(v___y_3668_, 0);
v_options_3697_ = lean_ctor_get(v_toCold_3696_, 2);
v_hasTrace_3698_ = lean_ctor_get_uint8(v_options_3697_, sizeof(void*)*1);
if (v_hasTrace_3698_ == 0)
{
lean_object* v___x_3699_; 
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
v___x_3699_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
return v___x_3699_;
}
else
{
lean_object* v_inheritedTraceOptions_3700_; lean_object* v___x_3701_; lean_object* v___x_3702_; uint8_t v___x_3703_; 
v_inheritedTraceOptions_3700_ = lean_ctor_get(v_toCold_3696_, 11);
v___x_3701_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__10));
v___x_3702_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__11);
v___x_3703_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3700_, v_options_3697_, v___x_3702_);
if (v___x_3703_ == 0)
{
lean_dec(v_a_3615_);
v___y_3622_ = v___x_3701_;
v___y_3623_ = v___y_3660_;
v___y_3624_ = v___y_3661_;
v___y_3625_ = v___y_3662_;
v___y_3626_ = v___y_3663_;
v___y_3627_ = v___y_3664_;
v___y_3628_ = v___y_3665_;
v___y_3629_ = v___y_3666_;
v___y_3630_ = v___y_3667_;
v___y_3631_ = v___y_3668_;
v_options_3632_ = v_options_3697_;
v_inheritedTraceOptions_3633_ = v_inheritedTraceOptions_3700_;
v___y_3634_ = v___y_3669_;
goto v___jp_3621_;
}
else
{
lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3704_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__13);
v___x_3705_ = lean_array_to_list(v_a_3615_);
v___x_3706_ = lean_box(0);
v___x_3707_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(v___x_3705_, v___x_3706_);
v___x_3708_ = l_Lean_MessageData_ofList(v___x_3707_);
v___x_3709_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3709_, 0, v___x_3704_);
lean_ctor_set(v___x_3709_, 1, v___x_3708_);
v___x_3710_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg(v___x_3701_, v___x_3709_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_);
if (lean_ptr_tag(v___x_3710_) == 0)
{
lean_dec_ref_known(v___x_3710_, 1);
v___y_3622_ = v___x_3701_;
v___y_3623_ = v___y_3660_;
v___y_3624_ = v___y_3661_;
v___y_3625_ = v___y_3662_;
v___y_3626_ = v___y_3663_;
v___y_3627_ = v___y_3664_;
v___y_3628_ = v___y_3665_;
v___y_3629_ = v___y_3666_;
v___y_3630_ = v___y_3667_;
v___y_3631_ = v___y_3668_;
v_options_3632_ = v_options_3697_;
v_inheritedTraceOptions_3633_ = v_inheritedTraceOptions_3700_;
v___y_3634_ = v___y_3669_;
goto v___jp_3621_;
}
else
{
lean_dec_ref(v___x_3620_);
return v___x_3710_;
}
}
}
}
else
{
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
return v___x_3695_;
}
}
else
{
lean_dec_ref(v___x_3682_);
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
return v___x_3693_;
}
}
else
{
lean_dec_ref(v___x_3682_);
lean_dec_ref(v___x_3679_);
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
return v___x_3691_;
}
}
else
{
lean_dec_ref(v___x_3682_);
lean_dec_ref(v___x_3679_);
lean_dec_ref(v___x_3675_);
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
return v___x_3688_;
}
}
else
{
lean_object* v_a_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3718_; 
lean_dec_ref(v___x_3682_);
lean_dec_ref(v___x_3679_);
lean_dec_ref(v___x_3675_);
lean_dec_ref(v___f_3658_);
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
v_a_3711_ = lean_ctor_get(v___x_3683_, 0);
v_isSharedCheck_3718_ = !lean_is_exclusive(v___x_3683_);
if (v_isSharedCheck_3718_ == 0)
{
v___x_3713_ = v___x_3683_;
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_a_3711_);
lean_dec(v___x_3683_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3718_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v___x_3716_; 
if (v_isShared_3714_ == 0)
{
v___x_3716_ = v___x_3713_;
goto v_reusejp_3715_;
}
else
{
lean_object* v_reuseFailAlloc_3717_; 
v_reuseFailAlloc_3717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3717_, 0, v_a_3711_);
v___x_3716_ = v_reuseFailAlloc_3717_;
goto v_reusejp_3715_;
}
v_reusejp_3715_:
{
return v___x_3716_;
}
}
}
}
else
{
lean_dec_ref(v___f_3658_);
lean_dec_ref(v___x_3620_);
lean_dec(v_a_3615_);
lean_dec_ref(v_diseqs_3610_);
lean_dec_ref(v_uppers_3609_);
lean_dec_ref(v_lowers_3608_);
lean_dec_ref(v_dvds_3607_);
return v___x_3670_;
}
}
}
v___jp_3621_:
{
lean_object* v___x_3635_; lean_object* v___x_3636_; uint8_t v___x_3637_; 
v___x_3635_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__1));
lean_inc(v___y_3622_);
v___x_3636_ = l_Lean_Name_append(v___x_3635_, v___y_3622_);
v___x_3637_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3633_, v_options_3632_, v___x_3636_);
lean_dec(v___x_3636_);
if (v___x_3637_ == 0)
{
lean_object* v___x_3638_; 
lean_dec(v___y_3622_);
lean_dec_ref(v___x_3620_);
v___x_3638_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3634_);
return v___x_3638_;
}
else
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3639_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___closed__3);
v___x_3640_ = lean_array_to_list(v___x_3620_);
v___x_3641_ = lean_box(0);
v___x_3642_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__17(v___x_3640_, v___x_3641_);
v___x_3643_ = l_Lean_MessageData_ofList(v___x_3642_);
v___x_3644_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3644_, 0, v___x_3639_);
lean_ctor_set(v___x_3644_, 1, v___x_3643_);
v___x_3645_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg(v___y_3622_, v___x_3644_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3634_);
if (lean_ptr_tag(v___x_3645_) == 0)
{
lean_object* v___x_3646_; 
lean_dec_ref_known(v___x_3645_, 1);
v___x_3646_ = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3634_);
return v___x_3646_;
}
else
{
return v___x_3645_;
}
}
}
}
}
else
{
lean_object* v_a_3732_; lean_object* v___x_3734_; uint8_t v_isShared_3735_; uint8_t v_isSharedCheck_3739_; 
lean_dec(v_a_3613_);
lean_dec_ref(v_diseqs_3610_);
lean_dec_ref(v_uppers_3609_);
lean_dec_ref(v_lowers_3608_);
lean_dec_ref(v_dvds_3607_);
lean_dec_ref(v_varsHistory_3606_);
lean_dec_ref(v_vars_3605_);
v_a_3732_ = lean_ctor_get(v___x_3614_, 0);
v_isSharedCheck_3739_ = !lean_is_exclusive(v___x_3614_);
if (v_isSharedCheck_3739_ == 0)
{
v___x_3734_ = v___x_3614_;
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
else
{
lean_inc(v_a_3732_);
lean_dec(v___x_3614_);
v___x_3734_ = lean_box(0);
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
v_resetjp_3733_:
{
lean_object* v___x_3737_; 
if (v_isShared_3735_ == 0)
{
v___x_3737_ = v___x_3734_;
goto v_reusejp_3736_;
}
else
{
lean_object* v_reuseFailAlloc_3738_; 
v_reuseFailAlloc_3738_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3738_, 0, v_a_3732_);
v___x_3737_ = v_reuseFailAlloc_3738_;
goto v_reusejp_3736_;
}
v_reusejp_3736_:
{
return v___x_3737_;
}
}
}
}
else
{
lean_object* v_a_3740_; lean_object* v___x_3742_; uint8_t v_isShared_3743_; uint8_t v_isSharedCheck_3747_; 
lean_dec_ref(v_diseqs_3610_);
lean_dec_ref(v_uppers_3609_);
lean_dec_ref(v_lowers_3608_);
lean_dec_ref(v_dvds_3607_);
lean_dec_ref(v_varsHistory_3606_);
lean_dec_ref(v_vars_3605_);
v_a_3740_ = lean_ctor_get(v___x_3612_, 0);
v_isSharedCheck_3747_ = !lean_is_exclusive(v___x_3612_);
if (v_isSharedCheck_3747_ == 0)
{
v___x_3742_ = v___x_3612_;
v_isShared_3743_ = v_isSharedCheck_3747_;
goto v_resetjp_3741_;
}
else
{
lean_inc(v_a_3740_);
lean_dec(v___x_3612_);
v___x_3742_ = lean_box(0);
v_isShared_3743_ = v_isSharedCheck_3747_;
goto v_resetjp_3741_;
}
v_resetjp_3741_:
{
lean_object* v___x_3745_; 
if (v_isShared_3743_ == 0)
{
v___x_3745_ = v___x_3742_;
goto v_reusejp_3744_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v_a_3740_);
v___x_3745_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3744_;
}
v_reusejp_3744_:
{
return v___x_3745_;
}
}
}
}
else
{
lean_object* v___x_3748_; lean_object* v___x_3750_; 
lean_dec_ref(v_diseqs_3610_);
lean_dec_ref(v_uppers_3609_);
lean_dec_ref(v_lowers_3608_);
lean_dec_ref(v_dvds_3607_);
lean_dec_ref(v_varsHistory_3606_);
lean_dec_ref(v_vars_3605_);
v___x_3748_ = lean_box(0);
if (v_isShared_3604_ == 0)
{
lean_ctor_set(v___x_3603_, 0, v___x_3748_);
v___x_3750_ = v___x_3603_;
goto v_reusejp_3749_;
}
else
{
lean_object* v_reuseFailAlloc_3751_; 
v_reuseFailAlloc_3751_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3751_, 0, v___x_3748_);
v___x_3750_ = v_reuseFailAlloc_3751_;
goto v_reusejp_3749_;
}
v_reusejp_3749_:
{
return v___x_3750_;
}
}
}
}
else
{
lean_object* v_a_3753_; lean_object* v___x_3755_; uint8_t v_isShared_3756_; uint8_t v_isSharedCheck_3760_; 
v_a_3753_ = lean_ctor_get(v___x_3600_, 0);
v_isSharedCheck_3760_ = !lean_is_exclusive(v___x_3600_);
if (v_isSharedCheck_3760_ == 0)
{
v___x_3755_ = v___x_3600_;
v_isShared_3756_ = v_isSharedCheck_3760_;
goto v_resetjp_3754_;
}
else
{
lean_inc(v_a_3753_);
lean_dec(v___x_3600_);
v___x_3755_ = lean_box(0);
v_isShared_3756_ = v_isSharedCheck_3760_;
goto v_resetjp_3754_;
}
v_resetjp_3754_:
{
lean_object* v___x_3758_; 
if (v_isShared_3756_ == 0)
{
v___x_3758_ = v___x_3755_;
goto v_reusejp_3757_;
}
else
{
lean_object* v_reuseFailAlloc_3759_; 
v_reuseFailAlloc_3759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3759_, 0, v_a_3753_);
v___x_3758_ = v_reuseFailAlloc_3759_;
goto v_reusejp_3757_;
}
v_reusejp_3757_:
{
return v___x_3758_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_reorderVars___boxed(lean_object* v_force_3761_, lean_object* v_a_3762_, lean_object* v_a_3763_, lean_object* v_a_3764_, lean_object* v_a_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_, lean_object* v_a_3770_, lean_object* v_a_3771_, lean_object* v_a_3772_){
_start:
{
uint8_t v_force_boxed_3773_; lean_object* v_res_3774_; 
v_force_boxed_3773_ = lean_unbox(v_force_3761_);
v_res_3774_ = l_Lean_Meta_Grind_Arith_Cutsat_reorderVars(v_force_boxed_3773_, v_a_3762_, v_a_3763_, v_a_3764_, v_a_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_, v_a_3770_, v_a_3771_);
lean_dec(v_a_3771_);
lean_dec_ref(v_a_3770_);
lean_dec(v_a_3769_);
lean_dec_ref(v_a_3768_);
lean_dec(v_a_3767_);
lean_dec_ref(v_a_3766_);
lean_dec(v_a_3765_);
lean_dec_ref(v_a_3764_);
lean_dec(v_a_3763_);
lean_dec(v_a_3762_);
return v_res_3774_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7(lean_object* v_00_u03b2_3775_, lean_object* v_00_u03c3_3776_, lean_object* v_pm_3777_, lean_object* v_f_3778_){
_start:
{
lean_object* v___x_3779_; 
v___x_3779_ = l_Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7___redArg(v_pm_3777_, v_f_3778_);
return v___x_3779_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(lean_object* v_cls_3780_, lean_object* v_msg_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_, lean_object* v___y_3791_){
_start:
{
lean_object* v___x_3793_; 
v___x_3793_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___redArg(v_cls_3780_, v_msg_3781_, v___y_3788_, v___y_3789_, v___y_3790_, v___y_3791_);
return v___x_3793_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18___boxed(lean_object* v_cls_3794_, lean_object* v_msg_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_){
_start:
{
lean_object* v_res_3807_; 
v_res_3807_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__18(v_cls_3794_, v_msg_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_, v___y_3805_);
lean_dec(v___y_3805_);
lean_dec_ref(v___y_3804_);
lean_dec(v___y_3803_);
lean_dec_ref(v___y_3802_);
lean_dec(v___y_3801_);
lean_dec_ref(v___y_3800_);
lean_dec(v___y_3799_);
lean_dec_ref(v___y_3798_);
lean_dec(v___y_3797_);
lean_dec(v___y_3796_);
return v_res_3807_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16___redArg(lean_object* v_pm_3808_, lean_object* v_f_3809_){
_start:
{
lean_object* v___x_3810_; 
v___x_3810_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_3809_, v_pm_3808_);
return v___x_3810_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16(lean_object* v_00_u03b2_3811_, lean_object* v_00_u03c3_3812_, lean_object* v_pm_3813_, lean_object* v_f_3814_){
_start:
{
lean_object* v___x_3815_; 
v___x_3815_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_3814_, v_pm_3813_);
return v___x_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20(lean_object* v_00_u03b1_3816_, lean_object* v_00_u03b2_3817_, lean_object* v_00_u03c3_3818_, lean_object* v_f_3819_, lean_object* v_n_3820_){
_start:
{
lean_object* v___x_3821_; 
v___x_3821_ = l_Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20___redArg(v_f_3819_, v_n_3820_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33(lean_object* v_00_u03b1_3822_, lean_object* v_00_u03b2_3823_, lean_object* v_00_u03c3_3824_, lean_object* v_f_3825_, size_t v_sz_3826_, size_t v_i_3827_, lean_object* v_bs_3828_){
_start:
{
lean_object* v___x_3829_; 
v___x_3829_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___redArg(v_f_3825_, v_sz_3826_, v_i_3827_, v_bs_3828_);
return v___x_3829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33___boxed(lean_object* v_00_u03b1_3830_, lean_object* v_00_u03b2_3831_, lean_object* v_00_u03c3_3832_, lean_object* v_f_3833_, lean_object* v_sz_3834_, lean_object* v_i_3835_, lean_object* v_bs_3836_){
_start:
{
size_t v_sz_boxed_3837_; size_t v_i_boxed_3838_; lean_object* v_res_3839_; 
v_sz_boxed_3837_ = lean_unbox_usize(v_sz_3834_);
lean_dec(v_sz_3834_);
v_i_boxed_3838_ = lean_unbox_usize(v_i_3835_);
lean_dec(v_i_3835_);
v_res_3839_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__33(v_00_u03b1_3830_, v_00_u03b2_3831_, v_00_u03c3_3832_, v_f_3833_, v_sz_boxed_3837_, v_i_boxed_3838_, v_bs_3836_);
return v_res_3839_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34(lean_object* v_00_u03b1_3840_, lean_object* v_00_u03b2_3841_, lean_object* v_f_3842_, lean_object* v_as_3843_){
_start:
{
lean_object* v___x_3844_; 
v___x_3844_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___redArg(v_f_3842_, v_as_3843_);
return v___x_3844_;
}
}
LEAN_EXPORT lean_object* l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34___boxed(lean_object* v_00_u03b1_3845_, lean_object* v_00_u03b2_3846_, lean_object* v_f_3847_, lean_object* v_as_3848_){
_start:
{
lean_object* v_res_3849_; 
v_res_3849_ = l_Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34(v_00_u03b1_3845_, v_00_u03b2_3846_, v_f_3847_, v_as_3848_);
lean_dec_ref(v_as_3848_);
return v_res_3849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45(lean_object* v_00_u03b1_3850_, lean_object* v_00_u03b2_3851_, lean_object* v_f_3852_, lean_object* v_as_3853_, lean_object* v_i_3854_, lean_object* v_acc_3855_, lean_object* v_hle_3856_){
_start:
{
lean_object* v___x_3857_; 
v___x_3857_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___redArg(v_f_3852_, v_as_3853_, v_i_3854_, v_acc_3855_);
return v___x_3857_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45___boxed(lean_object* v_00_u03b1_3858_, lean_object* v_00_u03b2_3859_, lean_object* v_f_3860_, lean_object* v_as_3861_, lean_object* v_i_3862_, lean_object* v_acc_3863_, lean_object* v_hle_3864_){
_start:
{
lean_object* v_res_3865_; 
v_res_3865_ = l___private_Init_Data_Array_BasicAux_0__Array_mapM_x27_go___at___00Array_mapM_x27___at___00Lean_PersistentHashMap_mapMAux___at___00Lean_PersistentHashMap_mapM___at___00Lean_PersistentHashMap_map___at___00Lean_Meta_Grind_Arith_Cutsat_reorderVars_spec__7_spec__16_spec__20_spec__34_spec__45(v_00_u03b1_3858_, v_00_u03b2_3859_, v_f_3860_, v_as_3861_, v_i_3862_, v_acc_3863_, v_hle_3864_);
lean_dec_ref(v_as_3861_);
return v_res_3865_;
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
