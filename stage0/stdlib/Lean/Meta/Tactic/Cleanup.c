// Lean compiler output
// Module: Lean.Meta.Tactic.Cleanup
// Imports: public import Lean.Meta.Basic import Lean.Meta.CollectFVars import Lean.Meta.Tactic.Util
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Expr_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_LocalContext_erase(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addDeps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectProps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectProps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "cleanup"};
static const lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(117, 245, 2, 152, 78, 142, 12, 191)}};
static const lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_cleanup(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_cleanup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(lean_object* v_k_1_, lean_object* v_t_2_){
_start:
{
if (!lean_is_scalar(v_t_2_))
{
lean_object* v_k_3_; lean_object* v_l_4_; lean_object* v_r_5_; uint8_t v___x_6_; 
v_k_3_ = lean_ctor_get(v_t_2_, 1);
v_l_4_ = lean_ctor_get(v_t_2_, 3);
v_r_5_ = lean_ctor_get(v_t_2_, 4);
v___x_6_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1_, v_k_3_);
switch(v___x_6_)
{
case 0:
{
v_t_2_ = v_l_4_;
goto _start;
}
case 1:
{
uint8_t v___x_8_; 
v___x_8_ = 1;
return v___x_8_;
}
case 2:
{
v_t_2_ = v_r_5_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg___boxed(lean_object* v_k_11_, lean_object* v_t_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v_k_11_, v_t_12_);
lean_dec(v_t_12_);
lean_dec(v_k_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg(lean_object* v_e_15_, lean_object* v___y_16_){
_start:
{
uint8_t v___x_18_; 
v___x_18_ = l_Lean_Expr_hasMVar(v_e_15_);
if (v___x_18_ == 0)
{
uint8_t v_tag_19_; 
v_tag_19_ = 0;
struct lean_results_1 _res = {v_e_15_, v_tag_19_};
return _res;
}
else
{
lean_object* v___x_20_; lean_object* v_mctx_21_; lean_object* v___x_22_; lean_object* v_fst_23_; lean_object* v_snd_24_; lean_object* v___x_25_; lean_object* v_cache_26_; lean_object* v_zetaDeltaFVarIds_27_; lean_object* v_postponed_28_; lean_object* v_diag_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_38_; 
v___x_20_ = lean_st_ref_get(v___y_16_);
v_mctx_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc_ref(v_mctx_21_);
lean_dec(v___x_20_);
v___x_22_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_15_, v_mctx_21_);
v_fst_23_ = lean_ctor_get(v___x_22_, 0);
lean_inc(v_fst_23_);
v_snd_24_ = lean_ctor_get(v___x_22_, 1);
lean_inc(v_snd_24_);
lean_dec_ref(v___x_22_);
v___x_25_ = lean_st_ref_take(v___y_16_);
v_cache_26_ = lean_ctor_get(v___x_25_, 1);
v_zetaDeltaFVarIds_27_ = lean_ctor_get(v___x_25_, 2);
v_postponed_28_ = lean_ctor_get(v___x_25_, 3);
v_diag_29_ = lean_ctor_get(v___x_25_, 4);
v_isSharedCheck_38_ = !lean_is_exclusive(v___x_25_);
if (v_isSharedCheck_38_ == 0)
{
lean_object* v_unused_39_; 
v_unused_39_ = lean_ctor_get(v___x_25_, 0);
lean_dec(v_unused_39_);
v___x_31_ = v___x_25_;
v_isShared_32_ = v_isSharedCheck_38_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_diag_29_);
lean_inc(v_postponed_28_);
lean_inc(v_zetaDeltaFVarIds_27_);
lean_inc(v_cache_26_);
lean_dec(v___x_25_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_38_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_34_; 
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 0, v_snd_24_);
v___x_34_ = v___x_31_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v_snd_24_);
lean_ctor_set(v_reuseFailAlloc_37_, 1, v_cache_26_);
lean_ctor_set(v_reuseFailAlloc_37_, 2, v_zetaDeltaFVarIds_27_);
lean_ctor_set(v_reuseFailAlloc_37_, 3, v_postponed_28_);
lean_ctor_set(v_reuseFailAlloc_37_, 4, v_diag_29_);
v___x_34_ = v_reuseFailAlloc_37_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
lean_object* v___x_35_; uint8_t v_tag_36_; 
v___x_35_ = lean_st_ref_put(v___y_16_, v___x_34_);
v_tag_36_ = 0;
struct lean_results_1 _res = {v_fst_23_, v_tag_36_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg___boxed(lean_object* v_e_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg(v_e_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
return v_res_43_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__1(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_46_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__0));
v___x_47_ = lean_box(1);
v___x_48_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_47_, v___x_46_);
return v___x_48_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(lean_object* v_fvarId_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_56_; lean_object* v_snd_57_; uint8_t v___x_58_; 
v___x_56_ = lean_st_ref_get(v_a_50_);
v_snd_57_ = lean_ctor_get(v___x_56_, 1);
lean_inc(v_snd_57_);
lean_dec(v___x_56_);
v___x_58_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v_fvarId_49_, v_snd_57_);
lean_dec(v_snd_57_);
if (v___x_58_ == 0)
{
uint8_t v___x_59_; lean_object* v___x_60_; lean_object* v_snd_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_73_; 
v___x_59_ = 1;
v___x_60_ = lean_st_ref_take(v_a_50_);
v_snd_61_ = lean_ctor_get(v___x_60_, 1);
v_isSharedCheck_73_ = !lean_is_exclusive(v___x_60_);
if (v_isSharedCheck_73_ == 0)
{
lean_object* v_unused_74_; 
v_unused_74_ = lean_ctor_get(v___x_60_, 0);
lean_dec(v_unused_74_);
v___x_63_ = v___x_60_;
v_isShared_64_ = v_isSharedCheck_73_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_snd_61_);
lean_dec(v___x_60_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_73_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_68_; 
lean_inc(v_fvarId_49_);
v___x_65_ = l_Lean_FVarIdSet_insert(v_snd_61_, v_fvarId_49_);
v___x_66_ = lean_box(v___x_59_);
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 1, v___x_65_);
lean_ctor_set(v___x_63_, 0, v___x_66_);
v___x_68_ = v___x_63_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v___x_66_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v___x_65_);
v___x_68_ = v_reuseFailAlloc_72_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
lean_object* v___x_69_; 
v___x_69_ = lean_st_ref_put(v_a_50_, v___x_68_);
return l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addDeps(v_fvarId_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_);
}
}
}
else
{
lean_object* v___x_75_; uint8_t v_tag_76_; 
lean_dec(v_fvarId_49_);
v___x_75_ = lean_box(0);
v_tag_76_ = 0;
struct lean_results_1 _res = {v___x_75_, v_tag_76_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__1(lean_object* v_init_77_, lean_object* v_x_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
if (!lean_is_scalar(v_x_78_))
{
lean_object* v_k_85_; lean_object* v_l_86_; lean_object* v_r_87_; lean_object* v___x_88_; lean_object* v___y_89_; uint8_t v___y_90_; 
v_k_85_ = lean_ctor_get(v_x_78_, 1);
lean_inc(v_k_85_);
v_l_86_ = lean_ctor_get(v_x_78_, 3);
lean_inc(v_l_86_);
v_r_87_ = lean_ctor_get(v_x_78_, 4);
lean_inc(v_r_87_);
lean_dec_ref_known(v_x_78_, 5);
v___x_88_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__1(v_init_77_, v_l_86_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_);
v___y_89_ = _res.v0;
v___y_90_ = _res.v1;
}
if (v___y_90_ == 0)
{
lean_object* v___y_91_; uint8_t v___y_92_; 
lean_dec(v___y_89_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v_k_85_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_);
v___y_91_ = _res.v0;
v___y_92_ = _res.v1;
}
if (v___y_92_ == 0)
{
lean_dec(v___y_91_);
v_init_77_ = v___x_88_;
v_x_78_ = v_r_87_;
goto _start;
}
else
{
uint8_t v_tag_95_; 
lean_dec(v_r_87_);
v_tag_95_ = 1;
struct lean_results_1 _res = {v___y_91_, v_tag_95_};
return _res;
}
}
else
{
lean_dec(v_r_87_);
lean_dec(v_k_85_);
struct lean_results_1 _res = {v___y_89_, v___y_90_};
return _res;
}
}
else
{
lean_object* v___x_96_; uint8_t v_tag_97_; 
v___x_96_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_96_, 0, v_init_77_);
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars(lean_object* v_e_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_){
_start:
{
lean_object* v___y_105_; uint8_t v___y_106_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg(v_e_98_, v_a_101_);
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
if (v___y_106_ == 0)
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___y_109_; uint8_t v___y_110_; 
v___x_107_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__1, &l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__1_once, _init_l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___closed__1);
v___x_108_ = lean_st_mk_ref(v___x_107_);
{
struct lean_results_1 _res = l_Lean_Expr_collectFVars(v___y_105_, v___x_108_, v_a_100_, v_a_101_, v_a_102_, v_a_103_);
v___y_109_ = _res.v0;
v___y_110_ = _res.v1;
}
if (v___y_110_ == 0)
{
lean_object* v___x_111_; lean_object* v_fvarSet_112_; lean_object* v___x_113_; lean_object* v___y_114_; uint8_t v___y_115_; 
lean_dec(v___y_109_);
v___x_111_ = lean_st_ref_get(v___x_108_);
lean_dec(v___x_108_);
v_fvarSet_112_ = lean_ctor_get(v___x_111_, 1);
lean_inc(v_fvarSet_112_);
lean_dec(v___x_111_);
v___x_113_ = lean_box(0);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__1(v___x_113_, v_fvarSet_112_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_);
v___y_114_ = _res.v0;
v___y_115_ = _res.v1;
}
if (v___y_115_ == 0)
{
uint8_t v_tag_116_; 
lean_dec(v___y_114_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___x_113_, v_tag_116_};
return _res;
}
else
{
uint8_t v_tag_117_; 
v_tag_117_ = 1;
struct lean_results_1 _res = {v___y_114_, v_tag_117_};
return _res;
}
}
else
{
lean_dec(v___x_108_);
struct lean_results_1 _res = {v___y_109_, v___y_110_};
return _res;
}
}
else
{
uint8_t v_tag_118_; 
v_tag_118_ = 1;
struct lean_results_1 _res = {v___y_105_, v_tag_118_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addDeps(lean_object* v_fvarId_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v___y_126_; uint8_t v___y_127_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_119_, v_a_121_, v_a_123_, v_a_124_);
v___y_126_ = _res.v0;
v___y_127_ = _res.v1;
}
if (v___y_127_ == 0)
{
lean_object* v___x_128_; lean_object* v___y_129_; uint8_t v___y_130_; 
v___x_128_ = l_Lean_LocalDecl_type(v___y_126_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars(v___x_128_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_);
v___y_129_ = _res.v0;
v___y_130_ = _res.v1;
}
if (v___y_130_ == 0)
{
uint8_t v___x_131_; lean_object* v___x_132_; 
lean_dec(v___y_129_);
v___x_131_ = 0;
v___x_132_ = l_Lean_LocalDecl_value_x3f(v___y_126_, v___x_131_);
lean_dec(v___y_126_);
if (lean_obj_tag(v___x_132_) == 1)
{
lean_object* v_val_133_; 
v_val_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_val_133_);
lean_dec_ref_known(v___x_132_, 1);
return l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars(v_val_133_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_);
}
else
{
lean_object* v___x_136_; uint8_t v_tag_137_; 
lean_dec(v___x_132_);
v___x_136_ = lean_box(0);
v_tag_137_ = 0;
struct lean_results_1 _res = {v___x_136_, v_tag_137_};
return _res;
}
}
else
{
lean_dec(v___y_126_);
struct lean_results_1 _res = {v___y_129_, v___y_130_};
return _res;
}
}
else
{
uint8_t v_tag_138_; 
v_tag_138_ = 1;
struct lean_results_1 _res = {v___y_126_, v_tag_138_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addDeps___boxed(lean_object* v_fvarId_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addDeps(v_fvarId_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__1___boxed(lean_object* v_init_147_, lean_object* v_x_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__1(v_init_147_, v_x_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
lean_dec(v___y_149_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar___boxed(lean_object* v_fvarId_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_res_163_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v_fvarId_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_);
v_res_163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_163_, 0, _res.v0);
}
lean_dec(v_a_161_);
lean_dec_ref(v_a_160_);
lean_dec(v_a_159_);
lean_dec_ref(v_a_158_);
lean_dec(v_a_157_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars___boxed(lean_object* v_e_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_){
_start:
{
lean_object* v_res_171_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars(v_e_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_);
v_res_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_171_, 0, _res.v0);
}
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
lean_dec(v_a_167_);
lean_dec_ref(v_a_166_);
lean_dec(v_a_165_);
return v_res_171_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0(lean_object* v_e_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg(v_e_172_, v___y_175_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___boxed(lean_object* v_e_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_){
_start:
{
lean_object* v_res_188_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0(v_e_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
return v_res_188_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3(lean_object* v_00_u03b2_189_, lean_object* v_k_190_, lean_object* v_t_191_){
_start:
{
uint8_t v___x_192_; 
v___x_192_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v_k_190_, v_t_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___boxed(lean_object* v_00_u03b2_193_, lean_object* v_k_194_, lean_object* v_t_195_){
_start:
{
uint8_t v_res_196_; lean_object* v_r_197_; 
v_res_196_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3(v_00_u03b2_193_, v_k_194_, v_t_195_);
lean_dec(v_t_195_);
lean_dec(v_k_194_);
v_r_197_ = lean_box(v_res_196_);
return v_r_197_;
}
}
static lean_object* _init_l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_198_ = lean_box(0);
v___x_199_ = lean_unsigned_to_nat(16u);
v___x_200_ = lean_mk_array(v___x_199_, v___x_198_);
return v___x_200_;
}
}
static lean_object* _init_l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_201_ = lean_obj_once(&l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__0, &l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__0_once, _init_l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__0);
v___x_202_ = lean_unsigned_to_nat(0u);
v___x_203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_203_, 0, v___x_202_);
lean_ctor_set(v___x_203_, 1, v___x_201_);
return v___x_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(lean_object* v_e_204_, lean_object* v_pf_205_, lean_object* v_pm_206_, lean_object* v___y_207_){
_start:
{
lean_object* v___x_209_; uint8_t v_fst_211_; lean_object* v_mctx_212_; lean_object* v___y_230_; lean_object* v_mctx_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_209_ = lean_st_ref_get(v___y_207_);
v_mctx_235_ = lean_ctor_get(v___x_209_, 0);
lean_inc_ref_n(v_mctx_235_, 2);
lean_dec(v___x_209_);
v___x_236_ = lean_obj_once(&l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__1, &l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__1_once, _init_l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___closed__1);
v___x_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v_mctx_235_);
v___x_238_ = l_Lean_Expr_hasFVar(v_e_204_);
if (v___x_238_ == 0)
{
uint8_t v___x_239_; 
v___x_239_ = l_Lean_Expr_hasMVar(v_e_204_);
if (v___x_239_ == 0)
{
lean_dec_ref_known(v___x_237_, 2);
lean_dec_ref(v_pm_206_);
lean_dec_ref(v_pf_205_);
lean_dec_ref(v_e_204_);
v_fst_211_ = v___x_239_;
v_mctx_212_ = v_mctx_235_;
goto v___jp_210_;
}
else
{
lean_object* v___x_240_; 
lean_dec_ref(v_mctx_235_);
v___x_240_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v_pf_205_, v_pm_206_, v_e_204_, v___x_237_);
v___y_230_ = v___x_240_;
goto v___jp_229_;
}
}
else
{
lean_object* v___x_241_; 
lean_dec_ref(v_mctx_235_);
v___x_241_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v_pf_205_, v_pm_206_, v_e_204_, v___x_237_);
v___y_230_ = v___x_241_;
goto v___jp_229_;
}
v___jp_210_:
{
lean_object* v___x_213_; lean_object* v_cache_214_; lean_object* v_zetaDeltaFVarIds_215_; lean_object* v_postponed_216_; lean_object* v_diag_217_; lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_227_; 
v___x_213_ = lean_st_ref_take(v___y_207_);
v_cache_214_ = lean_ctor_get(v___x_213_, 1);
v_zetaDeltaFVarIds_215_ = lean_ctor_get(v___x_213_, 2);
v_postponed_216_ = lean_ctor_get(v___x_213_, 3);
v_diag_217_ = lean_ctor_get(v___x_213_, 4);
v_isSharedCheck_227_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_227_ == 0)
{
lean_object* v_unused_228_; 
v_unused_228_ = lean_ctor_get(v___x_213_, 0);
lean_dec(v_unused_228_);
v___x_219_ = v___x_213_;
v_isShared_220_ = v_isSharedCheck_227_;
goto v_resetjp_218_;
}
else
{
lean_inc(v_diag_217_);
lean_inc(v_postponed_216_);
lean_inc(v_zetaDeltaFVarIds_215_);
lean_inc(v_cache_214_);
lean_dec(v___x_213_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_227_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v___x_222_; 
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 0, v_mctx_212_);
v___x_222_ = v___x_219_;
goto v_reusejp_221_;
}
else
{
lean_object* v_reuseFailAlloc_226_; 
v_reuseFailAlloc_226_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_226_, 0, v_mctx_212_);
lean_ctor_set(v_reuseFailAlloc_226_, 1, v_cache_214_);
lean_ctor_set(v_reuseFailAlloc_226_, 2, v_zetaDeltaFVarIds_215_);
lean_ctor_set(v_reuseFailAlloc_226_, 3, v_postponed_216_);
lean_ctor_set(v_reuseFailAlloc_226_, 4, v_diag_217_);
v___x_222_ = v_reuseFailAlloc_226_;
goto v_reusejp_221_;
}
v_reusejp_221_:
{
lean_object* v___x_223_; uint8_t v_tag_224_; lean_object* v___x_225_; 
v___x_223_ = lean_st_ref_put(v___y_207_, v___x_222_);
v_tag_224_ = 0;
v___x_225_ = lean_box(v_fst_211_);
struct lean_results_1 _res = {v___x_225_, v_tag_224_};
return _res;
}
}
}
v___jp_229_:
{
lean_object* v_snd_231_; lean_object* v_fst_232_; lean_object* v_mctx_233_; uint8_t v___x_234_; 
v_snd_231_ = lean_ctor_get(v___y_230_, 1);
lean_inc(v_snd_231_);
v_fst_232_ = lean_ctor_get(v___y_230_, 0);
lean_inc(v_fst_232_);
lean_dec_ref(v___y_230_);
v_mctx_233_ = lean_ctor_get(v_snd_231_, 1);
lean_inc_ref(v_mctx_233_);
lean_dec(v_snd_231_);
v___x_234_ = lean_unbox(v_fst_232_);
lean_dec(v_fst_232_);
v_fst_211_ = v___x_234_;
v_mctx_212_ = v_mctx_233_;
goto v___jp_210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg___boxed(lean_object* v_e_242_, lean_object* v_pf_243_, lean_object* v_pm_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v_e_242_, v_pf_243_, v_pm_244_, v___y_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v___y_245_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0(lean_object* v_e_248_, lean_object* v_pf_249_, lean_object* v_pm_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
return l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v_e_248_, v_pf_249_, v_pm_250_, v___y_253_);
}
}
LEAN_EXPORT lean_object* l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___boxed(lean_object* v_e_259_, lean_object* v_pf_260_, lean_object* v_pm_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_){
_start:
{
lean_object* v_res_268_; 
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0(v_e_259_, v_pf_260_, v_pm_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_, v___y_266_);
v_res_268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_268_, 0, _res.v0);
}
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
lean_dec(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec(v___y_262_);
return v_res_268_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0(lean_object* v_snd_269_, lean_object* v___y_270_){
_start:
{
uint8_t v___x_271_; 
v___x_271_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___y_270_, v_snd_269_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0___boxed(lean_object* v_snd_272_, lean_object* v___y_273_){
_start:
{
uint8_t v_res_274_; lean_object* v_r_275_; 
v_res_274_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0(v_snd_272_, v___y_273_);
lean_dec(v___y_273_);
lean_dec(v_snd_272_);
v_r_275_ = lean_box(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2(uint8_t v___x_276_, lean_object* v_x_277_){
_start:
{
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2___boxed(lean_object* v___x_278_, lean_object* v_x_279_){
_start:
{
uint8_t v___x_7286__boxed_280_; uint8_t v_res_281_; lean_object* v_r_282_; 
v___x_7286__boxed_280_ = lean_unbox(v___x_278_);
v_res_281_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2(v___x_7286__boxed_280_, v_x_279_);
lean_dec(v_x_279_);
v_r_282_ = lean_box(v_res_281_);
return v_r_282_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2_spec__5(lean_object* v_as_283_, size_t v_sz_284_, size_t v_i_285_, lean_object* v_b_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
uint8_t v___x_293_; 
v___x_293_ = lean_usize_dec_lt(v_i_285_, v_sz_284_);
if (v___x_293_ == 0)
{
uint8_t v_tag_294_; 
v_tag_294_ = 0;
struct lean_results_1 _res = {v_b_286_, v_tag_294_};
return _res;
}
else
{
lean_object* v_snd_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_346_; 
v_snd_295_ = lean_ctor_get(v_b_286_, 1);
v_isSharedCheck_346_ = !lean_is_exclusive(v_b_286_);
if (v_isSharedCheck_346_ == 0)
{
lean_object* v_unused_347_; 
v_unused_347_ = lean_ctor_get(v_b_286_, 0);
lean_dec(v_unused_347_);
v___x_297_ = v_b_286_;
v_isShared_298_ = v_isSharedCheck_346_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_snd_295_);
lean_dec(v_b_286_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_346_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v_a_301_; lean_object* v_a_309_; 
v___x_299_ = lean_box(0);
v_a_309_ = lean_array_uget_borrowed(v_as_283_, v_i_285_);
if (!lean_is_scalar(v_a_309_))
{
lean_object* v_val_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v_snd_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
lean_dec(v_snd_295_);
v_val_310_ = lean_ctor_get(v_a_309_, 0);
v___x_311_ = lean_box(0);
v___x_312_ = lean_st_ref_get(v___y_287_);
v_snd_313_ = lean_ctor_get(v___x_312_, 1);
lean_inc(v_snd_313_);
lean_dec(v___x_312_);
v___x_314_ = l_Lean_LocalDecl_fvarId(v_val_310_);
v___x_315_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_314_, v_snd_313_);
if (v___x_315_ == 0)
{
lean_object* v___f_316_; lean_object* v___x_317_; lean_object* v___f_318_; lean_object* v___y_320_; lean_object* v___y_321_; lean_object* v___y_322_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___x_334_; lean_object* v___y_335_; uint8_t v___y_336_; 
v___f_316_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_316_, 0, v_snd_313_);
v___x_317_ = lean_box(v___x_315_);
v___f_318_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2___boxed), 2, 1);
lean_closure_set(v___f_318_, 0, v___x_317_);
v___x_334_ = l_Lean_LocalDecl_type(v_val_310_);
lean_inc_ref(v___x_334_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_334_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v___y_335_ = _res.v0;
v___y_336_ = _res.v1;
}
if (v___y_336_ == 0)
{
uint8_t v___x_337_; 
v___x_337_ = lean_unbox(v___y_335_);
lean_dec(v___y_335_);
if (v___x_337_ == 0)
{
lean_dec_ref(v___x_334_);
v___y_320_ = v___y_287_;
v___y_321_ = v___y_288_;
v___y_322_ = v___y_289_;
v___y_323_ = v___y_290_;
v___y_324_ = v___y_291_;
goto v___jp_319_;
}
else
{
lean_object* v___y_338_; uint8_t v___y_339_; 
lean_inc_ref(v___f_318_);
lean_inc_ref(v___f_316_);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v___x_334_, v___f_316_, v___f_318_, v___y_289_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
if (v___y_339_ == 0)
{
uint8_t v___x_340_; 
v___x_340_ = lean_unbox(v___y_338_);
lean_dec(v___y_338_);
if (v___x_340_ == 0)
{
v___y_320_ = v___y_287_;
v___y_321_ = v___y_288_;
v___y_322_ = v___y_289_;
v___y_323_ = v___y_290_;
v___y_324_ = v___y_291_;
goto v___jp_319_;
}
else
{
lean_object* v___y_341_; uint8_t v___y_342_; 
lean_inc(v___x_314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_314_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v___y_341_ = _res.v0;
v___y_342_ = _res.v1;
}
if (v___y_342_ == 0)
{
lean_dec(v___y_341_);
v___y_320_ = v___y_287_;
v___y_321_ = v___y_288_;
v___y_322_ = v___y_289_;
v___y_323_ = v___y_290_;
v___y_324_ = v___y_291_;
goto v___jp_319_;
}
else
{
uint8_t v_tag_343_; 
lean_dec_ref(v___f_318_);
lean_dec_ref(v___f_316_);
lean_dec(v___x_314_);
lean_del_object(v___x_297_);
v_tag_343_ = 1;
struct lean_results_1 _res = {v___y_341_, v_tag_343_};
return _res;
}
}
}
else
{
uint8_t v_tag_344_; 
lean_dec_ref(v___f_318_);
lean_dec_ref(v___f_316_);
lean_dec(v___x_314_);
lean_del_object(v___x_297_);
v_tag_344_ = 1;
struct lean_results_1 _res = {v___y_338_, v_tag_344_};
return _res;
}
}
}
else
{
uint8_t v_tag_345_; 
lean_dec_ref(v___x_334_);
lean_dec_ref(v___f_318_);
lean_dec_ref(v___f_316_);
lean_dec(v___x_314_);
lean_del_object(v___x_297_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___y_335_, v_tag_345_};
return _res;
}
v___jp_319_:
{
lean_object* v___x_325_; 
v___x_325_ = l_Lean_LocalDecl_value_x3f(v_val_310_, v___x_315_);
if (lean_obj_tag(v___x_325_) == 1)
{
lean_object* v_val_326_; lean_object* v___y_327_; uint8_t v___y_328_; 
v_val_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc(v_val_326_);
lean_dec_ref_known(v___x_325_, 1);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v_val_326_, v___f_316_, v___f_318_, v___y_322_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
uint8_t v___x_329_; 
v___x_329_ = lean_unbox(v___y_327_);
lean_dec(v___y_327_);
if (v___x_329_ == 0)
{
lean_dec(v___x_314_);
v_a_301_ = v___x_311_;
goto v___jp_300_;
}
else
{
lean_object* v___y_330_; uint8_t v___y_331_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_314_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v___y_330_ = _res.v0;
v___y_331_ = _res.v1;
}
if (v___y_331_ == 0)
{
lean_dec(v___y_330_);
v_a_301_ = v___x_311_;
goto v___jp_300_;
}
else
{
uint8_t v_tag_332_; 
lean_del_object(v___x_297_);
v_tag_332_ = 1;
struct lean_results_1 _res = {v___y_330_, v_tag_332_};
return _res;
}
}
}
else
{
uint8_t v_tag_333_; 
lean_dec(v___x_314_);
lean_del_object(v___x_297_);
v_tag_333_ = 1;
struct lean_results_1 _res = {v___y_327_, v_tag_333_};
return _res;
}
}
else
{
lean_dec(v___x_325_);
lean_dec_ref(v___f_318_);
lean_dec_ref(v___f_316_);
lean_dec(v___x_314_);
v_a_301_ = v___x_311_;
goto v___jp_300_;
}
}
}
else
{
lean_dec(v___x_314_);
lean_dec(v_snd_313_);
v_a_301_ = v___x_311_;
goto v___jp_300_;
}
}
else
{
v_a_301_ = v_snd_295_;
goto v___jp_300_;
}
v___jp_300_:
{
lean_object* v___x_303_; 
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 1, v_a_301_);
lean_ctor_set(v___x_297_, 0, v___x_299_);
v___x_303_ = v___x_297_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_a_301_);
v___x_303_ = v_reuseFailAlloc_308_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
size_t v___x_304_; size_t v___x_305_; 
v___x_304_ = ((size_t)1ULL);
v___x_305_ = lean_usize_add(v_i_285_, v___x_304_);
v_i_285_ = v___x_305_;
v_b_286_ = v___x_303_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2_spec__5___boxed(lean_object* v_as_348_, lean_object* v_sz_349_, lean_object* v_i_350_, lean_object* v_b_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
size_t v_sz_boxed_358_; size_t v_i_boxed_359_; lean_object* v_res_360_; 
v_sz_boxed_358_ = lean_unbox_usize(v_sz_349_);
lean_dec(v_sz_349_);
v_i_boxed_359_ = lean_unbox_usize(v_i_350_);
lean_dec(v_i_350_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2_spec__5(v_as_348_, v_sz_boxed_358_, v_i_boxed_359_, v_b_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
lean_dec(v___y_354_);
lean_dec_ref(v___y_353_);
lean_dec(v___y_352_);
lean_dec_ref(v_as_348_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2(lean_object* v_as_361_, size_t v_sz_362_, size_t v_i_363_, lean_object* v_b_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
uint8_t v___x_371_; 
v___x_371_ = lean_usize_dec_lt(v_i_363_, v_sz_362_);
if (v___x_371_ == 0)
{
uint8_t v_tag_372_; 
v_tag_372_ = 0;
struct lean_results_1 _res = {v_b_364_, v_tag_372_};
return _res;
}
else
{
lean_object* v_snd_373_; lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_424_; 
v_snd_373_ = lean_ctor_get(v_b_364_, 1);
v_isSharedCheck_424_ = !lean_is_exclusive(v_b_364_);
if (v_isSharedCheck_424_ == 0)
{
lean_object* v_unused_425_; 
v_unused_425_ = lean_ctor_get(v_b_364_, 0);
lean_dec(v_unused_425_);
v___x_375_ = v_b_364_;
v_isShared_376_ = v_isSharedCheck_424_;
goto v_resetjp_374_;
}
else
{
lean_inc(v_snd_373_);
lean_dec(v_b_364_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_424_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___x_377_; lean_object* v_a_379_; lean_object* v_a_387_; 
v___x_377_ = lean_box(0);
v_a_387_ = lean_array_uget_borrowed(v_as_361_, v_i_363_);
if (!lean_is_scalar(v_a_387_))
{
lean_object* v_val_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v_snd_391_; lean_object* v___x_392_; uint8_t v___x_393_; 
lean_dec(v_snd_373_);
v_val_388_ = lean_ctor_get(v_a_387_, 0);
v___x_389_ = lean_box(0);
v___x_390_ = lean_st_ref_get(v___y_365_);
v_snd_391_ = lean_ctor_get(v___x_390_, 1);
lean_inc(v_snd_391_);
lean_dec(v___x_390_);
v___x_392_ = l_Lean_LocalDecl_fvarId(v_val_388_);
v___x_393_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_392_, v_snd_391_);
if (v___x_393_ == 0)
{
lean_object* v___f_394_; lean_object* v___x_395_; lean_object* v___f_396_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___x_412_; lean_object* v___y_413_; uint8_t v___y_414_; 
v___f_394_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_394_, 0, v_snd_391_);
v___x_395_ = lean_box(v___x_393_);
v___f_396_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2___boxed), 2, 1);
lean_closure_set(v___f_396_, 0, v___x_395_);
v___x_412_ = l_Lean_LocalDecl_type(v_val_388_);
lean_inc_ref(v___x_412_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_412_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
v___y_413_ = _res.v0;
v___y_414_ = _res.v1;
}
if (v___y_414_ == 0)
{
uint8_t v___x_415_; 
v___x_415_ = lean_unbox(v___y_413_);
lean_dec(v___y_413_);
if (v___x_415_ == 0)
{
lean_dec_ref(v___x_412_);
v___y_398_ = v___y_365_;
v___y_399_ = v___y_366_;
v___y_400_ = v___y_367_;
v___y_401_ = v___y_368_;
v___y_402_ = v___y_369_;
goto v___jp_397_;
}
else
{
lean_object* v___y_416_; uint8_t v___y_417_; 
lean_inc_ref(v___f_396_);
lean_inc_ref(v___f_394_);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v___x_412_, v___f_394_, v___f_396_, v___y_367_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
if (v___y_417_ == 0)
{
uint8_t v___x_418_; 
v___x_418_ = lean_unbox(v___y_416_);
lean_dec(v___y_416_);
if (v___x_418_ == 0)
{
v___y_398_ = v___y_365_;
v___y_399_ = v___y_366_;
v___y_400_ = v___y_367_;
v___y_401_ = v___y_368_;
v___y_402_ = v___y_369_;
goto v___jp_397_;
}
else
{
lean_object* v___y_419_; uint8_t v___y_420_; 
lean_inc(v___x_392_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_392_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
if (v___y_420_ == 0)
{
lean_dec(v___y_419_);
v___y_398_ = v___y_365_;
v___y_399_ = v___y_366_;
v___y_400_ = v___y_367_;
v___y_401_ = v___y_368_;
v___y_402_ = v___y_369_;
goto v___jp_397_;
}
else
{
uint8_t v_tag_421_; 
lean_dec_ref(v___f_396_);
lean_dec_ref(v___f_394_);
lean_dec(v___x_392_);
lean_del_object(v___x_375_);
v_tag_421_ = 1;
struct lean_results_1 _res = {v___y_419_, v_tag_421_};
return _res;
}
}
}
else
{
uint8_t v_tag_422_; 
lean_dec_ref(v___f_396_);
lean_dec_ref(v___f_394_);
lean_dec(v___x_392_);
lean_del_object(v___x_375_);
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_416_, v_tag_422_};
return _res;
}
}
}
else
{
uint8_t v_tag_423_; 
lean_dec_ref(v___x_412_);
lean_dec_ref(v___f_396_);
lean_dec_ref(v___f_394_);
lean_dec(v___x_392_);
lean_del_object(v___x_375_);
v_tag_423_ = 1;
struct lean_results_1 _res = {v___y_413_, v_tag_423_};
return _res;
}
v___jp_397_:
{
lean_object* v___x_403_; 
v___x_403_ = l_Lean_LocalDecl_value_x3f(v_val_388_, v___x_393_);
if (lean_obj_tag(v___x_403_) == 1)
{
lean_object* v_val_404_; lean_object* v___y_405_; uint8_t v___y_406_; 
v_val_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_val_404_);
lean_dec_ref_known(v___x_403_, 1);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v_val_404_, v___f_394_, v___f_396_, v___y_400_);
v___y_405_ = _res.v0;
v___y_406_ = _res.v1;
}
if (v___y_406_ == 0)
{
uint8_t v___x_407_; 
v___x_407_ = lean_unbox(v___y_405_);
lean_dec(v___y_405_);
if (v___x_407_ == 0)
{
lean_dec(v___x_392_);
v_a_379_ = v___x_389_;
goto v___jp_378_;
}
else
{
lean_object* v___y_408_; uint8_t v___y_409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_392_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
if (v___y_409_ == 0)
{
lean_dec(v___y_408_);
v_a_379_ = v___x_389_;
goto v___jp_378_;
}
else
{
uint8_t v_tag_410_; 
lean_del_object(v___x_375_);
v_tag_410_ = 1;
struct lean_results_1 _res = {v___y_408_, v_tag_410_};
return _res;
}
}
}
else
{
uint8_t v_tag_411_; 
lean_dec(v___x_392_);
lean_del_object(v___x_375_);
v_tag_411_ = 1;
struct lean_results_1 _res = {v___y_405_, v_tag_411_};
return _res;
}
}
else
{
lean_dec(v___x_403_);
lean_dec_ref(v___f_396_);
lean_dec_ref(v___f_394_);
lean_dec(v___x_392_);
v_a_379_ = v___x_389_;
goto v___jp_378_;
}
}
}
else
{
lean_dec(v___x_392_);
lean_dec(v_snd_391_);
v_a_379_ = v___x_389_;
goto v___jp_378_;
}
}
else
{
v_a_379_ = v_snd_373_;
goto v___jp_378_;
}
v___jp_378_:
{
lean_object* v___x_381_; 
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 1, v_a_379_);
lean_ctor_set(v___x_375_, 0, v___x_377_);
v___x_381_ = v___x_375_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_386_; 
v_reuseFailAlloc_386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_386_, 0, v___x_377_);
lean_ctor_set(v_reuseFailAlloc_386_, 1, v_a_379_);
v___x_381_ = v_reuseFailAlloc_386_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
size_t v___x_382_; size_t v___x_383_; 
v___x_382_ = ((size_t)1ULL);
v___x_383_ = lean_usize_add(v_i_363_, v___x_382_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2_spec__5(v_as_361_, v_sz_362_, v___x_383_, v___x_381_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___boxed(lean_object* v_as_426_, lean_object* v_sz_427_, lean_object* v_i_428_, lean_object* v_b_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
size_t v_sz_boxed_436_; size_t v_i_boxed_437_; lean_object* v_res_438_; 
v_sz_boxed_436_ = lean_unbox_usize(v_sz_427_);
lean_dec(v_sz_427_);
v_i_boxed_437_ = lean_unbox_usize(v_i_428_);
lean_dec(v_i_428_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2(v_as_426_, v_sz_boxed_436_, v_i_boxed_437_, v_b_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
v_res_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_438_, 0, _res.v0);
}
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
lean_dec(v___y_430_);
lean_dec_ref(v_as_426_);
return v_res_438_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_439_, size_t v_sz_440_, size_t v_i_441_, lean_object* v_b_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
uint8_t v___x_449_; 
v___x_449_ = lean_usize_dec_lt(v_i_441_, v_sz_440_);
if (v___x_449_ == 0)
{
uint8_t v_tag_450_; 
v_tag_450_ = 0;
struct lean_results_1 _res = {v_b_442_, v_tag_450_};
return _res;
}
else
{
lean_object* v_snd_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_502_; 
v_snd_451_ = lean_ctor_get(v_b_442_, 1);
v_isSharedCheck_502_ = !lean_is_exclusive(v_b_442_);
if (v_isSharedCheck_502_ == 0)
{
lean_object* v_unused_503_; 
v_unused_503_ = lean_ctor_get(v_b_442_, 0);
lean_dec(v_unused_503_);
v___x_453_ = v_b_442_;
v_isShared_454_ = v_isSharedCheck_502_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_snd_451_);
lean_dec(v_b_442_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_502_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v_a_457_; lean_object* v_a_465_; 
v___x_455_ = lean_box(0);
v_a_465_ = lean_array_uget_borrowed(v_as_439_, v_i_441_);
if (!lean_is_scalar(v_a_465_))
{
lean_object* v_val_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v_snd_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
lean_dec(v_snd_451_);
v_val_466_ = lean_ctor_get(v_a_465_, 0);
v___x_467_ = lean_box(0);
v___x_468_ = lean_st_ref_get(v___y_443_);
v_snd_469_ = lean_ctor_get(v___x_468_, 1);
lean_inc(v_snd_469_);
lean_dec(v___x_468_);
v___x_470_ = l_Lean_LocalDecl_fvarId(v_val_466_);
v___x_471_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_470_, v_snd_469_);
if (v___x_471_ == 0)
{
lean_object* v___f_472_; lean_object* v___x_473_; lean_object* v___f_474_; lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v___y_478_; lean_object* v___y_479_; lean_object* v___y_480_; lean_object* v___x_490_; lean_object* v___y_491_; uint8_t v___y_492_; 
v___f_472_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_472_, 0, v_snd_469_);
v___x_473_ = lean_box(v___x_471_);
v___f_474_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2___boxed), 2, 1);
lean_closure_set(v___f_474_, 0, v___x_473_);
v___x_490_ = l_Lean_LocalDecl_type(v_val_466_);
lean_inc_ref(v___x_490_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_490_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v___y_491_ = _res.v0;
v___y_492_ = _res.v1;
}
if (v___y_492_ == 0)
{
uint8_t v___x_493_; 
v___x_493_ = lean_unbox(v___y_491_);
lean_dec(v___y_491_);
if (v___x_493_ == 0)
{
lean_dec_ref(v___x_490_);
v___y_476_ = v___y_443_;
v___y_477_ = v___y_444_;
v___y_478_ = v___y_445_;
v___y_479_ = v___y_446_;
v___y_480_ = v___y_447_;
goto v___jp_475_;
}
else
{
lean_object* v___y_494_; uint8_t v___y_495_; 
lean_inc_ref(v___f_474_);
lean_inc_ref(v___f_472_);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v___x_490_, v___f_472_, v___f_474_, v___y_445_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
uint8_t v___x_496_; 
v___x_496_ = lean_unbox(v___y_494_);
lean_dec(v___y_494_);
if (v___x_496_ == 0)
{
v___y_476_ = v___y_443_;
v___y_477_ = v___y_444_;
v___y_478_ = v___y_445_;
v___y_479_ = v___y_446_;
v___y_480_ = v___y_447_;
goto v___jp_475_;
}
else
{
lean_object* v___y_497_; uint8_t v___y_498_; 
lean_inc(v___x_470_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_470_, v___y_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v___y_497_ = _res.v0;
v___y_498_ = _res.v1;
}
if (v___y_498_ == 0)
{
lean_dec(v___y_497_);
v___y_476_ = v___y_443_;
v___y_477_ = v___y_444_;
v___y_478_ = v___y_445_;
v___y_479_ = v___y_446_;
v___y_480_ = v___y_447_;
goto v___jp_475_;
}
else
{
uint8_t v_tag_499_; 
lean_dec_ref(v___f_474_);
lean_dec_ref(v___f_472_);
lean_dec(v___x_470_);
lean_del_object(v___x_453_);
v_tag_499_ = 1;
struct lean_results_1 _res = {v___y_497_, v_tag_499_};
return _res;
}
}
}
else
{
uint8_t v_tag_500_; 
lean_dec_ref(v___f_474_);
lean_dec_ref(v___f_472_);
lean_dec(v___x_470_);
lean_del_object(v___x_453_);
v_tag_500_ = 1;
struct lean_results_1 _res = {v___y_494_, v_tag_500_};
return _res;
}
}
}
else
{
uint8_t v_tag_501_; 
lean_dec_ref(v___x_490_);
lean_dec_ref(v___f_474_);
lean_dec_ref(v___f_472_);
lean_dec(v___x_470_);
lean_del_object(v___x_453_);
v_tag_501_ = 1;
struct lean_results_1 _res = {v___y_491_, v_tag_501_};
return _res;
}
v___jp_475_:
{
lean_object* v___x_481_; 
v___x_481_ = l_Lean_LocalDecl_value_x3f(v_val_466_, v___x_471_);
if (lean_obj_tag(v___x_481_) == 1)
{
lean_object* v_val_482_; lean_object* v___y_483_; uint8_t v___y_484_; 
v_val_482_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_val_482_);
lean_dec_ref_known(v___x_481_, 1);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v_val_482_, v___f_472_, v___f_474_, v___y_478_);
v___y_483_ = _res.v0;
v___y_484_ = _res.v1;
}
if (v___y_484_ == 0)
{
uint8_t v___x_485_; 
v___x_485_ = lean_unbox(v___y_483_);
lean_dec(v___y_483_);
if (v___x_485_ == 0)
{
lean_dec(v___x_470_);
v_a_457_ = v___x_467_;
goto v___jp_456_;
}
else
{
lean_object* v___y_486_; uint8_t v___y_487_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_470_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
lean_dec(v___y_486_);
v_a_457_ = v___x_467_;
goto v___jp_456_;
}
else
{
uint8_t v_tag_488_; 
lean_del_object(v___x_453_);
v_tag_488_ = 1;
struct lean_results_1 _res = {v___y_486_, v_tag_488_};
return _res;
}
}
}
else
{
uint8_t v_tag_489_; 
lean_dec(v___x_470_);
lean_del_object(v___x_453_);
v_tag_489_ = 1;
struct lean_results_1 _res = {v___y_483_, v_tag_489_};
return _res;
}
}
else
{
lean_dec(v___x_481_);
lean_dec_ref(v___f_474_);
lean_dec_ref(v___f_472_);
lean_dec(v___x_470_);
v_a_457_ = v___x_467_;
goto v___jp_456_;
}
}
}
else
{
lean_dec(v___x_470_);
lean_dec(v_snd_469_);
v_a_457_ = v___x_467_;
goto v___jp_456_;
}
}
else
{
v_a_457_ = v_snd_451_;
goto v___jp_456_;
}
v___jp_456_:
{
lean_object* v___x_459_; 
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v_a_457_);
lean_ctor_set(v___x_453_, 0, v___x_455_);
v___x_459_ = v___x_453_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_a_457_);
v___x_459_ = v_reuseFailAlloc_464_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
size_t v___x_460_; size_t v___x_461_; 
v___x_460_ = ((size_t)1ULL);
v___x_461_ = lean_usize_add(v_i_441_, v___x_460_);
v_i_441_ = v___x_461_;
v_b_442_ = v___x_459_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_504_, lean_object* v_sz_505_, lean_object* v_i_506_, lean_object* v_b_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_){
_start:
{
size_t v_sz_boxed_514_; size_t v_i_boxed_515_; lean_object* v_res_516_; 
v_sz_boxed_514_ = lean_unbox_usize(v_sz_505_);
lean_dec(v_sz_505_);
v_i_boxed_515_ = lean_unbox_usize(v_i_506_);
lean_dec(v_i_506_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3_spec__4(v_as_504_, v_sz_boxed_514_, v_i_boxed_515_, v_b_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
v_res_516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_516_, 0, _res.v0);
}
lean_dec(v___y_512_);
lean_dec_ref(v___y_511_);
lean_dec(v___y_510_);
lean_dec_ref(v___y_509_);
lean_dec(v___y_508_);
lean_dec_ref(v_as_504_);
return v_res_516_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3(lean_object* v_as_517_, size_t v_sz_518_, size_t v_i_519_, lean_object* v_b_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_){
_start:
{
uint8_t v___x_527_; 
v___x_527_ = lean_usize_dec_lt(v_i_519_, v_sz_518_);
if (v___x_527_ == 0)
{
uint8_t v_tag_528_; 
v_tag_528_ = 0;
struct lean_results_1 _res = {v_b_520_, v_tag_528_};
return _res;
}
else
{
lean_object* v_snd_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_580_; 
v_snd_529_ = lean_ctor_get(v_b_520_, 1);
v_isSharedCheck_580_ = !lean_is_exclusive(v_b_520_);
if (v_isSharedCheck_580_ == 0)
{
lean_object* v_unused_581_; 
v_unused_581_ = lean_ctor_get(v_b_520_, 0);
lean_dec(v_unused_581_);
v___x_531_ = v_b_520_;
v_isShared_532_ = v_isSharedCheck_580_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_snd_529_);
lean_dec(v_b_520_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_580_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_533_; lean_object* v_a_535_; lean_object* v_a_543_; 
v___x_533_ = lean_box(0);
v_a_543_ = lean_array_uget_borrowed(v_as_517_, v_i_519_);
if (!lean_is_scalar(v_a_543_))
{
lean_object* v_val_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v_snd_547_; lean_object* v___x_548_; uint8_t v___x_549_; 
lean_dec(v_snd_529_);
v_val_544_ = lean_ctor_get(v_a_543_, 0);
v___x_545_ = lean_box(0);
v___x_546_ = lean_st_ref_get(v___y_521_);
v_snd_547_ = lean_ctor_get(v___x_546_, 1);
lean_inc(v_snd_547_);
lean_dec(v___x_546_);
v___x_548_ = l_Lean_LocalDecl_fvarId(v_val_544_);
v___x_549_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_548_, v_snd_547_);
if (v___x_549_ == 0)
{
lean_object* v___f_550_; lean_object* v___x_551_; lean_object* v___f_552_; lean_object* v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; lean_object* v___y_557_; lean_object* v___y_558_; lean_object* v___x_568_; lean_object* v___y_569_; uint8_t v___y_570_; 
v___f_550_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_550_, 0, v_snd_547_);
v___x_551_ = lean_box(v___x_549_);
v___f_552_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2___lam__2___boxed), 2, 1);
lean_closure_set(v___f_552_, 0, v___x_551_);
v___x_568_ = l_Lean_LocalDecl_type(v_val_544_);
lean_inc_ref(v___x_568_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_568_, v___y_522_, v___y_523_, v___y_524_, v___y_525_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
if (v___y_570_ == 0)
{
uint8_t v___x_571_; 
v___x_571_ = lean_unbox(v___y_569_);
lean_dec(v___y_569_);
if (v___x_571_ == 0)
{
lean_dec_ref(v___x_568_);
v___y_554_ = v___y_521_;
v___y_555_ = v___y_522_;
v___y_556_ = v___y_523_;
v___y_557_ = v___y_524_;
v___y_558_ = v___y_525_;
goto v___jp_553_;
}
else
{
lean_object* v___y_572_; uint8_t v___y_573_; 
lean_inc_ref(v___f_552_);
lean_inc_ref(v___f_550_);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v___x_568_, v___f_550_, v___f_552_, v___y_523_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
uint8_t v___x_574_; 
v___x_574_ = lean_unbox(v___y_572_);
lean_dec(v___y_572_);
if (v___x_574_ == 0)
{
v___y_554_ = v___y_521_;
v___y_555_ = v___y_522_;
v___y_556_ = v___y_523_;
v___y_557_ = v___y_524_;
v___y_558_ = v___y_525_;
goto v___jp_553_;
}
else
{
lean_object* v___y_575_; uint8_t v___y_576_; 
lean_inc(v___x_548_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_548_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_);
v___y_575_ = _res.v0;
v___y_576_ = _res.v1;
}
if (v___y_576_ == 0)
{
lean_dec(v___y_575_);
v___y_554_ = v___y_521_;
v___y_555_ = v___y_522_;
v___y_556_ = v___y_523_;
v___y_557_ = v___y_524_;
v___y_558_ = v___y_525_;
goto v___jp_553_;
}
else
{
uint8_t v_tag_577_; 
lean_dec_ref(v___f_552_);
lean_dec_ref(v___f_550_);
lean_dec(v___x_548_);
lean_del_object(v___x_531_);
v_tag_577_ = 1;
struct lean_results_1 _res = {v___y_575_, v_tag_577_};
return _res;
}
}
}
else
{
uint8_t v_tag_578_; 
lean_dec_ref(v___f_552_);
lean_dec_ref(v___f_550_);
lean_dec(v___x_548_);
lean_del_object(v___x_531_);
v_tag_578_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_578_};
return _res;
}
}
}
else
{
uint8_t v_tag_579_; 
lean_dec_ref(v___x_568_);
lean_dec_ref(v___f_552_);
lean_dec_ref(v___f_550_);
lean_dec(v___x_548_);
lean_del_object(v___x_531_);
v_tag_579_ = 1;
struct lean_results_1 _res = {v___y_569_, v_tag_579_};
return _res;
}
v___jp_553_:
{
lean_object* v___x_559_; 
v___x_559_ = l_Lean_LocalDecl_value_x3f(v_val_544_, v___x_549_);
if (lean_obj_tag(v___x_559_) == 1)
{
lean_object* v_val_560_; lean_object* v___y_561_; uint8_t v___y_562_; 
v_val_560_ = lean_ctor_get(v___x_559_, 0);
lean_inc(v_val_560_);
lean_dec_ref_known(v___x_559_, 1);
{
struct lean_results_1 _res = l_Lean_dependsOnPred___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__0___redArg(v_val_560_, v___f_550_, v___f_552_, v___y_556_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (v___y_562_ == 0)
{
uint8_t v___x_563_; 
v___x_563_ = lean_unbox(v___y_561_);
lean_dec(v___y_561_);
if (v___x_563_ == 0)
{
lean_dec(v___x_548_);
v_a_535_ = v___x_545_;
goto v___jp_534_;
}
else
{
lean_object* v___y_564_; uint8_t v___y_565_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_548_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v___y_564_ = _res.v0;
v___y_565_ = _res.v1;
}
if (v___y_565_ == 0)
{
lean_dec(v___y_564_);
v_a_535_ = v___x_545_;
goto v___jp_534_;
}
else
{
uint8_t v_tag_566_; 
lean_del_object(v___x_531_);
v_tag_566_ = 1;
struct lean_results_1 _res = {v___y_564_, v_tag_566_};
return _res;
}
}
}
else
{
uint8_t v_tag_567_; 
lean_dec(v___x_548_);
lean_del_object(v___x_531_);
v_tag_567_ = 1;
struct lean_results_1 _res = {v___y_561_, v_tag_567_};
return _res;
}
}
else
{
lean_dec(v___x_559_);
lean_dec_ref(v___f_552_);
lean_dec_ref(v___f_550_);
lean_dec(v___x_548_);
v_a_535_ = v___x_545_;
goto v___jp_534_;
}
}
}
else
{
lean_dec(v___x_548_);
lean_dec(v_snd_547_);
v_a_535_ = v___x_545_;
goto v___jp_534_;
}
}
else
{
v_a_535_ = v_snd_529_;
goto v___jp_534_;
}
v___jp_534_:
{
lean_object* v___x_537_; 
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 1, v_a_535_);
lean_ctor_set(v___x_531_, 0, v___x_533_);
v___x_537_ = v___x_531_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_533_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_a_535_);
v___x_537_ = v_reuseFailAlloc_542_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
size_t v___x_538_; size_t v___x_539_; 
v___x_538_ = ((size_t)1ULL);
v___x_539_ = lean_usize_add(v_i_519_, v___x_538_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3_spec__4(v_as_517_, v_sz_518_, v___x_539_, v___x_537_, v___y_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3___boxed(lean_object* v_as_582_, lean_object* v_sz_583_, lean_object* v_i_584_, lean_object* v_b_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
size_t v_sz_boxed_592_; size_t v_i_boxed_593_; lean_object* v_res_594_; 
v_sz_boxed_592_ = lean_unbox_usize(v_sz_583_);
lean_dec(v_sz_583_);
v_i_boxed_593_ = lean_unbox_usize(v_i_584_);
lean_dec(v_i_584_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3(v_as_582_, v_sz_boxed_592_, v_i_boxed_593_, v_b_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v___y_590_);
lean_dec_ref(v___y_589_);
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v_as_582_);
return v_res_594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1(lean_object* v_init_595_, lean_object* v_n_596_, lean_object* v_b_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
if (lean_ptr_tag(v_n_596_) == 0)
{
lean_object* v_cs_604_; lean_object* v___x_605_; lean_object* v___x_606_; size_t v_sz_607_; size_t v___x_608_; lean_object* v___y_609_; uint8_t v___y_610_; 
v_cs_604_ = lean_ctor_get(v_n_596_, 0);
v___x_605_ = lean_box(0);
v___x_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
lean_ctor_set(v___x_606_, 1, v_b_597_);
v_sz_607_ = lean_array_size(v_cs_604_);
v___x_608_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__2(v_init_595_, v_cs_604_, v_sz_607_, v___x_608_, v___x_606_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
if (v___y_610_ == 0)
{
lean_object* v_fst_611_; 
v_fst_611_ = lean_ctor_get(v___y_609_, 0);
if (!lean_is_scalar(v_fst_611_))
{
lean_object* v_val_615_; uint8_t v_tag_616_; 
lean_inc_ref(v_fst_611_);
lean_dec(v___y_609_);
v_val_615_ = lean_ctor_get(v_fst_611_, 0);
lean_inc(v_val_615_);
lean_dec_ref_known(v_fst_611_, 1);
v_tag_616_ = 0;
struct lean_results_1 _res = {v_val_615_, v_tag_616_};
return _res;
}
else
{
lean_object* v_snd_612_; lean_object* v___x_613_; uint8_t v_tag_614_; 
v_snd_612_ = lean_ctor_get(v___y_609_, 1);
lean_inc(v_snd_612_);
lean_dec(v___y_609_);
v___x_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_613_, 0, v_snd_612_);
v_tag_614_ = 0;
struct lean_results_1 _res = {v___x_613_, v_tag_614_};
return _res;
}
}
else
{
uint8_t v_tag_617_; 
v_tag_617_ = 1;
struct lean_results_1 _res = {v___y_609_, v_tag_617_};
return _res;
}
}
else
{
lean_object* v_vs_618_; lean_object* v___x_619_; lean_object* v___x_620_; size_t v_sz_621_; size_t v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v_vs_618_ = lean_ctor_get(v_n_596_, 0);
v___x_619_ = lean_box(0);
v___x_620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_620_, 0, v___x_619_);
lean_ctor_set(v___x_620_, 1, v_b_597_);
v_sz_621_ = lean_array_size(v_vs_618_);
v___x_622_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__3(v_vs_618_, v_sz_621_, v___x_622_, v___x_620_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
lean_object* v_fst_625_; 
v_fst_625_ = lean_ctor_get(v___y_623_, 0);
if (!lean_is_scalar(v_fst_625_))
{
lean_object* v_val_629_; uint8_t v_tag_630_; 
lean_inc_ref(v_fst_625_);
lean_dec(v___y_623_);
v_val_629_ = lean_ctor_get(v_fst_625_, 0);
lean_inc(v_val_629_);
lean_dec_ref_known(v_fst_625_, 1);
v_tag_630_ = 0;
struct lean_results_1 _res = {v_val_629_, v_tag_630_};
return _res;
}
else
{
lean_object* v_snd_626_; lean_object* v___x_627_; uint8_t v_tag_628_; 
v_snd_626_ = lean_ctor_get(v___y_623_, 1);
lean_inc(v_snd_626_);
lean_dec(v___y_623_);
v___x_627_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_627_, 0, v_snd_626_);
v_tag_628_ = 0;
struct lean_results_1 _res = {v___x_627_, v_tag_628_};
return _res;
}
}
else
{
uint8_t v_tag_631_; 
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_623_, v_tag_631_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__2(lean_object* v_init_632_, lean_object* v_as_633_, size_t v_sz_634_, size_t v_i_635_, lean_object* v_b_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
uint8_t v___x_643_; 
v___x_643_ = lean_usize_dec_lt(v_i_635_, v_sz_634_);
if (v___x_643_ == 0)
{
uint8_t v_tag_644_; 
v_tag_644_ = 0;
struct lean_results_1 _res = {v_b_636_, v_tag_644_};
return _res;
}
else
{
lean_object* v_snd_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_667_; 
v_snd_645_ = lean_ctor_get(v_b_636_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v_b_636_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; 
v_unused_668_ = lean_ctor_get(v_b_636_, 0);
lean_dec(v_unused_668_);
v___x_647_ = v_b_636_;
v_isShared_648_ = v_isSharedCheck_667_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_snd_645_);
lean_dec(v_b_636_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_667_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_649_; lean_object* v_a_650_; lean_object* v___y_651_; uint8_t v___y_652_; 
v___x_649_ = lean_box(0);
v_a_650_ = lean_array_uget_borrowed(v_as_633_, v_i_635_);
lean_inc(v_snd_645_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1(v_init_632_, v_a_650_, v_snd_645_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_);
v___y_651_ = _res.v0;
v___y_652_ = _res.v1;
}
if (v___y_652_ == 0)
{
if (lean_obj_tag(v___y_651_) == 0)
{
lean_object* v___x_653_; lean_object* v___x_655_; 
v___x_653_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_653_, 0, v___y_651_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 0, v___x_653_);
v___x_655_ = v___x_647_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v___x_653_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_snd_645_);
v___x_655_ = v_reuseFailAlloc_657_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
uint8_t v_tag_656_; 
v_tag_656_ = 0;
struct lean_results_1 _res = {v___x_655_, v_tag_656_};
return _res;
}
}
else
{
lean_object* v_a_658_; lean_object* v___x_660_; 
lean_dec(v_snd_645_);
v_a_658_ = lean_ctor_get(v___y_651_, 0);
lean_inc(v_a_658_);
lean_dec_ref_known(v___y_651_, 1);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 1, v_a_658_);
lean_ctor_set(v___x_647_, 0, v___x_649_);
v___x_660_ = v___x_647_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v___x_649_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_a_658_);
v___x_660_ = v_reuseFailAlloc_665_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
size_t v___x_661_; size_t v___x_662_; 
v___x_661_ = ((size_t)1ULL);
v___x_662_ = lean_usize_add(v_i_635_, v___x_661_);
v_i_635_ = v___x_662_;
v_b_636_ = v___x_660_;
goto _start;
}
}
}
else
{
uint8_t v_tag_666_; 
lean_del_object(v___x_647_);
lean_dec(v_snd_645_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_651_, v_tag_666_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__2___boxed(lean_object* v_init_669_, lean_object* v_as_670_, lean_object* v_sz_671_, lean_object* v_i_672_, lean_object* v_b_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_){
_start:
{
size_t v_sz_boxed_680_; size_t v_i_boxed_681_; lean_object* v_res_682_; 
v_sz_boxed_680_ = lean_unbox_usize(v_sz_671_);
lean_dec(v_sz_671_);
v_i_boxed_681_ = lean_unbox_usize(v_i_672_);
lean_dec(v_i_672_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1_spec__2(v_init_669_, v_as_670_, v_sz_boxed_680_, v_i_boxed_681_, v_b_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_);
v_res_682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_682_, 0, _res.v0);
}
lean_dec(v___y_678_);
lean_dec_ref(v___y_677_);
lean_dec(v___y_676_);
lean_dec_ref(v___y_675_);
lean_dec(v___y_674_);
lean_dec_ref(v_as_670_);
return v_res_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1___boxed(lean_object* v_init_683_, lean_object* v_n_684_, lean_object* v_b_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_){
_start:
{
lean_object* v_res_692_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1(v_init_683_, v_n_684_, v_b_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_);
v_res_692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_692_, 0, _res.v0);
}
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v_n_684_);
return v_res_692_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1(lean_object* v_t_693_, lean_object* v_init_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_){
_start:
{
lean_object* v_root_701_; lean_object* v_tail_702_; lean_object* v___y_703_; uint8_t v___y_704_; 
v_root_701_ = lean_ctor_get(v_t_693_, 0);
v_tail_702_ = lean_ctor_get(v_t_693_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__1(v_init_694_, v_root_701_, v_init_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
v___y_703_ = _res.v0;
v___y_704_ = _res.v1;
}
if (v___y_704_ == 0)
{
if (lean_obj_tag(v___y_703_) == 0)
{
lean_object* v_a_705_; uint8_t v_tag_706_; 
v_a_705_ = lean_ctor_get(v___y_703_, 0);
lean_inc(v_a_705_);
lean_dec_ref_known(v___y_703_, 1);
v_tag_706_ = 0;
struct lean_results_1 _res = {v_a_705_, v_tag_706_};
return _res;
}
else
{
lean_object* v_a_707_; lean_object* v___x_708_; lean_object* v___x_709_; size_t v_sz_710_; size_t v___x_711_; lean_object* v___y_712_; uint8_t v___y_713_; 
v_a_707_ = lean_ctor_get(v___y_703_, 0);
lean_inc(v_a_707_);
lean_dec_ref_known(v___y_703_, 1);
v___x_708_ = lean_box(0);
v___x_709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
lean_ctor_set(v___x_709_, 1, v_a_707_);
v_sz_710_ = lean_array_size(v_tail_702_);
v___x_711_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1_spec__2(v_tail_702_, v_sz_710_, v___x_711_, v___x_709_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
v___y_712_ = _res.v0;
v___y_713_ = _res.v1;
}
if (v___y_713_ == 0)
{
lean_object* v_fst_714_; 
v_fst_714_ = lean_ctor_get(v___y_712_, 0);
if (!lean_is_scalar(v_fst_714_))
{
lean_object* v_val_717_; uint8_t v_tag_718_; 
lean_inc_ref(v_fst_714_);
lean_dec(v___y_712_);
v_val_717_ = lean_ctor_get(v_fst_714_, 0);
lean_inc(v_val_717_);
lean_dec_ref_known(v_fst_714_, 1);
v_tag_718_ = 0;
struct lean_results_1 _res = {v_val_717_, v_tag_718_};
return _res;
}
else
{
lean_object* v_snd_715_; uint8_t v_tag_716_; 
v_snd_715_ = lean_ctor_get(v___y_712_, 1);
lean_inc(v_snd_715_);
lean_dec(v___y_712_);
v_tag_716_ = 0;
struct lean_results_1 _res = {v_snd_715_, v_tag_716_};
return _res;
}
}
else
{
uint8_t v_tag_719_; 
v_tag_719_ = 1;
struct lean_results_1 _res = {v___y_712_, v_tag_719_};
return _res;
}
}
}
else
{
uint8_t v_tag_720_; 
v_tag_720_ = 1;
struct lean_results_1 _res = {v___y_703_, v_tag_720_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1___boxed(lean_object* v_t_721_, lean_object* v_init_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1(v_t_721_, v_init_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v_res_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_729_, 0, _res.v0);
}
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
lean_dec(v___y_723_);
lean_dec_ref(v_t_721_);
return v_res_729_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep(lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_){
_start:
{
lean_object* v_lctx_736_; lean_object* v_decls_737_; lean_object* v___x_738_; lean_object* v___y_739_; uint8_t v___y_740_; 
v_lctx_736_ = lean_ctor_get(v_a_731_, 2);
v_decls_737_ = lean_ctor_get(v_lctx_736_, 1);
v___x_738_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep_spec__1(v_decls_737_, v___x_738_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
if (v___y_740_ == 0)
{
uint8_t v_tag_741_; 
lean_dec(v___y_739_);
v_tag_741_ = 0;
struct lean_results_1 _res = {v___x_738_, v_tag_741_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_739_, v___y_740_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep___boxed(lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_){
_start:
{
lean_object* v_res_748_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep(v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_);
v_res_748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_748_, 0, _res.v0);
}
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
lean_dec(v_a_744_);
lean_dec_ref(v_a_743_);
lean_dec(v_a_742_);
return v_res_748_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectProps(lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v___x_755_; lean_object* v_snd_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_775_; 
v___x_755_ = lean_st_ref_take(v_a_749_);
v_snd_756_ = lean_ctor_get(v___x_755_, 1);
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_755_);
if (v_isSharedCheck_775_ == 0)
{
lean_object* v_unused_776_; 
v_unused_776_ = lean_ctor_get(v___x_755_, 0);
lean_dec(v_unused_776_);
v___x_758_ = v___x_755_;
v_isShared_759_ = v_isSharedCheck_775_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_snd_756_);
lean_dec(v___x_755_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_775_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
uint8_t v___x_760_; lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_760_ = 0;
v___x_761_ = lean_box(v___x_760_);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 0, v___x_761_);
v___x_763_ = v___x_758_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_761_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v_snd_756_);
v___x_763_ = v_reuseFailAlloc_774_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
lean_object* v___x_764_; lean_object* v___y_765_; uint8_t v___y_766_; 
v___x_764_ = lean_st_ref_put(v_a_749_, v___x_763_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectPropsStep(v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
if (v___y_766_ == 0)
{
lean_object* v___x_767_; lean_object* v_fst_768_; uint8_t v___x_769_; 
lean_dec(v___y_765_);
v___x_767_ = lean_st_ref_get(v_a_749_);
v_fst_768_ = lean_ctor_get(v___x_767_, 0);
lean_inc(v_fst_768_);
lean_dec(v___x_767_);
v___x_769_ = lean_unbox(v_fst_768_);
lean_dec(v_fst_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; uint8_t v_tag_771_; 
v___x_770_ = lean_box(0);
v_tag_771_ = 0;
struct lean_results_1 _res = {v___x_770_, v_tag_771_};
return _res;
}
else
{
goto _start;
}
}
else
{
struct lean_results_1 _res = {v___y_765_, v___y_766_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectProps___boxed(lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectProps(v_a_777_, v_a_778_, v_a_779_, v_a_780_, v_a_781_);
v_res_783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_783_, 0, _res.v0);
}
lean_dec(v_a_781_);
lean_dec_ref(v_a_780_);
lean_dec(v_a_779_);
lean_dec_ref(v_a_778_);
lean_dec(v_a_777_);
return v_res_783_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed_spec__0(lean_object* v_as_784_, size_t v_i_785_, size_t v_stop_786_, lean_object* v_b_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
uint8_t v___x_794_; 
v___x_794_ = lean_usize_dec_eq(v_i_785_, v_stop_786_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; lean_object* v___y_796_; uint8_t v___y_797_; 
v___x_795_ = lean_array_uget_borrowed(v_as_784_, v_i_785_);
lean_inc(v___x_795_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar(v___x_795_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
v___y_796_ = _res.v0;
v___y_797_ = _res.v1;
}
if (v___y_797_ == 0)
{
size_t v___x_798_; size_t v___x_799_; 
v___x_798_ = ((size_t)1ULL);
v___x_799_ = lean_usize_add(v_i_785_, v___x_798_);
v_i_785_ = v___x_799_;
v_b_787_ = v___y_796_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_796_, v___y_797_};
return _res;
}
}
else
{
uint8_t v_tag_802_; 
v_tag_802_ = 0;
struct lean_results_1 _res = {v_b_787_, v_tag_802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed_spec__0___boxed(lean_object* v_as_803_, lean_object* v_i_804_, lean_object* v_stop_805_, lean_object* v_b_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
size_t v_i_boxed_813_; size_t v_stop_boxed_814_; lean_object* v_res_815_; 
v_i_boxed_813_ = lean_unbox_usize(v_i_804_);
lean_dec(v_i_804_);
v_stop_boxed_814_ = lean_unbox_usize(v_stop_805_);
lean_dec(v_stop_805_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed_spec__0(v_as_803_, v_i_boxed_813_, v_stop_boxed_814_, v_b_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v_res_815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_815_, 0, _res.v0);
}
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v_as_803_);
return v_res_815_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed(lean_object* v_mvarId_816_, lean_object* v_toPreserve_817_, uint8_t v_indirectProps_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_){
_start:
{
lean_object* v___y_826_; lean_object* v___y_834_; uint8_t v___y_835_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_816_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_834_ = _res.v0;
v___y_835_ = _res.v1;
}
if (v___y_835_ == 0)
{
lean_object* v___y_836_; uint8_t v___y_837_; lean_object* v___y_838_; uint8_t v___y_839_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars_spec__0___redArg(v___y_834_, v_a_821_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVars(v___y_836_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_838_ = _res.v0;
v___y_839_ = _res.v1;
}
if (v___y_839_ == 0)
{
lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v___x_842_; 
lean_dec(v___y_838_);
v___x_840_ = lean_unsigned_to_nat(0u);
v___x_841_ = lean_array_get_size(v_toPreserve_817_);
v___x_842_ = lean_nat_dec_lt(v___x_840_, v___x_841_);
if (v___x_842_ == 0)
{
goto v___jp_830_;
}
else
{
lean_object* v___x_843_; size_t v___x_844_; size_t v___x_845_; lean_object* v___y_846_; uint8_t v___y_847_; 
v___x_843_ = lean_box(0);
v___x_844_ = ((size_t)0ULL);
v___x_845_ = lean_usize_of_nat(v___x_841_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed_spec__0(v_toPreserve_817_, v___x_844_, v___x_845_, v___x_843_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
if (v___y_847_ == 0)
{
lean_dec(v___y_846_);
goto v___jp_830_;
}
else
{
uint8_t v_tag_848_; 
v_tag_848_ = 1;
struct lean_results_1 _res = {v___y_846_, v_tag_848_};
return _res;
}
}
}
else
{
uint8_t v_tag_849_; 
v_tag_849_ = 1;
struct lean_results_1 _res = {v___y_838_, v_tag_849_};
return _res;
}
}
else
{
uint8_t v_tag_850_; 
v_tag_850_ = 1;
struct lean_results_1 _res = {v___y_834_, v_tag_850_};
return _res;
}
v___jp_825_:
{
lean_object* v___x_827_; lean_object* v_snd_828_; uint8_t v_tag_829_; 
v___x_827_ = lean_st_ref_get(v___y_826_);
v_snd_828_ = lean_ctor_get(v___x_827_, 1);
lean_inc(v_snd_828_);
lean_dec(v___x_827_);
v_tag_829_ = 0;
struct lean_results_1 _res = {v_snd_828_, v_tag_829_};
return _res;
}
v___jp_830_:
{
if (v_indirectProps_818_ == 0)
{
v___y_826_ = v_a_819_;
goto v___jp_825_;
}
else
{
lean_object* v___y_831_; uint8_t v___y_832_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectProps(v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_);
v___y_831_ = _res.v0;
v___y_832_ = _res.v1;
}
if (v___y_832_ == 0)
{
lean_dec(v___y_831_);
v___y_826_ = v_a_819_;
goto v___jp_825_;
}
else
{
uint8_t v_tag_833_; 
v_tag_833_ = 1;
struct lean_results_1 _res = {v___y_831_, v_tag_833_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed___boxed(lean_object* v_mvarId_851_, lean_object* v_toPreserve_852_, lean_object* v_indirectProps_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_){
_start:
{
uint8_t v_indirectProps_boxed_860_; lean_object* v_res_861_; 
v_indirectProps_boxed_860_ = lean_unbox(v_indirectProps_853_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed(v_mvarId_851_, v_toPreserve_852_, v_indirectProps_boxed_860_, v_a_854_, v_a_855_, v_a_856_, v_a_857_, v_a_858_);
v_res_861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_861_, 0, _res.v0);
}
lean_dec(v_a_858_);
lean_dec_ref(v_a_857_);
lean_dec(v_a_856_);
lean_dec_ref(v_a_855_);
lean_dec(v_a_854_);
lean_dec_ref(v_toPreserve_852_);
return v_res_861_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___redArg(lean_object* v_e_862_, lean_object* v___y_863_){
_start:
{
uint8_t v___x_865_; 
v___x_865_ = l_Lean_Expr_hasMVar(v_e_862_);
if (v___x_865_ == 0)
{
uint8_t v_tag_866_; 
v_tag_866_ = 0;
struct lean_results_1 _res = {v_e_862_, v_tag_866_};
return _res;
}
else
{
lean_object* v___x_867_; lean_object* v_mctx_868_; lean_object* v___x_869_; lean_object* v_fst_870_; lean_object* v_snd_871_; lean_object* v___x_872_; lean_object* v_cache_873_; lean_object* v_zetaDeltaFVarIds_874_; lean_object* v_postponed_875_; lean_object* v_diag_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_885_; 
v___x_867_ = lean_st_ref_get(v___y_863_);
v_mctx_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc_ref(v_mctx_868_);
lean_dec(v___x_867_);
v___x_869_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_862_, v_mctx_868_);
v_fst_870_ = lean_ctor_get(v___x_869_, 0);
lean_inc(v_fst_870_);
v_snd_871_ = lean_ctor_get(v___x_869_, 1);
lean_inc(v_snd_871_);
lean_dec_ref(v___x_869_);
v___x_872_ = lean_st_ref_take(v___y_863_);
v_cache_873_ = lean_ctor_get(v___x_872_, 1);
v_zetaDeltaFVarIds_874_ = lean_ctor_get(v___x_872_, 2);
v_postponed_875_ = lean_ctor_get(v___x_872_, 3);
v_diag_876_ = lean_ctor_get(v___x_872_, 4);
v_isSharedCheck_885_ = !lean_is_exclusive(v___x_872_);
if (v_isSharedCheck_885_ == 0)
{
lean_object* v_unused_886_; 
v_unused_886_ = lean_ctor_get(v___x_872_, 0);
lean_dec(v_unused_886_);
v___x_878_ = v___x_872_;
v_isShared_879_ = v_isSharedCheck_885_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_diag_876_);
lean_inc(v_postponed_875_);
lean_inc(v_zetaDeltaFVarIds_874_);
lean_inc(v_cache_873_);
lean_dec(v___x_872_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_885_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_881_; 
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 0, v_snd_871_);
v___x_881_ = v___x_878_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v_snd_871_);
lean_ctor_set(v_reuseFailAlloc_884_, 1, v_cache_873_);
lean_ctor_set(v_reuseFailAlloc_884_, 2, v_zetaDeltaFVarIds_874_);
lean_ctor_set(v_reuseFailAlloc_884_, 3, v_postponed_875_);
lean_ctor_set(v_reuseFailAlloc_884_, 4, v_diag_876_);
v___x_881_ = v_reuseFailAlloc_884_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
lean_object* v___x_882_; uint8_t v_tag_883_; 
v___x_882_ = lean_st_ref_put(v___y_863_, v___x_881_);
v_tag_883_ = 0;
struct lean_results_1 _res = {v_fst_870_, v_tag_883_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___redArg___boxed(lean_object* v_e_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
lean_object* v_res_890_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___redArg(v_e_887_, v___y_888_);
v_res_890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_890_, 0, _res.v0);
}
lean_dec(v___y_888_);
return v_res_890_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1(lean_object* v_e_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___redArg(v_e_891_, v___y_893_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___boxed(lean_object* v_e_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_){
_start:
{
lean_object* v_res_905_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1(v_e_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_);
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
lean_dec(v___y_903_);
lean_dec_ref(v___y_902_);
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
return v_res_905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___redArg(lean_object* v_mvarId_906_, lean_object* v_x_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_){
_start:
{
lean_object* v___y_913_; uint8_t v___y_914_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_906_, v_x_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v___y_913_ = _res.v0;
v___y_914_ = _res.v1;
}
if (v___y_914_ == 0)
{
uint8_t v_tag_915_; 
v_tag_915_ = 0;
struct lean_results_1 _res = {v___y_913_, v_tag_915_};
return _res;
}
else
{
uint8_t v_tag_916_; 
v_tag_916_ = 1;
struct lean_results_1 _res = {v___y_913_, v_tag_916_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___redArg___boxed(lean_object* v_mvarId_917_, lean_object* v_x_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
lean_object* v_res_924_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___redArg(v_mvarId_917_, v_x_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
v_res_924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_924_, 0, _res.v0);
}
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
return v_res_924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4(lean_object* v_00_u03b1_925_, lean_object* v_mvarId_926_, lean_object* v_x_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___redArg(v_mvarId_926_, v_x_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___boxed(lean_object* v_00_u03b1_935_, lean_object* v_mvarId_936_, lean_object* v_x_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_){
_start:
{
lean_object* v_res_943_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4(v_00_u03b1_935_, v_mvarId_936_, v_x_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
v_res_943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_943_, 0, _res.v0);
}
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__3(lean_object* v_a_944_, lean_object* v_as_945_, size_t v_i_946_, size_t v_stop_947_, lean_object* v_b_948_){
_start:
{
lean_object* v___y_950_; uint8_t v___x_954_; 
v___x_954_ = lean_usize_dec_eq(v_i_946_, v_stop_947_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; lean_object* v_fvar_956_; lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_955_ = lean_array_uget_borrowed(v_as_945_, v_i_946_);
v_fvar_956_ = lean_ctor_get(v___x_955_, 1);
v___x_957_ = l_Lean_Expr_fvarId_x21(v_fvar_956_);
v___x_958_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_957_, v_a_944_);
lean_dec(v___x_957_);
if (v___x_958_ == 0)
{
v___y_950_ = v_b_948_;
goto v___jp_949_;
}
else
{
lean_object* v___x_959_; 
lean_inc(v___x_955_);
v___x_959_ = lean_array_push(v_b_948_, v___x_955_);
v___y_950_ = v___x_959_;
goto v___jp_949_;
}
}
else
{
return v_b_948_;
}
v___jp_949_:
{
size_t v___x_951_; size_t v___x_952_; 
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_add(v_i_946_, v___x_951_);
v_i_946_ = v___x_952_;
v_b_948_ = v___y_950_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__3___boxed(lean_object* v_a_960_, lean_object* v_as_961_, lean_object* v_i_962_, lean_object* v_stop_963_, lean_object* v_b_964_){
_start:
{
size_t v_i_boxed_965_; size_t v_stop_boxed_966_; lean_object* v_res_967_; 
v_i_boxed_965_ = lean_unbox_usize(v_i_962_);
lean_dec(v_i_962_);
v_stop_boxed_966_ = lean_unbox_usize(v_stop_963_);
lean_dec(v_stop_963_);
v_res_967_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__3(v_a_960_, v_as_961_, v_i_boxed_965_, v_stop_boxed_966_, v_b_964_);
lean_dec_ref(v_as_961_);
lean_dec(v_a_960_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12_spec__13___redArg(lean_object* v_x_968_, lean_object* v_x_969_, lean_object* v_x_970_, lean_object* v_x_971_){
_start:
{
lean_object* v_ks_972_; lean_object* v_vs_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_997_; 
v_ks_972_ = lean_ctor_get(v_x_968_, 0);
v_vs_973_ = lean_ctor_get(v_x_968_, 1);
v_isSharedCheck_997_ = !lean_is_exclusive(v_x_968_);
if (v_isSharedCheck_997_ == 0)
{
v___x_975_ = v_x_968_;
v_isShared_976_ = v_isSharedCheck_997_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_vs_973_);
lean_inc(v_ks_972_);
lean_dec(v_x_968_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_997_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_977_; uint8_t v___x_978_; 
v___x_977_ = lean_array_get_size(v_ks_972_);
v___x_978_ = lean_nat_dec_lt(v_x_969_, v___x_977_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_982_; 
lean_dec(v_x_969_);
v___x_979_ = lean_array_push(v_ks_972_, v_x_970_);
v___x_980_ = lean_array_push(v_vs_973_, v_x_971_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 1, v___x_980_);
lean_ctor_set(v___x_975_, 0, v___x_979_);
v___x_982_ = v___x_975_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_983_, 1, v___x_980_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
return v___x_982_;
}
}
else
{
lean_object* v_k_x27_984_; uint8_t v___x_985_; 
v_k_x27_984_ = lean_array_fget_borrowed(v_ks_972_, v_x_969_);
v___x_985_ = l_Lean_instBEqMVarId_beq(v_x_970_, v_k_x27_984_);
if (v___x_985_ == 0)
{
lean_object* v___x_987_; 
if (v_isShared_976_ == 0)
{
v___x_987_ = v___x_975_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v_ks_972_);
lean_ctor_set(v_reuseFailAlloc_991_, 1, v_vs_973_);
v___x_987_ = v_reuseFailAlloc_991_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_988_ = lean_unsigned_to_nat(1u);
v___x_989_ = lean_nat_add(v_x_969_, v___x_988_);
lean_dec(v_x_969_);
v_x_968_ = v___x_987_;
v_x_969_ = v___x_989_;
goto _start;
}
}
else
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_995_; 
v___x_992_ = lean_array_fset(v_ks_972_, v_x_969_, v_x_970_);
v___x_993_ = lean_array_fset(v_vs_973_, v_x_969_, v_x_971_);
lean_dec(v_x_969_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 1, v___x_993_);
lean_ctor_set(v___x_975_, 0, v___x_992_);
v___x_995_ = v___x_975_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v___x_993_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12___redArg(lean_object* v_n_998_, lean_object* v_k_999_, lean_object* v_v_1000_){
_start:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; 
v___x_1001_ = lean_unsigned_to_nat(0u);
v___x_1002_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12_spec__13___redArg(v_n_998_, v___x_1001_, v_k_999_, v_v_1000_);
return v___x_1002_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg(lean_object* v_x_1004_, size_t v_x_1005_, size_t v_x_1006_, lean_object* v_x_1007_, lean_object* v_x_1008_){
_start:
{
if (lean_ptr_tag(v_x_1004_) == 0)
{
lean_object* v_es_1009_; size_t v___x_1010_; size_t v___x_1011_; lean_object* v_j_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v_es_1009_ = lean_ctor_get(v_x_1004_, 0);
v___x_1010_ = ((size_t)31ULL);
v___x_1011_ = lean_usize_land(v_x_1005_, v___x_1010_);
v_j_1012_ = lean_usize_to_nat(v___x_1011_);
v___x_1013_ = lean_array_get_size(v_es_1009_);
v___x_1014_ = lean_nat_dec_lt(v_j_1012_, v___x_1013_);
if (v___x_1014_ == 0)
{
lean_dec(v_j_1012_);
lean_dec(v_x_1008_);
lean_dec(v_x_1007_);
return v_x_1004_;
}
else
{
lean_object* v___x_1016_; uint8_t v_isShared_1017_; uint8_t v_isSharedCheck_1054_; 
lean_inc_ref(v_es_1009_);
v_isSharedCheck_1054_ = !lean_is_exclusive(v_x_1004_);
if (v_isSharedCheck_1054_ == 0)
{
lean_object* v_unused_1055_; 
v_unused_1055_ = lean_ctor_get(v_x_1004_, 0);
lean_dec(v_unused_1055_);
v___x_1016_ = v_x_1004_;
v_isShared_1017_ = v_isSharedCheck_1054_;
goto v_resetjp_1015_;
}
else
{
lean_dec(v_x_1004_);
v___x_1016_ = lean_box(0);
v_isShared_1017_ = v_isSharedCheck_1054_;
goto v_resetjp_1015_;
}
v_resetjp_1015_:
{
lean_object* v_xs_1018_; lean_object* v_v_1019_; lean_object* v___x_1020_; lean_object* v_xs_x27_1021_; lean_object* v___y_1023_; 
v_xs_1018_ = lean_ensure_exclusive_array(v_es_1009_);
v_v_1019_ = lean_array_fget_borrowed(v_xs_1018_, v_j_1012_);
v___x_1020_ = lean_box(0);
v_xs_x27_1021_ = lean_array_fset_exclusive_no_dec(v_xs_1018_, v_j_1012_, v___x_1020_);
switch(lean_obj_tag(v_v_1019_))
{
case 0:
{
lean_object* v_key_1028_; lean_object* v_val_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1039_; 
v_key_1028_ = lean_ctor_get(v_v_1019_, 0);
v_val_1029_ = lean_ctor_get(v_v_1019_, 1);
v_isSharedCheck_1039_ = !lean_is_exclusive(v_v_1019_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1031_ = v_v_1019_;
v_isShared_1032_ = v_isSharedCheck_1039_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_val_1029_);
lean_inc(v_key_1028_);
lean_dec(v_v_1019_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1039_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
uint8_t v___x_1033_; 
v___x_1033_ = l_Lean_instBEqMVarId_beq(v_x_1007_, v_key_1028_);
if (v___x_1033_ == 0)
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
lean_del_object(v___x_1031_);
v___x_1034_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1028_, v_val_1029_, v_x_1007_, v_x_1008_);
v___x_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
v___y_1023_ = v___x_1035_;
goto v___jp_1022_;
}
else
{
lean_object* v___x_1037_; 
lean_dec(v_val_1029_);
lean_dec(v_key_1028_);
if (v_isShared_1032_ == 0)
{
lean_ctor_set(v___x_1031_, 1, v_x_1008_);
lean_ctor_set(v___x_1031_, 0, v_x_1007_);
v___x_1037_ = v___x_1031_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v_x_1007_);
lean_ctor_set(v_reuseFailAlloc_1038_, 1, v_x_1008_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
v___y_1023_ = v___x_1037_;
goto v___jp_1022_;
}
}
}
}
case 1:
{
lean_object* v_node_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1052_; 
v_node_1040_ = lean_ctor_get(v_v_1019_, 0);
v_isSharedCheck_1052_ = !lean_is_exclusive(v_v_1019_);
if (v_isSharedCheck_1052_ == 0)
{
v___x_1042_ = v_v_1019_;
v_isShared_1043_ = v_isSharedCheck_1052_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_node_1040_);
lean_dec(v_v_1019_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1052_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
size_t v___x_1044_; size_t v___x_1045_; size_t v___x_1046_; size_t v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1050_; 
v___x_1044_ = ((size_t)5ULL);
v___x_1045_ = lean_usize_shift_right(v_x_1005_, v___x_1044_);
v___x_1046_ = ((size_t)1ULL);
v___x_1047_ = lean_usize_add(v_x_1006_, v___x_1046_);
v___x_1048_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg(v_node_1040_, v___x_1045_, v___x_1047_, v_x_1007_, v_x_1008_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1048_);
v___x_1050_ = v___x_1042_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v___x_1048_);
v___x_1050_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
v___y_1023_ = v___x_1050_;
goto v___jp_1022_;
}
}
}
case 2:
{
lean_object* v___x_1053_; 
v___x_1053_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1053_, 0, v_x_1007_);
lean_ctor_set(v___x_1053_, 1, v_x_1008_);
v___y_1023_ = v___x_1053_;
goto v___jp_1022_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1022_:
{
lean_object* v___x_1024_; lean_object* v___x_1026_; 
v___x_1024_ = lean_array_fset(v_xs_x27_1021_, v_j_1012_, v___y_1023_);
lean_dec(v_j_1012_);
if (v_isShared_1017_ == 0)
{
lean_ctor_set(v___x_1016_, 0, v___x_1024_);
v___x_1026_ = v___x_1016_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_1024_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
}
}
else
{
lean_object* v_ks_1056_; lean_object* v_vs_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1075_; 
v_ks_1056_ = lean_ctor_get(v_x_1004_, 0);
v_vs_1057_ = lean_ctor_get(v_x_1004_, 1);
v_isSharedCheck_1075_ = !lean_is_exclusive(v_x_1004_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_1059_ = v_x_1004_;
v_isShared_1060_ = v_isSharedCheck_1075_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_vs_1057_);
lean_inc(v_ks_1056_);
lean_dec(v_x_1004_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1075_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1062_; 
if (v_isShared_1060_ == 0)
{
v___x_1062_ = v___x_1059_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v_ks_1056_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v_vs_1057_);
v___x_1062_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
lean_object* v_newNode_1063_; size_t v___x_1064_; uint8_t v___x_1065_; 
v_newNode_1063_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12___redArg(v___x_1062_, v_x_1007_, v_x_1008_);
v___x_1064_ = ((size_t)7ULL);
v___x_1065_ = lean_usize_dec_le(v___x_1064_, v_x_1006_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1066_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1063_);
v___x_1067_ = lean_unsigned_to_nat(4u);
v___x_1068_ = lean_nat_dec_lt(v___x_1066_, v___x_1067_);
lean_dec(v___x_1066_);
if (v___x_1068_ == 0)
{
lean_object* v_ks_1069_; lean_object* v_vs_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; 
v_ks_1069_ = lean_ctor_get(v_newNode_1063_, 0);
lean_inc_ref(v_ks_1069_);
v_vs_1070_ = lean_ctor_get(v_newNode_1063_, 1);
lean_inc_ref(v_vs_1070_);
lean_dec_ref(v_newNode_1063_);
v___x_1071_ = lean_unsigned_to_nat(0u);
v___x_1072_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___closed__0);
v___x_1073_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___redArg(v_x_1006_, v_ks_1069_, v_vs_1070_, v___x_1071_, v___x_1072_);
lean_dec_ref(v_vs_1070_);
lean_dec_ref(v_ks_1069_);
return v___x_1073_;
}
else
{
return v_newNode_1063_;
}
}
else
{
return v_newNode_1063_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___redArg(size_t v_depth_1076_, lean_object* v_keys_1077_, lean_object* v_vals_1078_, lean_object* v_i_1079_, lean_object* v_entries_1080_){
_start:
{
lean_object* v___x_1081_; uint8_t v___x_1082_; 
v___x_1081_ = lean_array_get_size(v_keys_1077_);
v___x_1082_ = lean_nat_dec_lt(v_i_1079_, v___x_1081_);
if (v___x_1082_ == 0)
{
lean_dec(v_i_1079_);
return v_entries_1080_;
}
else
{
lean_object* v_k_1083_; lean_object* v_v_1084_; uint64_t v___x_1085_; size_t v_h_1086_; size_t v___x_1087_; lean_object* v___x_1088_; size_t v___x_1089_; size_t v___x_1090_; size_t v___x_1091_; size_t v_h_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v_k_1083_ = lean_array_fget_borrowed(v_keys_1077_, v_i_1079_);
v_v_1084_ = lean_array_fget_borrowed(v_vals_1078_, v_i_1079_);
v___x_1085_ = l_Lean_instHashableMVarId_hash(v_k_1083_);
v_h_1086_ = lean_uint64_to_usize(v___x_1085_);
v___x_1087_ = ((size_t)5ULL);
v___x_1088_ = lean_unsigned_to_nat(1u);
v___x_1089_ = ((size_t)1ULL);
v___x_1090_ = lean_usize_sub(v_depth_1076_, v___x_1089_);
v___x_1091_ = lean_usize_mul(v___x_1087_, v___x_1090_);
v_h_1092_ = lean_usize_shift_right(v_h_1086_, v___x_1091_);
v___x_1093_ = lean_nat_add(v_i_1079_, v___x_1088_);
lean_dec(v_i_1079_);
lean_inc(v_v_1084_);
lean_inc(v_k_1083_);
v___x_1094_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg(v_entries_1080_, v_h_1092_, v_depth_1076_, v_k_1083_, v_v_1084_);
v_i_1079_ = v___x_1093_;
v_entries_1080_ = v___x_1094_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___redArg___boxed(lean_object* v_depth_1096_, lean_object* v_keys_1097_, lean_object* v_vals_1098_, lean_object* v_i_1099_, lean_object* v_entries_1100_){
_start:
{
size_t v_depth_boxed_1101_; lean_object* v_res_1102_; 
v_depth_boxed_1101_ = lean_unbox_usize(v_depth_1096_);
lean_dec(v_depth_1096_);
v_res_1102_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___redArg(v_depth_boxed_1101_, v_keys_1097_, v_vals_1098_, v_i_1099_, v_entries_1100_);
lean_dec_ref(v_vals_1098_);
lean_dec_ref(v_keys_1097_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg___boxed(lean_object* v_x_1103_, lean_object* v_x_1104_, lean_object* v_x_1105_, lean_object* v_x_1106_, lean_object* v_x_1107_){
_start:
{
size_t v_x_6102__boxed_1108_; size_t v_x_6103__boxed_1109_; lean_object* v_res_1110_; 
v_x_6102__boxed_1108_ = lean_unbox_usize(v_x_1104_);
lean_dec(v_x_1104_);
v_x_6103__boxed_1109_ = lean_unbox_usize(v_x_1105_);
lean_dec(v_x_1105_);
v_res_1110_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg(v_x_1103_, v_x_6102__boxed_1108_, v_x_6103__boxed_1109_, v_x_1106_, v_x_1107_);
return v_res_1110_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4___redArg(lean_object* v_x_1111_, lean_object* v_x_1112_, lean_object* v_x_1113_){
_start:
{
uint64_t v___x_1114_; size_t v___x_1115_; size_t v___x_1116_; lean_object* v___x_1117_; 
v___x_1114_ = l_Lean_instHashableMVarId_hash(v_x_1112_);
v___x_1115_ = lean_uint64_to_usize(v___x_1114_);
v___x_1116_ = ((size_t)1ULL);
v___x_1117_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg(v_x_1111_, v___x_1115_, v___x_1116_, v_x_1112_, v_x_1113_);
return v___x_1117_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___redArg(lean_object* v_mvarId_1118_, lean_object* v_val_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___x_1122_; lean_object* v_mctx_1123_; lean_object* v_cache_1124_; lean_object* v_zetaDeltaFVarIds_1125_; lean_object* v_postponed_1126_; lean_object* v_diag_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1156_; 
v___x_1122_ = lean_st_ref_take(v___y_1120_);
v_mctx_1123_ = lean_ctor_get(v___x_1122_, 0);
v_cache_1124_ = lean_ctor_get(v___x_1122_, 1);
v_zetaDeltaFVarIds_1125_ = lean_ctor_get(v___x_1122_, 2);
v_postponed_1126_ = lean_ctor_get(v___x_1122_, 3);
v_diag_1127_ = lean_ctor_get(v___x_1122_, 4);
v_isSharedCheck_1156_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1129_ = v___x_1122_;
v_isShared_1130_ = v_isSharedCheck_1156_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_diag_1127_);
lean_inc(v_postponed_1126_);
lean_inc(v_zetaDeltaFVarIds_1125_);
lean_inc(v_cache_1124_);
lean_inc(v_mctx_1123_);
lean_dec(v___x_1122_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1156_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v_depth_1131_; lean_object* v_levelAssignDepth_1132_; lean_object* v_lmvarCounter_1133_; lean_object* v_mvarCounter_1134_; lean_object* v_lDecls_1135_; lean_object* v_decls_1136_; lean_object* v_userNames_1137_; lean_object* v_lAssignment_1138_; lean_object* v_eAssignment_1139_; lean_object* v_dAssignment_1140_; lean_object* v_instanceTypedMVars_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1155_; 
v_depth_1131_ = lean_ctor_get(v_mctx_1123_, 0);
v_levelAssignDepth_1132_ = lean_ctor_get(v_mctx_1123_, 1);
v_lmvarCounter_1133_ = lean_ctor_get(v_mctx_1123_, 2);
v_mvarCounter_1134_ = lean_ctor_get(v_mctx_1123_, 3);
v_lDecls_1135_ = lean_ctor_get(v_mctx_1123_, 4);
v_decls_1136_ = lean_ctor_get(v_mctx_1123_, 5);
v_userNames_1137_ = lean_ctor_get(v_mctx_1123_, 6);
v_lAssignment_1138_ = lean_ctor_get(v_mctx_1123_, 7);
v_eAssignment_1139_ = lean_ctor_get(v_mctx_1123_, 8);
v_dAssignment_1140_ = lean_ctor_get(v_mctx_1123_, 9);
v_instanceTypedMVars_1141_ = lean_ctor_get(v_mctx_1123_, 10);
v_isSharedCheck_1155_ = !lean_is_exclusive(v_mctx_1123_);
if (v_isSharedCheck_1155_ == 0)
{
v___x_1143_ = v_mctx_1123_;
v_isShared_1144_ = v_isSharedCheck_1155_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_instanceTypedMVars_1141_);
lean_inc(v_dAssignment_1140_);
lean_inc(v_eAssignment_1139_);
lean_inc(v_lAssignment_1138_);
lean_inc(v_userNames_1137_);
lean_inc(v_decls_1136_);
lean_inc(v_lDecls_1135_);
lean_inc(v_mvarCounter_1134_);
lean_inc(v_lmvarCounter_1133_);
lean_inc(v_levelAssignDepth_1132_);
lean_inc(v_depth_1131_);
lean_dec(v_mctx_1123_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1155_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1148_; 
v___x_1145_ = lean_box(0);
v___x_1146_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4___redArg(v_eAssignment_1139_, v_mvarId_1118_, v_val_1119_);
if (v_isShared_1144_ == 0)
{
lean_ctor_set(v___x_1143_, 8, v___x_1146_);
v___x_1148_ = v___x_1143_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v_depth_1131_);
lean_ctor_set(v_reuseFailAlloc_1154_, 1, v_levelAssignDepth_1132_);
lean_ctor_set(v_reuseFailAlloc_1154_, 2, v_lmvarCounter_1133_);
lean_ctor_set(v_reuseFailAlloc_1154_, 3, v_mvarCounter_1134_);
lean_ctor_set(v_reuseFailAlloc_1154_, 4, v_lDecls_1135_);
lean_ctor_set(v_reuseFailAlloc_1154_, 5, v_decls_1136_);
lean_ctor_set(v_reuseFailAlloc_1154_, 6, v_userNames_1137_);
lean_ctor_set(v_reuseFailAlloc_1154_, 7, v_lAssignment_1138_);
lean_ctor_set(v_reuseFailAlloc_1154_, 8, v___x_1146_);
lean_ctor_set(v_reuseFailAlloc_1154_, 9, v_dAssignment_1140_);
lean_ctor_set(v_reuseFailAlloc_1154_, 10, v_instanceTypedMVars_1141_);
v___x_1148_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
lean_object* v___x_1150_; 
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 0, v___x_1148_);
v___x_1150_ = v___x_1129_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v___x_1148_);
lean_ctor_set(v_reuseFailAlloc_1153_, 1, v_cache_1124_);
lean_ctor_set(v_reuseFailAlloc_1153_, 2, v_zetaDeltaFVarIds_1125_);
lean_ctor_set(v_reuseFailAlloc_1153_, 3, v_postponed_1126_);
lean_ctor_set(v_reuseFailAlloc_1153_, 4, v_diag_1127_);
v___x_1150_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
lean_object* v___x_1151_; uint8_t v_tag_1152_; 
v___x_1151_ = lean_st_ref_put(v___y_1120_, v___x_1150_);
v_tag_1152_ = 0;
struct lean_results_1 _res = {v___x_1145_, v_tag_1152_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___redArg___boxed(lean_object* v_mvarId_1157_, lean_object* v_val_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
lean_object* v_res_1161_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___redArg(v_mvarId_1157_, v_val_1158_, v___y_1159_);
v_res_1161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1161_, 0, _res.v0);
}
lean_dec(v___y_1159_);
return v_res_1161_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___redArg(lean_object* v_a_1162_, lean_object* v_as_1163_, size_t v_sz_1164_, size_t v_i_1165_, lean_object* v_b_1166_){
_start:
{
uint8_t v___x_1168_; 
v___x_1168_ = lean_usize_dec_lt(v_i_1165_, v_sz_1164_);
if (v___x_1168_ == 0)
{
uint8_t v_tag_1169_; 
v_tag_1169_ = 0;
struct lean_results_1 _res = {v_b_1166_, v_tag_1169_};
return _res;
}
else
{
lean_object* v_snd_1170_; lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1189_; 
v_snd_1170_ = lean_ctor_get(v_b_1166_, 1);
v_isSharedCheck_1189_ = !lean_is_exclusive(v_b_1166_);
if (v_isSharedCheck_1189_ == 0)
{
lean_object* v_unused_1190_; 
v_unused_1190_ = lean_ctor_get(v_b_1166_, 0);
lean_dec(v_unused_1190_);
v___x_1172_ = v_b_1166_;
v_isShared_1173_ = v_isSharedCheck_1189_;
goto v_resetjp_1171_;
}
else
{
lean_inc(v_snd_1170_);
lean_dec(v_b_1166_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1189_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v___x_1174_; lean_object* v_a_1176_; lean_object* v_a_1184_; 
v___x_1174_ = lean_box(0);
v_a_1184_ = lean_array_uget_borrowed(v_as_1163_, v_i_1165_);
if (!lean_is_scalar(v_a_1184_))
{
lean_object* v_val_1185_; lean_object* v___x_1186_; uint8_t v___x_1187_; 
v_val_1185_ = lean_ctor_get(v_a_1184_, 0);
v___x_1186_ = l_Lean_LocalDecl_fvarId(v_val_1185_);
v___x_1187_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_1186_, v_a_1162_);
if (v___x_1187_ == 0)
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_LocalContext_erase(v_snd_1170_, v___x_1186_);
lean_dec(v___x_1186_);
v_a_1176_ = v___x_1188_;
goto v___jp_1175_;
}
else
{
lean_dec(v___x_1186_);
v_a_1176_ = v_snd_1170_;
goto v___jp_1175_;
}
}
else
{
v_a_1176_ = v_snd_1170_;
goto v___jp_1175_;
}
v___jp_1175_:
{
lean_object* v___x_1178_; 
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 1, v_a_1176_);
lean_ctor_set(v___x_1172_, 0, v___x_1174_);
v___x_1178_ = v___x_1172_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1174_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_a_1176_);
v___x_1178_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
size_t v___x_1179_; size_t v___x_1180_; 
v___x_1179_ = ((size_t)1ULL);
v___x_1180_ = lean_usize_add(v_i_1165_, v___x_1179_);
v_i_1165_ = v___x_1180_;
v_b_1166_ = v___x_1178_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v_a_1191_, lean_object* v_as_1192_, lean_object* v_sz_1193_, lean_object* v_i_1194_, lean_object* v_b_1195_, lean_object* v___y_1196_){
_start:
{
size_t v_sz_boxed_1197_; size_t v_i_boxed_1198_; lean_object* v_res_1199_; 
v_sz_boxed_1197_ = lean_unbox_usize(v_sz_1193_);
lean_dec(v_sz_1193_);
v_i_boxed_1198_ = lean_unbox_usize(v_i_1194_);
lean_dec(v_i_1194_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___redArg(v_a_1191_, v_as_1192_, v_sz_boxed_1197_, v_i_boxed_1198_, v_b_1195_);
v_res_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1199_, 0, _res.v0);
}
lean_dec_ref(v_as_1192_);
lean_dec(v_a_1191_);
return v_res_1199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4(lean_object* v_a_1200_, lean_object* v_as_1201_, size_t v_sz_1202_, size_t v_i_1203_, lean_object* v_b_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_){
_start:
{
uint8_t v___x_1210_; 
v___x_1210_ = lean_usize_dec_lt(v_i_1203_, v_sz_1202_);
if (v___x_1210_ == 0)
{
uint8_t v_tag_1211_; 
v_tag_1211_ = 0;
struct lean_results_1 _res = {v_b_1204_, v_tag_1211_};
return _res;
}
else
{
lean_object* v_snd_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1231_; 
v_snd_1212_ = lean_ctor_get(v_b_1204_, 1);
v_isSharedCheck_1231_ = !lean_is_exclusive(v_b_1204_);
if (v_isSharedCheck_1231_ == 0)
{
lean_object* v_unused_1232_; 
v_unused_1232_ = lean_ctor_get(v_b_1204_, 0);
lean_dec(v_unused_1232_);
v___x_1214_ = v_b_1204_;
v_isShared_1215_ = v_isSharedCheck_1231_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_snd_1212_);
lean_dec(v_b_1204_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1231_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1216_; lean_object* v_a_1218_; lean_object* v_a_1226_; 
v___x_1216_ = lean_box(0);
v_a_1226_ = lean_array_uget_borrowed(v_as_1201_, v_i_1203_);
if (!lean_is_scalar(v_a_1226_))
{
lean_object* v_val_1227_; lean_object* v___x_1228_; uint8_t v___x_1229_; 
v_val_1227_ = lean_ctor_get(v_a_1226_, 0);
v___x_1228_ = l_Lean_LocalDecl_fvarId(v_val_1227_);
v___x_1229_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_1228_, v_a_1200_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; 
v___x_1230_ = l_Lean_LocalContext_erase(v_snd_1212_, v___x_1228_);
lean_dec(v___x_1228_);
v_a_1218_ = v___x_1230_;
goto v___jp_1217_;
}
else
{
lean_dec(v___x_1228_);
v_a_1218_ = v_snd_1212_;
goto v___jp_1217_;
}
}
else
{
v_a_1218_ = v_snd_1212_;
goto v___jp_1217_;
}
v___jp_1217_:
{
lean_object* v___x_1220_; 
if (v_isShared_1215_ == 0)
{
lean_ctor_set(v___x_1214_, 1, v_a_1218_);
lean_ctor_set(v___x_1214_, 0, v___x_1216_);
v___x_1220_ = v___x_1214_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v___x_1216_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_a_1218_);
v___x_1220_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
size_t v___x_1221_; size_t v___x_1222_; 
v___x_1221_ = ((size_t)1ULL);
v___x_1222_ = lean_usize_add(v_i_1203_, v___x_1221_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___redArg(v_a_1200_, v_as_1201_, v_sz_1202_, v___x_1222_, v___x_1220_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4___boxed(lean_object* v_a_1233_, lean_object* v_as_1234_, lean_object* v_sz_1235_, lean_object* v_i_1236_, lean_object* v_b_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
size_t v_sz_boxed_1243_; size_t v_i_boxed_1244_; lean_object* v_res_1245_; 
v_sz_boxed_1243_ = lean_unbox_usize(v_sz_1235_);
lean_dec(v_sz_1235_);
v_i_boxed_1244_ = lean_unbox_usize(v_i_1236_);
lean_dec(v_i_1236_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4(v_a_1233_, v_as_1234_, v_sz_boxed_1243_, v_i_boxed_1244_, v_b_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
v_res_1245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1245_, 0, _res.v0);
}
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec_ref(v_as_1234_);
lean_dec(v_a_1233_);
return v_res_1245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0(lean_object* v_init_1246_, lean_object* v_a_1247_, lean_object* v_n_1248_, lean_object* v_b_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
if (lean_ptr_tag(v_n_1248_) == 0)
{
lean_object* v_cs_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; size_t v_sz_1258_; size_t v___x_1259_; lean_object* v___y_1260_; uint8_t v___y_1261_; 
v_cs_1255_ = lean_ctor_get(v_n_1248_, 0);
v___x_1256_ = lean_box(0);
v___x_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1256_);
lean_ctor_set(v___x_1257_, 1, v_b_1249_);
v_sz_1258_ = lean_array_size(v_cs_1255_);
v___x_1259_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__3(v_init_1246_, v_a_1247_, v_cs_1255_, v_sz_1258_, v___x_1259_, v___x_1257_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_);
v___y_1260_ = _res.v0;
v___y_1261_ = _res.v1;
}
if (v___y_1261_ == 0)
{
lean_object* v_fst_1262_; 
v_fst_1262_ = lean_ctor_get(v___y_1260_, 0);
if (!lean_is_scalar(v_fst_1262_))
{
lean_object* v_val_1266_; uint8_t v_tag_1267_; 
lean_inc_ref(v_fst_1262_);
lean_dec(v___y_1260_);
v_val_1266_ = lean_ctor_get(v_fst_1262_, 0);
lean_inc(v_val_1266_);
lean_dec_ref_known(v_fst_1262_, 1);
v_tag_1267_ = 0;
struct lean_results_1 _res = {v_val_1266_, v_tag_1267_};
return _res;
}
else
{
lean_object* v_snd_1263_; lean_object* v___x_1264_; uint8_t v_tag_1265_; 
v_snd_1263_ = lean_ctor_get(v___y_1260_, 1);
lean_inc(v_snd_1263_);
lean_dec(v___y_1260_);
v___x_1264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1264_, 0, v_snd_1263_);
v_tag_1265_ = 0;
struct lean_results_1 _res = {v___x_1264_, v_tag_1265_};
return _res;
}
}
else
{
uint8_t v_tag_1268_; 
v_tag_1268_ = 1;
struct lean_results_1 _res = {v___y_1260_, v_tag_1268_};
return _res;
}
}
else
{
lean_object* v_vs_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; size_t v_sz_1272_; size_t v___x_1273_; lean_object* v___y_1274_; uint8_t v___y_1275_; 
v_vs_1269_ = lean_ctor_get(v_n_1248_, 0);
v___x_1270_ = lean_box(0);
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v_b_1249_);
v_sz_1272_ = lean_array_size(v_vs_1269_);
v___x_1273_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4(v_a_1247_, v_vs_1269_, v_sz_1272_, v___x_1273_, v___x_1271_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_);
v___y_1274_ = _res.v0;
v___y_1275_ = _res.v1;
}
if (v___y_1275_ == 0)
{
lean_object* v_fst_1276_; 
v_fst_1276_ = lean_ctor_get(v___y_1274_, 0);
if (!lean_is_scalar(v_fst_1276_))
{
lean_object* v_val_1280_; uint8_t v_tag_1281_; 
lean_inc_ref(v_fst_1276_);
lean_dec(v___y_1274_);
v_val_1280_ = lean_ctor_get(v_fst_1276_, 0);
lean_inc(v_val_1280_);
lean_dec_ref_known(v_fst_1276_, 1);
v_tag_1281_ = 0;
struct lean_results_1 _res = {v_val_1280_, v_tag_1281_};
return _res;
}
else
{
lean_object* v_snd_1277_; lean_object* v___x_1278_; uint8_t v_tag_1279_; 
v_snd_1277_ = lean_ctor_get(v___y_1274_, 1);
lean_inc(v_snd_1277_);
lean_dec(v___y_1274_);
v___x_1278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1278_, 0, v_snd_1277_);
v_tag_1279_ = 0;
struct lean_results_1 _res = {v___x_1278_, v_tag_1279_};
return _res;
}
}
else
{
uint8_t v_tag_1282_; 
v_tag_1282_ = 1;
struct lean_results_1 _res = {v___y_1274_, v_tag_1282_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__3(lean_object* v_init_1283_, lean_object* v_a_1284_, lean_object* v_as_1285_, size_t v_sz_1286_, size_t v_i_1287_, lean_object* v_b_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
uint8_t v___x_1294_; 
v___x_1294_ = lean_usize_dec_lt(v_i_1287_, v_sz_1286_);
if (v___x_1294_ == 0)
{
uint8_t v_tag_1295_; 
v_tag_1295_ = 0;
struct lean_results_1 _res = {v_b_1288_, v_tag_1295_};
return _res;
}
else
{
lean_object* v_snd_1296_; lean_object* v___x_1298_; uint8_t v_isShared_1299_; uint8_t v_isSharedCheck_1318_; 
v_snd_1296_ = lean_ctor_get(v_b_1288_, 1);
v_isSharedCheck_1318_ = !lean_is_exclusive(v_b_1288_);
if (v_isSharedCheck_1318_ == 0)
{
lean_object* v_unused_1319_; 
v_unused_1319_ = lean_ctor_get(v_b_1288_, 0);
lean_dec(v_unused_1319_);
v___x_1298_ = v_b_1288_;
v_isShared_1299_ = v_isSharedCheck_1318_;
goto v_resetjp_1297_;
}
else
{
lean_inc(v_snd_1296_);
lean_dec(v_b_1288_);
v___x_1298_ = lean_box(0);
v_isShared_1299_ = v_isSharedCheck_1318_;
goto v_resetjp_1297_;
}
v_resetjp_1297_:
{
lean_object* v___x_1300_; lean_object* v_a_1301_; lean_object* v___y_1302_; uint8_t v___y_1303_; 
v___x_1300_ = lean_box(0);
v_a_1301_ = lean_array_uget_borrowed(v_as_1285_, v_i_1287_);
lean_inc(v_snd_1296_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0(v_init_1283_, v_a_1284_, v_a_1301_, v_snd_1296_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_);
v___y_1302_ = _res.v0;
v___y_1303_ = _res.v1;
}
if (v___y_1303_ == 0)
{
if (lean_obj_tag(v___y_1302_) == 0)
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1304_, 0, v___y_1302_);
if (v_isShared_1299_ == 0)
{
lean_ctor_set(v___x_1298_, 0, v___x_1304_);
v___x_1306_ = v___x_1298_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v_snd_1296_);
v___x_1306_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
uint8_t v_tag_1307_; 
v_tag_1307_ = 0;
struct lean_results_1 _res = {v___x_1306_, v_tag_1307_};
return _res;
}
}
else
{
lean_object* v_a_1309_; lean_object* v___x_1311_; 
lean_dec(v_snd_1296_);
v_a_1309_ = lean_ctor_get(v___y_1302_, 0);
lean_inc(v_a_1309_);
lean_dec_ref_known(v___y_1302_, 1);
if (v_isShared_1299_ == 0)
{
lean_ctor_set(v___x_1298_, 1, v_a_1309_);
lean_ctor_set(v___x_1298_, 0, v___x_1300_);
v___x_1311_ = v___x_1298_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v___x_1300_);
lean_ctor_set(v_reuseFailAlloc_1316_, 1, v_a_1309_);
v___x_1311_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
size_t v___x_1312_; size_t v___x_1313_; 
v___x_1312_ = ((size_t)1ULL);
v___x_1313_ = lean_usize_add(v_i_1287_, v___x_1312_);
v_i_1287_ = v___x_1313_;
v_b_1288_ = v___x_1311_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1317_; 
lean_del_object(v___x_1298_);
lean_dec(v_snd_1296_);
v_tag_1317_ = 1;
struct lean_results_1 _res = {v___y_1302_, v_tag_1317_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__3___boxed(lean_object* v_init_1320_, lean_object* v_a_1321_, lean_object* v_as_1322_, lean_object* v_sz_1323_, lean_object* v_i_1324_, lean_object* v_b_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
size_t v_sz_boxed_1331_; size_t v_i_boxed_1332_; lean_object* v_res_1333_; 
v_sz_boxed_1331_ = lean_unbox_usize(v_sz_1323_);
lean_dec(v_sz_1323_);
v_i_boxed_1332_ = lean_unbox_usize(v_i_1324_);
lean_dec(v_i_1324_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__3(v_init_1320_, v_a_1321_, v_as_1322_, v_sz_boxed_1331_, v_i_boxed_1332_, v_b_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1333_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec_ref(v_as_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_init_1320_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0___boxed(lean_object* v_init_1334_, lean_object* v_a_1335_, lean_object* v_n_1336_, lean_object* v_b_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
lean_object* v_res_1343_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0(v_init_1334_, v_a_1335_, v_n_1336_, v_b_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_);
v_res_1343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1343_, 0, _res.v0);
}
lean_dec(v___y_1341_);
lean_dec_ref(v___y_1340_);
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1338_);
lean_dec_ref(v_n_1336_);
lean_dec(v_a_1335_);
lean_dec_ref(v_init_1334_);
return v_res_1343_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___redArg(lean_object* v_a_1344_, lean_object* v_as_1345_, size_t v_sz_1346_, size_t v_i_1347_, lean_object* v_b_1348_){
_start:
{
uint8_t v___x_1350_; 
v___x_1350_ = lean_usize_dec_lt(v_i_1347_, v_sz_1346_);
if (v___x_1350_ == 0)
{
uint8_t v_tag_1351_; 
v_tag_1351_ = 0;
struct lean_results_1 _res = {v_b_1348_, v_tag_1351_};
return _res;
}
else
{
lean_object* v_snd_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1371_; 
v_snd_1352_ = lean_ctor_get(v_b_1348_, 1);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_b_1348_);
if (v_isSharedCheck_1371_ == 0)
{
lean_object* v_unused_1372_; 
v_unused_1372_ = lean_ctor_get(v_b_1348_, 0);
lean_dec(v_unused_1372_);
v___x_1354_ = v_b_1348_;
v_isShared_1355_ = v_isSharedCheck_1371_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_snd_1352_);
lean_dec(v_b_1348_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1371_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1356_; lean_object* v_a_1358_; lean_object* v_a_1366_; 
v___x_1356_ = lean_box(0);
v_a_1366_ = lean_array_uget_borrowed(v_as_1345_, v_i_1347_);
if (!lean_is_scalar(v_a_1366_))
{
lean_object* v_val_1367_; lean_object* v___x_1368_; uint8_t v___x_1369_; 
v_val_1367_ = lean_ctor_get(v_a_1366_, 0);
v___x_1368_ = l_Lean_LocalDecl_fvarId(v_val_1367_);
v___x_1369_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_1368_, v_a_1344_);
if (v___x_1369_ == 0)
{
lean_object* v___x_1370_; 
v___x_1370_ = l_Lean_LocalContext_erase(v_snd_1352_, v___x_1368_);
lean_dec(v___x_1368_);
v_a_1358_ = v___x_1370_;
goto v___jp_1357_;
}
else
{
lean_dec(v___x_1368_);
v_a_1358_ = v_snd_1352_;
goto v___jp_1357_;
}
}
else
{
v_a_1358_ = v_snd_1352_;
goto v___jp_1357_;
}
v___jp_1357_:
{
lean_object* v___x_1360_; 
if (v_isShared_1355_ == 0)
{
lean_ctor_set(v___x_1354_, 1, v_a_1358_);
lean_ctor_set(v___x_1354_, 0, v___x_1356_);
v___x_1360_ = v___x_1354_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v___x_1356_);
lean_ctor_set(v_reuseFailAlloc_1365_, 1, v_a_1358_);
v___x_1360_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
size_t v___x_1361_; size_t v___x_1362_; 
v___x_1361_ = ((size_t)1ULL);
v___x_1362_ = lean_usize_add(v_i_1347_, v___x_1361_);
v_i_1347_ = v___x_1362_;
v_b_1348_ = v___x_1360_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___redArg___boxed(lean_object* v_a_1373_, lean_object* v_as_1374_, lean_object* v_sz_1375_, lean_object* v_i_1376_, lean_object* v_b_1377_, lean_object* v___y_1378_){
_start:
{
size_t v_sz_boxed_1379_; size_t v_i_boxed_1380_; lean_object* v_res_1381_; 
v_sz_boxed_1379_ = lean_unbox_usize(v_sz_1375_);
lean_dec(v_sz_1375_);
v_i_boxed_1380_ = lean_unbox_usize(v_i_1376_);
lean_dec(v_i_1376_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___redArg(v_a_1373_, v_as_1374_, v_sz_boxed_1379_, v_i_boxed_1380_, v_b_1377_);
v_res_1381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1381_, 0, _res.v0);
}
lean_dec_ref(v_as_1374_);
lean_dec(v_a_1373_);
return v_res_1381_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1(lean_object* v_a_1382_, lean_object* v_as_1383_, size_t v_sz_1384_, size_t v_i_1385_, lean_object* v_b_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
uint8_t v___x_1392_; 
v___x_1392_ = lean_usize_dec_lt(v_i_1385_, v_sz_1384_);
if (v___x_1392_ == 0)
{
uint8_t v_tag_1393_; 
v_tag_1393_ = 0;
struct lean_results_1 _res = {v_b_1386_, v_tag_1393_};
return _res;
}
else
{
lean_object* v_snd_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1413_; 
v_snd_1394_ = lean_ctor_get(v_b_1386_, 1);
v_isSharedCheck_1413_ = !lean_is_exclusive(v_b_1386_);
if (v_isSharedCheck_1413_ == 0)
{
lean_object* v_unused_1414_; 
v_unused_1414_ = lean_ctor_get(v_b_1386_, 0);
lean_dec(v_unused_1414_);
v___x_1396_ = v_b_1386_;
v_isShared_1397_ = v_isSharedCheck_1413_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_snd_1394_);
lean_dec(v_b_1386_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1413_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; lean_object* v_a_1400_; lean_object* v_a_1408_; 
v___x_1398_ = lean_box(0);
v_a_1408_ = lean_array_uget_borrowed(v_as_1383_, v_i_1385_);
if (!lean_is_scalar(v_a_1408_))
{
lean_object* v_val_1409_; lean_object* v___x_1410_; uint8_t v___x_1411_; 
v_val_1409_ = lean_ctor_get(v_a_1408_, 0);
v___x_1410_ = l_Lean_LocalDecl_fvarId(v_val_1409_);
v___x_1411_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_addUsedFVar_spec__3___redArg(v___x_1410_, v_a_1382_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1412_; 
v___x_1412_ = l_Lean_LocalContext_erase(v_snd_1394_, v___x_1410_);
lean_dec(v___x_1410_);
v_a_1400_ = v___x_1412_;
goto v___jp_1399_;
}
else
{
lean_dec(v___x_1410_);
v_a_1400_ = v_snd_1394_;
goto v___jp_1399_;
}
}
else
{
v_a_1400_ = v_snd_1394_;
goto v___jp_1399_;
}
v___jp_1399_:
{
lean_object* v___x_1402_; 
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 1, v_a_1400_);
lean_ctor_set(v___x_1396_, 0, v___x_1398_);
v___x_1402_ = v___x_1396_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1407_, 1, v_a_1400_);
v___x_1402_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
size_t v___x_1403_; size_t v___x_1404_; 
v___x_1403_ = ((size_t)1ULL);
v___x_1404_ = lean_usize_add(v_i_1385_, v___x_1403_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___redArg(v_a_1382_, v_as_1383_, v_sz_1384_, v___x_1404_, v___x_1402_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1___boxed(lean_object* v_a_1415_, lean_object* v_as_1416_, lean_object* v_sz_1417_, lean_object* v_i_1418_, lean_object* v_b_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
size_t v_sz_boxed_1425_; size_t v_i_boxed_1426_; lean_object* v_res_1427_; 
v_sz_boxed_1425_ = lean_unbox_usize(v_sz_1417_);
lean_dec(v_sz_1417_);
v_i_boxed_1426_ = lean_unbox_usize(v_i_1418_);
lean_dec(v_i_1418_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1(v_a_1415_, v_as_1416_, v_sz_boxed_1425_, v_i_boxed_1426_, v_b_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v_res_1427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1427_, 0, _res.v0);
}
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec_ref(v_as_1416_);
lean_dec(v_a_1415_);
return v_res_1427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0(lean_object* v_a_1428_, lean_object* v_t_1429_, lean_object* v_init_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
lean_object* v_root_1436_; lean_object* v_tail_1437_; lean_object* v___y_1438_; uint8_t v___y_1439_; 
v_root_1436_ = lean_ctor_get(v_t_1429_, 0);
v_tail_1437_ = lean_ctor_get(v_t_1429_, 1);
lean_inc_ref(v_init_1430_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0(v_init_1430_, v_a_1428_, v_root_1436_, v_init_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v___y_1438_ = _res.v0;
v___y_1439_ = _res.v1;
}
lean_dec_ref(v_init_1430_);
if (v___y_1439_ == 0)
{
if (lean_obj_tag(v___y_1438_) == 0)
{
lean_object* v_a_1440_; uint8_t v_tag_1441_; 
v_a_1440_ = lean_ctor_get(v___y_1438_, 0);
lean_inc(v_a_1440_);
lean_dec_ref_known(v___y_1438_, 1);
v_tag_1441_ = 0;
struct lean_results_1 _res = {v_a_1440_, v_tag_1441_};
return _res;
}
else
{
lean_object* v_a_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; size_t v_sz_1445_; size_t v___x_1446_; lean_object* v___y_1447_; uint8_t v___y_1448_; 
v_a_1442_ = lean_ctor_get(v___y_1438_, 0);
lean_inc(v_a_1442_);
lean_dec_ref_known(v___y_1438_, 1);
v___x_1443_ = lean_box(0);
v___x_1444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1444_, 0, v___x_1443_);
lean_ctor_set(v___x_1444_, 1, v_a_1442_);
v_sz_1445_ = lean_array_size(v_tail_1437_);
v___x_1446_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1(v_a_1428_, v_tail_1437_, v_sz_1445_, v___x_1446_, v___x_1444_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v___y_1447_ = _res.v0;
v___y_1448_ = _res.v1;
}
if (v___y_1448_ == 0)
{
lean_object* v_fst_1449_; 
v_fst_1449_ = lean_ctor_get(v___y_1447_, 0);
if (!lean_is_scalar(v_fst_1449_))
{
lean_object* v_val_1452_; uint8_t v_tag_1453_; 
lean_inc_ref(v_fst_1449_);
lean_dec(v___y_1447_);
v_val_1452_ = lean_ctor_get(v_fst_1449_, 0);
lean_inc(v_val_1452_);
lean_dec_ref_known(v_fst_1449_, 1);
v_tag_1453_ = 0;
struct lean_results_1 _res = {v_val_1452_, v_tag_1453_};
return _res;
}
else
{
lean_object* v_snd_1450_; uint8_t v_tag_1451_; 
v_snd_1450_ = lean_ctor_get(v___y_1447_, 1);
lean_inc(v_snd_1450_);
lean_dec(v___y_1447_);
v_tag_1451_ = 0;
struct lean_results_1 _res = {v_snd_1450_, v_tag_1451_};
return _res;
}
}
else
{
uint8_t v_tag_1454_; 
v_tag_1454_ = 1;
struct lean_results_1 _res = {v___y_1447_, v_tag_1454_};
return _res;
}
}
}
else
{
uint8_t v_tag_1455_; 
v_tag_1455_ = 1;
struct lean_results_1 _res = {v___y_1438_, v_tag_1455_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0___boxed(lean_object* v_a_1456_, lean_object* v_t_1457_, lean_object* v_init_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0(v_a_1456_, v_t_1457_, v_init_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
lean_dec_ref(v_t_1457_);
lean_dec(v_a_1456_);
return v_res_1464_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0(lean_object* v_mvarId_1467_, lean_object* v___x_1468_, lean_object* v___x_1469_, lean_object* v_toPreserve_1470_, uint8_t v_indirectProps_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_){
_start:
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
lean_inc(v_mvarId_1467_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1467_, v___x_1468_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
uint8_t v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___y_1483_; uint8_t v___y_1484_; 
lean_dec(v___y_1477_);
v___x_1479_ = 0;
v___x_1480_ = lean_box(v___x_1479_);
v___x_1481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
lean_ctor_set(v___x_1481_, 1, v___x_1469_);
v___x_1482_ = lean_st_mk_ref(v___x_1481_);
lean_inc(v_mvarId_1467_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_collectUsed(v_mvarId_1467_, v_toPreserve_1470_, v_indirectProps_1471_, v___x_1482_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
lean_object* v___x_1485_; lean_object* v_lctx_1486_; lean_object* v_localInstances_1487_; lean_object* v_decls_1488_; lean_object* v___y_1489_; uint8_t v___y_1490_; 
v___x_1485_ = lean_st_ref_get(v___x_1482_);
lean_dec(v___x_1482_);
lean_dec(v___x_1485_);
v_lctx_1486_ = lean_ctor_get(v___y_1472_, 2);
v_localInstances_1487_ = lean_ctor_get(v___y_1472_, 3);
v_decls_1488_ = lean_ctor_get(v_lctx_1486_, 1);
lean_inc_ref(v_lctx_1486_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0(v___y_1483_, v_decls_1488_, v_lctx_1486_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v___y_1489_ = _res.v0;
v___y_1490_ = _res.v1;
}
if (v___y_1490_ == 0)
{
lean_object* v___x_1491_; lean_object* v___y_1493_; lean_object* v___x_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; 
v___x_1491_ = lean_unsigned_to_nat(0u);
v___x_1510_ = lean_array_get_size(v_localInstances_1487_);
v___x_1511_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0___closed__0));
v___x_1512_ = lean_nat_dec_lt(v___x_1491_, v___x_1510_);
if (v___x_1512_ == 0)
{
lean_dec(v___y_1483_);
v___y_1493_ = v___x_1511_;
goto v___jp_1492_;
}
else
{
size_t v___x_1513_; size_t v___x_1514_; lean_object* v___x_1515_; 
v___x_1513_ = ((size_t)0ULL);
v___x_1514_ = lean_usize_of_nat(v___x_1510_);
v___x_1515_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__3(v___y_1483_, v_localInstances_1487_, v___x_1513_, v___x_1514_, v___x_1511_);
lean_dec(v___y_1483_);
v___y_1493_ = v___x_1515_;
goto v___jp_1492_;
}
v___jp_1492_:
{
lean_object* v___y_1494_; uint8_t v___y_1495_; 
lean_inc(v_mvarId_1467_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1467_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v___y_1494_ = _res.v0;
v___y_1495_ = _res.v1;
}
if (v___y_1495_ == 0)
{
lean_object* v___y_1496_; uint8_t v___y_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__1___redArg(v___y_1494_, v___y_1473_);
v___y_1496_ = _res.v0;
v___y_1497_ = _res.v1;
}
lean_inc(v_mvarId_1467_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_1467_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
if (v___y_1499_ == 0)
{
uint8_t v___x_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; 
v___x_1500_ = 2;
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___y_1489_, v___y_1493_, v___y_1496_, v___x_1500_, v___y_1498_, v___x_1491_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
lean_dec_ref(v___y_1472_);
if (v___y_1502_ == 0)
{
lean_object* v___y_1503_; uint8_t v___y_1504_; lean_object* v___x_1505_; uint8_t v_tag_1506_; 
lean_inc(v___y_1501_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___redArg(v_mvarId_1467_, v___y_1501_, v___y_1473_);
v___y_1503_ = _res.v0;
v___y_1504_ = _res.v1;
}
lean_dec(v___y_1503_);
v___x_1505_ = l_Lean_Expr_mvarId_x21(v___y_1501_);
lean_dec(v___y_1501_);
v_tag_1506_ = 0;
struct lean_results_1 _res = {v___x_1505_, v_tag_1506_};
return _res;
}
else
{
uint8_t v_tag_1507_; 
lean_dec(v_mvarId_1467_);
v_tag_1507_ = 1;
struct lean_results_1 _res = {v___y_1501_, v_tag_1507_};
return _res;
}
}
else
{
uint8_t v_tag_1508_; 
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1493_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1472_);
lean_dec(v_mvarId_1467_);
v_tag_1508_ = 1;
struct lean_results_1 _res = {v___y_1498_, v_tag_1508_};
return _res;
}
}
else
{
uint8_t v_tag_1509_; 
lean_dec_ref(v___y_1493_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1472_);
lean_dec(v_mvarId_1467_);
v_tag_1509_ = 1;
struct lean_results_1 _res = {v___y_1494_, v_tag_1509_};
return _res;
}
}
}
else
{
uint8_t v_tag_1516_; 
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1472_);
lean_dec(v_mvarId_1467_);
v_tag_1516_ = 1;
struct lean_results_1 _res = {v___y_1489_, v_tag_1516_};
return _res;
}
}
else
{
uint8_t v_tag_1517_; 
lean_dec(v___x_1482_);
lean_dec_ref(v___y_1472_);
lean_dec(v_mvarId_1467_);
v_tag_1517_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1517_};
return _res;
}
}
else
{
uint8_t v_tag_1518_; 
lean_dec_ref(v___y_1472_);
lean_dec(v___x_1469_);
lean_dec(v_mvarId_1467_);
v_tag_1518_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1518_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0___boxed(lean_object* v_mvarId_1519_, lean_object* v___x_1520_, lean_object* v___x_1521_, lean_object* v_toPreserve_1522_, lean_object* v_indirectProps_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
uint8_t v_indirectProps_boxed_1529_; lean_object* v_res_1530_; 
v_indirectProps_boxed_1529_ = lean_unbox(v_indirectProps_1523_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0(v_mvarId_1519_, v___x_1520_, v___x_1521_, v_toPreserve_1522_, v_indirectProps_boxed_1529_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v_res_1530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1530_, 0, _res.v0);
}
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v_toPreserve_1522_);
return v_res_1530_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(lean_object* v_mvarId_1534_, lean_object* v_toPreserve_1535_, uint8_t v_indirectProps_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_){
_start:
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___f_1545_; 
v___x_1542_ = lean_box(1);
v___x_1543_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___closed__1));
v___x_1544_ = lean_box(v_indirectProps_1536_);
lean_inc(v_mvarId_1534_);
v___f_1545_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___lam__0___boxed), 10, 5);
lean_closure_set(v___f_1545_, 0, v_mvarId_1534_);
lean_closure_set(v___f_1545_, 1, v___x_1543_);
lean_closure_set(v___f_1545_, 2, v___x_1542_);
lean_closure_set(v___f_1545_, 3, v_toPreserve_1535_);
lean_closure_set(v___f_1545_, 4, v___x_1544_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__4___redArg(v_mvarId_1534_, v___f_1545_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore___boxed(lean_object* v_mvarId_1548_, lean_object* v_toPreserve_1549_, lean_object* v_indirectProps_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_){
_start:
{
uint8_t v_indirectProps_boxed_1556_; lean_object* v_res_1557_; 
v_indirectProps_boxed_1556_ = lean_unbox(v_indirectProps_1550_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(v_mvarId_1548_, v_toPreserve_1549_, v_indirectProps_boxed_1556_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v_a_1554_);
lean_dec_ref(v_a_1553_);
lean_dec(v_a_1552_);
lean_dec_ref(v_a_1551_);
return v_res_1557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2(lean_object* v_mvarId_1558_, lean_object* v_val_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___redArg(v_mvarId_1558_, v_val_1559_, v___y_1561_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2___boxed(lean_object* v_mvarId_1567_, lean_object* v_val_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v_res_1574_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2(v_mvarId_1567_, v_val_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
lean_dec(v___y_1572_);
lean_dec_ref(v___y_1571_);
lean_dec(v___y_1570_);
lean_dec_ref(v___y_1569_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4(lean_object* v_00_u03b2_1575_, lean_object* v_x_1576_, lean_object* v_x_1577_, lean_object* v_x_1578_){
_start:
{
lean_object* v___x_1579_; 
v___x_1579_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4___redArg(v_x_1576_, v_x_1577_, v_x_1578_);
return v___x_1579_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6(lean_object* v_a_1580_, lean_object* v_as_1581_, size_t v_sz_1582_, size_t v_i_1583_, lean_object* v_b_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___redArg(v_a_1580_, v_as_1581_, v_sz_1582_, v_i_1583_, v_b_1584_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6___boxed(lean_object* v_a_1592_, lean_object* v_as_1593_, lean_object* v_sz_1594_, lean_object* v_i_1595_, lean_object* v_b_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
size_t v_sz_boxed_1602_; size_t v_i_boxed_1603_; lean_object* v_res_1604_; 
v_sz_boxed_1602_ = lean_unbox_usize(v_sz_1594_);
lean_dec(v_sz_1594_);
v_i_boxed_1603_ = lean_unbox_usize(v_i_1595_);
lean_dec(v_i_1595_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__1_spec__6(v_a_1592_, v_as_1593_, v_sz_boxed_1602_, v_i_boxed_1603_, v_b_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_);
v_res_1604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1604_, 0, _res.v0);
}
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec(v___y_1598_);
lean_dec_ref(v___y_1597_);
lean_dec_ref(v_as_1593_);
lean_dec(v_a_1592_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9(lean_object* v_00_u03b2_1605_, lean_object* v_x_1606_, size_t v_x_1607_, size_t v_x_1608_, lean_object* v_x_1609_, lean_object* v_x_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___redArg(v_x_1606_, v_x_1607_, v_x_1608_, v_x_1609_, v_x_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9___boxed(lean_object* v_00_u03b2_1612_, lean_object* v_x_1613_, lean_object* v_x_1614_, lean_object* v_x_1615_, lean_object* v_x_1616_, lean_object* v_x_1617_){
_start:
{
size_t v_x_6953__boxed_1618_; size_t v_x_6954__boxed_1619_; lean_object* v_res_1620_; 
v_x_6953__boxed_1618_ = lean_unbox_usize(v_x_1614_);
lean_dec(v_x_1614_);
v_x_6954__boxed_1619_ = lean_unbox_usize(v_x_1615_);
lean_dec(v_x_1615_);
v_res_1620_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9(v_00_u03b2_1612_, v_x_1613_, v_x_6953__boxed_1618_, v_x_6954__boxed_1619_, v_x_1616_, v_x_1617_);
return v_res_1620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7(lean_object* v_a_1621_, lean_object* v_as_1622_, size_t v_sz_1623_, size_t v_i_1624_, lean_object* v_b_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___redArg(v_a_1621_, v_as_1622_, v_sz_1623_, v_i_1624_, v_b_1625_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_a_1633_, lean_object* v_as_1634_, lean_object* v_sz_1635_, lean_object* v_i_1636_, lean_object* v_b_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_){
_start:
{
size_t v_sz_boxed_1643_; size_t v_i_boxed_1644_; lean_object* v_res_1645_; 
v_sz_boxed_1643_ = lean_unbox_usize(v_sz_1635_);
lean_dec(v_sz_1635_);
v_i_boxed_1644_ = lean_unbox_usize(v_i_1636_);
lean_dec(v_i_1636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__0_spec__0_spec__4_spec__7(v_a_1633_, v_as_1634_, v_sz_boxed_1643_, v_i_boxed_1644_, v_b_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_);
v_res_1645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1645_, 0, _res.v0);
}
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec_ref(v_as_1634_);
lean_dec(v_a_1633_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12(lean_object* v_00_u03b2_1646_, lean_object* v_n_1647_, lean_object* v_k_1648_, lean_object* v_v_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12___redArg(v_n_1647_, v_k_1648_, v_v_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13(lean_object* v_00_u03b2_1651_, size_t v_depth_1652_, lean_object* v_keys_1653_, lean_object* v_vals_1654_, lean_object* v_heq_1655_, lean_object* v_i_1656_, lean_object* v_entries_1657_){
_start:
{
lean_object* v___x_1658_; 
v___x_1658_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___redArg(v_depth_1652_, v_keys_1653_, v_vals_1654_, v_i_1656_, v_entries_1657_);
return v___x_1658_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13___boxed(lean_object* v_00_u03b2_1659_, lean_object* v_depth_1660_, lean_object* v_keys_1661_, lean_object* v_vals_1662_, lean_object* v_heq_1663_, lean_object* v_i_1664_, lean_object* v_entries_1665_){
_start:
{
size_t v_depth_boxed_1666_; lean_object* v_res_1667_; 
v_depth_boxed_1666_ = lean_unbox_usize(v_depth_1660_);
lean_dec(v_depth_1660_);
v_res_1667_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__13(v_00_u03b2_1659_, v_depth_boxed_1666_, v_keys_1661_, v_vals_1662_, v_heq_1663_, v_i_1664_, v_entries_1665_);
lean_dec_ref(v_vals_1662_);
lean_dec_ref(v_keys_1661_);
return v_res_1667_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12_spec__13(lean_object* v_00_u03b2_1668_, lean_object* v_x_1669_, lean_object* v_x_1670_, lean_object* v_x_1671_, lean_object* v_x_1672_){
_start:
{
lean_object* v___x_1673_; 
v___x_1673_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore_spec__2_spec__4_spec__9_spec__12_spec__13___redArg(v_x_1669_, v_x_1670_, v_x_1671_, v_x_1672_);
return v___x_1673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_cleanup(lean_object* v_mvarId_1674_, lean_object* v_toPreserve_1675_, uint8_t v_indirectProps_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_){
_start:
{
return l___private_Lean_Meta_Tactic_Cleanup_0__Lean_Meta_cleanupCore(v_mvarId_1674_, v_toPreserve_1675_, v_indirectProps_1676_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_cleanup___boxed(lean_object* v_mvarId_1684_, lean_object* v_toPreserve_1685_, lean_object* v_indirectProps_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_){
_start:
{
uint8_t v_indirectProps_boxed_1692_; lean_object* v_res_1693_; 
v_indirectProps_boxed_1692_ = lean_unbox(v_indirectProps_1686_);
{
struct lean_results_1 _res = l_Lean_MVarId_cleanup(v_mvarId_1684_, v_toPreserve_1685_, v_indirectProps_boxed_1692_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_);
v_res_1693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1693_, 0, _res.v0);
}
lean_dec(v_a_1690_);
lean_dec_ref(v_a_1689_);
lean_dec(v_a_1688_);
lean_dec_ref(v_a_1687_);
return v_res_1693_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CollectFVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_CollectFVars(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Cleanup(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Cleanup(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Cleanup(builtin);
}
#ifdef __cplusplus
}
#endif
