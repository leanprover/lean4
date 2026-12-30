// Lean compiler output
// Module: Lean.Meta.CollectMVars
// Imports: public import Lean.Util.CollectMVars public import Lean.Meta.Basic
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
lean_object* lean_st_ref_get(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
extern lean_object* l_Lean_CollectMVars_State_empty;
lean_object* lean_st_mk_ref(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Expr_collectMVars(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_collectMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_collectMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getMVarsNoDelayed_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getMVarsNoDelayed_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_getMVarsNoDelayed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_getMVarsNoDelayed___closed__0 = (const lean_object*)&l_Lean_Meta_getMVarsNoDelayed___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMVarsNoDelayed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMVarsNoDelayed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_collectMVarsAtDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_collectMVarsAtDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMVarsAtDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getMVarsAtDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_CollectMVars_0__addMVars___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CollectMVars_0__addMVars___closed__0;
static lean_once_cell_t l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectMVars_0__addMVars(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__11(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12_spec__15(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8_spec__14(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectMVars_0__go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectMVars_0__addMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectMVars_0__go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getMVarDependencies(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getMVarDependencies___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_getMVarDependencies(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getMVarDependencies___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___redArg(lean_object* v_e_1_, lean_object* v___y_2_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = l_Lean_Expr_hasMVar(v_e_1_);
if (v___x_4_ == 0)
{
uint8_t v_tag_5_; 
v_tag_5_ = 0;
struct lean_results_1 _res = {v_e_1_, v_tag_5_};
return _res;
}
else
{
lean_object* v___x_6_; lean_object* v_mctx_7_; lean_object* v___x_8_; lean_object* v_fst_9_; lean_object* v_snd_10_; lean_object* v___x_11_; lean_object* v_cache_12_; lean_object* v_zetaDeltaFVarIds_13_; lean_object* v_postponed_14_; lean_object* v_diag_15_; lean_object* v___x_17_; uint8_t v_isShared_18_; uint8_t v_isSharedCheck_24_; 
v___x_6_ = lean_st_ref_get(v___y_2_);
v_mctx_7_ = lean_ctor_get(v___x_6_, 0);
lean_inc_ref(v_mctx_7_);
lean_dec(v___x_6_);
v___x_8_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1_, v_mctx_7_);
v_fst_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_fst_9_);
v_snd_10_ = lean_ctor_get(v___x_8_, 1);
lean_inc(v_snd_10_);
lean_dec_ref(v___x_8_);
v___x_11_ = lean_st_ref_take(v___y_2_);
v_cache_12_ = lean_ctor_get(v___x_11_, 1);
v_zetaDeltaFVarIds_13_ = lean_ctor_get(v___x_11_, 2);
v_postponed_14_ = lean_ctor_get(v___x_11_, 3);
v_diag_15_ = lean_ctor_get(v___x_11_, 4);
v_isSharedCheck_24_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_24_ == 0)
{
lean_object* v_unused_25_; 
v_unused_25_ = lean_ctor_get(v___x_11_, 0);
lean_dec(v_unused_25_);
v___x_17_ = v___x_11_;
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
else
{
lean_inc(v_diag_15_);
lean_inc(v_postponed_14_);
lean_inc(v_zetaDeltaFVarIds_13_);
lean_inc(v_cache_12_);
lean_dec(v___x_11_);
v___x_17_ = lean_box(0);
v_isShared_18_ = v_isSharedCheck_24_;
goto v_resetjp_16_;
}
v_resetjp_16_:
{
lean_object* v___x_20_; 
if (v_isShared_18_ == 0)
{
lean_ctor_set(v___x_17_, 0, v_snd_10_);
v___x_20_ = v___x_17_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_23_; 
v_reuseFailAlloc_23_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_23_, 0, v_snd_10_);
lean_ctor_set(v_reuseFailAlloc_23_, 1, v_cache_12_);
lean_ctor_set(v_reuseFailAlloc_23_, 2, v_zetaDeltaFVarIds_13_);
lean_ctor_set(v_reuseFailAlloc_23_, 3, v_postponed_14_);
lean_ctor_set(v_reuseFailAlloc_23_, 4, v_diag_15_);
v___x_20_ = v_reuseFailAlloc_23_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
lean_object* v___x_21_; uint8_t v_tag_22_; 
v___x_21_ = lean_st_ref_put(v___y_2_, v___x_20_);
v_tag_22_ = 0;
struct lean_results_1 _res = {v_fst_9_, v_tag_22_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___redArg___boxed(lean_object* v_e_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___redArg(v_e_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0(lean_object* v_e_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___redArg(v_e_30_, v___y_33_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___boxed(lean_object* v_e_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0(v_e_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___redArg(lean_object* v_mvarId_47_, lean_object* v___y_48_){
_start:
{
lean_object* v___x_50_; lean_object* v_mctx_51_; lean_object* v___x_52_; uint8_t v_tag_53_; 
v___x_50_ = lean_st_ref_get(v___y_48_);
v_mctx_51_ = lean_ctor_get(v___x_50_, 0);
lean_inc_ref(v_mctx_51_);
lean_dec(v___x_50_);
v___x_52_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_51_, v_mvarId_47_);
lean_dec_ref(v_mctx_51_);
v_tag_53_ = 0;
struct lean_results_1 _res = {v___x_52_, v_tag_53_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___redArg___boxed(lean_object* v_mvarId_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___redArg(v_mvarId_54_, v___y_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v___y_55_);
lean_dec(v_mvarId_54_);
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1(lean_object* v_mvarId_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___redArg(v_mvarId_58_, v___y_61_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___boxed(lean_object* v_mvarId_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1(v_mvarId_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec(v_mvarId_67_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_collectMVars(lean_object* v_e_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___y_82_; uint8_t v___y_83_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_collectMVars_spec__0___redArg(v_e_75_, v_a_78_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
lean_object* v___x_84_; lean_object* v_result_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v_result_89_; lean_object* v_lower_91_; lean_object* v_upper_92_; lean_object* v___x_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_84_ = lean_st_ref_get(v_a_76_);
v_result_85_ = lean_ctor_get(v___x_84_, 2);
v___x_86_ = lean_array_get_size(v_result_85_);
v___x_87_ = l_Lean_Expr_collectMVars(v___x_84_, v___y_82_);
lean_inc_ref(v___x_87_);
v___x_88_ = lean_st_ref_swap(v_a_76_, v___x_87_);
lean_dec(v___x_88_);
v_result_89_ = lean_ctor_get(v___x_87_, 2);
lean_inc_ref(v_result_89_);
lean_dec_ref(v___x_87_);
v___x_98_ = lean_unsigned_to_nat(0u);
v___x_99_ = lean_array_get_size(v_result_89_);
v___x_100_ = lean_nat_dec_le(v___x_86_, v___x_98_);
if (v___x_100_ == 0)
{
v_lower_91_ = v___x_86_;
v_upper_92_ = v___x_99_;
goto v___jp_90_;
}
else
{
v_lower_91_ = v___x_98_;
v_upper_92_ = v___x_99_;
goto v___jp_90_;
}
v___jp_90_:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___y_95_; uint8_t v___y_96_; 
v___x_93_ = l_Array_toSubarray___redArg(v_result_89_, v_lower_91_, v_upper_92_);
v___x_94_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___redArg(v___x_93_, v___x_94_, v_a_76_, v_a_77_, v_a_78_, v_a_79_, v_a_80_);
v___y_95_ = _res.v0;
v___y_96_ = _res.v1;
}
if (v___y_96_ == 0)
{
uint8_t v_tag_97_; 
lean_dec(v___y_95_);
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_94_, v_tag_97_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_95_, v___y_96_};
return _res;
}
}
}
else
{
uint8_t v_tag_101_; 
v_tag_101_ = 1;
struct lean_results_1 _res = {v___y_82_, v_tag_101_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___redArg(lean_object* v_a_102_, lean_object* v_b_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v_array_110_; lean_object* v_start_111_; lean_object* v_stop_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_137_; 
v_array_110_ = lean_ctor_get(v_a_102_, 0);
v_start_111_ = lean_ctor_get(v_a_102_, 1);
v_stop_112_ = lean_ctor_get(v_a_102_, 2);
v_isSharedCheck_137_ = !lean_is_exclusive(v_a_102_);
if (v_isSharedCheck_137_ == 0)
{
v___x_114_ = v_a_102_;
v_isShared_115_ = v_isSharedCheck_137_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_stop_112_);
lean_inc(v_start_111_);
lean_inc(v_array_110_);
lean_dec(v_a_102_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_137_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
uint8_t v___x_116_; 
v___x_116_ = lean_nat_dec_lt(v_start_111_, v_stop_112_);
if (v___x_116_ == 0)
{
uint8_t v_tag_117_; 
lean_del_object(v___x_114_);
lean_dec(v_stop_112_);
lean_dec(v_start_111_);
lean_dec_ref(v_array_110_);
v_tag_117_ = 0;
struct lean_results_1 _res = {v_b_103_, v_tag_117_};
return _res;
}
else
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_122_; 
v___x_118_ = lean_box(0);
v___x_119_ = lean_unsigned_to_nat(1u);
v___x_120_ = lean_nat_add(v_start_111_, v___x_119_);
lean_inc_ref(v_array_110_);
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 1, v___x_120_);
v___x_122_ = v___x_114_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_array_110_);
lean_ctor_set(v_reuseFailAlloc_136_, 1, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_136_, 2, v_stop_112_);
v___x_122_ = v_reuseFailAlloc_136_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
lean_object* v___x_123_; lean_object* v___y_124_; uint8_t v___y_125_; 
v___x_123_ = lean_array_fget(v_array_110_, v_start_111_);
lean_dec(v_start_111_);
lean_dec_ref(v_array_110_);
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00Lean_Meta_collectMVars_spec__1___redArg(v___x_123_, v___y_106_);
v___y_124_ = _res.v0;
v___y_125_ = _res.v1;
}
lean_dec(v___x_123_);
if (v___y_125_ == 0)
{
if (!lean_is_scalar(v___y_124_))
{
lean_object* v_val_128_; lean_object* v_mvarIdPending_129_; lean_object* v___x_130_; lean_object* v___y_131_; uint8_t v___y_132_; 
v_val_128_ = lean_ctor_get(v___y_124_, 0);
lean_inc(v_val_128_);
lean_dec_ref_known(v___y_124_, 1);
v_mvarIdPending_129_ = lean_ctor_get(v_val_128_, 1);
lean_inc(v_mvarIdPending_129_);
lean_dec(v_val_128_);
v___x_130_ = l_Lean_mkMVar(v_mvarIdPending_129_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v___x_130_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v___y_131_ = _res.v0;
v___y_132_ = _res.v1;
}
if (v___y_132_ == 0)
{
lean_dec(v___y_131_);
v_a_102_ = v___x_122_;
v_b_103_ = v___x_118_;
goto _start;
}
else
{
lean_dec_ref(v___x_122_);
struct lean_results_1 _res = {v___y_131_, v___y_132_};
return _res;
}
}
else
{
v_a_102_ = v___x_122_;
v_b_103_ = v___x_118_;
goto _start;
}
}
else
{
uint8_t v_tag_135_; 
lean_dec_ref(v___x_122_);
v_tag_135_ = 1;
struct lean_results_1 _res = {v___y_124_, v_tag_135_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___redArg___boxed(lean_object* v_a_138_, lean_object* v_b_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___redArg(v_a_138_, v_b_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_144_);
lean_dec_ref(v___y_143_);
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
lean_dec(v___y_140_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_collectMVars___boxed(lean_object* v_e_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_res_154_; 
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v_e_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_);
v_res_154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_154_, 0, _res.v0);
}
lean_dec(v_a_152_);
lean_dec_ref(v_a_151_);
lean_dec(v_a_150_);
lean_dec_ref(v_a_149_);
lean_dec(v_a_148_);
return v_res_154_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2(lean_object* v_inst_155_, lean_object* v_R_156_, lean_object* v_a_157_, lean_object* v_b_158_, lean_object* v_c_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___redArg(v_a_157_, v_b_158_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2___boxed(lean_object* v_inst_168_, lean_object* v_R_169_, lean_object* v_a_170_, lean_object* v_b_171_, lean_object* v_c_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_collectMVars_spec__2(v_inst_168_, v_R_169_, v_a_170_, v_b_171_, v_c_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
lean_dec(v___y_173_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMVars(lean_object* v_e_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___y_188_; uint8_t v___y_189_; 
v___x_186_ = l_Lean_CollectMVars_State_empty;
v___x_187_ = lean_st_mk_ref(v___x_186_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v_e_180_, v___x_187_, v_a_181_, v_a_182_, v_a_183_, v_a_184_);
v___y_188_ = _res.v0;
v___y_189_ = _res.v1;
}
if (v___y_189_ == 0)
{
lean_object* v___x_190_; lean_object* v_result_191_; uint8_t v_tag_192_; 
lean_dec(v___y_188_);
v___x_190_ = lean_st_ref_get(v___x_187_);
lean_dec(v___x_187_);
v_result_191_ = lean_ctor_get(v___x_190_, 2);
lean_inc_ref(v_result_191_);
lean_dec(v___x_190_);
v_tag_192_ = 0;
struct lean_results_1 _res = {v_result_191_, v_tag_192_};
return _res;
}
else
{
uint8_t v_tag_193_; 
lean_dec(v___x_187_);
v_tag_193_ = 1;
struct lean_results_1 _res = {v___y_188_, v_tag_193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMVars___boxed(lean_object* v_e_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v_e_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
return v_res_200_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_keys_201_, lean_object* v_k_202_, uint8_t v_miss_203_, size_t v_i_204_){
_start:
{
size_t v___x_205_; uint8_t v___x_206_; 
v___x_205_ = lean_array_size(v_keys_201_);
v___x_206_ = lean_usize_dec_lt(v_i_204_, v___x_205_);
if (v___x_206_ == 0)
{
return v_miss_203_;
}
else
{
lean_object* v_key_207_; uint8_t v___x_208_; 
v_key_207_ = lean_array_uget_borrowed(v_keys_201_, v_i_204_);
v___x_208_ = l_Lean_instBEqMVarId_beq(v_k_202_, v_key_207_);
if (v___x_208_ == 0)
{
size_t v___x_209_; size_t v___x_210_; 
v___x_209_ = ((size_t)1ULL);
v___x_210_ = lean_usize_add(v_i_204_, v___x_209_);
v_i_204_ = v___x_210_;
goto _start;
}
else
{
return v___x_208_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_keys_212_, lean_object* v_k_213_, lean_object* v_miss_214_, lean_object* v_i_215_){
_start:
{
uint8_t v_miss_boxed_216_; size_t v_i_boxed_217_; uint8_t v_res_218_; lean_object* v_r_219_; 
v_miss_boxed_216_ = lean_unbox(v_miss_214_);
v_i_boxed_217_ = lean_unbox_usize(v_i_215_);
lean_dec(v_i_215_);
v_res_218_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_212_, v_k_213_, v_miss_boxed_216_, v_i_boxed_217_);
lean_dec(v_k_213_);
lean_dec_ref(v_keys_212_);
v_r_219_ = lean_box(v_res_218_);
return v_r_219_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___redArg(lean_object* v_x_220_, size_t v_x_221_, lean_object* v_x_222_){
_start:
{
if (lean_ptr_tag(v_x_220_) == 0)
{
lean_object* v_es_223_; lean_object* v___x_224_; size_t v___x_225_; size_t v___x_226_; lean_object* v_j_227_; lean_object* v___x_228_; 
v_es_223_ = lean_ctor_get(v_x_220_, 0);
v___x_224_ = lean_box(2);
v___x_225_ = ((size_t)31ULL);
v___x_226_ = lean_usize_land(v_x_221_, v___x_225_);
v_j_227_ = lean_usize_to_nat(v___x_226_);
v___x_228_ = lean_array_get_borrowed(v___x_224_, v_es_223_, v_j_227_);
lean_dec(v_j_227_);
switch(lean_obj_tag(v___x_228_))
{
case 0:
{
lean_object* v_key_229_; uint8_t v___x_230_; 
v_key_229_ = lean_ctor_get(v___x_228_, 0);
v___x_230_ = l_Lean_instBEqMVarId_beq(v_x_222_, v_key_229_);
return v___x_230_;
}
case 1:
{
lean_object* v_node_231_; size_t v___x_232_; size_t v___x_233_; 
v_node_231_ = lean_ctor_get(v___x_228_, 0);
v___x_232_ = ((size_t)5ULL);
v___x_233_ = lean_usize_shift_right(v_x_221_, v___x_232_);
v_x_220_ = v_node_231_;
v_x_221_ = v___x_233_;
goto _start;
}
case 2:
{
uint8_t v___x_235_; 
v___x_235_ = 0;
return v___x_235_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_236_; uint8_t v___x_237_; size_t v_i_238_; uint8_t v___x_239_; 
v_ks_236_ = lean_ctor_get(v_x_220_, 0);
v___x_237_ = 0;
v_i_238_ = ((size_t)0ULL);
v___x_239_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___redArg(v_ks_236_, v_x_222_, v___x_237_, v_i_238_);
return v___x_239_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_240_, lean_object* v_x_241_, lean_object* v_x_242_){
_start:
{
size_t v_x_989__boxed_243_; uint8_t v_res_244_; lean_object* v_r_245_; 
v_x_989__boxed_243_ = lean_unbox_usize(v_x_241_);
lean_dec(v_x_241_);
v_res_244_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___redArg(v_x_240_, v_x_989__boxed_243_, v_x_242_);
lean_dec(v_x_242_);
lean_dec_ref(v_x_240_);
v_r_245_ = lean_box(v_res_244_);
return v_r_245_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
uint64_t v___x_248_; size_t v___x_249_; uint8_t v___x_250_; 
v___x_248_ = l_Lean_instHashableMVarId_hash(v_x_247_);
v___x_249_ = lean_uint64_to_usize(v___x_248_);
v___x_250_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___redArg(v_x_246_, v___x_249_, v_x_247_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg___boxed(lean_object* v_x_251_, lean_object* v_x_252_){
_start:
{
uint8_t v_res_253_; lean_object* v_r_254_; 
v_res_253_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(v_x_251_, v_x_252_);
lean_dec(v_x_252_);
lean_dec_ref(v_x_251_);
v_r_254_ = lean_box(v_res_253_);
return v_r_254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___redArg(lean_object* v_mvarId_255_, lean_object* v___y_256_){
_start:
{
lean_object* v___x_258_; lean_object* v_mctx_259_; lean_object* v_dAssignment_260_; uint8_t v___x_261_; uint8_t v_tag_262_; lean_object* v___x_263_; 
v___x_258_ = lean_st_ref_get(v___y_256_);
v_mctx_259_ = lean_ctor_get(v___x_258_, 0);
lean_inc_ref(v_mctx_259_);
lean_dec(v___x_258_);
v_dAssignment_260_ = lean_ctor_get(v_mctx_259_, 9);
lean_inc_ref(v_dAssignment_260_);
lean_dec_ref(v_mctx_259_);
v___x_261_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(v_dAssignment_260_, v_mvarId_255_);
lean_dec_ref(v_dAssignment_260_);
v_tag_262_ = 0;
v___x_263_ = lean_box(v___x_261_);
struct lean_results_1 _res = {v___x_263_, v_tag_262_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___redArg___boxed(lean_object* v_mvarId_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___redArg(v_mvarId_264_, v___y_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_265_);
lean_dec(v_mvarId_264_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getMVarsNoDelayed_spec__1(lean_object* v_as_268_, size_t v_i_269_, size_t v_stop_270_, lean_object* v_b_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v_a_278_; uint8_t v___x_283_; 
v___x_283_ = lean_usize_dec_eq(v_i_269_, v_stop_270_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___y_285_; uint8_t v___y_286_; 
v___x_284_ = lean_array_uget_borrowed(v_as_268_, v_i_269_);
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___redArg(v___x_284_, v___y_273_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
uint8_t v___x_287_; 
v___x_287_ = lean_unbox(v___y_285_);
lean_dec(v___y_285_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; 
lean_inc(v___x_284_);
v___x_288_ = lean_array_push(v_b_271_, v___x_284_);
v_a_278_ = v___x_288_;
goto v___jp_277_;
}
else
{
v_a_278_ = v_b_271_;
goto v___jp_277_;
}
}
else
{
uint8_t v_tag_289_; 
lean_dec_ref(v_b_271_);
v_tag_289_ = 1;
struct lean_results_1 _res = {v___y_285_, v_tag_289_};
return _res;
}
}
else
{
uint8_t v_tag_290_; 
v_tag_290_ = 0;
struct lean_results_1 _res = {v_b_271_, v_tag_290_};
return _res;
}
v___jp_277_:
{
size_t v___x_279_; size_t v___x_280_; 
v___x_279_ = ((size_t)1ULL);
v___x_280_ = lean_usize_add(v_i_269_, v___x_279_);
v_i_269_ = v___x_280_;
v_b_271_ = v_a_278_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getMVarsNoDelayed_spec__1___boxed(lean_object* v_as_291_, lean_object* v_i_292_, lean_object* v_stop_293_, lean_object* v_b_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
size_t v_i_boxed_300_; size_t v_stop_boxed_301_; lean_object* v_res_302_; 
v_i_boxed_300_ = lean_unbox_usize(v_i_292_);
lean_dec(v_i_292_);
v_stop_boxed_301_ = lean_unbox_usize(v_stop_293_);
lean_dec(v_stop_293_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getMVarsNoDelayed_spec__1(v_as_291_, v_i_boxed_300_, v_stop_boxed_301_, v_b_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_);
v_res_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_302_, 0, _res.v0);
}
lean_dec(v___y_298_);
lean_dec_ref(v___y_297_);
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec_ref(v_as_291_);
return v_res_302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMVarsNoDelayed(lean_object* v_e_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v___y_311_; uint8_t v___y_312_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v_e_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_);
v___y_311_ = _res.v0;
v___y_312_ = _res.v1;
}
if (v___y_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_313_ = lean_unsigned_to_nat(0u);
v___x_314_ = lean_array_get_size(v___y_311_);
v___x_315_ = ((lean_object*)(l_Lean_Meta_getMVarsNoDelayed___closed__0));
v___x_316_ = lean_nat_dec_lt(v___x_313_, v___x_314_);
if (v___x_316_ == 0)
{
uint8_t v_tag_317_; 
lean_dec(v___y_311_);
v_tag_317_ = 0;
struct lean_results_1 _res = {v___x_315_, v_tag_317_};
return _res;
}
else
{
size_t v___x_318_; size_t v___x_319_; lean_object* v___y_320_; uint8_t v___y_321_; 
v___x_318_ = ((size_t)0ULL);
v___x_319_ = lean_usize_of_nat(v___x_314_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_getMVarsNoDelayed_spec__1(v___y_311_, v___x_318_, v___x_319_, v___x_315_, v_a_306_, v_a_307_, v_a_308_, v_a_309_);
v___y_320_ = _res.v0;
v___y_321_ = _res.v1;
}
lean_dec(v___y_311_);
struct lean_results_1 _res = {v___y_320_, v___y_321_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_311_, v___y_312_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMVarsNoDelayed___boxed(lean_object* v_e_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_){
_start:
{
lean_object* v_res_328_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMVarsNoDelayed(v_e_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_);
v_res_328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_328_, 0, _res.v0);
}
lean_dec(v_a_326_);
lean_dec_ref(v_a_325_);
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
return v_res_328_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0(lean_object* v_mvarId_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
return l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___redArg(v_mvarId_329_, v___y_331_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0___boxed(lean_object* v_mvarId_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v_res_343_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0(v_mvarId_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_);
v_res_343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_343_, 0, _res.v0);
}
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
lean_dec(v_mvarId_337_);
return v_res_343_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0(lean_object* v_00_u03b2_344_, lean_object* v_x_345_, lean_object* v_x_346_){
_start:
{
uint8_t v___x_347_; 
v___x_347_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(v_x_345_, v_x_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___boxed(lean_object* v_00_u03b2_348_, lean_object* v_x_349_, lean_object* v_x_350_){
_start:
{
uint8_t v_res_351_; lean_object* v_r_352_; 
v_res_351_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0(v_00_u03b2_348_, v_x_349_, v_x_350_);
lean_dec(v_x_350_);
lean_dec_ref(v_x_349_);
v_r_352_ = lean_box(v_res_351_);
return v_r_352_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_353_, lean_object* v_x_354_, size_t v_x_355_, lean_object* v_x_356_){
_start:
{
uint8_t v___x_357_; 
v___x_357_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___redArg(v_x_354_, v_x_355_, v_x_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_358_, lean_object* v_x_359_, lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
size_t v_x_1171__boxed_362_; uint8_t v_res_363_; lean_object* v_r_364_; 
v_x_1171__boxed_362_ = lean_unbox_usize(v_x_360_);
lean_dec(v_x_360_);
v_res_363_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1(v_00_u03b2_358_, v_x_359_, v_x_1171__boxed_362_, v_x_361_);
lean_dec(v_x_361_);
lean_dec_ref(v_x_359_);
v_r_364_ = lean_box(v_res_363_);
return v_r_364_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_365_, lean_object* v_keys_366_, lean_object* v_vals_367_, lean_object* v_heq_368_, lean_object* v_k_369_, uint8_t v_miss_370_, size_t v_i_371_){
_start:
{
uint8_t v___x_372_; 
v___x_372_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___redArg(v_keys_366_, v_k_369_, v_miss_370_, v_i_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_373_, lean_object* v_keys_374_, lean_object* v_vals_375_, lean_object* v_heq_376_, lean_object* v_k_377_, lean_object* v_miss_378_, lean_object* v_i_379_){
_start:
{
uint8_t v_miss_boxed_380_; size_t v_i_boxed_381_; uint8_t v_res_382_; lean_object* v_r_383_; 
v_miss_boxed_380_ = lean_unbox(v_miss_378_);
v_i_boxed_381_ = lean_unbox_usize(v_i_379_);
lean_dec(v_i_379_);
v_res_382_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_373_, v_keys_374_, v_vals_375_, v_heq_376_, v_k_377_, v_miss_boxed_380_, v_i_boxed_381_);
lean_dec(v_k_377_);
lean_dec_ref(v_vals_375_);
lean_dec_ref(v_keys_374_);
v_r_383_ = lean_box(v_res_382_);
return v_r_383_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__0(lean_object* v_x_384_, lean_object* v_x_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
if (!lean_is_scalar(v_x_385_))
{
lean_object* v_head_393_; lean_object* v_tail_394_; lean_object* v_type_395_; lean_object* v___y_396_; uint8_t v___y_397_; 
v_head_393_ = lean_ctor_get(v_x_385_, 0);
lean_inc(v_head_393_);
v_tail_394_ = lean_ctor_get(v_x_385_, 1);
lean_inc(v_tail_394_);
lean_dec_ref_known(v_x_385_, 2);
v_type_395_ = lean_ctor_get(v_head_393_, 1);
lean_inc_ref(v_type_395_);
lean_dec(v_head_393_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v_type_395_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
v___y_396_ = _res.v0;
v___y_397_ = _res.v1;
}
if (v___y_397_ == 0)
{
v_x_384_ = v___y_396_;
v_x_385_ = v_tail_394_;
goto _start;
}
else
{
lean_dec(v_tail_394_);
struct lean_results_1 _res = {v___y_396_, v___y_397_};
return _res;
}
}
else
{
uint8_t v_tag_392_; 
v_tag_392_ = 0;
struct lean_results_1 _res = {v_x_384_, v_tag_392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__0___boxed(lean_object* v_x_400_, lean_object* v_x_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
lean_object* v_res_408_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__0(v_x_400_, v_x_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_402_);
return v_res_408_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__2(lean_object* v_x_409_, lean_object* v_x_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
if (!lean_is_scalar(v_x_410_))
{
lean_object* v_head_418_; lean_object* v_tail_419_; lean_object* v_type_420_; lean_object* v_ctors_421_; lean_object* v___y_422_; uint8_t v___y_423_; 
v_head_418_ = lean_ctor_get(v_x_410_, 0);
lean_inc(v_head_418_);
v_tail_419_ = lean_ctor_get(v_x_410_, 1);
lean_inc(v_tail_419_);
lean_dec_ref_known(v_x_410_, 2);
v_type_420_ = lean_ctor_get(v_head_418_, 1);
lean_inc_ref(v_type_420_);
v_ctors_421_ = lean_ctor_get(v_head_418_, 2);
lean_inc(v_ctors_421_);
lean_dec(v_head_418_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v_type_420_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_);
v___y_422_ = _res.v0;
v___y_423_ = _res.v1;
}
if (v___y_423_ == 0)
{
lean_object* v___y_424_; uint8_t v___y_425_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__0(v___y_422_, v_ctors_421_, v___y_411_, v___y_412_, v___y_413_, v___y_414_, v___y_415_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
if (v___y_425_ == 0)
{
v_x_409_ = v___y_424_;
v_x_410_ = v_tail_419_;
goto _start;
}
else
{
lean_dec(v_tail_419_);
struct lean_results_1 _res = {v___y_424_, v___y_425_};
return _res;
}
}
else
{
lean_dec(v_ctors_421_);
lean_dec(v_tail_419_);
struct lean_results_1 _res = {v___y_422_, v___y_423_};
return _res;
}
}
else
{
uint8_t v_tag_417_; 
v_tag_417_ = 0;
struct lean_results_1 _res = {v_x_409_, v_tag_417_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__2___boxed(lean_object* v_x_428_, lean_object* v_x_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
lean_object* v_res_436_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__2(v_x_428_, v_x_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
v_res_436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_436_, 0, _res.v0);
}
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
lean_dec(v___y_430_);
return v_res_436_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__1(lean_object* v_x_437_, lean_object* v_x_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
if (!lean_is_scalar(v_x_438_))
{
lean_object* v_head_446_; lean_object* v_toConstantVal_447_; lean_object* v_tail_448_; lean_object* v_value_449_; lean_object* v_type_450_; lean_object* v___y_451_; uint8_t v___y_452_; 
v_head_446_ = lean_ctor_get(v_x_438_, 0);
lean_inc(v_head_446_);
v_toConstantVal_447_ = lean_ctor_get(v_head_446_, 0);
lean_inc_ref(v_toConstantVal_447_);
v_tail_448_ = lean_ctor_get(v_x_438_, 1);
lean_inc(v_tail_448_);
lean_dec_ref_known(v_x_438_, 2);
v_value_449_ = lean_ctor_get(v_head_446_, 1);
lean_inc_ref(v_value_449_);
lean_dec(v_head_446_);
v_type_450_ = lean_ctor_get(v_toConstantVal_447_, 2);
lean_inc_ref(v_type_450_);
lean_dec_ref(v_toConstantVal_447_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v_type_450_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v___y_453_; uint8_t v___y_454_; 
lean_dec(v___y_451_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v_value_449_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
v_x_437_ = v___y_453_;
v_x_438_ = v_tail_448_;
goto _start;
}
else
{
lean_dec(v_tail_448_);
struct lean_results_1 _res = {v___y_453_, v___y_454_};
return _res;
}
}
else
{
lean_dec_ref(v_value_449_);
lean_dec(v_tail_448_);
struct lean_results_1 _res = {v___y_451_, v___y_452_};
return _res;
}
}
else
{
uint8_t v_tag_445_; 
v_tag_445_ = 0;
struct lean_results_1 _res = {v_x_437_, v_tag_445_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__1___boxed(lean_object* v_x_457_, lean_object* v_x_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__1(v_x_457_, v_x_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
return v_res_465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0(lean_object* v_d_466_, lean_object* v_a_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_){
_start:
{
switch(lean_obj_tag(v_d_466_))
{
case 0:
{
lean_object* v_val_474_; lean_object* v_toConstantVal_475_; lean_object* v_type_476_; 
v_val_474_ = lean_ctor_get(v_d_466_, 0);
lean_inc_ref(v_val_474_);
lean_dec_ref_known(v_d_466_, 1);
v_toConstantVal_475_ = lean_ctor_get(v_val_474_, 0);
lean_inc_ref(v_toConstantVal_475_);
lean_dec_ref(v_val_474_);
v_type_476_ = lean_ctor_get(v_toConstantVal_475_, 2);
lean_inc_ref(v_type_476_);
lean_dec_ref(v_toConstantVal_475_);
return l_Lean_Meta_collectMVars(v_type_476_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
}
case 4:
{
uint8_t v_tag_479_; 
v_tag_479_ = 0;
struct lean_results_1 _res = {v_a_467_, v_tag_479_};
return _res;
}
case 5:
{
lean_object* v_defns_480_; 
v_defns_480_ = lean_ctor_get(v_d_466_, 0);
lean_inc(v_defns_480_);
lean_dec_ref_known(v_d_466_, 1);
return l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__1(v_a_467_, v_defns_480_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
}
case 6:
{
lean_object* v_types_483_; 
v_types_483_ = lean_ctor_get(v_d_466_, 2);
lean_inc(v_types_483_);
lean_dec_ref_known(v_d_466_, 3);
return l_List_foldlM___at___00Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0_spec__2(v_a_467_, v_types_483_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
}
default: 
{
lean_object* v_val_486_; lean_object* v_toConstantVal_487_; lean_object* v_value_488_; lean_object* v_type_489_; lean_object* v___y_490_; uint8_t v___y_491_; 
v_val_486_ = lean_ctor_get(v_d_466_, 0);
lean_inc_ref(v_val_486_);
lean_dec(v_d_466_);
v_toConstantVal_487_ = lean_ctor_get(v_val_486_, 0);
lean_inc_ref(v_toConstantVal_487_);
v_value_488_ = lean_ctor_get(v_val_486_, 1);
lean_inc_ref(v_value_488_);
lean_dec_ref(v_val_486_);
v_type_489_ = lean_ctor_get(v_toConstantVal_487_, 2);
lean_inc_ref(v_type_489_);
lean_dec_ref(v_toConstantVal_487_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVars(v_type_489_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v___y_490_ = _res.v0;
v___y_491_ = _res.v1;
}
if (v___y_491_ == 0)
{
lean_dec(v___y_490_);
return l_Lean_Meta_collectMVars(v_value_488_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
}
else
{
lean_dec_ref(v_value_488_);
struct lean_results_1 _res = {v___y_490_, v___y_491_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0___boxed(lean_object* v_d_494_, lean_object* v_a_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l_Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0(v_d_494_, v_a_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_collectMVarsAtDecl(lean_object* v_d_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = lean_box(0);
return l_Lean_Declaration_foldExprM___at___00Lean_Meta_collectMVarsAtDecl_spec__0(v_d_503_, v___x_510_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_collectMVarsAtDecl___boxed(lean_object* v_d_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l_Lean_Meta_collectMVarsAtDecl(v_d_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_, v_a_518_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec(v_a_516_);
lean_dec_ref(v_a_515_);
lean_dec(v_a_514_);
return v_res_520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getMVarsAtDecl(lean_object* v_d_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___y_529_; uint8_t v___y_530_; 
v___x_527_ = l_Lean_CollectMVars_State_empty;
v___x_528_ = lean_st_mk_ref(v___x_527_);
{
struct lean_results_1 _res = l_Lean_Meta_collectMVarsAtDecl(v_d_521_, v___x_528_, v_a_522_, v_a_523_, v_a_524_, v_a_525_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v___x_531_; lean_object* v_result_532_; uint8_t v_tag_533_; 
lean_dec(v___y_529_);
v___x_531_ = lean_st_ref_get(v___x_528_);
lean_dec(v___x_528_);
v_result_532_ = lean_ctor_get(v___x_531_, 2);
lean_inc_ref(v_result_532_);
lean_dec(v___x_531_);
v_tag_533_ = 0;
struct lean_results_1 _res = {v_result_532_, v_tag_533_};
return _res;
}
else
{
uint8_t v_tag_534_; 
lean_dec(v___x_528_);
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_534_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getMVarsAtDecl___boxed(lean_object* v_d_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v_res_541_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMVarsAtDecl(v_d_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_);
v_res_541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_541_, 0, _res.v0);
}
lean_dec(v_a_539_);
lean_dec_ref(v_a_538_);
lean_dec(v_a_537_);
lean_dec_ref(v_a_536_);
return v_res_541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___redArg(lean_object* v_mvarId_542_, lean_object* v___y_543_){
_start:
{
lean_object* v___x_545_; lean_object* v_mctx_546_; lean_object* v_dAssignment_547_; uint8_t v___x_548_; uint8_t v_tag_549_; lean_object* v___x_550_; 
v___x_545_ = lean_st_ref_get(v___y_543_);
v_mctx_546_ = lean_ctor_get(v___x_545_, 0);
lean_inc_ref(v_mctx_546_);
lean_dec(v___x_545_);
v_dAssignment_547_ = lean_ctor_get(v_mctx_546_, 9);
lean_inc_ref(v_dAssignment_547_);
lean_dec_ref(v_mctx_546_);
v___x_548_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(v_dAssignment_547_, v_mvarId_542_);
lean_dec_ref(v_dAssignment_547_);
v_tag_549_ = 0;
v___x_550_ = lean_box(v___x_548_);
struct lean_results_1 _res = {v___x_550_, v_tag_549_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___redArg___boxed(lean_object* v_mvarId_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
lean_object* v_res_554_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___redArg(v_mvarId_551_, v___y_552_);
v_res_554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_554_, 0, _res.v0);
}
lean_dec(v___y_552_);
lean_dec(v_mvarId_551_);
return v_res_554_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___redArg(lean_object* v_a_555_, lean_object* v_x_556_){
_start:
{
if (!lean_is_scalar(v_x_556_))
{
lean_object* v_key_558_; lean_object* v_tail_559_; uint8_t v___x_560_; 
v_key_558_ = lean_ctor_get(v_x_556_, 0);
v_tail_559_ = lean_ctor_get(v_x_556_, 2);
v___x_560_ = l_Lean_instBEqMVarId_beq(v_key_558_, v_a_555_);
if (v___x_560_ == 0)
{
v_x_556_ = v_tail_559_;
goto _start;
}
else
{
return v___x_560_;
}
}
else
{
uint8_t v___x_557_; 
v___x_557_ = 0;
return v___x_557_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___redArg___boxed(lean_object* v_a_562_, lean_object* v_x_563_){
_start:
{
uint8_t v_res_564_; lean_object* v_r_565_; 
v_res_564_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___redArg(v_a_562_, v_x_563_);
lean_dec(v_x_563_);
lean_dec(v_a_562_);
v_r_565_ = lean_box(v_res_564_);
return v_r_565_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5_spec__11___redArg(lean_object* v_x_566_, lean_object* v_x_567_){
_start:
{
if (!lean_is_scalar(v_x_567_))
{
lean_object* v_key_568_; lean_object* v_value_569_; lean_object* v_tail_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_593_; 
v_key_568_ = lean_ctor_get(v_x_567_, 0);
v_value_569_ = lean_ctor_get(v_x_567_, 1);
v_tail_570_ = lean_ctor_get(v_x_567_, 2);
v_isSharedCheck_593_ = !lean_is_exclusive(v_x_567_);
if (v_isSharedCheck_593_ == 0)
{
v___x_572_ = v_x_567_;
v_isShared_573_ = v_isSharedCheck_593_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_tail_570_);
lean_inc(v_value_569_);
lean_inc(v_key_568_);
lean_dec(v_x_567_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_593_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; uint64_t v___x_575_; uint64_t v___x_576_; uint64_t v___x_577_; uint64_t v_fold_578_; uint64_t v___x_579_; uint64_t v___x_580_; uint64_t v___x_581_; size_t v___x_582_; size_t v___x_583_; size_t v___x_584_; size_t v___x_585_; size_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_574_ = lean_array_get_size(v_x_566_);
v___x_575_ = l_Lean_instHashableMVarId_hash(v_key_568_);
v___x_576_ = 32ULL;
v___x_577_ = lean_uint64_shift_right(v___x_575_, v___x_576_);
v_fold_578_ = lean_uint64_xor(v___x_575_, v___x_577_);
v___x_579_ = 16ULL;
v___x_580_ = lean_uint64_shift_right(v_fold_578_, v___x_579_);
v___x_581_ = lean_uint64_xor(v_fold_578_, v___x_580_);
v___x_582_ = lean_uint64_to_usize(v___x_581_);
v___x_583_ = lean_usize_of_nat(v___x_574_);
v___x_584_ = ((size_t)1ULL);
v___x_585_ = lean_usize_sub(v___x_583_, v___x_584_);
v___x_586_ = lean_usize_land(v___x_582_, v___x_585_);
v___x_587_ = lean_array_uget_borrowed(v_x_566_, v___x_586_);
lean_inc(v___x_587_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 2, v___x_587_);
v___x_589_ = v___x_572_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_key_568_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_value_569_);
lean_ctor_set(v_reuseFailAlloc_592_, 2, v___x_587_);
v___x_589_ = v_reuseFailAlloc_592_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_590_; 
v___x_590_ = lean_array_uset(v_x_566_, v___x_586_, v___x_589_);
v_x_566_ = v___x_590_;
v_x_567_ = v_tail_570_;
goto _start;
}
}
}
else
{
return v_x_566_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5___redArg(lean_object* v_i_594_, lean_object* v_source_595_, lean_object* v_target_596_){
_start:
{
lean_object* v___x_597_; uint8_t v___x_598_; 
v___x_597_ = lean_array_get_size(v_source_595_);
v___x_598_ = lean_nat_dec_lt(v_i_594_, v___x_597_);
if (v___x_598_ == 0)
{
lean_dec_ref(v_source_595_);
lean_dec(v_i_594_);
return v_target_596_;
}
else
{
lean_object* v_xs_599_; lean_object* v_es_600_; lean_object* v___x_601_; lean_object* v_source_602_; lean_object* v_target_603_; lean_object* v___x_604_; lean_object* v___x_605_; 
v_xs_599_ = lean_ensure_exclusive_array(v_source_595_);
v_es_600_ = lean_array_fget_borrowed(v_xs_599_, v_i_594_);
v___x_601_ = lean_box(0);
v_source_602_ = lean_array_fset_exclusive_no_dec(v_xs_599_, v_i_594_, v___x_601_);
v_target_603_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5_spec__11___redArg(v_target_596_, v_es_600_);
v___x_604_ = lean_unsigned_to_nat(1u);
v___x_605_ = lean_nat_add(v_i_594_, v___x_604_);
lean_dec(v_i_594_);
v_i_594_ = v___x_605_;
v_source_595_ = v_source_602_;
v_target_596_ = v_target_603_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1___redArg(lean_object* v_data_607_){
_start:
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v_nbuckets_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_608_ = lean_array_get_size(v_data_607_);
v___x_609_ = lean_unsigned_to_nat(2u);
v_nbuckets_610_ = lean_nat_mul(v___x_608_, v___x_609_);
v___x_611_ = lean_unsigned_to_nat(0u);
v___x_612_ = lean_box(0);
v___x_613_ = lean_mk_array(v_nbuckets_610_, v___x_612_);
v___x_614_ = lean_array_propagate_mark(v_data_607_, v___x_613_);
v___x_615_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5___redArg(v___x_611_, v_data_607_, v___x_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0___redArg(lean_object* v_m_616_, lean_object* v_a_617_, lean_object* v_b_618_){
_start:
{
lean_object* v_size_619_; lean_object* v_buckets_620_; lean_object* v___x_621_; uint64_t v___x_622_; uint64_t v___x_623_; uint64_t v___x_624_; uint64_t v_fold_625_; uint64_t v___x_626_; uint64_t v___x_627_; uint64_t v___x_628_; size_t v___x_629_; size_t v___x_630_; size_t v___x_631_; size_t v___x_632_; size_t v___x_633_; lean_object* v_bkt_634_; uint8_t v___x_635_; 
v_size_619_ = lean_ctor_get(v_m_616_, 0);
v_buckets_620_ = lean_ctor_get(v_m_616_, 1);
v___x_621_ = lean_array_get_size(v_buckets_620_);
v___x_622_ = l_Lean_instHashableMVarId_hash(v_a_617_);
v___x_623_ = 32ULL;
v___x_624_ = lean_uint64_shift_right(v___x_622_, v___x_623_);
v_fold_625_ = lean_uint64_xor(v___x_622_, v___x_624_);
v___x_626_ = 16ULL;
v___x_627_ = lean_uint64_shift_right(v_fold_625_, v___x_626_);
v___x_628_ = lean_uint64_xor(v_fold_625_, v___x_627_);
v___x_629_ = lean_uint64_to_usize(v___x_628_);
v___x_630_ = lean_usize_of_nat(v___x_621_);
v___x_631_ = ((size_t)1ULL);
v___x_632_ = lean_usize_sub(v___x_630_, v___x_631_);
v___x_633_ = lean_usize_land(v___x_629_, v___x_632_);
v_bkt_634_ = lean_array_uget_borrowed(v_buckets_620_, v___x_633_);
v___x_635_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___redArg(v_a_617_, v_bkt_634_);
if (v___x_635_ == 0)
{
lean_object* v___x_637_; uint8_t v_isShared_638_; uint8_t v_isSharedCheck_656_; 
lean_inc_ref(v_buckets_620_);
lean_inc(v_size_619_);
v_isSharedCheck_656_ = !lean_is_exclusive(v_m_616_);
if (v_isSharedCheck_656_ == 0)
{
lean_object* v_unused_657_; lean_object* v_unused_658_; 
v_unused_657_ = lean_ctor_get(v_m_616_, 1);
lean_dec(v_unused_657_);
v_unused_658_ = lean_ctor_get(v_m_616_, 0);
lean_dec(v_unused_658_);
v___x_637_ = v_m_616_;
v_isShared_638_ = v_isSharedCheck_656_;
goto v_resetjp_636_;
}
else
{
lean_dec(v_m_616_);
v___x_637_ = lean_box(0);
v_isShared_638_ = v_isSharedCheck_656_;
goto v_resetjp_636_;
}
v_resetjp_636_:
{
lean_object* v___x_639_; lean_object* v_size_x27_640_; lean_object* v___x_641_; lean_object* v_buckets_x27_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_639_ = lean_unsigned_to_nat(1u);
v_size_x27_640_ = lean_nat_add(v_size_619_, v___x_639_);
lean_dec(v_size_619_);
lean_inc(v_bkt_634_);
v___x_641_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_641_, 0, v_a_617_);
lean_ctor_set(v___x_641_, 1, v_b_618_);
lean_ctor_set(v___x_641_, 2, v_bkt_634_);
v_buckets_x27_642_ = lean_array_uset(v_buckets_620_, v___x_633_, v___x_641_);
v___x_643_ = lean_unsigned_to_nat(4u);
v___x_644_ = lean_nat_mul(v_size_x27_640_, v___x_643_);
v___x_645_ = lean_unsigned_to_nat(3u);
v___x_646_ = lean_nat_div(v___x_644_, v___x_645_);
lean_dec(v___x_644_);
v___x_647_ = lean_array_get_size(v_buckets_x27_642_);
v___x_648_ = lean_nat_dec_le(v___x_646_, v___x_647_);
lean_dec(v___x_646_);
if (v___x_648_ == 0)
{
lean_object* v_val_649_; lean_object* v___x_651_; 
v_val_649_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1___redArg(v_buckets_x27_642_);
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 1, v_val_649_);
lean_ctor_set(v___x_637_, 0, v_size_x27_640_);
v___x_651_ = v___x_637_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_size_x27_640_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_val_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
return v___x_651_;
}
}
else
{
lean_object* v___x_654_; 
if (v_isShared_638_ == 0)
{
lean_ctor_set(v___x_637_, 1, v_buckets_x27_642_);
lean_ctor_set(v___x_637_, 0, v_size_x27_640_);
v___x_654_ = v___x_637_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_size_x27_640_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v_buckets_x27_642_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
return v___x_654_;
}
}
}
}
else
{
lean_dec(v_b_618_);
lean_dec(v_a_617_);
return v_m_616_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__2(uint8_t v_includeDelayed_659_, lean_object* v_as_660_, size_t v_sz_661_, size_t v_i_662_, lean_object* v_b_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_){
_start:
{
lean_object* v_a_671_; uint8_t v___x_676_; 
v___x_676_ = lean_usize_dec_lt(v_i_662_, v_sz_661_);
if (v___x_676_ == 0)
{
uint8_t v_tag_677_; 
v_tag_677_ = 0;
struct lean_results_1 _res = {v_b_663_, v_tag_677_};
return _res;
}
else
{
lean_object* v_a_678_; 
v_a_678_ = lean_array_uget_borrowed(v_as_660_, v_i_662_);
if (v_includeDelayed_659_ == 0)
{
lean_object* v___y_682_; uint8_t v___y_683_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___redArg(v_a_678_, v___y_666_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
if (v___y_683_ == 0)
{
uint8_t v___x_684_; 
v___x_684_ = lean_unbox(v___y_682_);
lean_dec(v___y_682_);
if (v___x_684_ == 0)
{
goto v___jp_679_;
}
else
{
v_a_671_ = v_b_663_;
goto v___jp_670_;
}
}
else
{
uint8_t v_tag_685_; 
lean_dec_ref(v_b_663_);
v_tag_685_ = 1;
struct lean_results_1 _res = {v___y_682_, v_tag_685_};
return _res;
}
}
else
{
goto v___jp_679_;
}
v___jp_679_:
{
lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_680_ = lean_box(0);
lean_inc(v_a_678_);
v___x_681_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0___redArg(v_b_663_, v_a_678_, v___x_680_);
v_a_671_ = v___x_681_;
goto v___jp_670_;
}
}
v___jp_670_:
{
size_t v___x_672_; size_t v___x_673_; 
v___x_672_ = ((size_t)1ULL);
v___x_673_ = lean_usize_add(v_i_662_, v___x_672_);
v_i_662_ = v___x_673_;
v_b_663_ = v_a_671_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__2___boxed(lean_object* v_includeDelayed_686_, lean_object* v_as_687_, lean_object* v_sz_688_, lean_object* v_i_689_, lean_object* v_b_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
uint8_t v_includeDelayed_boxed_697_; size_t v_sz_boxed_698_; size_t v_i_boxed_699_; lean_object* v_res_700_; 
v_includeDelayed_boxed_697_ = lean_unbox(v_includeDelayed_686_);
v_sz_boxed_698_ = lean_unbox_usize(v_sz_688_);
lean_dec(v_sz_688_);
v_i_boxed_699_ = lean_unbox_usize(v_i_689_);
lean_dec(v_i_689_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__2(v_includeDelayed_boxed_697_, v_as_687_, v_sz_boxed_698_, v_i_boxed_699_, v_b_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
v_res_700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_700_, 0, _res.v0);
}
lean_dec(v___y_695_);
lean_dec_ref(v___y_694_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec(v___y_691_);
lean_dec_ref(v_as_687_);
return v_res_700_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_706_ = l_Lean_maxRecDepthErrorMessage;
v___x_707_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_707_, 0, v___x_706_);
return v___x_707_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__4(void){
_start:
{
lean_object* v___x_708_; lean_object* v___x_709_; 
v___x_708_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__3);
v___x_709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_709_, 0, v___x_708_);
return v___x_709_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_710_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__4);
v___x_711_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__2));
v___x_712_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
lean_ctor_set(v___x_712_, 1, v___x_710_);
return v___x_712_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg(lean_object* v_ref_713_){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; uint8_t v_tag_717_; 
v___x_715_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___closed__5);
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v_ref_713_);
lean_ctor_set(v___x_716_, 1, v___x_715_);
v_tag_717_ = 1;
struct lean_results_1 _res = {v___x_716_, v_tag_717_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg___boxed(lean_object* v_ref_718_, lean_object* v___y_719_){
_start:
{
lean_object* v_res_720_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg(v_ref_718_);
v_res_720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_720_, 0, _res.v0);
}
return v_res_720_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___redArg(lean_object* v_mvarId_721_, lean_object* v___y_722_){
_start:
{
lean_object* v___x_724_; lean_object* v_mctx_725_; lean_object* v_eAssignment_726_; lean_object* v_dAssignment_727_; uint8_t v___x_728_; 
v___x_724_ = lean_st_ref_get(v___y_722_);
v_mctx_725_ = lean_ctor_get(v___x_724_, 0);
lean_inc_ref(v_mctx_725_);
lean_dec(v___x_724_);
v_eAssignment_726_ = lean_ctor_get(v_mctx_725_, 8);
lean_inc_ref(v_eAssignment_726_);
v_dAssignment_727_ = lean_ctor_get(v_mctx_725_, 9);
lean_inc_ref(v_dAssignment_727_);
lean_dec_ref(v_mctx_725_);
v___x_728_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(v_eAssignment_726_, v_mvarId_721_);
lean_dec_ref(v_eAssignment_726_);
if (v___x_728_ == 0)
{
uint8_t v___x_729_; uint8_t v_tag_730_; lean_object* v___x_731_; 
v___x_729_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isDelayedAssigned___at___00Lean_Meta_getMVarsNoDelayed_spec__0_spec__0___redArg(v_dAssignment_727_, v_mvarId_721_);
lean_dec_ref(v_dAssignment_727_);
v_tag_730_ = 0;
v___x_731_ = lean_box(v___x_729_);
struct lean_results_1 _res = {v___x_731_, v_tag_730_};
return _res;
}
else
{
uint8_t v_tag_732_; lean_object* v___x_733_; 
lean_dec_ref(v_dAssignment_727_);
v_tag_732_ = 0;
v___x_733_ = lean_box(v___x_728_);
struct lean_results_1 _res = {v___x_733_, v_tag_732_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___redArg___boxed(lean_object* v_mvarId_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___redArg(v_mvarId_734_, v___y_735_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec(v___y_735_);
lean_dec(v_mvarId_734_);
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___redArg(lean_object* v_mvarId_738_, lean_object* v___y_739_){
_start:
{
lean_object* v___x_741_; lean_object* v_mctx_742_; lean_object* v___x_743_; uint8_t v_tag_744_; 
v___x_741_ = lean_st_ref_get(v___y_739_);
v_mctx_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref(v_mctx_742_);
lean_dec(v___x_741_);
v___x_743_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_742_, v_mvarId_738_);
lean_dec_ref(v_mctx_742_);
v_tag_744_ = 0;
struct lean_results_1 _res = {v___x_743_, v_tag_744_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___redArg___boxed(lean_object* v_mvarId_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
lean_object* v_res_748_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___redArg(v_mvarId_745_, v___y_746_);
v_res_748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_748_, 0, _res.v0);
}
lean_dec(v___y_746_);
lean_dec(v_mvarId_745_);
return v_res_748_;
}
}
static lean_object* _init_l___private_Lean_Meta_CollectMVars_0__addMVars___closed__0(void){
_start:
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v___x_749_ = lean_box(0);
v___x_750_ = lean_unsigned_to_nat(16u);
v___x_751_ = lean_mk_array(v___x_750_, v___x_749_);
return v___x_751_;
}
}
static lean_object* _init_l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1(void){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_752_ = lean_obj_once(&l___private_Lean_Meta_CollectMVars_0__addMVars___closed__0, &l___private_Lean_Meta_CollectMVars_0__addMVars___closed__0_once, _init_l___private_Lean_Meta_CollectMVars_0__addMVars___closed__0);
v___x_753_ = lean_unsigned_to_nat(0u);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_753_);
lean_ctor_set(v___x_754_, 1, v___x_752_);
return v___x_754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectMVars_0__addMVars(lean_object* v_e_755_, uint8_t v_includeDelayed_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_){
_start:
{
lean_object* v___y_763_; uint8_t v___y_764_; 
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v_e_755_, v_a_758_, v_a_759_, v_a_760_, v_a_761_);
v___y_763_ = _res.v0;
v___y_764_ = _res.v1;
}
if (v___y_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; size_t v_sz_769_; size_t v___x_770_; lean_object* v___y_771_; uint8_t v___y_772_; 
v___x_765_ = lean_st_ref_get(v_a_757_);
v___x_766_ = lean_unsigned_to_nat(0u);
v___x_767_ = lean_obj_once(&l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1, &l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1_once, _init_l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1);
v___x_768_ = lean_st_ref_swap(v_a_757_, v___x_767_);
lean_dec(v___x_768_);
v_sz_769_ = lean_array_size(v___y_763_);
v___x_770_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__2(v_includeDelayed_756_, v___y_763_, v_sz_769_, v___x_770_, v___x_765_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_);
v___y_771_ = _res.v0;
v___y_772_ = _res.v1;
}
if (v___y_772_ == 0)
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_773_ = lean_st_ref_swap(v_a_757_, v___y_771_);
lean_dec(v___x_773_);
v___x_774_ = lean_array_get_size(v___y_763_);
v___x_775_ = lean_box(0);
v___x_776_ = lean_nat_dec_lt(v___x_766_, v___x_774_);
if (v___x_776_ == 0)
{
uint8_t v_tag_777_; 
lean_dec(v___y_763_);
v_tag_777_ = 0;
struct lean_results_1 _res = {v___x_775_, v_tag_777_};
return _res;
}
else
{
size_t v___x_778_; lean_object* v___y_779_; uint8_t v___y_780_; 
v___x_778_ = lean_usize_of_nat(v___x_774_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__3(v___y_763_, v___x_770_, v___x_778_, v___x_775_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
lean_dec(v___y_763_);
struct lean_results_1 _res = {v___y_779_, v___y_780_};
return _res;
}
}
else
{
uint8_t v_tag_781_; 
lean_dec(v___y_763_);
v_tag_781_ = 1;
struct lean_results_1 _res = {v___y_771_, v_tag_781_};
return _res;
}
}
else
{
uint8_t v_tag_782_; 
v_tag_782_ = 1;
struct lean_results_1 _res = {v___y_763_, v_tag_782_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__11(lean_object* v_init_783_, uint8_t v_includeDelayed_784_, lean_object* v_as_785_, size_t v_sz_786_, size_t v_i_787_, lean_object* v_b_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
uint8_t v___x_795_; 
v___x_795_ = lean_usize_dec_lt(v_i_787_, v_sz_786_);
if (v___x_795_ == 0)
{
uint8_t v_tag_796_; 
v_tag_796_ = 0;
struct lean_results_1 _res = {v_b_788_, v_tag_796_};
return _res;
}
else
{
lean_object* v_snd_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_819_; 
v_snd_797_ = lean_ctor_get(v_b_788_, 1);
v_isSharedCheck_819_ = !lean_is_exclusive(v_b_788_);
if (v_isSharedCheck_819_ == 0)
{
lean_object* v_unused_820_; 
v_unused_820_ = lean_ctor_get(v_b_788_, 0);
lean_dec(v_unused_820_);
v___x_799_ = v_b_788_;
v_isShared_800_ = v_isSharedCheck_819_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_snd_797_);
lean_dec(v_b_788_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_819_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
lean_object* v___x_801_; lean_object* v_a_802_; lean_object* v___y_803_; uint8_t v___y_804_; 
v___x_801_ = lean_box(0);
v_a_802_ = lean_array_uget_borrowed(v_as_785_, v_i_787_);
lean_inc(v_snd_797_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7(v_init_783_, v_includeDelayed_784_, v_a_802_, v_snd_797_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
if (lean_obj_tag(v___y_803_) == 0)
{
lean_object* v___x_805_; lean_object* v___x_807_; 
v___x_805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_805_, 0, v___y_803_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 0, v___x_805_);
v___x_807_ = v___x_799_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v___x_805_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_snd_797_);
v___x_807_ = v_reuseFailAlloc_809_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
uint8_t v_tag_808_; 
v_tag_808_ = 0;
struct lean_results_1 _res = {v___x_807_, v_tag_808_};
return _res;
}
}
else
{
lean_object* v_a_810_; lean_object* v___x_812_; 
lean_dec(v_snd_797_);
v_a_810_ = lean_ctor_get(v___y_803_, 0);
lean_inc(v_a_810_);
lean_dec_ref_known(v___y_803_, 1);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 1, v_a_810_);
lean_ctor_set(v___x_799_, 0, v___x_801_);
v___x_812_ = v___x_799_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v___x_801_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v_a_810_);
v___x_812_ = v_reuseFailAlloc_817_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
size_t v___x_813_; size_t v___x_814_; 
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_add(v_i_787_, v___x_813_);
v_i_787_ = v___x_814_;
v_b_788_ = v___x_812_;
goto _start;
}
}
}
else
{
uint8_t v_tag_818_; 
lean_del_object(v___x_799_);
lean_dec(v_snd_797_);
v_tag_818_ = 1;
struct lean_results_1 _res = {v___y_803_, v_tag_818_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12_spec__15(uint8_t v_includeDelayed_821_, lean_object* v_as_822_, size_t v_sz_823_, size_t v_i_824_, lean_object* v_b_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
uint8_t v___x_832_; 
v___x_832_ = lean_usize_dec_lt(v_i_824_, v_sz_823_);
if (v___x_832_ == 0)
{
uint8_t v_tag_833_; 
v_tag_833_ = 0;
struct lean_results_1 _res = {v_b_825_, v_tag_833_};
return _res;
}
else
{
lean_object* v_snd_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_861_; 
v_snd_834_ = lean_ctor_get(v_b_825_, 1);
v_isSharedCheck_861_ = !lean_is_exclusive(v_b_825_);
if (v_isSharedCheck_861_ == 0)
{
lean_object* v_unused_862_; 
v_unused_862_ = lean_ctor_get(v_b_825_, 0);
lean_dec(v_unused_862_);
v___x_836_ = v_b_825_;
v_isShared_837_ = v_isSharedCheck_861_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_snd_834_);
lean_dec(v_b_825_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_861_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_838_; lean_object* v_a_840_; lean_object* v_a_848_; 
v___x_838_ = lean_box(0);
v_a_848_ = lean_array_uget_borrowed(v_as_822_, v_i_824_);
if (!lean_is_scalar(v_a_848_))
{
lean_object* v_val_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___y_852_; uint8_t v___y_853_; 
lean_dec(v_snd_834_);
v_val_849_ = lean_ctor_get(v_a_848_, 0);
v___x_850_ = lean_box(0);
v___x_851_ = l_Lean_LocalDecl_type(v_val_849_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v___x_851_, v_includeDelayed_821_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
v___y_852_ = _res.v0;
v___y_853_ = _res.v1;
}
if (v___y_853_ == 0)
{
uint8_t v___x_854_; lean_object* v___x_855_; 
lean_dec(v___y_852_);
v___x_854_ = 0;
v___x_855_ = l_Lean_LocalDecl_value_x3f(v_val_849_, v___x_854_);
if (lean_obj_tag(v___x_855_) == 1)
{
lean_object* v_val_856_; lean_object* v___y_857_; uint8_t v___y_858_; 
v_val_856_ = lean_ctor_get(v___x_855_, 0);
lean_inc(v_val_856_);
lean_dec_ref_known(v___x_855_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v_val_856_, v_includeDelayed_821_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
v___y_857_ = _res.v0;
v___y_858_ = _res.v1;
}
if (v___y_858_ == 0)
{
lean_dec(v___y_857_);
v_a_840_ = v___x_850_;
goto v___jp_839_;
}
else
{
uint8_t v_tag_859_; 
lean_del_object(v___x_836_);
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_857_, v_tag_859_};
return _res;
}
}
else
{
lean_dec(v___x_855_);
v_a_840_ = v___x_850_;
goto v___jp_839_;
}
}
else
{
uint8_t v_tag_860_; 
lean_del_object(v___x_836_);
v_tag_860_ = 1;
struct lean_results_1 _res = {v___y_852_, v_tag_860_};
return _res;
}
}
else
{
v_a_840_ = v_snd_834_;
goto v___jp_839_;
}
v___jp_839_:
{
lean_object* v___x_842_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 1, v_a_840_);
lean_ctor_set(v___x_836_, 0, v___x_838_);
v___x_842_ = v___x_836_;
goto v_reusejp_841_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_838_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_a_840_);
v___x_842_ = v_reuseFailAlloc_847_;
goto v_reusejp_841_;
}
v_reusejp_841_:
{
size_t v___x_843_; size_t v___x_844_; 
v___x_843_ = ((size_t)1ULL);
v___x_844_ = lean_usize_add(v_i_824_, v___x_843_);
v_i_824_ = v___x_844_;
v_b_825_ = v___x_842_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12(uint8_t v_includeDelayed_863_, lean_object* v_as_864_, size_t v_sz_865_, size_t v_i_866_, lean_object* v_b_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
uint8_t v___x_874_; 
v___x_874_ = lean_usize_dec_lt(v_i_866_, v_sz_865_);
if (v___x_874_ == 0)
{
uint8_t v_tag_875_; 
v_tag_875_ = 0;
struct lean_results_1 _res = {v_b_867_, v_tag_875_};
return _res;
}
else
{
lean_object* v_snd_876_; lean_object* v___x_878_; uint8_t v_isShared_879_; uint8_t v_isSharedCheck_903_; 
v_snd_876_ = lean_ctor_get(v_b_867_, 1);
v_isSharedCheck_903_ = !lean_is_exclusive(v_b_867_);
if (v_isSharedCheck_903_ == 0)
{
lean_object* v_unused_904_; 
v_unused_904_ = lean_ctor_get(v_b_867_, 0);
lean_dec(v_unused_904_);
v___x_878_ = v_b_867_;
v_isShared_879_ = v_isSharedCheck_903_;
goto v_resetjp_877_;
}
else
{
lean_inc(v_snd_876_);
lean_dec(v_b_867_);
v___x_878_ = lean_box(0);
v_isShared_879_ = v_isSharedCheck_903_;
goto v_resetjp_877_;
}
v_resetjp_877_:
{
lean_object* v___x_880_; lean_object* v_a_882_; lean_object* v_a_890_; 
v___x_880_ = lean_box(0);
v_a_890_ = lean_array_uget_borrowed(v_as_864_, v_i_866_);
if (!lean_is_scalar(v_a_890_))
{
lean_object* v_val_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___y_894_; uint8_t v___y_895_; 
lean_dec(v_snd_876_);
v_val_891_ = lean_ctor_get(v_a_890_, 0);
v___x_892_ = lean_box(0);
v___x_893_ = l_Lean_LocalDecl_type(v_val_891_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v___x_893_, v_includeDelayed_863_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
if (v___y_895_ == 0)
{
uint8_t v___x_896_; lean_object* v___x_897_; 
lean_dec(v___y_894_);
v___x_896_ = 0;
v___x_897_ = l_Lean_LocalDecl_value_x3f(v_val_891_, v___x_896_);
if (lean_obj_tag(v___x_897_) == 1)
{
lean_object* v_val_898_; lean_object* v___y_899_; uint8_t v___y_900_; 
v_val_898_ = lean_ctor_get(v___x_897_, 0);
lean_inc(v_val_898_);
lean_dec_ref_known(v___x_897_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v_val_898_, v_includeDelayed_863_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
v___y_899_ = _res.v0;
v___y_900_ = _res.v1;
}
if (v___y_900_ == 0)
{
lean_dec(v___y_899_);
v_a_882_ = v___x_892_;
goto v___jp_881_;
}
else
{
uint8_t v_tag_901_; 
lean_del_object(v___x_878_);
v_tag_901_ = 1;
struct lean_results_1 _res = {v___y_899_, v_tag_901_};
return _res;
}
}
else
{
lean_dec(v___x_897_);
v_a_882_ = v___x_892_;
goto v___jp_881_;
}
}
else
{
uint8_t v_tag_902_; 
lean_del_object(v___x_878_);
v_tag_902_ = 1;
struct lean_results_1 _res = {v___y_894_, v_tag_902_};
return _res;
}
}
else
{
v_a_882_ = v_snd_876_;
goto v___jp_881_;
}
v___jp_881_:
{
lean_object* v___x_884_; 
if (v_isShared_879_ == 0)
{
lean_ctor_set(v___x_878_, 1, v_a_882_);
lean_ctor_set(v___x_878_, 0, v___x_880_);
v___x_884_ = v___x_878_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v___x_880_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v_a_882_);
v___x_884_ = v_reuseFailAlloc_889_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
size_t v___x_885_; size_t v___x_886_; 
v___x_885_ = ((size_t)1ULL);
v___x_886_ = lean_usize_add(v_i_866_, v___x_885_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12_spec__15(v_includeDelayed_863_, v_as_864_, v_sz_865_, v___x_886_, v___x_884_, v___y_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7(lean_object* v_init_905_, uint8_t v_includeDelayed_906_, lean_object* v_n_907_, lean_object* v_b_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_){
_start:
{
if (lean_ptr_tag(v_n_907_) == 0)
{
lean_object* v_cs_915_; lean_object* v___x_916_; lean_object* v___x_917_; size_t v_sz_918_; size_t v___x_919_; lean_object* v___y_920_; uint8_t v___y_921_; 
v_cs_915_ = lean_ctor_get(v_n_907_, 0);
v___x_916_ = lean_box(0);
v___x_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
lean_ctor_set(v___x_917_, 1, v_b_908_);
v_sz_918_ = lean_array_size(v_cs_915_);
v___x_919_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__11(v_init_905_, v_includeDelayed_906_, v_cs_915_, v_sz_918_, v___x_919_, v___x_917_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_920_ = _res.v0;
v___y_921_ = _res.v1;
}
if (v___y_921_ == 0)
{
lean_object* v_fst_922_; 
v_fst_922_ = lean_ctor_get(v___y_920_, 0);
if (!lean_is_scalar(v_fst_922_))
{
lean_object* v_val_926_; uint8_t v_tag_927_; 
lean_inc_ref(v_fst_922_);
lean_dec(v___y_920_);
v_val_926_ = lean_ctor_get(v_fst_922_, 0);
lean_inc(v_val_926_);
lean_dec_ref_known(v_fst_922_, 1);
v_tag_927_ = 0;
struct lean_results_1 _res = {v_val_926_, v_tag_927_};
return _res;
}
else
{
lean_object* v_snd_923_; lean_object* v___x_924_; uint8_t v_tag_925_; 
v_snd_923_ = lean_ctor_get(v___y_920_, 1);
lean_inc(v_snd_923_);
lean_dec(v___y_920_);
v___x_924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_924_, 0, v_snd_923_);
v_tag_925_ = 0;
struct lean_results_1 _res = {v___x_924_, v_tag_925_};
return _res;
}
}
else
{
uint8_t v_tag_928_; 
v_tag_928_ = 1;
struct lean_results_1 _res = {v___y_920_, v_tag_928_};
return _res;
}
}
else
{
lean_object* v_vs_929_; lean_object* v___x_930_; lean_object* v___x_931_; size_t v_sz_932_; size_t v___x_933_; lean_object* v___y_934_; uint8_t v___y_935_; 
v_vs_929_ = lean_ctor_get(v_n_907_, 0);
v___x_930_ = lean_box(0);
v___x_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
lean_ctor_set(v___x_931_, 1, v_b_908_);
v_sz_932_ = lean_array_size(v_vs_929_);
v___x_933_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12(v_includeDelayed_906_, v_vs_929_, v_sz_932_, v___x_933_, v___x_931_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
v___y_934_ = _res.v0;
v___y_935_ = _res.v1;
}
if (v___y_935_ == 0)
{
lean_object* v_fst_936_; 
v_fst_936_ = lean_ctor_get(v___y_934_, 0);
if (!lean_is_scalar(v_fst_936_))
{
lean_object* v_val_940_; uint8_t v_tag_941_; 
lean_inc_ref(v_fst_936_);
lean_dec(v___y_934_);
v_val_940_ = lean_ctor_get(v_fst_936_, 0);
lean_inc(v_val_940_);
lean_dec_ref_known(v_fst_936_, 1);
v_tag_941_ = 0;
struct lean_results_1 _res = {v_val_940_, v_tag_941_};
return _res;
}
else
{
lean_object* v_snd_937_; lean_object* v___x_938_; uint8_t v_tag_939_; 
v_snd_937_ = lean_ctor_get(v___y_934_, 1);
lean_inc(v_snd_937_);
lean_dec(v___y_934_);
v___x_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_938_, 0, v_snd_937_);
v_tag_939_ = 0;
struct lean_results_1 _res = {v___x_938_, v_tag_939_};
return _res;
}
}
else
{
uint8_t v_tag_942_; 
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_934_, v_tag_942_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8_spec__14(uint8_t v_includeDelayed_943_, lean_object* v_as_944_, size_t v_sz_945_, size_t v_i_946_, lean_object* v_b_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
uint8_t v___x_954_; 
v___x_954_ = lean_usize_dec_lt(v_i_946_, v_sz_945_);
if (v___x_954_ == 0)
{
uint8_t v_tag_955_; 
v_tag_955_ = 0;
struct lean_results_1 _res = {v_b_947_, v_tag_955_};
return _res;
}
else
{
lean_object* v_snd_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_983_; 
v_snd_956_ = lean_ctor_get(v_b_947_, 1);
v_isSharedCheck_983_ = !lean_is_exclusive(v_b_947_);
if (v_isSharedCheck_983_ == 0)
{
lean_object* v_unused_984_; 
v_unused_984_ = lean_ctor_get(v_b_947_, 0);
lean_dec(v_unused_984_);
v___x_958_ = v_b_947_;
v_isShared_959_ = v_isSharedCheck_983_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_snd_956_);
lean_dec(v_b_947_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_983_;
goto v_resetjp_957_;
}
v_resetjp_957_:
{
lean_object* v___x_960_; lean_object* v_a_962_; lean_object* v_a_970_; 
v___x_960_ = lean_box(0);
v_a_970_ = lean_array_uget_borrowed(v_as_944_, v_i_946_);
if (!lean_is_scalar(v_a_970_))
{
lean_object* v_val_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___y_974_; uint8_t v___y_975_; 
lean_dec(v_snd_956_);
v_val_971_ = lean_ctor_get(v_a_970_, 0);
v___x_972_ = lean_box(0);
v___x_973_ = l_Lean_LocalDecl_type(v_val_971_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v___x_973_, v_includeDelayed_943_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_);
v___y_974_ = _res.v0;
v___y_975_ = _res.v1;
}
if (v___y_975_ == 0)
{
uint8_t v___x_976_; lean_object* v___x_977_; 
lean_dec(v___y_974_);
v___x_976_ = 0;
v___x_977_ = l_Lean_LocalDecl_value_x3f(v_val_971_, v___x_976_);
if (lean_obj_tag(v___x_977_) == 1)
{
lean_object* v_val_978_; lean_object* v___y_979_; uint8_t v___y_980_; 
v_val_978_ = lean_ctor_get(v___x_977_, 0);
lean_inc(v_val_978_);
lean_dec_ref_known(v___x_977_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v_val_978_, v_includeDelayed_943_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_);
v___y_979_ = _res.v0;
v___y_980_ = _res.v1;
}
if (v___y_980_ == 0)
{
lean_dec(v___y_979_);
v_a_962_ = v___x_972_;
goto v___jp_961_;
}
else
{
uint8_t v_tag_981_; 
lean_del_object(v___x_958_);
v_tag_981_ = 1;
struct lean_results_1 _res = {v___y_979_, v_tag_981_};
return _res;
}
}
else
{
lean_dec(v___x_977_);
v_a_962_ = v___x_972_;
goto v___jp_961_;
}
}
else
{
uint8_t v_tag_982_; 
lean_del_object(v___x_958_);
v_tag_982_ = 1;
struct lean_results_1 _res = {v___y_974_, v_tag_982_};
return _res;
}
}
else
{
v_a_962_ = v_snd_956_;
goto v___jp_961_;
}
v___jp_961_:
{
lean_object* v___x_964_; 
if (v_isShared_959_ == 0)
{
lean_ctor_set(v___x_958_, 1, v_a_962_);
lean_ctor_set(v___x_958_, 0, v___x_960_);
v___x_964_ = v___x_958_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_969_, 1, v_a_962_);
v___x_964_ = v_reuseFailAlloc_969_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
size_t v___x_965_; size_t v___x_966_; 
v___x_965_ = ((size_t)1ULL);
v___x_966_ = lean_usize_add(v_i_946_, v___x_965_);
v_i_946_ = v___x_966_;
v_b_947_ = v___x_964_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8(uint8_t v_includeDelayed_985_, lean_object* v_as_986_, size_t v_sz_987_, size_t v_i_988_, lean_object* v_b_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
uint8_t v___x_996_; 
v___x_996_ = lean_usize_dec_lt(v_i_988_, v_sz_987_);
if (v___x_996_ == 0)
{
uint8_t v_tag_997_; 
v_tag_997_ = 0;
struct lean_results_1 _res = {v_b_989_, v_tag_997_};
return _res;
}
else
{
lean_object* v_snd_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1025_; 
v_snd_998_ = lean_ctor_get(v_b_989_, 1);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_b_989_);
if (v_isSharedCheck_1025_ == 0)
{
lean_object* v_unused_1026_; 
v_unused_1026_ = lean_ctor_get(v_b_989_, 0);
lean_dec(v_unused_1026_);
v___x_1000_ = v_b_989_;
v_isShared_1001_ = v_isSharedCheck_1025_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_snd_998_);
lean_dec(v_b_989_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1025_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1002_; lean_object* v_a_1004_; lean_object* v_a_1012_; 
v___x_1002_ = lean_box(0);
v_a_1012_ = lean_array_uget_borrowed(v_as_986_, v_i_988_);
if (!lean_is_scalar(v_a_1012_))
{
lean_object* v_val_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___y_1016_; uint8_t v___y_1017_; 
lean_dec(v_snd_998_);
v_val_1013_ = lean_ctor_get(v_a_1012_, 0);
v___x_1014_ = lean_box(0);
v___x_1015_ = l_Lean_LocalDecl_type(v_val_1013_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v___x_1015_, v_includeDelayed_985_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1016_ = _res.v0;
v___y_1017_ = _res.v1;
}
if (v___y_1017_ == 0)
{
uint8_t v___x_1018_; lean_object* v___x_1019_; 
lean_dec(v___y_1016_);
v___x_1018_ = 0;
v___x_1019_ = l_Lean_LocalDecl_value_x3f(v_val_1013_, v___x_1018_);
if (lean_obj_tag(v___x_1019_) == 1)
{
lean_object* v_val_1020_; lean_object* v___y_1021_; uint8_t v___y_1022_; 
v_val_1020_ = lean_ctor_get(v___x_1019_, 0);
lean_inc(v_val_1020_);
lean_dec_ref_known(v___x_1019_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v_val_1020_, v_includeDelayed_985_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v___y_1021_ = _res.v0;
v___y_1022_ = _res.v1;
}
if (v___y_1022_ == 0)
{
lean_dec(v___y_1021_);
v_a_1004_ = v___x_1014_;
goto v___jp_1003_;
}
else
{
uint8_t v_tag_1023_; 
lean_del_object(v___x_1000_);
v_tag_1023_ = 1;
struct lean_results_1 _res = {v___y_1021_, v_tag_1023_};
return _res;
}
}
else
{
lean_dec(v___x_1019_);
v_a_1004_ = v___x_1014_;
goto v___jp_1003_;
}
}
else
{
uint8_t v_tag_1024_; 
lean_del_object(v___x_1000_);
v_tag_1024_ = 1;
struct lean_results_1 _res = {v___y_1016_, v_tag_1024_};
return _res;
}
}
else
{
v_a_1004_ = v_snd_998_;
goto v___jp_1003_;
}
v___jp_1003_:
{
lean_object* v___x_1006_; 
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 1, v_a_1004_);
lean_ctor_set(v___x_1000_, 0, v___x_1002_);
v___x_1006_ = v___x_1000_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v___x_1002_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_a_1004_);
v___x_1006_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
size_t v___x_1007_; size_t v___x_1008_; 
v___x_1007_ = ((size_t)1ULL);
v___x_1008_ = lean_usize_add(v_i_988_, v___x_1007_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8_spec__14(v_includeDelayed_985_, v_as_986_, v_sz_987_, v___x_1008_, v___x_1006_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5(uint8_t v_includeDelayed_1027_, lean_object* v_t_1028_, lean_object* v_init_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v_root_1036_; lean_object* v_tail_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v_root_1036_ = lean_ctor_get(v_t_1028_, 0);
v_tail_1037_ = lean_ctor_get(v_t_1028_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7(v_init_1029_, v_includeDelayed_1027_, v_root_1036_, v_init_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
if (lean_obj_tag(v___y_1038_) == 0)
{
lean_object* v_a_1040_; uint8_t v_tag_1041_; 
v_a_1040_ = lean_ctor_get(v___y_1038_, 0);
lean_inc(v_a_1040_);
lean_dec_ref_known(v___y_1038_, 1);
v_tag_1041_ = 0;
struct lean_results_1 _res = {v_a_1040_, v_tag_1041_};
return _res;
}
else
{
lean_object* v_a_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; size_t v_sz_1045_; size_t v___x_1046_; lean_object* v___y_1047_; uint8_t v___y_1048_; 
v_a_1042_ = lean_ctor_get(v___y_1038_, 0);
lean_inc(v_a_1042_);
lean_dec_ref_known(v___y_1038_, 1);
v___x_1043_ = lean_box(0);
v___x_1044_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1043_);
lean_ctor_set(v___x_1044_, 1, v_a_1042_);
v_sz_1045_ = lean_array_size(v_tail_1037_);
v___x_1046_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8(v_includeDelayed_1027_, v_tail_1037_, v_sz_1045_, v___x_1046_, v___x_1044_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_);
v___y_1047_ = _res.v0;
v___y_1048_ = _res.v1;
}
if (v___y_1048_ == 0)
{
lean_object* v_fst_1049_; 
v_fst_1049_ = lean_ctor_get(v___y_1047_, 0);
if (!lean_is_scalar(v_fst_1049_))
{
lean_object* v_val_1052_; uint8_t v_tag_1053_; 
lean_inc_ref(v_fst_1049_);
lean_dec(v___y_1047_);
v_val_1052_ = lean_ctor_get(v_fst_1049_, 0);
lean_inc(v_val_1052_);
lean_dec_ref_known(v_fst_1049_, 1);
v_tag_1053_ = 0;
struct lean_results_1 _res = {v_val_1052_, v_tag_1053_};
return _res;
}
else
{
lean_object* v_snd_1050_; uint8_t v_tag_1051_; 
v_snd_1050_ = lean_ctor_get(v___y_1047_, 1);
lean_inc(v_snd_1050_);
lean_dec(v___y_1047_);
v_tag_1051_ = 0;
struct lean_results_1 _res = {v_snd_1050_, v_tag_1051_};
return _res;
}
}
else
{
uint8_t v_tag_1054_; 
v_tag_1054_ = 1;
struct lean_results_1 _res = {v___y_1047_, v_tag_1054_};
return _res;
}
}
}
else
{
uint8_t v_tag_1055_; 
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1038_, v_tag_1055_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CollectMVars_0__go(lean_object* v_mvarId_1056_, uint8_t v_includeDelayed_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_){
_start:
{
lean_object* v_toCold_1064_; lean_object* v_currRecDepth_1065_; lean_object* v_ref_1066_; uint16_t v_optionFlags_1067_; uint8_t v_suppressElabErrors_1068_; uint8_t v_checkDeprecated_1069_; uint8_t v_isRecordingDeps_1070_; lean_object* v_maxRecDepth_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v_toCold_1064_ = lean_ctor_get(v_a_1061_, 0);
lean_inc_ref(v_toCold_1064_);
v_currRecDepth_1065_ = lean_ctor_get(v_a_1061_, 1);
lean_inc(v_currRecDepth_1065_);
v_ref_1066_ = lean_ctor_get(v_a_1061_, 2);
lean_inc(v_ref_1066_);
v_optionFlags_1067_ = lean_ctor_get_uint16(v_a_1061_, sizeof(void*)*3);
v_suppressElabErrors_1068_ = lean_ctor_get_uint8(v_a_1061_, sizeof(void*)*3 + 2);
v_checkDeprecated_1069_ = lean_ctor_get_uint8(v_a_1061_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1070_ = lean_ctor_get_uint8(v_a_1061_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_1061_);
v_maxRecDepth_1103_ = lean_ctor_get(v_toCold_1064_, 3);
v___x_1104_ = lean_unsigned_to_nat(0u);
v___x_1105_ = lean_nat_dec_eq(v_maxRecDepth_1103_, v___x_1104_);
if (v___x_1105_ == 0)
{
uint8_t v___x_1106_; 
v___x_1106_ = lean_nat_dec_eq(v_currRecDepth_1065_, v_maxRecDepth_1103_);
if (v___x_1106_ == 0)
{
goto v___jp_1071_;
}
else
{
lean_dec(v_currRecDepth_1065_);
lean_dec_ref(v_toCold_1064_);
lean_dec(v_mvarId_1056_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg(v_ref_1066_);
}
}
else
{
goto v___jp_1071_;
}
v___jp_1071_:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___y_1075_; uint8_t v___y_1076_; 
v___x_1072_ = lean_unsigned_to_nat(1u);
v___x_1073_ = lean_nat_add(v_currRecDepth_1065_, v___x_1072_);
lean_dec(v_currRecDepth_1065_);
v___x_1074_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1074_, 0, v_toCold_1064_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
lean_ctor_set(v___x_1074_, 2, v_ref_1066_);
lean_ctor_set_uint16(v___x_1074_, sizeof(void*)*3, v_optionFlags_1067_);
lean_ctor_set_uint8(v___x_1074_, sizeof(void*)*3 + 2, v_suppressElabErrors_1068_);
lean_ctor_set_uint8(v___x_1074_, sizeof(void*)*3 + 3, v_checkDeprecated_1069_);
lean_ctor_set_uint8(v___x_1074_, sizeof(void*)*3 + 4, v_isRecordingDeps_1070_);
lean_inc(v_mvarId_1056_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1056_, v_a_1059_, v_a_1060_, v___x_1074_, v_a_1062_);
v___y_1075_ = _res.v0;
v___y_1076_ = _res.v1;
}
if (v___y_1076_ == 0)
{
lean_object* v_lctx_1077_; lean_object* v_type_1078_; lean_object* v___y_1079_; uint8_t v___y_1080_; 
v_lctx_1077_ = lean_ctor_get(v___y_1075_, 1);
lean_inc_ref(v_lctx_1077_);
v_type_1078_ = lean_ctor_get(v___y_1075_, 2);
lean_inc_ref(v_type_1078_);
lean_dec(v___y_1075_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v_type_1078_, v_includeDelayed_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v___x_1074_, v_a_1062_);
v___y_1079_ = _res.v0;
v___y_1080_ = _res.v1;
}
if (v___y_1080_ == 0)
{
lean_object* v_decls_1081_; lean_object* v___x_1082_; lean_object* v___y_1083_; uint8_t v___y_1084_; 
lean_dec(v___y_1079_);
v_decls_1081_ = lean_ctor_get(v_lctx_1077_, 1);
lean_inc_ref(v_decls_1081_);
lean_dec_ref(v_lctx_1077_);
v___x_1082_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5(v_includeDelayed_1057_, v_decls_1081_, v___x_1082_, v_a_1058_, v_a_1059_, v_a_1060_, v___x_1074_, v_a_1062_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
lean_dec_ref(v_decls_1081_);
if (v___y_1084_ == 0)
{
lean_object* v___y_1085_; uint8_t v___y_1086_; 
lean_dec(v___y_1083_);
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___redArg(v_mvarId_1056_, v_a_1060_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
lean_dec(v_mvarId_1056_);
if (v___y_1086_ == 0)
{
if (lean_obj_tag(v___y_1085_) == 1)
{
lean_object* v_val_1087_; lean_object* v_mvarIdPending_1088_; lean_object* v___y_1089_; uint8_t v___y_1090_; 
v_val_1087_ = lean_ctor_get(v___y_1085_, 0);
lean_inc(v_val_1087_);
lean_dec_ref_known(v___y_1085_, 1);
v_mvarIdPending_1088_ = lean_ctor_get(v_val_1087_, 1);
lean_inc(v_mvarIdPending_1088_);
lean_dec(v_val_1087_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___redArg(v_mvarIdPending_1088_, v_a_1060_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
uint8_t v___x_1091_; 
v___x_1091_ = lean_unbox(v___y_1089_);
lean_dec(v___y_1089_);
if (v___x_1091_ == 0)
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1092_ = lean_st_ref_take(v_a_1058_);
lean_inc(v_mvarIdPending_1088_);
v___x_1093_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0___redArg(v___x_1092_, v_mvarIdPending_1088_, v___x_1082_);
v___x_1094_ = lean_st_ref_put(v_a_1058_, v___x_1093_);
v_mvarId_1056_ = v_mvarIdPending_1088_;
v_a_1061_ = v___x_1074_;
goto _start;
}
else
{
v_mvarId_1056_ = v_mvarIdPending_1088_;
v_a_1061_ = v___x_1074_;
goto _start;
}
}
else
{
uint8_t v_tag_1099_; 
lean_dec(v_mvarIdPending_1088_);
lean_dec_ref_known(v___x_1074_, 3);
v_tag_1099_ = 1;
struct lean_results_1 _res = {v___y_1089_, v_tag_1099_};
return _res;
}
}
else
{
uint8_t v_tag_1100_; 
lean_dec(v___y_1085_);
lean_dec_ref_known(v___x_1074_, 3);
v_tag_1100_ = 0;
struct lean_results_1 _res = {v___x_1082_, v_tag_1100_};
return _res;
}
}
else
{
uint8_t v_tag_1101_; 
lean_dec_ref_known(v___x_1074_, 3);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1085_, v_tag_1101_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1074_, 3);
lean_dec(v_mvarId_1056_);
struct lean_results_1 _res = {v___y_1083_, v___y_1084_};
return _res;
}
}
else
{
lean_dec_ref(v_lctx_1077_);
lean_dec_ref_known(v___x_1074_, 3);
lean_dec(v_mvarId_1056_);
struct lean_results_1 _res = {v___y_1079_, v___y_1080_};
return _res;
}
}
else
{
uint8_t v_tag_1102_; 
lean_dec_ref_known(v___x_1074_, 3);
lean_dec(v_mvarId_1056_);
v_tag_1102_ = 1;
struct lean_results_1 _res = {v___y_1075_, v_tag_1102_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__3(lean_object* v_as_1109_, size_t v_i_1110_, size_t v_stop_1111_, lean_object* v_b_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_){
_start:
{
uint8_t v___x_1119_; 
v___x_1119_ = lean_usize_dec_eq(v_i_1110_, v_stop_1111_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v___y_1121_; uint8_t v___y_1122_; 
v___x_1120_ = lean_array_uget_borrowed(v_as_1109_, v_i_1110_);
lean_inc_ref(v___y_1116_);
lean_inc(v___x_1120_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__go(v___x_1120_, v___x_1119_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v___y_1121_ = _res.v0;
v___y_1122_ = _res.v1;
}
if (v___y_1122_ == 0)
{
size_t v___x_1123_; size_t v___x_1124_; 
v___x_1123_ = ((size_t)1ULL);
v___x_1124_ = lean_usize_add(v_i_1110_, v___x_1123_);
v_i_1110_ = v___x_1124_;
v_b_1112_ = v___y_1121_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1121_, v___y_1122_};
return _res;
}
}
else
{
uint8_t v_tag_1127_; 
v_tag_1127_ = 0;
struct lean_results_1 _res = {v_b_1112_, v_tag_1127_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__3___boxed(lean_object* v_as_1128_, lean_object* v_i_1129_, lean_object* v_stop_1130_, lean_object* v_b_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_){
_start:
{
size_t v_i_boxed_1138_; size_t v_stop_boxed_1139_; lean_object* v_res_1140_; 
v_i_boxed_1138_ = lean_unbox_usize(v_i_1129_);
lean_dec(v_i_1129_);
v_stop_boxed_1139_ = lean_unbox_usize(v_stop_1130_);
lean_dec(v_stop_1130_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__3(v_as_1128_, v_i_boxed_1138_, v_stop_boxed_1139_, v_b_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
v_res_1140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1140_, 0, _res.v0);
}
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v_as_1128_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__11___boxed(lean_object* v_init_1141_, lean_object* v_includeDelayed_1142_, lean_object* v_as_1143_, lean_object* v_sz_1144_, lean_object* v_i_1145_, lean_object* v_b_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
uint8_t v_includeDelayed_boxed_1153_; size_t v_sz_boxed_1154_; size_t v_i_boxed_1155_; lean_object* v_res_1156_; 
v_includeDelayed_boxed_1153_ = lean_unbox(v_includeDelayed_1142_);
v_sz_boxed_1154_ = lean_unbox_usize(v_sz_1144_);
lean_dec(v_sz_1144_);
v_i_boxed_1155_ = lean_unbox_usize(v_i_1145_);
lean_dec(v_i_1145_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__11(v_init_1141_, v_includeDelayed_boxed_1153_, v_as_1143_, v_sz_boxed_1154_, v_i_boxed_1155_, v_b_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v_res_1156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1156_, 0, _res.v0);
}
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec_ref(v_as_1143_);
return v_res_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5___boxed(lean_object* v_includeDelayed_1157_, lean_object* v_t_1158_, lean_object* v_init_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
uint8_t v_includeDelayed_boxed_1166_; lean_object* v_res_1167_; 
v_includeDelayed_boxed_1166_ = lean_unbox(v_includeDelayed_1157_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5(v_includeDelayed_boxed_1166_, v_t_1158_, v_init_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
v_res_1167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1167_, 0, _res.v0);
}
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v_t_1158_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectMVars_0__addMVars___boxed(lean_object* v_e_1168_, lean_object* v_includeDelayed_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_){
_start:
{
uint8_t v_includeDelayed_boxed_1176_; lean_object* v_res_1177_; 
v_includeDelayed_boxed_1176_ = lean_unbox(v_includeDelayed_1169_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v_e_1168_, v_includeDelayed_boxed_1176_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_);
v_res_1177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1177_, 0, _res.v0);
}
lean_dec(v_a_1174_);
lean_dec_ref(v_a_1173_);
lean_dec(v_a_1172_);
lean_dec_ref(v_a_1171_);
lean_dec(v_a_1170_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8___boxed(lean_object* v_includeDelayed_1178_, lean_object* v_as_1179_, lean_object* v_sz_1180_, lean_object* v_i_1181_, lean_object* v_b_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
uint8_t v_includeDelayed_boxed_1189_; size_t v_sz_boxed_1190_; size_t v_i_boxed_1191_; lean_object* v_res_1192_; 
v_includeDelayed_boxed_1189_ = lean_unbox(v_includeDelayed_1178_);
v_sz_boxed_1190_ = lean_unbox_usize(v_sz_1180_);
lean_dec(v_sz_1180_);
v_i_boxed_1191_ = lean_unbox_usize(v_i_1181_);
lean_dec(v_i_1181_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8(v_includeDelayed_boxed_1189_, v_as_1179_, v_sz_boxed_1190_, v_i_boxed_1191_, v_b_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
v_res_1192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1192_, 0, _res.v0);
}
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v_as_1179_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12___boxed(lean_object* v_includeDelayed_1193_, lean_object* v_as_1194_, lean_object* v_sz_1195_, lean_object* v_i_1196_, lean_object* v_b_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
uint8_t v_includeDelayed_boxed_1204_; size_t v_sz_boxed_1205_; size_t v_i_boxed_1206_; lean_object* v_res_1207_; 
v_includeDelayed_boxed_1204_ = lean_unbox(v_includeDelayed_1193_);
v_sz_boxed_1205_ = lean_unbox_usize(v_sz_1195_);
lean_dec(v_sz_1195_);
v_i_boxed_1206_ = lean_unbox_usize(v_i_1196_);
lean_dec(v_i_1196_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12(v_includeDelayed_boxed_1204_, v_as_1194_, v_sz_boxed_1205_, v_i_boxed_1206_, v_b_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_);
v_res_1207_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1207_, 0, _res.v0);
}
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v_as_1194_);
return v_res_1207_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8_spec__14___boxed(lean_object* v_includeDelayed_1208_, lean_object* v_as_1209_, lean_object* v_sz_1210_, lean_object* v_i_1211_, lean_object* v_b_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
uint8_t v_includeDelayed_boxed_1219_; size_t v_sz_boxed_1220_; size_t v_i_boxed_1221_; lean_object* v_res_1222_; 
v_includeDelayed_boxed_1219_ = lean_unbox(v_includeDelayed_1208_);
v_sz_boxed_1220_ = lean_unbox_usize(v_sz_1210_);
lean_dec(v_sz_1210_);
v_i_boxed_1221_ = lean_unbox_usize(v_i_1211_);
lean_dec(v_i_1211_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__8_spec__14(v_includeDelayed_boxed_1219_, v_as_1209_, v_sz_boxed_1220_, v_i_boxed_1221_, v_b_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_);
v_res_1222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1222_, 0, _res.v0);
}
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
lean_dec(v___y_1213_);
lean_dec_ref(v_as_1209_);
return v_res_1222_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12_spec__15___boxed(lean_object* v_includeDelayed_1223_, lean_object* v_as_1224_, lean_object* v_sz_1225_, lean_object* v_i_1226_, lean_object* v_b_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
uint8_t v_includeDelayed_boxed_1234_; size_t v_sz_boxed_1235_; size_t v_i_boxed_1236_; lean_object* v_res_1237_; 
v_includeDelayed_boxed_1234_ = lean_unbox(v_includeDelayed_1223_);
v_sz_boxed_1235_ = lean_unbox_usize(v_sz_1225_);
lean_dec(v_sz_1225_);
v_i_boxed_1236_ = lean_unbox_usize(v_i_1226_);
lean_dec(v_i_1226_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7_spec__12_spec__15(v_includeDelayed_boxed_1234_, v_as_1224_, v_sz_boxed_1235_, v_i_boxed_1236_, v_b_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
v_res_1237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1237_, 0, _res.v0);
}
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec_ref(v___y_1229_);
lean_dec(v___y_1228_);
lean_dec_ref(v_as_1224_);
return v_res_1237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7___boxed(lean_object* v_init_1238_, lean_object* v_includeDelayed_1239_, lean_object* v_n_1240_, lean_object* v_b_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_){
_start:
{
uint8_t v_includeDelayed_boxed_1248_; lean_object* v_res_1249_; 
v_includeDelayed_boxed_1248_ = lean_unbox(v_includeDelayed_1239_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_CollectMVars_0__go_spec__5_spec__7(v_init_1238_, v_includeDelayed_boxed_1248_, v_n_1240_, v_b_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v_res_1249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1249_, 0, _res.v0);
}
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v_n_1240_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CollectMVars_0__go___boxed(lean_object* v_mvarId_1250_, lean_object* v_includeDelayed_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_){
_start:
{
uint8_t v_includeDelayed_boxed_1258_; lean_object* v_res_1259_; 
v_includeDelayed_boxed_1258_ = lean_unbox(v_includeDelayed_1251_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__go(v_mvarId_1250_, v_includeDelayed_boxed_1258_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v_a_1256_);
lean_dec(v_a_1254_);
lean_dec_ref(v_a_1253_);
lean_dec(v_a_1252_);
return v_res_1259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6(lean_object* v_mvarId_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___redArg(v_mvarId_1260_, v___y_1263_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6___boxed(lean_object* v_mvarId_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v_res_1276_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_CollectMVars_0__go_spec__6(v_mvarId_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
lean_dec(v___y_1270_);
lean_dec(v_mvarId_1269_);
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8(lean_object* v_00_u03b1_1277_, lean_object* v_ref_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___redArg(v_ref_1278_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8___boxed(lean_object* v_00_u03b1_1287_, lean_object* v_ref_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v_res_1295_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_CollectMVars_0__go_spec__8(v_00_u03b1_1287_, v_ref_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
v_res_1295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1295_, 0, _res.v0);
}
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0(lean_object* v_00_u03b2_1296_, lean_object* v_m_1297_, lean_object* v_a_1298_, lean_object* v_b_1299_){
_start:
{
lean_object* v___x_1300_; 
v___x_1300_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0___redArg(v_m_1297_, v_a_1298_, v_b_1299_);
return v___x_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1(lean_object* v_mvarId_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
return l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___redArg(v_mvarId_1301_, v___y_1304_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1___boxed(lean_object* v_mvarId_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_){
_start:
{
lean_object* v_res_1317_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__1(v_mvarId_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_);
v_res_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1317_, 0, _res.v0);
}
lean_dec(v___y_1315_);
lean_dec_ref(v___y_1314_);
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec(v_mvarId_1310_);
return v_res_1317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7(lean_object* v_mvarId_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
return l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___redArg(v_mvarId_1318_, v___y_1321_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7___boxed(lean_object* v_mvarId_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
lean_object* v_res_1334_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssignedOrDelayedAssigned___at___00__private_Lean_Meta_CollectMVars_0__go_spec__7(v_mvarId_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_);
v_res_1334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1334_, 0, _res.v0);
}
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1328_);
lean_dec(v_mvarId_1327_);
return v_res_1334_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0(lean_object* v_00_u03b2_1335_, lean_object* v_a_1336_, lean_object* v_x_1337_){
_start:
{
uint8_t v___x_1338_; 
v___x_1338_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___redArg(v_a_1336_, v_x_1337_);
return v___x_1338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1339_, lean_object* v_a_1340_, lean_object* v_x_1341_){
_start:
{
uint8_t v_res_1342_; lean_object* v_r_1343_; 
v_res_1342_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__0(v_00_u03b2_1339_, v_a_1340_, v_x_1341_);
lean_dec(v_x_1341_);
lean_dec(v_a_1340_);
v_r_1343_ = lean_box(v_res_1342_);
return v_r_1343_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1(lean_object* v_00_u03b2_1344_, lean_object* v_data_1345_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1___redArg(v_data_1345_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_1347_, lean_object* v_i_1348_, lean_object* v_source_1349_, lean_object* v_target_1350_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5___redArg(v_i_1348_, v_source_1349_, v_target_1350_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5_spec__11(lean_object* v_00_u03b2_1352_, lean_object* v_x_1353_, lean_object* v_x_1354_){
_start:
{
lean_object* v___x_1355_; 
v___x_1355_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_CollectMVars_0__addMVars_spec__0_spec__1_spec__5_spec__11___redArg(v_x_1353_, v_x_1354_);
return v___x_1355_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getMVarDependencies(lean_object* v_mvarId_1356_, uint8_t v_includeDelayed_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___y_1365_; uint8_t v___y_1366_; 
v___x_1363_ = lean_obj_once(&l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1, &l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1_once, _init_l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1);
v___x_1364_ = lean_st_mk_ref(v___x_1363_);
lean_inc_ref(v_a_1360_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__go(v_mvarId_1356_, v_includeDelayed_1357_, v___x_1364_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_);
v___y_1365_ = _res.v0;
v___y_1366_ = _res.v1;
}
if (v___y_1366_ == 0)
{
lean_object* v___x_1367_; uint8_t v_tag_1368_; 
lean_dec(v___y_1365_);
v___x_1367_ = lean_st_ref_get(v___x_1364_);
lean_dec(v___x_1364_);
v_tag_1368_ = 0;
struct lean_results_1 _res = {v___x_1367_, v_tag_1368_};
return _res;
}
else
{
uint8_t v_tag_1369_; 
lean_dec(v___x_1364_);
v_tag_1369_ = 1;
struct lean_results_1 _res = {v___y_1365_, v_tag_1369_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getMVarDependencies___boxed(lean_object* v_mvarId_1370_, lean_object* v_includeDelayed_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_){
_start:
{
uint8_t v_includeDelayed_boxed_1377_; lean_object* v_res_1378_; 
v_includeDelayed_boxed_1377_ = lean_unbox(v_includeDelayed_1371_);
{
struct lean_results_1 _res = l_Lean_MVarId_getMVarDependencies(v_mvarId_1370_, v_includeDelayed_boxed_1377_, v_a_1372_, v_a_1373_, v_a_1374_, v_a_1375_);
v_res_1378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1378_, 0, _res.v0);
}
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
lean_dec(v_a_1373_);
lean_dec_ref(v_a_1372_);
return v_res_1378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Expr_getMVarDependencies(lean_object* v_e_1379_, uint8_t v_includeDelayed_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___y_1388_; uint8_t v___y_1389_; 
v___x_1386_ = lean_obj_once(&l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1, &l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1_once, _init_l___private_Lean_Meta_CollectMVars_0__addMVars___closed__1);
v___x_1387_ = lean_st_mk_ref(v___x_1386_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CollectMVars_0__addMVars(v_e_1379_, v_includeDelayed_1380_, v___x_1387_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_);
v___y_1388_ = _res.v0;
v___y_1389_ = _res.v1;
}
if (v___y_1389_ == 0)
{
lean_object* v___x_1390_; uint8_t v_tag_1391_; 
lean_dec(v___y_1388_);
v___x_1390_ = lean_st_ref_get(v___x_1387_);
lean_dec(v___x_1387_);
v_tag_1391_ = 0;
struct lean_results_1 _res = {v___x_1390_, v_tag_1391_};
return _res;
}
else
{
uint8_t v_tag_1392_; 
lean_dec(v___x_1387_);
v_tag_1392_ = 1;
struct lean_results_1 _res = {v___y_1388_, v_tag_1392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getMVarDependencies___boxed(lean_object* v_e_1393_, lean_object* v_includeDelayed_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_){
_start:
{
uint8_t v_includeDelayed_boxed_1400_; lean_object* v_res_1401_; 
v_includeDelayed_boxed_1400_ = lean_unbox(v_includeDelayed_1394_);
{
struct lean_results_1 _res = l_Lean_Expr_getMVarDependencies(v_e_1393_, v_includeDelayed_boxed_1400_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_);
v_res_1401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1401_, 0, _res.v0);
}
lean_dec(v_a_1398_);
lean_dec_ref(v_a_1397_);
lean_dec(v_a_1396_);
lean_dec_ref(v_a_1395_);
return v_res_1401_;
}
}
lean_object* runtime_initialize_Lean_Util_CollectMVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_CollectMVars(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_CollectMVars(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_CollectMVars(uint8_t builtin);
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_CollectMVars(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_CollectMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_CollectMVars(builtin);
}
#ifdef __cplusplus
}
#endif
