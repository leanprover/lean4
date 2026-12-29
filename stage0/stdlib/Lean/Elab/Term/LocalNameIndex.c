// Lean compiler output
// Module: Lean.Elab.Term.LocalNameIndex
// Imports: import Init.While public import Lean.LocalContext public import Std.Data.TreeSet.Basic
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_LocalContext_getAt_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__0 = (const lean_object*)&l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__0_value)}};
static const lean_object* l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__1 = (const lean_object*)&l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__2;
static lean_once_cell_t l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__3;
static lean_once_cell_t l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_instInhabitedLocalNameIndex_default;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_instInhabitedLocalNameIndex;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Term_LocalNameIndex_refresh_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(size_t, size_t, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0;
static lean_once_cell_t l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__2(void){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_5_;
}
}
static lean_object* _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__3(void){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_6_ = lean_obj_once(&l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__2, &l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__2_once, _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__2);
v___x_7_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7_, 0, v___x_6_);
return v___x_7_;
}
}
static lean_object* _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; size_t v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_8_ = lean_box(1);
v___x_9_ = lean_obj_once(&l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__3, &l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__3_once, _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__3);
v___x_10_ = ((size_t)5ULL);
v___x_11_ = ((lean_object*)(l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__1));
v___x_12_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v___x_9_);
lean_ctor_set(v___x_12_, 2, v___x_8_);
lean_ctor_set_usize(v___x_12_, 3, v___x_10_);
return v___x_12_;
}
}
static lean_object* _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_obj_once(&l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4, &l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4_once, _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4);
return v___x_13_;
}
}
static lean_object* _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Elab_Term_instInhabitedLocalNameIndex_default;
return v___x_14_;
}
}
static lean_object* _init_l_Lean_Elab_Term_LocalNameIndex_empty(void){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = lean_obj_once(&l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4, &l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4_once, _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default___closed__4);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(lean_object* v_k_16_, lean_object* v_t_17_){
_start:
{
if (!lean_is_scalar(v_t_17_))
{
lean_object* v_k_18_; lean_object* v_v_19_; lean_object* v_l_20_; lean_object* v_r_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_676_; 
v_k_18_ = lean_ctor_get(v_t_17_, 1);
v_v_19_ = lean_ctor_get(v_t_17_, 2);
v_l_20_ = lean_ctor_get(v_t_17_, 3);
v_r_21_ = lean_ctor_get(v_t_17_, 4);
v_isSharedCheck_676_ = !lean_is_exclusive(v_t_17_);
if (v_isSharedCheck_676_ == 0)
{
lean_object* v_unused_677_; 
v_unused_677_ = lean_ctor_get(v_t_17_, 0);
lean_dec(v_unused_677_);
v___x_23_ = v_t_17_;
v_isShared_24_ = v_isSharedCheck_676_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_r_21_);
lean_inc(v_l_20_);
lean_inc(v_v_19_);
lean_inc(v_k_18_);
lean_dec(v_t_17_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_676_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
uint8_t v___x_25_; 
v___x_25_ = lean_nat_dec_lt(v_k_16_, v_k_18_);
if (v___x_25_ == 0)
{
uint8_t v___x_26_; 
v___x_26_ = lean_nat_dec_eq(v_k_16_, v_k_18_);
if (v___x_26_ == 0)
{
lean_object* v_impl_27_; lean_object* v___x_28_; 
v_impl_27_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_16_, v_r_21_);
v___x_28_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_27_))
{
if (!lean_is_scalar(v_l_20_))
{
lean_object* v_size_29_; lean_object* v_size_30_; lean_object* v_k_31_; lean_object* v_v_32_; lean_object* v_l_33_; lean_object* v_r_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; 
v_size_29_ = lean_ctor_get(v_impl_27_, 0);
v_size_30_ = lean_ctor_get(v_l_20_, 0);
v_k_31_ = lean_ctor_get(v_l_20_, 1);
v_v_32_ = lean_ctor_get(v_l_20_, 2);
v_l_33_ = lean_ctor_get(v_l_20_, 3);
v_r_34_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_34_);
v___x_35_ = lean_unsigned_to_nat(3u);
v___x_36_ = lean_nat_mul(v___x_35_, v_size_29_);
v___x_37_ = lean_nat_dec_lt(v___x_36_, v_size_30_);
lean_dec(v___x_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_41_; 
lean_dec(v_r_34_);
v___x_38_ = lean_nat_add(v___x_28_, v_size_30_);
v___x_39_ = lean_nat_add(v___x_38_, v_size_29_);
lean_dec(v___x_38_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_impl_27_);
lean_ctor_set(v___x_23_, 0, v___x_39_);
v___x_41_ = v___x_23_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v___x_39_);
lean_ctor_set(v_reuseFailAlloc_42_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_42_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_42_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_42_, 4, v_impl_27_);
v___x_41_ = v_reuseFailAlloc_42_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
return v___x_41_;
}
}
else
{
lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_108_; 
lean_inc(v_l_33_);
lean_inc(v_v_32_);
lean_inc(v_k_31_);
lean_inc(v_size_30_);
v_isSharedCheck_108_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_108_ == 0)
{
lean_object* v_unused_109_; lean_object* v_unused_110_; lean_object* v_unused_111_; lean_object* v_unused_112_; lean_object* v_unused_113_; 
v_unused_109_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_109_);
v_unused_110_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_110_);
v_unused_111_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_111_);
v_unused_112_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_112_);
v_unused_113_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_113_);
v___x_44_ = v_l_20_;
v_isShared_45_ = v_isSharedCheck_108_;
goto v_resetjp_43_;
}
else
{
lean_dec(v_l_20_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_108_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v_size_46_; lean_object* v_size_47_; lean_object* v_k_48_; lean_object* v_v_49_; lean_object* v_l_50_; lean_object* v_r_51_; lean_object* v___x_52_; lean_object* v___x_53_; uint8_t v___x_54_; 
v_size_46_ = lean_ctor_get(v_l_33_, 0);
v_size_47_ = lean_ctor_get(v_r_34_, 0);
v_k_48_ = lean_ctor_get(v_r_34_, 1);
v_v_49_ = lean_ctor_get(v_r_34_, 2);
v_l_50_ = lean_ctor_get(v_r_34_, 3);
v_r_51_ = lean_ctor_get(v_r_34_, 4);
v___x_52_ = lean_unsigned_to_nat(2u);
v___x_53_ = lean_nat_mul(v___x_52_, v_size_46_);
v___x_54_ = lean_nat_dec_lt(v_size_47_, v___x_53_);
lean_dec(v___x_53_);
if (v___x_54_ == 0)
{
lean_object* v___x_56_; uint8_t v_isShared_57_; uint8_t v_isSharedCheck_83_; 
lean_inc(v_r_51_);
lean_inc(v_l_50_);
lean_inc(v_v_49_);
lean_inc(v_k_48_);
v_isSharedCheck_83_ = !lean_is_exclusive(v_r_34_);
if (v_isSharedCheck_83_ == 0)
{
lean_object* v_unused_84_; lean_object* v_unused_85_; lean_object* v_unused_86_; lean_object* v_unused_87_; lean_object* v_unused_88_; 
v_unused_84_ = lean_ctor_get(v_r_34_, 4);
lean_dec(v_unused_84_);
v_unused_85_ = lean_ctor_get(v_r_34_, 3);
lean_dec(v_unused_85_);
v_unused_86_ = lean_ctor_get(v_r_34_, 2);
lean_dec(v_unused_86_);
v_unused_87_ = lean_ctor_get(v_r_34_, 1);
lean_dec(v_unused_87_);
v_unused_88_ = lean_ctor_get(v_r_34_, 0);
lean_dec(v_unused_88_);
v___x_56_ = v_r_34_;
v_isShared_57_ = v_isSharedCheck_83_;
goto v_resetjp_55_;
}
else
{
lean_dec(v_r_34_);
v___x_56_ = lean_box(0);
v_isShared_57_ = v_isSharedCheck_83_;
goto v_resetjp_55_;
}
v_resetjp_55_:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___y_61_; lean_object* v___y_62_; lean_object* v___y_63_; lean_object* v___x_71_; lean_object* v___y_73_; 
v___x_58_ = lean_nat_add(v___x_28_, v_size_30_);
lean_dec(v_size_30_);
v___x_59_ = lean_nat_add(v___x_58_, v_size_29_);
lean_dec(v___x_58_);
v___x_71_ = lean_nat_add(v___x_28_, v_size_46_);
if (!lean_is_scalar(v_l_50_))
{
lean_object* v_size_81_; 
v_size_81_ = lean_ctor_get(v_l_50_, 0);
lean_inc(v_size_81_);
v___y_73_ = v_size_81_;
goto v___jp_72_;
}
else
{
lean_object* v___x_82_; 
v___x_82_ = lean_unsigned_to_nat(0u);
v___y_73_ = v___x_82_;
goto v___jp_72_;
}
v___jp_60_:
{
lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_64_ = lean_nat_add(v___y_61_, v___y_63_);
lean_dec(v___y_63_);
lean_dec(v___y_61_);
if (v_isShared_57_ == 0)
{
lean_ctor_set(v___x_56_, 4, v_impl_27_);
lean_ctor_set(v___x_56_, 3, v_r_51_);
lean_ctor_set(v___x_56_, 2, v_v_19_);
lean_ctor_set(v___x_56_, 1, v_k_18_);
lean_ctor_set(v___x_56_, 0, v___x_64_);
v___x_66_ = v___x_56_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_70_; 
v_reuseFailAlloc_70_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_70_, 0, v___x_64_);
lean_ctor_set(v_reuseFailAlloc_70_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_70_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_70_, 3, v_r_51_);
lean_ctor_set(v_reuseFailAlloc_70_, 4, v_impl_27_);
v___x_66_ = v_reuseFailAlloc_70_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
lean_object* v___x_68_; 
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 4, v___x_66_);
lean_ctor_set(v___x_44_, 3, v___y_62_);
lean_ctor_set(v___x_44_, 2, v_v_49_);
lean_ctor_set(v___x_44_, 1, v_k_48_);
lean_ctor_set(v___x_44_, 0, v___x_59_);
v___x_68_ = v___x_44_;
goto v_reusejp_67_;
}
else
{
lean_object* v_reuseFailAlloc_69_; 
v_reuseFailAlloc_69_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_69_, 0, v___x_59_);
lean_ctor_set(v_reuseFailAlloc_69_, 1, v_k_48_);
lean_ctor_set(v_reuseFailAlloc_69_, 2, v_v_49_);
lean_ctor_set(v_reuseFailAlloc_69_, 3, v___y_62_);
lean_ctor_set(v_reuseFailAlloc_69_, 4, v___x_66_);
v___x_68_ = v_reuseFailAlloc_69_;
goto v_reusejp_67_;
}
v_reusejp_67_:
{
return v___x_68_;
}
}
}
v___jp_72_:
{
lean_object* v___x_74_; lean_object* v___x_76_; 
v___x_74_ = lean_nat_add(v___x_71_, v___y_73_);
lean_dec(v___y_73_);
lean_dec(v___x_71_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_l_50_);
lean_ctor_set(v___x_23_, 3, v_l_33_);
lean_ctor_set(v___x_23_, 2, v_v_32_);
lean_ctor_set(v___x_23_, 1, v_k_31_);
lean_ctor_set(v___x_23_, 0, v___x_74_);
v___x_76_ = v___x_23_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_80_; 
v_reuseFailAlloc_80_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_80_, 0, v___x_74_);
lean_ctor_set(v_reuseFailAlloc_80_, 1, v_k_31_);
lean_ctor_set(v_reuseFailAlloc_80_, 2, v_v_32_);
lean_ctor_set(v_reuseFailAlloc_80_, 3, v_l_33_);
lean_ctor_set(v_reuseFailAlloc_80_, 4, v_l_50_);
v___x_76_ = v_reuseFailAlloc_80_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
lean_object* v___x_77_; 
v___x_77_ = lean_nat_add(v___x_28_, v_size_29_);
if (!lean_is_scalar(v_r_51_))
{
lean_object* v_size_78_; 
v_size_78_ = lean_ctor_get(v_r_51_, 0);
lean_inc(v_size_78_);
v___y_61_ = v___x_77_;
v___y_62_ = v___x_76_;
v___y_63_ = v_size_78_;
goto v___jp_60_;
}
else
{
lean_object* v___x_79_; 
v___x_79_ = lean_unsigned_to_nat(0u);
v___y_61_ = v___x_77_;
v___y_62_ = v___x_76_;
v___y_63_ = v___x_79_;
goto v___jp_60_;
}
}
}
}
}
else
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_94_; 
lean_del_object(v___x_23_);
v___x_89_ = lean_nat_add(v___x_28_, v_size_30_);
lean_dec(v_size_30_);
v___x_90_ = lean_nat_add(v___x_89_, v_size_29_);
lean_dec(v___x_89_);
v___x_91_ = lean_nat_add(v___x_28_, v_size_29_);
v___x_92_ = lean_nat_add(v___x_91_, v_size_47_);
lean_dec(v___x_91_);
lean_inc_ref(v_impl_27_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 4, v_impl_27_);
lean_ctor_set(v___x_44_, 3, v_r_34_);
lean_ctor_set(v___x_44_, 2, v_v_19_);
lean_ctor_set(v___x_44_, 1, v_k_18_);
lean_ctor_set(v___x_44_, 0, v___x_92_);
v___x_94_ = v___x_44_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_107_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_107_, 3, v_r_34_);
lean_ctor_set(v_reuseFailAlloc_107_, 4, v_impl_27_);
v___x_94_ = v_reuseFailAlloc_107_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
lean_object* v___x_96_; uint8_t v_isShared_97_; uint8_t v_isSharedCheck_101_; 
v_isSharedCheck_101_ = !lean_is_exclusive(v_impl_27_);
if (v_isSharedCheck_101_ == 0)
{
lean_object* v_unused_102_; lean_object* v_unused_103_; lean_object* v_unused_104_; lean_object* v_unused_105_; lean_object* v_unused_106_; 
v_unused_102_ = lean_ctor_get(v_impl_27_, 4);
lean_dec(v_unused_102_);
v_unused_103_ = lean_ctor_get(v_impl_27_, 3);
lean_dec(v_unused_103_);
v_unused_104_ = lean_ctor_get(v_impl_27_, 2);
lean_dec(v_unused_104_);
v_unused_105_ = lean_ctor_get(v_impl_27_, 1);
lean_dec(v_unused_105_);
v_unused_106_ = lean_ctor_get(v_impl_27_, 0);
lean_dec(v_unused_106_);
v___x_96_ = v_impl_27_;
v_isShared_97_ = v_isSharedCheck_101_;
goto v_resetjp_95_;
}
else
{
lean_dec(v_impl_27_);
v___x_96_ = lean_box(0);
v_isShared_97_ = v_isSharedCheck_101_;
goto v_resetjp_95_;
}
v_resetjp_95_:
{
lean_object* v___x_99_; 
if (v_isShared_97_ == 0)
{
lean_ctor_set(v___x_96_, 4, v___x_94_);
lean_ctor_set(v___x_96_, 3, v_l_33_);
lean_ctor_set(v___x_96_, 2, v_v_32_);
lean_ctor_set(v___x_96_, 1, v_k_31_);
lean_ctor_set(v___x_96_, 0, v___x_90_);
v___x_99_ = v___x_96_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_90_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_k_31_);
lean_ctor_set(v_reuseFailAlloc_100_, 2, v_v_32_);
lean_ctor_set(v_reuseFailAlloc_100_, 3, v_l_33_);
lean_ctor_set(v_reuseFailAlloc_100_, 4, v___x_94_);
v___x_99_ = v_reuseFailAlloc_100_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
return v___x_99_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_114_; lean_object* v___x_115_; lean_object* v___x_117_; 
v_size_114_ = lean_ctor_get(v_impl_27_, 0);
v___x_115_ = lean_nat_add(v___x_28_, v_size_114_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_impl_27_);
lean_ctor_set(v___x_23_, 0, v___x_115_);
v___x_117_ = v___x_23_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v___x_115_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_118_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_118_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_118_, 4, v_impl_27_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
}
else
{
if (!lean_is_scalar(v_l_20_))
{
lean_object* v_l_119_; 
v_l_119_ = lean_ctor_get(v_l_20_, 3);
if (!lean_is_scalar(v_l_119_))
{
lean_object* v_r_120_; 
lean_inc_ref(v_l_119_);
v_r_120_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_120_);
if (!lean_is_scalar(v_r_120_))
{
lean_object* v_size_121_; lean_object* v_k_122_; lean_object* v_v_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_136_; 
v_size_121_ = lean_ctor_get(v_l_20_, 0);
v_k_122_ = lean_ctor_get(v_l_20_, 1);
v_v_123_ = lean_ctor_get(v_l_20_, 2);
v_isSharedCheck_136_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; lean_object* v_unused_138_; 
v_unused_137_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_137_);
v_unused_138_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_138_);
v___x_125_ = v_l_20_;
v_isShared_126_ = v_isSharedCheck_136_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_v_123_);
lean_inc(v_k_122_);
lean_inc(v_size_121_);
lean_dec(v_l_20_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_136_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v_size_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_131_; 
v_size_127_ = lean_ctor_get(v_r_120_, 0);
v___x_128_ = lean_nat_add(v___x_28_, v_size_121_);
lean_dec(v_size_121_);
v___x_129_ = lean_nat_add(v___x_28_, v_size_127_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 4, v_impl_27_);
lean_ctor_set(v___x_125_, 3, v_r_120_);
lean_ctor_set(v___x_125_, 2, v_v_19_);
lean_ctor_set(v___x_125_, 1, v_k_18_);
lean_ctor_set(v___x_125_, 0, v___x_129_);
v___x_131_ = v___x_125_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_129_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_135_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_135_, 3, v_r_120_);
lean_ctor_set(v_reuseFailAlloc_135_, 4, v_impl_27_);
v___x_131_ = v_reuseFailAlloc_135_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_133_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_131_);
lean_ctor_set(v___x_23_, 3, v_l_119_);
lean_ctor_set(v___x_23_, 2, v_v_123_);
lean_ctor_set(v___x_23_, 1, v_k_122_);
lean_ctor_set(v___x_23_, 0, v___x_128_);
v___x_133_ = v___x_23_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_k_122_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_v_123_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_l_119_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v___x_131_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
}
else
{
lean_object* v_k_139_; lean_object* v_v_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_151_; 
v_k_139_ = lean_ctor_get(v_l_20_, 1);
v_v_140_ = lean_ctor_get(v_l_20_, 2);
v_isSharedCheck_151_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_151_ == 0)
{
lean_object* v_unused_152_; lean_object* v_unused_153_; lean_object* v_unused_154_; 
v_unused_152_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_152_);
v_unused_153_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_153_);
v_unused_154_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_154_);
v___x_142_ = v_l_20_;
v_isShared_143_ = v_isSharedCheck_151_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_v_140_);
lean_inc(v_k_139_);
lean_dec(v_l_20_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_151_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_144_; lean_object* v___x_146_; 
v___x_144_ = lean_unsigned_to_nat(3u);
if (v_isShared_143_ == 0)
{
lean_ctor_set(v___x_142_, 3, v_r_120_);
lean_ctor_set(v___x_142_, 2, v_v_19_);
lean_ctor_set(v___x_142_, 1, v_k_18_);
lean_ctor_set(v___x_142_, 0, v___x_28_);
v___x_146_ = v___x_142_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_150_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_150_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_150_, 3, v_r_120_);
lean_ctor_set(v_reuseFailAlloc_150_, 4, v_r_120_);
v___x_146_ = v_reuseFailAlloc_150_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
lean_object* v___x_148_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_146_);
lean_ctor_set(v___x_23_, 3, v_l_119_);
lean_ctor_set(v___x_23_, 2, v_v_140_);
lean_ctor_set(v___x_23_, 1, v_k_139_);
lean_ctor_set(v___x_23_, 0, v___x_144_);
v___x_148_ = v___x_23_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_k_139_);
lean_ctor_set(v_reuseFailAlloc_149_, 2, v_v_140_);
lean_ctor_set(v_reuseFailAlloc_149_, 3, v_l_119_);
lean_ctor_set(v_reuseFailAlloc_149_, 4, v___x_146_);
v___x_148_ = v_reuseFailAlloc_149_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
return v___x_148_;
}
}
}
}
}
else
{
lean_object* v_r_155_; 
v_r_155_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_155_);
if (!lean_is_scalar(v_r_155_))
{
lean_object* v_k_156_; lean_object* v_v_157_; lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_180_; 
lean_inc(v_l_119_);
v_k_156_ = lean_ctor_get(v_l_20_, 1);
v_v_157_ = lean_ctor_get(v_l_20_, 2);
v_isSharedCheck_180_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_180_ == 0)
{
lean_object* v_unused_181_; lean_object* v_unused_182_; lean_object* v_unused_183_; 
v_unused_181_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_181_);
v_unused_182_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_182_);
v_unused_183_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_183_);
v___x_159_ = v_l_20_;
v_isShared_160_ = v_isSharedCheck_180_;
goto v_resetjp_158_;
}
else
{
lean_inc(v_v_157_);
lean_inc(v_k_156_);
lean_dec(v_l_20_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_180_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v_k_161_; lean_object* v_v_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_176_; 
v_k_161_ = lean_ctor_get(v_r_155_, 1);
v_v_162_ = lean_ctor_get(v_r_155_, 2);
v_isSharedCheck_176_ = !lean_is_exclusive(v_r_155_);
if (v_isSharedCheck_176_ == 0)
{
lean_object* v_unused_177_; lean_object* v_unused_178_; lean_object* v_unused_179_; 
v_unused_177_ = lean_ctor_get(v_r_155_, 4);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_r_155_, 3);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_r_155_, 0);
lean_dec(v_unused_179_);
v___x_164_ = v_r_155_;
v_isShared_165_ = v_isSharedCheck_176_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_v_162_);
lean_inc(v_k_161_);
lean_dec(v_r_155_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_176_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; lean_object* v___x_168_; 
v___x_166_ = lean_unsigned_to_nat(3u);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 4, v_l_119_);
lean_ctor_set(v___x_164_, 3, v_l_119_);
lean_ctor_set(v___x_164_, 2, v_v_157_);
lean_ctor_set(v___x_164_, 1, v_k_156_);
lean_ctor_set(v___x_164_, 0, v___x_28_);
v___x_168_ = v___x_164_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_k_156_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v_v_157_);
lean_ctor_set(v_reuseFailAlloc_175_, 3, v_l_119_);
lean_ctor_set(v_reuseFailAlloc_175_, 4, v_l_119_);
v___x_168_ = v_reuseFailAlloc_175_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
lean_object* v___x_170_; 
if (v_isShared_160_ == 0)
{
lean_ctor_set(v___x_159_, 4, v_l_119_);
lean_ctor_set(v___x_159_, 2, v_v_19_);
lean_ctor_set(v___x_159_, 1, v_k_18_);
lean_ctor_set(v___x_159_, 0, v___x_28_);
v___x_170_ = v___x_159_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_174_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_174_, 3, v_l_119_);
lean_ctor_set(v_reuseFailAlloc_174_, 4, v_l_119_);
v___x_170_ = v_reuseFailAlloc_174_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_172_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_170_);
lean_ctor_set(v___x_23_, 3, v___x_168_);
lean_ctor_set(v___x_23_, 2, v_v_162_);
lean_ctor_set(v___x_23_, 1, v_k_161_);
lean_ctor_set(v___x_23_, 0, v___x_166_);
v___x_172_ = v___x_23_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_k_161_);
lean_ctor_set(v_reuseFailAlloc_173_, 2, v_v_162_);
lean_ctor_set(v_reuseFailAlloc_173_, 3, v___x_168_);
lean_ctor_set(v_reuseFailAlloc_173_, 4, v___x_170_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
}
}
}
}
else
{
lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_184_ = lean_unsigned_to_nat(2u);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_r_155_);
lean_ctor_set(v___x_23_, 0, v___x_184_);
v___x_186_ = v___x_23_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_187_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_187_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_187_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_187_, 4, v_r_155_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
}
}
else
{
lean_object* v___x_189_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_l_20_);
lean_ctor_set(v___x_23_, 0, v___x_28_);
v___x_189_ = v___x_23_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_190_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_190_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_190_, 4, v_l_20_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
else
{
lean_del_object(v___x_23_);
lean_dec(v_v_19_);
lean_dec(v_k_18_);
if (!lean_is_scalar(v_l_20_))
{
if (!lean_is_scalar(v_r_21_))
{
lean_object* v_size_191_; lean_object* v_k_192_; lean_object* v_v_193_; lean_object* v_l_194_; lean_object* v_r_195_; lean_object* v_size_196_; lean_object* v_k_197_; lean_object* v_v_198_; lean_object* v_l_199_; lean_object* v_r_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v_size_191_ = lean_ctor_get(v_l_20_, 0);
v_k_192_ = lean_ctor_get(v_l_20_, 1);
v_v_193_ = lean_ctor_get(v_l_20_, 2);
v_l_194_ = lean_ctor_get(v_l_20_, 3);
v_r_195_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_195_);
v_size_196_ = lean_ctor_get(v_r_21_, 0);
v_k_197_ = lean_ctor_get(v_r_21_, 1);
v_v_198_ = lean_ctor_get(v_r_21_, 2);
v_l_199_ = lean_ctor_get(v_r_21_, 3);
lean_inc(v_l_199_);
v_r_200_ = lean_ctor_get(v_r_21_, 4);
v___x_201_ = lean_unsigned_to_nat(1u);
v___x_202_ = lean_nat_dec_lt(v_size_191_, v_size_196_);
if (v___x_202_ == 0)
{
lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_338_; 
lean_inc(v_l_194_);
lean_inc(v_v_193_);
lean_inc(v_k_192_);
v_isSharedCheck_338_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_338_ == 0)
{
lean_object* v_unused_339_; lean_object* v_unused_340_; lean_object* v_unused_341_; lean_object* v_unused_342_; lean_object* v_unused_343_; 
v_unused_339_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_339_);
v_unused_340_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_340_);
v_unused_341_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_341_);
v_unused_342_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_343_);
v___x_204_ = v_l_20_;
v_isShared_205_ = v_isSharedCheck_338_;
goto v_resetjp_203_;
}
else
{
lean_dec(v_l_20_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_338_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___x_206_; lean_object* v_tree_207_; 
v___x_206_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_192_, v_v_193_, v_l_194_, v_r_195_);
v_tree_207_ = lean_ctor_get(v___x_206_, 2);
if (!lean_is_scalar(v_tree_207_))
{
lean_object* v_k_208_; lean_object* v_v_209_; lean_object* v_size_210_; lean_object* v___x_211_; lean_object* v___x_212_; uint8_t v___x_213_; 
lean_inc_ref(v_tree_207_);
v_k_208_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_k_208_);
v_v_209_ = lean_ctor_get(v___x_206_, 1);
lean_inc(v_v_209_);
lean_dec_ref(v___x_206_);
v_size_210_ = lean_ctor_get(v_tree_207_, 0);
v___x_211_ = lean_unsigned_to_nat(3u);
v___x_212_ = lean_nat_mul(v___x_211_, v_size_210_);
v___x_213_ = lean_nat_dec_lt(v___x_212_, v_size_196_);
lean_dec(v___x_212_);
if (v___x_213_ == 0)
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_217_; 
lean_dec(v_l_199_);
v___x_214_ = lean_nat_add(v___x_201_, v_size_210_);
v___x_215_ = lean_nat_add(v___x_214_, v_size_196_);
lean_dec(v___x_214_);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v_r_21_);
lean_ctor_set(v___x_204_, 3, v_tree_207_);
lean_ctor_set(v___x_204_, 2, v_v_209_);
lean_ctor_set(v___x_204_, 1, v_k_208_);
lean_ctor_set(v___x_204_, 0, v___x_215_);
v___x_217_ = v___x_204_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_215_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_k_208_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_v_209_);
lean_ctor_set(v_reuseFailAlloc_218_, 3, v_tree_207_);
lean_ctor_set(v_reuseFailAlloc_218_, 4, v_r_21_);
v___x_217_ = v_reuseFailAlloc_218_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
return v___x_217_;
}
}
else
{
lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_273_; 
lean_inc(v_r_200_);
lean_inc(v_v_198_);
lean_inc(v_k_197_);
lean_inc(v_size_196_);
v_isSharedCheck_273_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_273_ == 0)
{
lean_object* v_unused_274_; lean_object* v_unused_275_; lean_object* v_unused_276_; lean_object* v_unused_277_; lean_object* v_unused_278_; 
v_unused_274_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_274_);
v_unused_275_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_275_);
v_unused_276_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_276_);
v_unused_277_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_277_);
v_unused_278_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_278_);
v___x_220_ = v_r_21_;
v_isShared_221_ = v_isSharedCheck_273_;
goto v_resetjp_219_;
}
else
{
lean_dec(v_r_21_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_273_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v_size_222_; lean_object* v_k_223_; lean_object* v_v_224_; lean_object* v_l_225_; lean_object* v_r_226_; lean_object* v_size_227_; lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v___x_230_; 
v_size_222_ = lean_ctor_get(v_l_199_, 0);
v_k_223_ = lean_ctor_get(v_l_199_, 1);
v_v_224_ = lean_ctor_get(v_l_199_, 2);
v_l_225_ = lean_ctor_get(v_l_199_, 3);
v_r_226_ = lean_ctor_get(v_l_199_, 4);
v_size_227_ = lean_ctor_get(v_r_200_, 0);
v___x_228_ = lean_unsigned_to_nat(2u);
v___x_229_ = lean_nat_mul(v___x_228_, v_size_227_);
v___x_230_ = lean_nat_dec_lt(v_size_222_, v___x_229_);
lean_dec(v___x_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_258_; 
lean_inc(v_r_226_);
lean_inc(v_l_225_);
lean_inc(v_v_224_);
lean_inc(v_k_223_);
v_isSharedCheck_258_ = !lean_is_exclusive(v_l_199_);
if (v_isSharedCheck_258_ == 0)
{
lean_object* v_unused_259_; lean_object* v_unused_260_; lean_object* v_unused_261_; lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_259_ = lean_ctor_get(v_l_199_, 4);
lean_dec(v_unused_259_);
v_unused_260_ = lean_ctor_get(v_l_199_, 3);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v_l_199_, 2);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_l_199_, 1);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_l_199_, 0);
lean_dec(v_unused_263_);
v___x_232_ = v_l_199_;
v_isShared_233_ = v_isSharedCheck_258_;
goto v_resetjp_231_;
}
else
{
lean_dec(v_l_199_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_258_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___y_239_; lean_object* v___y_248_; 
v___x_234_ = lean_nat_add(v___x_201_, v_size_210_);
v___x_235_ = lean_nat_add(v___x_234_, v_size_196_);
lean_dec(v_size_196_);
if (!lean_is_scalar(v_l_225_))
{
lean_object* v_size_256_; 
v_size_256_ = lean_ctor_get(v_l_225_, 0);
lean_inc(v_size_256_);
v___y_248_ = v_size_256_;
goto v___jp_247_;
}
else
{
lean_object* v___x_257_; 
v___x_257_ = lean_unsigned_to_nat(0u);
v___y_248_ = v___x_257_;
goto v___jp_247_;
}
v___jp_236_:
{
lean_object* v___x_240_; lean_object* v___x_242_; 
v___x_240_ = lean_nat_add(v___y_237_, v___y_239_);
lean_dec(v___y_239_);
lean_dec(v___y_237_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 4, v_r_200_);
lean_ctor_set(v___x_232_, 3, v_r_226_);
lean_ctor_set(v___x_232_, 2, v_v_198_);
lean_ctor_set(v___x_232_, 1, v_k_197_);
lean_ctor_set(v___x_232_, 0, v___x_240_);
v___x_242_ = v___x_232_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_k_197_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_v_198_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v_r_226_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v_r_200_);
v___x_242_ = v_reuseFailAlloc_246_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
lean_object* v___x_244_; 
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 4, v___x_242_);
lean_ctor_set(v___x_220_, 3, v___y_238_);
lean_ctor_set(v___x_220_, 2, v_v_224_);
lean_ctor_set(v___x_220_, 1, v_k_223_);
lean_ctor_set(v___x_220_, 0, v___x_235_);
v___x_244_ = v___x_220_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_k_223_);
lean_ctor_set(v_reuseFailAlloc_245_, 2, v_v_224_);
lean_ctor_set(v_reuseFailAlloc_245_, 3, v___y_238_);
lean_ctor_set(v_reuseFailAlloc_245_, 4, v___x_242_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
v___jp_247_:
{
lean_object* v___x_249_; lean_object* v___x_251_; 
v___x_249_ = lean_nat_add(v___x_234_, v___y_248_);
lean_dec(v___y_248_);
lean_dec(v___x_234_);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v_l_225_);
lean_ctor_set(v___x_204_, 3, v_tree_207_);
lean_ctor_set(v___x_204_, 2, v_v_209_);
lean_ctor_set(v___x_204_, 1, v_k_208_);
lean_ctor_set(v___x_204_, 0, v___x_249_);
v___x_251_ = v___x_204_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_249_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_k_208_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_v_209_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v_tree_207_);
lean_ctor_set(v_reuseFailAlloc_255_, 4, v_l_225_);
v___x_251_ = v_reuseFailAlloc_255_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
lean_object* v___x_252_; 
v___x_252_ = lean_nat_add(v___x_201_, v_size_227_);
if (!lean_is_scalar(v_r_226_))
{
lean_object* v_size_253_; 
v_size_253_ = lean_ctor_get(v_r_226_, 0);
lean_inc(v_size_253_);
v___y_237_ = v___x_252_;
v___y_238_ = v___x_251_;
v___y_239_ = v_size_253_;
goto v___jp_236_;
}
else
{
lean_object* v___x_254_; 
v___x_254_ = lean_unsigned_to_nat(0u);
v___y_237_ = v___x_252_;
v___y_238_ = v___x_251_;
v___y_239_ = v___x_254_;
goto v___jp_236_;
}
}
}
}
}
else
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_268_; 
v___x_264_ = lean_nat_add(v___x_201_, v_size_210_);
v___x_265_ = lean_nat_add(v___x_264_, v_size_196_);
lean_dec(v_size_196_);
v___x_266_ = lean_nat_add(v___x_264_, v_size_222_);
lean_dec(v___x_264_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 4, v_l_199_);
lean_ctor_set(v___x_220_, 3, v_tree_207_);
lean_ctor_set(v___x_220_, 2, v_v_209_);
lean_ctor_set(v___x_220_, 1, v_k_208_);
lean_ctor_set(v___x_220_, 0, v___x_266_);
v___x_268_ = v___x_220_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_k_208_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v_v_209_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_tree_207_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v_l_199_);
v___x_268_ = v_reuseFailAlloc_272_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
lean_object* v___x_270_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v_r_200_);
lean_ctor_set(v___x_204_, 3, v___x_268_);
lean_ctor_set(v___x_204_, 2, v_v_198_);
lean_ctor_set(v___x_204_, 1, v_k_197_);
lean_ctor_set(v___x_204_, 0, v___x_265_);
v___x_270_ = v___x_204_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_k_197_);
lean_ctor_set(v_reuseFailAlloc_271_, 2, v_v_198_);
lean_ctor_set(v_reuseFailAlloc_271_, 3, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_271_, 4, v_r_200_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
}
}
}
}
else
{
lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_332_; 
lean_inc(v_r_200_);
lean_inc(v_v_198_);
lean_inc(v_k_197_);
lean_inc(v_size_196_);
v_isSharedCheck_332_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_332_ == 0)
{
lean_object* v_unused_333_; lean_object* v_unused_334_; lean_object* v_unused_335_; lean_object* v_unused_336_; lean_object* v_unused_337_; 
v_unused_333_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_333_);
v_unused_334_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_335_);
v_unused_336_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_336_);
v_unused_337_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_337_);
v___x_280_ = v_r_21_;
v_isShared_281_ = v_isSharedCheck_332_;
goto v_resetjp_279_;
}
else
{
lean_dec(v_r_21_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_332_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
if (!lean_is_scalar(v_l_199_))
{
if (!lean_is_scalar(v_r_200_))
{
lean_object* v_k_282_; lean_object* v_v_283_; lean_object* v_size_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_288_; 
lean_inc(v_tree_207_);
v_k_282_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_k_282_);
v_v_283_ = lean_ctor_get(v___x_206_, 1);
lean_inc(v_v_283_);
lean_dec_ref(v___x_206_);
v_size_284_ = lean_ctor_get(v_l_199_, 0);
v___x_285_ = lean_nat_add(v___x_201_, v_size_196_);
lean_dec(v_size_196_);
v___x_286_ = lean_nat_add(v___x_201_, v_size_284_);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 4, v_l_199_);
lean_ctor_set(v___x_280_, 3, v_tree_207_);
lean_ctor_set(v___x_280_, 2, v_v_283_);
lean_ctor_set(v___x_280_, 1, v_k_282_);
lean_ctor_set(v___x_280_, 0, v___x_286_);
v___x_288_ = v___x_280_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_286_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_k_282_);
lean_ctor_set(v_reuseFailAlloc_292_, 2, v_v_283_);
lean_ctor_set(v_reuseFailAlloc_292_, 3, v_tree_207_);
lean_ctor_set(v_reuseFailAlloc_292_, 4, v_l_199_);
v___x_288_ = v_reuseFailAlloc_292_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
lean_object* v___x_290_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v_r_200_);
lean_ctor_set(v___x_204_, 3, v___x_288_);
lean_ctor_set(v___x_204_, 2, v_v_198_);
lean_ctor_set(v___x_204_, 1, v_k_197_);
lean_ctor_set(v___x_204_, 0, v___x_285_);
v___x_290_ = v___x_204_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_291_; 
v_reuseFailAlloc_291_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_291_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_291_, 1, v_k_197_);
lean_ctor_set(v_reuseFailAlloc_291_, 2, v_v_198_);
lean_ctor_set(v_reuseFailAlloc_291_, 3, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_291_, 4, v_r_200_);
v___x_290_ = v_reuseFailAlloc_291_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
return v___x_290_;
}
}
}
else
{
lean_object* v_k_293_; lean_object* v_v_294_; lean_object* v_k_295_; lean_object* v_v_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_310_; 
lean_dec(v_size_196_);
v_k_293_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_k_293_);
v_v_294_ = lean_ctor_get(v___x_206_, 1);
lean_inc(v_v_294_);
lean_dec_ref(v___x_206_);
v_k_295_ = lean_ctor_get(v_l_199_, 1);
v_v_296_ = lean_ctor_get(v_l_199_, 2);
v_isSharedCheck_310_ = !lean_is_exclusive(v_l_199_);
if (v_isSharedCheck_310_ == 0)
{
lean_object* v_unused_311_; lean_object* v_unused_312_; lean_object* v_unused_313_; 
v_unused_311_ = lean_ctor_get(v_l_199_, 4);
lean_dec(v_unused_311_);
v_unused_312_ = lean_ctor_get(v_l_199_, 3);
lean_dec(v_unused_312_);
v_unused_313_ = lean_ctor_get(v_l_199_, 0);
lean_dec(v_unused_313_);
v___x_298_ = v_l_199_;
v_isShared_299_ = v_isSharedCheck_310_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_v_296_);
lean_inc(v_k_295_);
lean_dec(v_l_199_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_310_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_300_ = lean_unsigned_to_nat(3u);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 4, v_r_200_);
lean_ctor_set(v___x_298_, 3, v_r_200_);
lean_ctor_set(v___x_298_, 2, v_v_294_);
lean_ctor_set(v___x_298_, 1, v_k_293_);
lean_ctor_set(v___x_298_, 0, v___x_201_);
v___x_302_ = v___x_298_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_k_293_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v_v_294_);
lean_ctor_set(v_reuseFailAlloc_309_, 3, v_r_200_);
lean_ctor_set(v_reuseFailAlloc_309_, 4, v_r_200_);
v___x_302_ = v_reuseFailAlloc_309_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_304_; 
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 3, v_r_200_);
lean_ctor_set(v___x_280_, 0, v___x_201_);
v___x_304_ = v___x_280_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_308_, 1, v_k_197_);
lean_ctor_set(v_reuseFailAlloc_308_, 2, v_v_198_);
lean_ctor_set(v_reuseFailAlloc_308_, 3, v_r_200_);
lean_ctor_set(v_reuseFailAlloc_308_, 4, v_r_200_);
v___x_304_ = v_reuseFailAlloc_308_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_306_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v___x_304_);
lean_ctor_set(v___x_204_, 3, v___x_302_);
lean_ctor_set(v___x_204_, 2, v_v_296_);
lean_ctor_set(v___x_204_, 1, v_k_295_);
lean_ctor_set(v___x_204_, 0, v___x_300_);
v___x_306_ = v___x_204_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_307_, 2, v_v_296_);
lean_ctor_set(v_reuseFailAlloc_307_, 3, v___x_302_);
lean_ctor_set(v_reuseFailAlloc_307_, 4, v___x_304_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_200_))
{
lean_object* v_k_314_; lean_object* v_v_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
lean_dec(v_size_196_);
v_k_314_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_k_314_);
v_v_315_ = lean_ctor_get(v___x_206_, 1);
lean_inc(v_v_315_);
lean_dec_ref(v___x_206_);
v___x_316_ = lean_unsigned_to_nat(3u);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 4, v_l_199_);
lean_ctor_set(v___x_280_, 2, v_v_315_);
lean_ctor_set(v___x_280_, 1, v_k_314_);
lean_ctor_set(v___x_280_, 0, v___x_201_);
v___x_318_ = v___x_280_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_322_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_322_, 3, v_l_199_);
lean_ctor_set(v_reuseFailAlloc_322_, 4, v_l_199_);
v___x_318_ = v_reuseFailAlloc_322_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_320_; 
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v_r_200_);
lean_ctor_set(v___x_204_, 3, v___x_318_);
lean_ctor_set(v___x_204_, 2, v_v_198_);
lean_ctor_set(v___x_204_, 1, v_k_197_);
lean_ctor_set(v___x_204_, 0, v___x_316_);
v___x_320_ = v___x_204_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_316_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_k_197_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_v_198_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_321_, 4, v_r_200_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
else
{
lean_object* v_k_323_; lean_object* v_v_324_; lean_object* v___x_326_; 
v_k_323_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_k_323_);
v_v_324_ = lean_ctor_get(v___x_206_, 1);
lean_inc(v_v_324_);
lean_dec_ref(v___x_206_);
if (v_isShared_281_ == 0)
{
lean_ctor_set(v___x_280_, 3, v_r_200_);
v___x_326_ = v___x_280_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_size_196_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_k_197_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v_v_198_);
lean_ctor_set(v_reuseFailAlloc_331_, 3, v_r_200_);
lean_ctor_set(v_reuseFailAlloc_331_, 4, v_r_200_);
v___x_326_ = v_reuseFailAlloc_331_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; lean_object* v___x_329_; 
v___x_327_ = lean_unsigned_to_nat(2u);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 4, v___x_326_);
lean_ctor_set(v___x_204_, 3, v_r_200_);
lean_ctor_set(v___x_204_, 2, v_v_324_);
lean_ctor_set(v___x_204_, 1, v_k_323_);
lean_ctor_set(v___x_204_, 0, v___x_327_);
v___x_329_ = v___x_204_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_327_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_k_323_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_v_324_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v_r_200_);
lean_ctor_set(v_reuseFailAlloc_330_, 4, v___x_326_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_496_; 
lean_inc(v_r_200_);
lean_inc(v_v_198_);
lean_inc(v_k_197_);
v_isSharedCheck_496_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_496_ == 0)
{
lean_object* v_unused_497_; lean_object* v_unused_498_; lean_object* v_unused_499_; lean_object* v_unused_500_; lean_object* v_unused_501_; 
v_unused_497_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_497_);
v_unused_498_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_498_);
v_unused_499_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_499_);
v_unused_500_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_500_);
v_unused_501_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_501_);
v___x_345_ = v_r_21_;
v_isShared_346_ = v_isSharedCheck_496_;
goto v_resetjp_344_;
}
else
{
lean_dec(v_r_21_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_496_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_347_; lean_object* v_tree_348_; 
v___x_347_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_197_, v_v_198_, v_l_199_, v_r_200_);
v_tree_348_ = lean_ctor_get(v___x_347_, 2);
lean_inc(v_tree_348_);
if (!lean_is_scalar(v_tree_348_))
{
lean_object* v_k_349_; lean_object* v_v_350_; lean_object* v_size_351_; lean_object* v___x_352_; lean_object* v___x_353_; uint8_t v___x_354_; 
v_k_349_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_k_349_);
v_v_350_ = lean_ctor_get(v___x_347_, 1);
lean_inc(v_v_350_);
lean_dec_ref(v___x_347_);
v_size_351_ = lean_ctor_get(v_tree_348_, 0);
v___x_352_ = lean_unsigned_to_nat(3u);
v___x_353_ = lean_nat_mul(v___x_352_, v_size_351_);
v___x_354_ = lean_nat_dec_lt(v___x_353_, v_size_191_);
lean_dec(v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_358_; 
lean_dec(v_r_195_);
v___x_355_ = lean_nat_add(v___x_201_, v_size_191_);
v___x_356_ = lean_nat_add(v___x_355_, v_size_351_);
lean_dec(v___x_355_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_tree_348_);
lean_ctor_set(v___x_345_, 3, v_l_20_);
lean_ctor_set(v___x_345_, 2, v_v_350_);
lean_ctor_set(v___x_345_, 1, v_k_349_);
lean_ctor_set(v___x_345_, 0, v___x_356_);
v___x_358_ = v___x_345_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_k_349_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_v_350_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_359_, 4, v_tree_348_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
}
else
{
lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_425_; 
lean_inc(v_l_194_);
lean_inc(v_v_193_);
lean_inc(v_k_192_);
lean_inc(v_size_191_);
v_isSharedCheck_425_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; lean_object* v_unused_427_; lean_object* v_unused_428_; lean_object* v_unused_429_; lean_object* v_unused_430_; 
v_unused_426_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_426_);
v_unused_427_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_427_);
v_unused_428_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_428_);
v_unused_429_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_429_);
v_unused_430_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_430_);
v___x_361_ = v_l_20_;
v_isShared_362_ = v_isSharedCheck_425_;
goto v_resetjp_360_;
}
else
{
lean_dec(v_l_20_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_425_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v_size_363_; lean_object* v_size_364_; lean_object* v_k_365_; lean_object* v_v_366_; lean_object* v_l_367_; lean_object* v_r_368_; lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v___x_371_; 
v_size_363_ = lean_ctor_get(v_l_194_, 0);
v_size_364_ = lean_ctor_get(v_r_195_, 0);
v_k_365_ = lean_ctor_get(v_r_195_, 1);
v_v_366_ = lean_ctor_get(v_r_195_, 2);
v_l_367_ = lean_ctor_get(v_r_195_, 3);
v_r_368_ = lean_ctor_get(v_r_195_, 4);
v___x_369_ = lean_unsigned_to_nat(2u);
v___x_370_ = lean_nat_mul(v___x_369_, v_size_363_);
v___x_371_ = lean_nat_dec_lt(v_size_364_, v___x_370_);
lean_dec(v___x_370_);
if (v___x_371_ == 0)
{
lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_409_; 
lean_inc(v_r_368_);
lean_inc(v_l_367_);
lean_inc(v_v_366_);
lean_inc(v_k_365_);
lean_del_object(v___x_361_);
v_isSharedCheck_409_ = !lean_is_exclusive(v_r_195_);
if (v_isSharedCheck_409_ == 0)
{
lean_object* v_unused_410_; lean_object* v_unused_411_; lean_object* v_unused_412_; lean_object* v_unused_413_; lean_object* v_unused_414_; 
v_unused_410_ = lean_ctor_get(v_r_195_, 4);
lean_dec(v_unused_410_);
v_unused_411_ = lean_ctor_get(v_r_195_, 3);
lean_dec(v_unused_411_);
v_unused_412_ = lean_ctor_get(v_r_195_, 2);
lean_dec(v_unused_412_);
v_unused_413_ = lean_ctor_get(v_r_195_, 1);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v_r_195_, 0);
lean_dec(v_unused_414_);
v___x_373_ = v_r_195_;
v_isShared_374_ = v_isSharedCheck_409_;
goto v_resetjp_372_;
}
else
{
lean_dec(v_r_195_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_409_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v___y_380_; lean_object* v___x_397_; lean_object* v___y_399_; 
v___x_375_ = lean_nat_add(v___x_201_, v_size_191_);
lean_dec(v_size_191_);
v___x_376_ = lean_nat_add(v___x_375_, v_size_351_);
lean_dec(v___x_375_);
v___x_397_ = lean_nat_add(v___x_201_, v_size_363_);
if (!lean_is_scalar(v_l_367_))
{
lean_object* v_size_407_; 
v_size_407_ = lean_ctor_get(v_l_367_, 0);
lean_inc(v_size_407_);
v___y_399_ = v_size_407_;
goto v___jp_398_;
}
else
{
lean_object* v___x_408_; 
v___x_408_ = lean_unsigned_to_nat(0u);
v___y_399_ = v___x_408_;
goto v___jp_398_;
}
v___jp_377_:
{
lean_object* v___x_381_; lean_object* v___x_383_; 
v___x_381_ = lean_nat_add(v___y_378_, v___y_380_);
lean_dec(v___y_380_);
lean_dec(v___y_378_);
lean_inc_ref(v_tree_348_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 4, v_tree_348_);
lean_ctor_set(v___x_373_, 3, v_r_368_);
lean_ctor_set(v___x_373_, 2, v_v_350_);
lean_ctor_set(v___x_373_, 1, v_k_349_);
lean_ctor_set(v___x_373_, 0, v___x_381_);
v___x_383_ = v___x_373_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v___x_381_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_k_349_);
lean_ctor_set(v_reuseFailAlloc_396_, 2, v_v_350_);
lean_ctor_set(v_reuseFailAlloc_396_, 3, v_r_368_);
lean_ctor_set(v_reuseFailAlloc_396_, 4, v_tree_348_);
v___x_383_ = v_reuseFailAlloc_396_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_390_; 
v_isSharedCheck_390_ = !lean_is_exclusive(v_tree_348_);
if (v_isSharedCheck_390_ == 0)
{
lean_object* v_unused_391_; lean_object* v_unused_392_; lean_object* v_unused_393_; lean_object* v_unused_394_; lean_object* v_unused_395_; 
v_unused_391_ = lean_ctor_get(v_tree_348_, 4);
lean_dec(v_unused_391_);
v_unused_392_ = lean_ctor_get(v_tree_348_, 3);
lean_dec(v_unused_392_);
v_unused_393_ = lean_ctor_get(v_tree_348_, 2);
lean_dec(v_unused_393_);
v_unused_394_ = lean_ctor_get(v_tree_348_, 1);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_tree_348_, 0);
lean_dec(v_unused_395_);
v___x_385_ = v_tree_348_;
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
else
{
lean_dec(v_tree_348_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_388_; 
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 4, v___x_383_);
lean_ctor_set(v___x_385_, 3, v___y_379_);
lean_ctor_set(v___x_385_, 2, v_v_366_);
lean_ctor_set(v___x_385_, 1, v_k_365_);
lean_ctor_set(v___x_385_, 0, v___x_376_);
v___x_388_ = v___x_385_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_389_, 1, v_k_365_);
lean_ctor_set(v_reuseFailAlloc_389_, 2, v_v_366_);
lean_ctor_set(v_reuseFailAlloc_389_, 3, v___y_379_);
lean_ctor_set(v_reuseFailAlloc_389_, 4, v___x_383_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
}
v___jp_398_:
{
lean_object* v___x_400_; lean_object* v___x_402_; 
v___x_400_ = lean_nat_add(v___x_397_, v___y_399_);
lean_dec(v___y_399_);
lean_dec(v___x_397_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_l_367_);
lean_ctor_set(v___x_345_, 3, v_l_194_);
lean_ctor_set(v___x_345_, 2, v_v_193_);
lean_ctor_set(v___x_345_, 1, v_k_192_);
lean_ctor_set(v___x_345_, 0, v___x_400_);
v___x_402_ = v___x_345_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_400_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_k_192_);
lean_ctor_set(v_reuseFailAlloc_406_, 2, v_v_193_);
lean_ctor_set(v_reuseFailAlloc_406_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_406_, 4, v_l_367_);
v___x_402_ = v_reuseFailAlloc_406_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
lean_object* v___x_403_; 
v___x_403_ = lean_nat_add(v___x_201_, v_size_351_);
if (!lean_is_scalar(v_r_368_))
{
lean_object* v_size_404_; 
v_size_404_ = lean_ctor_get(v_r_368_, 0);
lean_inc(v_size_404_);
v___y_378_ = v___x_403_;
v___y_379_ = v___x_402_;
v___y_380_ = v_size_404_;
goto v___jp_377_;
}
else
{
lean_object* v___x_405_; 
v___x_405_ = lean_unsigned_to_nat(0u);
v___y_378_ = v___x_403_;
v___y_379_ = v___x_402_;
v___y_380_ = v___x_405_;
goto v___jp_377_;
}
}
}
}
}
else
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_420_; 
v___x_415_ = lean_nat_add(v___x_201_, v_size_191_);
lean_dec(v_size_191_);
v___x_416_ = lean_nat_add(v___x_415_, v_size_351_);
lean_dec(v___x_415_);
v___x_417_ = lean_nat_add(v___x_201_, v_size_351_);
v___x_418_ = lean_nat_add(v___x_417_, v_size_364_);
lean_dec(v___x_417_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_tree_348_);
lean_ctor_set(v___x_345_, 3, v_r_195_);
lean_ctor_set(v___x_345_, 2, v_v_350_);
lean_ctor_set(v___x_345_, 1, v_k_349_);
lean_ctor_set(v___x_345_, 0, v___x_418_);
v___x_420_ = v___x_345_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_418_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_k_349_);
lean_ctor_set(v_reuseFailAlloc_424_, 2, v_v_350_);
lean_ctor_set(v_reuseFailAlloc_424_, 3, v_r_195_);
lean_ctor_set(v_reuseFailAlloc_424_, 4, v_tree_348_);
v___x_420_ = v_reuseFailAlloc_424_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v___x_422_; 
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 4, v___x_420_);
lean_ctor_set(v___x_361_, 0, v___x_416_);
v___x_422_ = v___x_361_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_416_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_k_192_);
lean_ctor_set(v_reuseFailAlloc_423_, 2, v_v_193_);
lean_ctor_set(v_reuseFailAlloc_423_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_423_, 4, v___x_420_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
return v___x_422_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_194_))
{
lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_454_; 
lean_inc_ref(v_l_194_);
lean_inc(v_v_193_);
lean_inc(v_k_192_);
lean_inc(v_size_191_);
v_isSharedCheck_454_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_454_ == 0)
{
lean_object* v_unused_455_; lean_object* v_unused_456_; lean_object* v_unused_457_; lean_object* v_unused_458_; lean_object* v_unused_459_; 
v_unused_455_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_455_);
v_unused_456_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_456_);
v_unused_457_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_457_);
v_unused_458_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_458_);
v_unused_459_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_459_);
v___x_432_ = v_l_20_;
v_isShared_433_ = v_isSharedCheck_454_;
goto v_resetjp_431_;
}
else
{
lean_dec(v_l_20_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_454_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
if (!lean_is_scalar(v_r_195_))
{
lean_object* v_k_434_; lean_object* v_v_435_; lean_object* v_size_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_440_; 
v_k_434_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_k_434_);
v_v_435_ = lean_ctor_get(v___x_347_, 1);
lean_inc(v_v_435_);
lean_dec_ref(v___x_347_);
v_size_436_ = lean_ctor_get(v_r_195_, 0);
v___x_437_ = lean_nat_add(v___x_201_, v_size_191_);
lean_dec(v_size_191_);
v___x_438_ = lean_nat_add(v___x_201_, v_size_436_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_tree_348_);
lean_ctor_set(v___x_345_, 3, v_r_195_);
lean_ctor_set(v___x_345_, 2, v_v_435_);
lean_ctor_set(v___x_345_, 1, v_k_434_);
lean_ctor_set(v___x_345_, 0, v___x_438_);
v___x_440_ = v___x_345_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v_k_434_);
lean_ctor_set(v_reuseFailAlloc_444_, 2, v_v_435_);
lean_ctor_set(v_reuseFailAlloc_444_, 3, v_r_195_);
lean_ctor_set(v_reuseFailAlloc_444_, 4, v_tree_348_);
v___x_440_ = v_reuseFailAlloc_444_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
lean_object* v___x_442_; 
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 4, v___x_440_);
lean_ctor_set(v___x_432_, 0, v___x_437_);
v___x_442_ = v___x_432_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_k_192_);
lean_ctor_set(v_reuseFailAlloc_443_, 2, v_v_193_);
lean_ctor_set(v_reuseFailAlloc_443_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_443_, 4, v___x_440_);
v___x_442_ = v_reuseFailAlloc_443_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
return v___x_442_;
}
}
}
else
{
lean_object* v_k_445_; lean_object* v_v_446_; lean_object* v___x_447_; lean_object* v___x_449_; 
lean_dec(v_size_191_);
v_k_445_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_k_445_);
v_v_446_ = lean_ctor_get(v___x_347_, 1);
lean_inc(v_v_446_);
lean_dec_ref(v___x_347_);
v___x_447_ = lean_unsigned_to_nat(3u);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_r_195_);
lean_ctor_set(v___x_345_, 3, v_r_195_);
lean_ctor_set(v___x_345_, 2, v_v_446_);
lean_ctor_set(v___x_345_, 1, v_k_445_);
lean_ctor_set(v___x_345_, 0, v___x_201_);
v___x_449_ = v___x_345_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_453_, 1, v_k_445_);
lean_ctor_set(v_reuseFailAlloc_453_, 2, v_v_446_);
lean_ctor_set(v_reuseFailAlloc_453_, 3, v_r_195_);
lean_ctor_set(v_reuseFailAlloc_453_, 4, v_r_195_);
v___x_449_ = v_reuseFailAlloc_453_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_433_ == 0)
{
lean_ctor_set(v___x_432_, 4, v___x_449_);
lean_ctor_set(v___x_432_, 0, v___x_447_);
v___x_451_ = v___x_432_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_447_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_k_192_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v_v_193_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v___x_449_);
v___x_451_ = v_reuseFailAlloc_452_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
return v___x_451_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_195_))
{
lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_484_; 
lean_inc(v_l_194_);
lean_inc(v_v_193_);
lean_inc(v_k_192_);
v_isSharedCheck_484_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; lean_object* v_unused_486_; lean_object* v_unused_487_; lean_object* v_unused_488_; lean_object* v_unused_489_; 
v_unused_485_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_485_);
v_unused_486_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_487_);
v_unused_488_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_488_);
v_unused_489_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_489_);
v___x_461_ = v_l_20_;
v_isShared_462_ = v_isSharedCheck_484_;
goto v_resetjp_460_;
}
else
{
lean_dec(v_l_20_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_484_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v_k_463_; lean_object* v_v_464_; lean_object* v_k_465_; lean_object* v_v_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_480_; 
v_k_463_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_k_463_);
v_v_464_ = lean_ctor_get(v___x_347_, 1);
lean_inc(v_v_464_);
lean_dec_ref(v___x_347_);
v_k_465_ = lean_ctor_get(v_r_195_, 1);
v_v_466_ = lean_ctor_get(v_r_195_, 2);
v_isSharedCheck_480_ = !lean_is_exclusive(v_r_195_);
if (v_isSharedCheck_480_ == 0)
{
lean_object* v_unused_481_; lean_object* v_unused_482_; lean_object* v_unused_483_; 
v_unused_481_ = lean_ctor_get(v_r_195_, 4);
lean_dec(v_unused_481_);
v_unused_482_ = lean_ctor_get(v_r_195_, 3);
lean_dec(v_unused_482_);
v_unused_483_ = lean_ctor_get(v_r_195_, 0);
lean_dec(v_unused_483_);
v___x_468_ = v_r_195_;
v_isShared_469_ = v_isSharedCheck_480_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_v_466_);
lean_inc(v_k_465_);
lean_dec(v_r_195_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_480_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_470_; lean_object* v___x_472_; 
v___x_470_ = lean_unsigned_to_nat(3u);
if (v_isShared_469_ == 0)
{
lean_ctor_set(v___x_468_, 4, v_l_194_);
lean_ctor_set(v___x_468_, 3, v_l_194_);
lean_ctor_set(v___x_468_, 2, v_v_193_);
lean_ctor_set(v___x_468_, 1, v_k_192_);
lean_ctor_set(v___x_468_, 0, v___x_201_);
v___x_472_ = v___x_468_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_k_192_);
lean_ctor_set(v_reuseFailAlloc_479_, 2, v_v_193_);
lean_ctor_set(v_reuseFailAlloc_479_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_479_, 4, v_l_194_);
v___x_472_ = v_reuseFailAlloc_479_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
lean_object* v___x_474_; 
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_l_194_);
lean_ctor_set(v___x_345_, 3, v_l_194_);
lean_ctor_set(v___x_345_, 2, v_v_464_);
lean_ctor_set(v___x_345_, 1, v_k_463_);
lean_ctor_set(v___x_345_, 0, v___x_201_);
v___x_474_ = v___x_345_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v___x_201_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v_k_463_);
lean_ctor_set(v_reuseFailAlloc_478_, 2, v_v_464_);
lean_ctor_set(v_reuseFailAlloc_478_, 3, v_l_194_);
lean_ctor_set(v_reuseFailAlloc_478_, 4, v_l_194_);
v___x_474_ = v_reuseFailAlloc_478_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
lean_object* v___x_476_; 
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 4, v___x_474_);
lean_ctor_set(v___x_461_, 3, v___x_472_);
lean_ctor_set(v___x_461_, 2, v_v_466_);
lean_ctor_set(v___x_461_, 1, v_k_465_);
lean_ctor_set(v___x_461_, 0, v___x_470_);
v___x_476_ = v___x_461_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_470_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v_k_465_);
lean_ctor_set(v_reuseFailAlloc_477_, 2, v_v_466_);
lean_ctor_set(v_reuseFailAlloc_477_, 3, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_477_, 4, v___x_474_);
v___x_476_ = v_reuseFailAlloc_477_;
goto v_reusejp_475_;
}
v_reusejp_475_:
{
return v___x_476_;
}
}
}
}
}
}
else
{
lean_object* v_k_490_; lean_object* v_v_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
v_k_490_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_k_490_);
v_v_491_ = lean_ctor_get(v___x_347_, 1);
lean_inc(v_v_491_);
lean_dec_ref(v___x_347_);
v___x_492_ = lean_unsigned_to_nat(2u);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 4, v_r_195_);
lean_ctor_set(v___x_345_, 3, v_l_20_);
lean_ctor_set(v___x_345_, 2, v_v_491_);
lean_ctor_set(v___x_345_, 1, v_k_490_);
lean_ctor_set(v___x_345_, 0, v___x_492_);
v___x_494_ = v___x_345_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_495_; 
v_reuseFailAlloc_495_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_495_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_495_, 1, v_k_490_);
lean_ctor_set(v_reuseFailAlloc_495_, 2, v_v_491_);
lean_ctor_set(v_reuseFailAlloc_495_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_495_, 4, v_r_195_);
v___x_494_ = v_reuseFailAlloc_495_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
return v___x_494_;
}
}
}
}
}
}
}
else
{
return v_l_20_;
}
}
else
{
return v_r_21_;
}
}
}
else
{
lean_object* v_impl_502_; lean_object* v___x_503_; 
v_impl_502_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_16_, v_l_20_);
v___x_503_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_502_))
{
if (!lean_is_scalar(v_r_21_))
{
lean_object* v_size_504_; lean_object* v_size_505_; lean_object* v_k_506_; lean_object* v_v_507_; lean_object* v_l_508_; lean_object* v_r_509_; lean_object* v___x_510_; lean_object* v___x_511_; uint8_t v___x_512_; 
v_size_504_ = lean_ctor_get(v_impl_502_, 0);
v_size_505_ = lean_ctor_get(v_r_21_, 0);
v_k_506_ = lean_ctor_get(v_r_21_, 1);
v_v_507_ = lean_ctor_get(v_r_21_, 2);
v_l_508_ = lean_ctor_get(v_r_21_, 3);
lean_inc(v_l_508_);
v_r_509_ = lean_ctor_get(v_r_21_, 4);
v___x_510_ = lean_unsigned_to_nat(3u);
v___x_511_ = lean_nat_mul(v___x_510_, v_size_504_);
v___x_512_ = lean_nat_dec_lt(v___x_511_, v_size_505_);
lean_dec(v___x_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_516_; 
lean_dec(v_l_508_);
v___x_513_ = lean_nat_add(v___x_503_, v_size_504_);
v___x_514_ = lean_nat_add(v___x_513_, v_size_505_);
lean_dec(v___x_513_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 3, v_impl_502_);
lean_ctor_set(v___x_23_, 0, v___x_514_);
v___x_516_ = v___x_23_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_517_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_517_, 3, v_impl_502_);
lean_ctor_set(v_reuseFailAlloc_517_, 4, v_r_21_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
else
{
lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_581_; 
lean_inc(v_r_509_);
lean_inc(v_v_507_);
lean_inc(v_k_506_);
lean_inc(v_size_505_);
v_isSharedCheck_581_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_581_ == 0)
{
lean_object* v_unused_582_; lean_object* v_unused_583_; lean_object* v_unused_584_; lean_object* v_unused_585_; lean_object* v_unused_586_; 
v_unused_582_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_582_);
v_unused_583_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_583_);
v_unused_584_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_584_);
v_unused_585_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_585_);
v_unused_586_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_586_);
v___x_519_ = v_r_21_;
v_isShared_520_ = v_isSharedCheck_581_;
goto v_resetjp_518_;
}
else
{
lean_dec(v_r_21_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_581_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v_size_521_; lean_object* v_k_522_; lean_object* v_v_523_; lean_object* v_l_524_; lean_object* v_r_525_; lean_object* v_size_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v___x_529_; 
v_size_521_ = lean_ctor_get(v_l_508_, 0);
v_k_522_ = lean_ctor_get(v_l_508_, 1);
v_v_523_ = lean_ctor_get(v_l_508_, 2);
v_l_524_ = lean_ctor_get(v_l_508_, 3);
v_r_525_ = lean_ctor_get(v_l_508_, 4);
v_size_526_ = lean_ctor_get(v_r_509_, 0);
v___x_527_ = lean_unsigned_to_nat(2u);
v___x_528_ = lean_nat_mul(v___x_527_, v_size_526_);
v___x_529_ = lean_nat_dec_lt(v_size_521_, v___x_528_);
lean_dec(v___x_528_);
if (v___x_529_ == 0)
{
lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_557_; 
lean_inc(v_r_525_);
lean_inc(v_l_524_);
lean_inc(v_v_523_);
lean_inc(v_k_522_);
v_isSharedCheck_557_ = !lean_is_exclusive(v_l_508_);
if (v_isSharedCheck_557_ == 0)
{
lean_object* v_unused_558_; lean_object* v_unused_559_; lean_object* v_unused_560_; lean_object* v_unused_561_; lean_object* v_unused_562_; 
v_unused_558_ = lean_ctor_get(v_l_508_, 4);
lean_dec(v_unused_558_);
v_unused_559_ = lean_ctor_get(v_l_508_, 3);
lean_dec(v_unused_559_);
v_unused_560_ = lean_ctor_get(v_l_508_, 2);
lean_dec(v_unused_560_);
v_unused_561_ = lean_ctor_get(v_l_508_, 1);
lean_dec(v_unused_561_);
v_unused_562_ = lean_ctor_get(v_l_508_, 0);
lean_dec(v_unused_562_);
v___x_531_ = v_l_508_;
v_isShared_532_ = v_isSharedCheck_557_;
goto v_resetjp_530_;
}
else
{
lean_dec(v_l_508_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_557_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v___y_547_; 
v___x_533_ = lean_nat_add(v___x_503_, v_size_504_);
v___x_534_ = lean_nat_add(v___x_533_, v_size_505_);
lean_dec(v_size_505_);
if (!lean_is_scalar(v_l_524_))
{
lean_object* v_size_555_; 
v_size_555_ = lean_ctor_get(v_l_524_, 0);
lean_inc(v_size_555_);
v___y_547_ = v_size_555_;
goto v___jp_546_;
}
else
{
lean_object* v___x_556_; 
v___x_556_ = lean_unsigned_to_nat(0u);
v___y_547_ = v___x_556_;
goto v___jp_546_;
}
v___jp_535_:
{
lean_object* v___x_539_; lean_object* v___x_541_; 
v___x_539_ = lean_nat_add(v___y_537_, v___y_538_);
lean_dec(v___y_538_);
lean_dec(v___y_537_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 4, v_r_509_);
lean_ctor_set(v___x_531_, 3, v_r_525_);
lean_ctor_set(v___x_531_, 2, v_v_507_);
lean_ctor_set(v___x_531_, 1, v_k_506_);
lean_ctor_set(v___x_531_, 0, v___x_539_);
v___x_541_ = v___x_531_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_k_506_);
lean_ctor_set(v_reuseFailAlloc_545_, 2, v_v_507_);
lean_ctor_set(v_reuseFailAlloc_545_, 3, v_r_525_);
lean_ctor_set(v_reuseFailAlloc_545_, 4, v_r_509_);
v___x_541_ = v_reuseFailAlloc_545_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
lean_object* v___x_543_; 
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 4, v___x_541_);
lean_ctor_set(v___x_519_, 3, v___y_536_);
lean_ctor_set(v___x_519_, 2, v_v_523_);
lean_ctor_set(v___x_519_, 1, v_k_522_);
lean_ctor_set(v___x_519_, 0, v___x_534_);
v___x_543_ = v___x_519_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v___x_534_);
lean_ctor_set(v_reuseFailAlloc_544_, 1, v_k_522_);
lean_ctor_set(v_reuseFailAlloc_544_, 2, v_v_523_);
lean_ctor_set(v_reuseFailAlloc_544_, 3, v___y_536_);
lean_ctor_set(v_reuseFailAlloc_544_, 4, v___x_541_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
v___jp_546_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = lean_nat_add(v___x_533_, v___y_547_);
lean_dec(v___y_547_);
lean_dec(v___x_533_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_l_524_);
lean_ctor_set(v___x_23_, 3, v_impl_502_);
lean_ctor_set(v___x_23_, 0, v___x_548_);
v___x_550_ = v___x_23_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v___x_548_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_554_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_554_, 3, v_impl_502_);
lean_ctor_set(v_reuseFailAlloc_554_, 4, v_l_524_);
v___x_550_ = v_reuseFailAlloc_554_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_551_; 
v___x_551_ = lean_nat_add(v___x_503_, v_size_526_);
if (!lean_is_scalar(v_r_525_))
{
lean_object* v_size_552_; 
v_size_552_ = lean_ctor_get(v_r_525_, 0);
lean_inc(v_size_552_);
v___y_536_ = v___x_550_;
v___y_537_ = v___x_551_;
v___y_538_ = v_size_552_;
goto v___jp_535_;
}
else
{
lean_object* v___x_553_; 
v___x_553_ = lean_unsigned_to_nat(0u);
v___y_536_ = v___x_550_;
v___y_537_ = v___x_551_;
v___y_538_ = v___x_553_;
goto v___jp_535_;
}
}
}
}
}
else
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_567_; 
lean_del_object(v___x_23_);
v___x_563_ = lean_nat_add(v___x_503_, v_size_504_);
v___x_564_ = lean_nat_add(v___x_563_, v_size_505_);
lean_dec(v_size_505_);
v___x_565_ = lean_nat_add(v___x_563_, v_size_521_);
lean_dec(v___x_563_);
lean_inc_ref(v_impl_502_);
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 4, v_l_508_);
lean_ctor_set(v___x_519_, 3, v_impl_502_);
lean_ctor_set(v___x_519_, 2, v_v_19_);
lean_ctor_set(v___x_519_, 1, v_k_18_);
lean_ctor_set(v___x_519_, 0, v___x_565_);
v___x_567_ = v___x_519_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v___x_565_);
lean_ctor_set(v_reuseFailAlloc_580_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_580_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_580_, 3, v_impl_502_);
lean_ctor_set(v_reuseFailAlloc_580_, 4, v_l_508_);
v___x_567_ = v_reuseFailAlloc_580_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_574_; 
v_isSharedCheck_574_ = !lean_is_exclusive(v_impl_502_);
if (v_isSharedCheck_574_ == 0)
{
lean_object* v_unused_575_; lean_object* v_unused_576_; lean_object* v_unused_577_; lean_object* v_unused_578_; lean_object* v_unused_579_; 
v_unused_575_ = lean_ctor_get(v_impl_502_, 4);
lean_dec(v_unused_575_);
v_unused_576_ = lean_ctor_get(v_impl_502_, 3);
lean_dec(v_unused_576_);
v_unused_577_ = lean_ctor_get(v_impl_502_, 2);
lean_dec(v_unused_577_);
v_unused_578_ = lean_ctor_get(v_impl_502_, 1);
lean_dec(v_unused_578_);
v_unused_579_ = lean_ctor_get(v_impl_502_, 0);
lean_dec(v_unused_579_);
v___x_569_ = v_impl_502_;
v_isShared_570_ = v_isSharedCheck_574_;
goto v_resetjp_568_;
}
else
{
lean_dec(v_impl_502_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_574_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v___x_572_; 
if (v_isShared_570_ == 0)
{
lean_ctor_set(v___x_569_, 4, v_r_509_);
lean_ctor_set(v___x_569_, 3, v___x_567_);
lean_ctor_set(v___x_569_, 2, v_v_507_);
lean_ctor_set(v___x_569_, 1, v_k_506_);
lean_ctor_set(v___x_569_, 0, v___x_564_);
v___x_572_ = v___x_569_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_k_506_);
lean_ctor_set(v_reuseFailAlloc_573_, 2, v_v_507_);
lean_ctor_set(v_reuseFailAlloc_573_, 3, v___x_567_);
lean_ctor_set(v_reuseFailAlloc_573_, 4, v_r_509_);
v___x_572_ = v_reuseFailAlloc_573_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
return v___x_572_;
}
}
}
}
}
}
}
else
{
lean_object* v_size_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
v_size_587_ = lean_ctor_get(v_impl_502_, 0);
v___x_588_ = lean_nat_add(v___x_503_, v_size_587_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 3, v_impl_502_);
lean_ctor_set(v___x_23_, 0, v___x_588_);
v___x_590_ = v___x_23_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_591_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_591_, 3, v_impl_502_);
lean_ctor_set(v_reuseFailAlloc_591_, 4, v_r_21_);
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
if (!lean_is_scalar(v_r_21_))
{
lean_object* v_l_592_; 
v_l_592_ = lean_ctor_get(v_r_21_, 3);
lean_inc(v_l_592_);
if (!lean_is_scalar(v_l_592_))
{
lean_object* v_r_593_; 
v_r_593_ = lean_ctor_get(v_r_21_, 4);
lean_inc(v_r_593_);
if (!lean_is_scalar(v_r_593_))
{
lean_object* v_size_594_; lean_object* v_k_595_; lean_object* v_v_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_609_; 
v_size_594_ = lean_ctor_get(v_r_21_, 0);
v_k_595_ = lean_ctor_get(v_r_21_, 1);
v_v_596_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_609_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_609_ == 0)
{
lean_object* v_unused_610_; lean_object* v_unused_611_; 
v_unused_610_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_610_);
v_unused_611_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_611_);
v___x_598_ = v_r_21_;
v_isShared_599_ = v_isSharedCheck_609_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_v_596_);
lean_inc(v_k_595_);
lean_inc(v_size_594_);
lean_dec(v_r_21_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_609_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v_size_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_604_; 
v_size_600_ = lean_ctor_get(v_l_592_, 0);
v___x_601_ = lean_nat_add(v___x_503_, v_size_594_);
lean_dec(v_size_594_);
v___x_602_ = lean_nat_add(v___x_503_, v_size_600_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 4, v_l_592_);
lean_ctor_set(v___x_598_, 3, v_impl_502_);
lean_ctor_set(v___x_598_, 2, v_v_19_);
lean_ctor_set(v___x_598_, 1, v_k_18_);
lean_ctor_set(v___x_598_, 0, v___x_602_);
v___x_604_ = v___x_598_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_608_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_608_, 3, v_impl_502_);
lean_ctor_set(v_reuseFailAlloc_608_, 4, v_l_592_);
v___x_604_ = v_reuseFailAlloc_608_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
lean_object* v___x_606_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_r_593_);
lean_ctor_set(v___x_23_, 3, v___x_604_);
lean_ctor_set(v___x_23_, 2, v_v_596_);
lean_ctor_set(v___x_23_, 1, v_k_595_);
lean_ctor_set(v___x_23_, 0, v___x_601_);
v___x_606_ = v___x_23_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_k_595_);
lean_ctor_set(v_reuseFailAlloc_607_, 2, v_v_596_);
lean_ctor_set(v_reuseFailAlloc_607_, 3, v___x_604_);
lean_ctor_set(v_reuseFailAlloc_607_, 4, v_r_593_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
return v___x_606_;
}
}
}
}
else
{
lean_object* v_k_612_; lean_object* v_v_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_636_; 
v_k_612_ = lean_ctor_get(v_r_21_, 1);
v_v_613_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_636_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_636_ == 0)
{
lean_object* v_unused_637_; lean_object* v_unused_638_; lean_object* v_unused_639_; 
v_unused_637_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_637_);
v_unused_638_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_638_);
v_unused_639_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_639_);
v___x_615_ = v_r_21_;
v_isShared_616_ = v_isSharedCheck_636_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_v_613_);
lean_inc(v_k_612_);
lean_dec(v_r_21_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_636_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v_k_617_; lean_object* v_v_618_; lean_object* v___x_620_; uint8_t v_isShared_621_; uint8_t v_isSharedCheck_632_; 
v_k_617_ = lean_ctor_get(v_l_592_, 1);
v_v_618_ = lean_ctor_get(v_l_592_, 2);
v_isSharedCheck_632_ = !lean_is_exclusive(v_l_592_);
if (v_isSharedCheck_632_ == 0)
{
lean_object* v_unused_633_; lean_object* v_unused_634_; lean_object* v_unused_635_; 
v_unused_633_ = lean_ctor_get(v_l_592_, 4);
lean_dec(v_unused_633_);
v_unused_634_ = lean_ctor_get(v_l_592_, 3);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_l_592_, 0);
lean_dec(v_unused_635_);
v___x_620_ = v_l_592_;
v_isShared_621_ = v_isSharedCheck_632_;
goto v_resetjp_619_;
}
else
{
lean_inc(v_v_618_);
lean_inc(v_k_617_);
lean_dec(v_l_592_);
v___x_620_ = lean_box(0);
v_isShared_621_ = v_isSharedCheck_632_;
goto v_resetjp_619_;
}
v_resetjp_619_:
{
lean_object* v___x_622_; lean_object* v___x_624_; 
v___x_622_ = lean_unsigned_to_nat(3u);
if (v_isShared_621_ == 0)
{
lean_ctor_set(v___x_620_, 4, v_r_593_);
lean_ctor_set(v___x_620_, 3, v_r_593_);
lean_ctor_set(v___x_620_, 2, v_v_19_);
lean_ctor_set(v___x_620_, 1, v_k_18_);
lean_ctor_set(v___x_620_, 0, v___x_503_);
v___x_624_ = v___x_620_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_631_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_631_, 3, v_r_593_);
lean_ctor_set(v_reuseFailAlloc_631_, 4, v_r_593_);
v___x_624_ = v_reuseFailAlloc_631_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
lean_object* v___x_626_; 
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 3, v_r_593_);
lean_ctor_set(v___x_615_, 0, v___x_503_);
v___x_626_ = v___x_615_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_k_612_);
lean_ctor_set(v_reuseFailAlloc_630_, 2, v_v_613_);
lean_ctor_set(v_reuseFailAlloc_630_, 3, v_r_593_);
lean_ctor_set(v_reuseFailAlloc_630_, 4, v_r_593_);
v___x_626_ = v_reuseFailAlloc_630_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_628_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_626_);
lean_ctor_set(v___x_23_, 3, v___x_624_);
lean_ctor_set(v___x_23_, 2, v_v_618_);
lean_ctor_set(v___x_23_, 1, v_k_617_);
lean_ctor_set(v___x_23_, 0, v___x_622_);
v___x_628_ = v___x_23_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___x_622_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_k_617_);
lean_ctor_set(v_reuseFailAlloc_629_, 2, v_v_618_);
lean_ctor_set(v_reuseFailAlloc_629_, 3, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_629_, 4, v___x_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_640_; 
v_r_640_ = lean_ctor_get(v_r_21_, 4);
lean_inc(v_r_640_);
if (!lean_is_scalar(v_r_640_))
{
lean_object* v_k_641_; lean_object* v_v_642_; lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_653_; 
v_k_641_ = lean_ctor_get(v_r_21_, 1);
v_v_642_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_653_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_653_ == 0)
{
lean_object* v_unused_654_; lean_object* v_unused_655_; lean_object* v_unused_656_; 
v_unused_654_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_654_);
v_unused_655_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_655_);
v_unused_656_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_656_);
v___x_644_ = v_r_21_;
v_isShared_645_ = v_isSharedCheck_653_;
goto v_resetjp_643_;
}
else
{
lean_inc(v_v_642_);
lean_inc(v_k_641_);
lean_dec(v_r_21_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_653_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_646_; lean_object* v___x_648_; 
v___x_646_ = lean_unsigned_to_nat(3u);
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 4, v_l_592_);
lean_ctor_set(v___x_644_, 2, v_v_19_);
lean_ctor_set(v___x_644_, 1, v_k_18_);
lean_ctor_set(v___x_644_, 0, v___x_503_);
v___x_648_ = v___x_644_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_652_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_652_, 3, v_l_592_);
lean_ctor_set(v_reuseFailAlloc_652_, 4, v_l_592_);
v___x_648_ = v_reuseFailAlloc_652_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
lean_object* v___x_650_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_r_640_);
lean_ctor_set(v___x_23_, 3, v___x_648_);
lean_ctor_set(v___x_23_, 2, v_v_642_);
lean_ctor_set(v___x_23_, 1, v_k_641_);
lean_ctor_set(v___x_23_, 0, v___x_646_);
v___x_650_ = v___x_23_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_646_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_k_641_);
lean_ctor_set(v_reuseFailAlloc_651_, 2, v_v_642_);
lean_ctor_set(v_reuseFailAlloc_651_, 3, v___x_648_);
lean_ctor_set(v_reuseFailAlloc_651_, 4, v_r_640_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
return v___x_650_;
}
}
}
}
else
{
lean_object* v_size_657_; lean_object* v_k_658_; lean_object* v_v_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_670_; 
v_size_657_ = lean_ctor_get(v_r_21_, 0);
v_k_658_ = lean_ctor_get(v_r_21_, 1);
v_v_659_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_670_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_670_ == 0)
{
lean_object* v_unused_671_; lean_object* v_unused_672_; 
v_unused_671_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_671_);
v_unused_672_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_672_);
v___x_661_ = v_r_21_;
v_isShared_662_ = v_isSharedCheck_670_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_v_659_);
lean_inc(v_k_658_);
lean_inc(v_size_657_);
lean_dec(v_r_21_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_670_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_664_; 
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 3, v_r_640_);
v___x_664_ = v___x_661_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_size_657_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_669_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_669_, 3, v_r_640_);
lean_ctor_set(v_reuseFailAlloc_669_, 4, v_r_640_);
v___x_664_ = v_reuseFailAlloc_669_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_665_ = lean_unsigned_to_nat(2u);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_664_);
lean_ctor_set(v___x_23_, 3, v_r_640_);
lean_ctor_set(v___x_23_, 0, v___x_665_);
v___x_667_ = v___x_23_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_668_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_668_, 3, v_r_640_);
lean_ctor_set(v_reuseFailAlloc_668_, 4, v___x_664_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
}
}
}
}
else
{
lean_object* v___x_674_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 3, v_r_21_);
lean_ctor_set(v___x_23_, 0, v___x_503_);
v___x_674_ = v___x_23_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v_r_21_);
lean_ctor_set(v_reuseFailAlloc_675_, 4, v_r_21_);
v___x_674_ = v_reuseFailAlloc_675_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
return v___x_674_;
}
}
}
}
}
}
else
{
return v_t_17_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg___boxed(lean_object* v_k_678_, lean_object* v_t_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_678_, v_t_679_);
lean_dec(v_k_678_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(lean_object* v_k_681_, lean_object* v_v_682_, lean_object* v_t_683_){
_start:
{
if (!lean_is_scalar(v_t_683_))
{
lean_object* v_size_684_; lean_object* v_k_685_; lean_object* v_v_686_; lean_object* v_l_687_; lean_object* v_r_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_969_; 
v_size_684_ = lean_ctor_get(v_t_683_, 0);
v_k_685_ = lean_ctor_get(v_t_683_, 1);
v_v_686_ = lean_ctor_get(v_t_683_, 2);
v_l_687_ = lean_ctor_get(v_t_683_, 3);
v_r_688_ = lean_ctor_get(v_t_683_, 4);
v_isSharedCheck_969_ = !lean_is_exclusive(v_t_683_);
if (v_isSharedCheck_969_ == 0)
{
v___x_690_ = v_t_683_;
v_isShared_691_ = v_isSharedCheck_969_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_r_688_);
lean_inc(v_l_687_);
lean_inc(v_v_686_);
lean_inc(v_k_685_);
lean_inc(v_size_684_);
lean_dec(v_t_683_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_969_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
uint8_t v___x_692_; 
v___x_692_ = lean_nat_dec_lt(v_k_681_, v_k_685_);
if (v___x_692_ == 0)
{
uint8_t v___x_693_; 
v___x_693_ = lean_nat_dec_eq(v_k_681_, v_k_685_);
if (v___x_693_ == 0)
{
lean_object* v_impl_694_; lean_object* v___x_695_; 
lean_dec(v_size_684_);
v_impl_694_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v_k_681_, v_v_682_, v_r_688_);
v___x_695_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_687_))
{
lean_object* v_size_696_; lean_object* v_size_697_; lean_object* v_k_698_; lean_object* v_v_699_; lean_object* v_l_700_; lean_object* v_r_701_; lean_object* v___x_702_; lean_object* v___x_703_; uint8_t v___x_704_; 
v_size_696_ = lean_ctor_get(v_l_687_, 0);
v_size_697_ = lean_ctor_get(v_impl_694_, 0);
v_k_698_ = lean_ctor_get(v_impl_694_, 1);
v_v_699_ = lean_ctor_get(v_impl_694_, 2);
v_l_700_ = lean_ctor_get(v_impl_694_, 3);
lean_inc(v_l_700_);
v_r_701_ = lean_ctor_get(v_impl_694_, 4);
v___x_702_ = lean_unsigned_to_nat(3u);
v___x_703_ = lean_nat_mul(v___x_702_, v_size_696_);
v___x_704_ = lean_nat_dec_lt(v___x_703_, v_size_697_);
lean_dec(v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
lean_dec(v_l_700_);
v___x_705_ = lean_nat_add(v___x_695_, v_size_696_);
v___x_706_ = lean_nat_add(v___x_705_, v_size_697_);
lean_dec(v___x_705_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v_impl_694_);
lean_ctor_set(v___x_690_, 0, v___x_706_);
v___x_708_ = v___x_690_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_706_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v_l_687_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v_impl_694_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
else
{
lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_773_; 
lean_inc(v_r_701_);
lean_inc(v_v_699_);
lean_inc(v_k_698_);
lean_inc(v_size_697_);
v_isSharedCheck_773_ = !lean_is_exclusive(v_impl_694_);
if (v_isSharedCheck_773_ == 0)
{
lean_object* v_unused_774_; lean_object* v_unused_775_; lean_object* v_unused_776_; lean_object* v_unused_777_; lean_object* v_unused_778_; 
v_unused_774_ = lean_ctor_get(v_impl_694_, 4);
lean_dec(v_unused_774_);
v_unused_775_ = lean_ctor_get(v_impl_694_, 3);
lean_dec(v_unused_775_);
v_unused_776_ = lean_ctor_get(v_impl_694_, 2);
lean_dec(v_unused_776_);
v_unused_777_ = lean_ctor_get(v_impl_694_, 1);
lean_dec(v_unused_777_);
v_unused_778_ = lean_ctor_get(v_impl_694_, 0);
lean_dec(v_unused_778_);
v___x_711_ = v_impl_694_;
v_isShared_712_ = v_isSharedCheck_773_;
goto v_resetjp_710_;
}
else
{
lean_dec(v_impl_694_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_773_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v_size_713_; lean_object* v_k_714_; lean_object* v_v_715_; lean_object* v_l_716_; lean_object* v_r_717_; lean_object* v_size_718_; lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v_size_713_ = lean_ctor_get(v_l_700_, 0);
v_k_714_ = lean_ctor_get(v_l_700_, 1);
v_v_715_ = lean_ctor_get(v_l_700_, 2);
v_l_716_ = lean_ctor_get(v_l_700_, 3);
v_r_717_ = lean_ctor_get(v_l_700_, 4);
v_size_718_ = lean_ctor_get(v_r_701_, 0);
v___x_719_ = lean_unsigned_to_nat(2u);
v___x_720_ = lean_nat_mul(v___x_719_, v_size_718_);
v___x_721_ = lean_nat_dec_lt(v_size_713_, v___x_720_);
lean_dec(v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_749_; 
lean_inc(v_r_717_);
lean_inc(v_l_716_);
lean_inc(v_v_715_);
lean_inc(v_k_714_);
v_isSharedCheck_749_ = !lean_is_exclusive(v_l_700_);
if (v_isSharedCheck_749_ == 0)
{
lean_object* v_unused_750_; lean_object* v_unused_751_; lean_object* v_unused_752_; lean_object* v_unused_753_; lean_object* v_unused_754_; 
v_unused_750_ = lean_ctor_get(v_l_700_, 4);
lean_dec(v_unused_750_);
v_unused_751_ = lean_ctor_get(v_l_700_, 3);
lean_dec(v_unused_751_);
v_unused_752_ = lean_ctor_get(v_l_700_, 2);
lean_dec(v_unused_752_);
v_unused_753_ = lean_ctor_get(v_l_700_, 1);
lean_dec(v_unused_753_);
v_unused_754_ = lean_ctor_get(v_l_700_, 0);
lean_dec(v_unused_754_);
v___x_723_ = v_l_700_;
v_isShared_724_ = v_isSharedCheck_749_;
goto v_resetjp_722_;
}
else
{
lean_dec(v_l_700_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_749_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; lean_object* v___y_739_; 
v___x_725_ = lean_nat_add(v___x_695_, v_size_696_);
v___x_726_ = lean_nat_add(v___x_725_, v_size_697_);
lean_dec(v_size_697_);
if (!lean_is_scalar(v_l_716_))
{
lean_object* v_size_747_; 
v_size_747_ = lean_ctor_get(v_l_716_, 0);
lean_inc(v_size_747_);
v___y_739_ = v_size_747_;
goto v___jp_738_;
}
else
{
lean_object* v___x_748_; 
v___x_748_ = lean_unsigned_to_nat(0u);
v___y_739_ = v___x_748_;
goto v___jp_738_;
}
v___jp_727_:
{
lean_object* v___x_731_; lean_object* v___x_733_; 
v___x_731_ = lean_nat_add(v___y_728_, v___y_730_);
lean_dec(v___y_730_);
lean_dec(v___y_728_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 4, v_r_701_);
lean_ctor_set(v___x_723_, 3, v_r_717_);
lean_ctor_set(v___x_723_, 2, v_v_699_);
lean_ctor_set(v___x_723_, 1, v_k_698_);
lean_ctor_set(v___x_723_, 0, v___x_731_);
v___x_733_ = v___x_723_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_731_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_k_698_);
lean_ctor_set(v_reuseFailAlloc_737_, 2, v_v_699_);
lean_ctor_set(v_reuseFailAlloc_737_, 3, v_r_717_);
lean_ctor_set(v_reuseFailAlloc_737_, 4, v_r_701_);
v___x_733_ = v_reuseFailAlloc_737_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_object* v___x_735_; 
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 4, v___x_733_);
lean_ctor_set(v___x_711_, 3, v___y_729_);
lean_ctor_set(v___x_711_, 2, v_v_715_);
lean_ctor_set(v___x_711_, 1, v_k_714_);
lean_ctor_set(v___x_711_, 0, v___x_726_);
v___x_735_ = v___x_711_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_726_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v_k_714_);
lean_ctor_set(v_reuseFailAlloc_736_, 2, v_v_715_);
lean_ctor_set(v_reuseFailAlloc_736_, 3, v___y_729_);
lean_ctor_set(v_reuseFailAlloc_736_, 4, v___x_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
return v___x_735_;
}
}
}
v___jp_738_:
{
lean_object* v___x_740_; lean_object* v___x_742_; 
v___x_740_ = lean_nat_add(v___x_725_, v___y_739_);
lean_dec(v___y_739_);
lean_dec(v___x_725_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v_l_716_);
lean_ctor_set(v___x_690_, 0, v___x_740_);
v___x_742_ = v___x_690_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v___x_740_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_746_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_746_, 3, v_l_687_);
lean_ctor_set(v_reuseFailAlloc_746_, 4, v_l_716_);
v___x_742_ = v_reuseFailAlloc_746_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_743_; 
v___x_743_ = lean_nat_add(v___x_695_, v_size_718_);
if (!lean_is_scalar(v_r_717_))
{
lean_object* v_size_744_; 
v_size_744_ = lean_ctor_get(v_r_717_, 0);
lean_inc(v_size_744_);
v___y_728_ = v___x_743_;
v___y_729_ = v___x_742_;
v___y_730_ = v_size_744_;
goto v___jp_727_;
}
else
{
lean_object* v___x_745_; 
v___x_745_ = lean_unsigned_to_nat(0u);
v___y_728_ = v___x_743_;
v___y_729_ = v___x_742_;
v___y_730_ = v___x_745_;
goto v___jp_727_;
}
}
}
}
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_759_; 
lean_del_object(v___x_690_);
v___x_755_ = lean_nat_add(v___x_695_, v_size_696_);
v___x_756_ = lean_nat_add(v___x_755_, v_size_697_);
lean_dec(v_size_697_);
v___x_757_ = lean_nat_add(v___x_755_, v_size_713_);
lean_dec(v___x_755_);
lean_inc_ref(v_l_687_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 4, v_l_700_);
lean_ctor_set(v___x_711_, 3, v_l_687_);
lean_ctor_set(v___x_711_, 2, v_v_686_);
lean_ctor_set(v___x_711_, 1, v_k_685_);
lean_ctor_set(v___x_711_, 0, v___x_757_);
v___x_759_ = v___x_711_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_772_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_772_, 3, v_l_687_);
lean_ctor_set(v_reuseFailAlloc_772_, 4, v_l_700_);
v___x_759_ = v_reuseFailAlloc_772_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_766_; 
v_isSharedCheck_766_ = !lean_is_exclusive(v_l_687_);
if (v_isSharedCheck_766_ == 0)
{
lean_object* v_unused_767_; lean_object* v_unused_768_; lean_object* v_unused_769_; lean_object* v_unused_770_; lean_object* v_unused_771_; 
v_unused_767_ = lean_ctor_get(v_l_687_, 4);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_l_687_, 3);
lean_dec(v_unused_768_);
v_unused_769_ = lean_ctor_get(v_l_687_, 2);
lean_dec(v_unused_769_);
v_unused_770_ = lean_ctor_get(v_l_687_, 1);
lean_dec(v_unused_770_);
v_unused_771_ = lean_ctor_get(v_l_687_, 0);
lean_dec(v_unused_771_);
v___x_761_ = v_l_687_;
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
else
{
lean_dec(v_l_687_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_766_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_764_; 
if (v_isShared_762_ == 0)
{
lean_ctor_set(v___x_761_, 4, v_r_701_);
lean_ctor_set(v___x_761_, 3, v___x_759_);
lean_ctor_set(v___x_761_, 2, v_v_699_);
lean_ctor_set(v___x_761_, 1, v_k_698_);
lean_ctor_set(v___x_761_, 0, v___x_756_);
v___x_764_ = v___x_761_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_756_);
lean_ctor_set(v_reuseFailAlloc_765_, 1, v_k_698_);
lean_ctor_set(v_reuseFailAlloc_765_, 2, v_v_699_);
lean_ctor_set(v_reuseFailAlloc_765_, 3, v___x_759_);
lean_ctor_set(v_reuseFailAlloc_765_, 4, v_r_701_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
return v___x_764_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_779_; 
v_l_779_ = lean_ctor_get(v_impl_694_, 3);
lean_inc(v_l_779_);
if (!lean_is_scalar(v_l_779_))
{
lean_object* v_r_780_; lean_object* v_k_781_; lean_object* v_v_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_805_; 
v_r_780_ = lean_ctor_get(v_impl_694_, 4);
v_k_781_ = lean_ctor_get(v_impl_694_, 1);
v_v_782_ = lean_ctor_get(v_impl_694_, 2);
v_isSharedCheck_805_ = !lean_is_exclusive(v_impl_694_);
if (v_isSharedCheck_805_ == 0)
{
lean_object* v_unused_806_; lean_object* v_unused_807_; 
v_unused_806_ = lean_ctor_get(v_impl_694_, 3);
lean_dec(v_unused_806_);
v_unused_807_ = lean_ctor_get(v_impl_694_, 0);
lean_dec(v_unused_807_);
v___x_784_ = v_impl_694_;
v_isShared_785_ = v_isSharedCheck_805_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_r_780_);
lean_inc(v_v_782_);
lean_inc(v_k_781_);
lean_dec(v_impl_694_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_805_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v_k_786_; lean_object* v_v_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_801_; 
v_k_786_ = lean_ctor_get(v_l_779_, 1);
v_v_787_ = lean_ctor_get(v_l_779_, 2);
v_isSharedCheck_801_ = !lean_is_exclusive(v_l_779_);
if (v_isSharedCheck_801_ == 0)
{
lean_object* v_unused_802_; lean_object* v_unused_803_; lean_object* v_unused_804_; 
v_unused_802_ = lean_ctor_get(v_l_779_, 4);
lean_dec(v_unused_802_);
v_unused_803_ = lean_ctor_get(v_l_779_, 3);
lean_dec(v_unused_803_);
v_unused_804_ = lean_ctor_get(v_l_779_, 0);
lean_dec(v_unused_804_);
v___x_789_ = v_l_779_;
v_isShared_790_ = v_isSharedCheck_801_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_v_787_);
lean_inc(v_k_786_);
lean_dec(v_l_779_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_801_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_791_; lean_object* v___x_793_; 
v___x_791_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_780_, 2);
if (v_isShared_790_ == 0)
{
lean_ctor_set(v___x_789_, 4, v_r_780_);
lean_ctor_set(v___x_789_, 3, v_r_780_);
lean_ctor_set(v___x_789_, 2, v_v_686_);
lean_ctor_set(v___x_789_, 1, v_k_685_);
lean_ctor_set(v___x_789_, 0, v___x_695_);
v___x_793_ = v___x_789_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_800_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_800_, 3, v_r_780_);
lean_ctor_set(v_reuseFailAlloc_800_, 4, v_r_780_);
v___x_793_ = v_reuseFailAlloc_800_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
lean_object* v___x_795_; 
lean_inc(v_r_780_);
if (v_isShared_785_ == 0)
{
lean_ctor_set(v___x_784_, 3, v_r_780_);
lean_ctor_set(v___x_784_, 0, v___x_695_);
v___x_795_ = v___x_784_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v_k_781_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v_v_782_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v_r_780_);
lean_ctor_set(v_reuseFailAlloc_799_, 4, v_r_780_);
v___x_795_ = v_reuseFailAlloc_799_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
lean_object* v___x_797_; 
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v___x_795_);
lean_ctor_set(v___x_690_, 3, v___x_793_);
lean_ctor_set(v___x_690_, 2, v_v_787_);
lean_ctor_set(v___x_690_, 1, v_k_786_);
lean_ctor_set(v___x_690_, 0, v___x_791_);
v___x_797_ = v___x_690_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_798_; 
v_reuseFailAlloc_798_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_798_, 0, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_798_, 1, v_k_786_);
lean_ctor_set(v_reuseFailAlloc_798_, 2, v_v_787_);
lean_ctor_set(v_reuseFailAlloc_798_, 3, v___x_793_);
lean_ctor_set(v_reuseFailAlloc_798_, 4, v___x_795_);
v___x_797_ = v_reuseFailAlloc_798_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
return v___x_797_;
}
}
}
}
}
}
else
{
lean_object* v_r_808_; 
v_r_808_ = lean_ctor_get(v_impl_694_, 4);
lean_inc(v_r_808_);
if (!lean_is_scalar(v_r_808_))
{
lean_object* v_k_809_; lean_object* v_v_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_821_; 
v_k_809_ = lean_ctor_get(v_impl_694_, 1);
v_v_810_ = lean_ctor_get(v_impl_694_, 2);
v_isSharedCheck_821_ = !lean_is_exclusive(v_impl_694_);
if (v_isSharedCheck_821_ == 0)
{
lean_object* v_unused_822_; lean_object* v_unused_823_; lean_object* v_unused_824_; 
v_unused_822_ = lean_ctor_get(v_impl_694_, 4);
lean_dec(v_unused_822_);
v_unused_823_ = lean_ctor_get(v_impl_694_, 3);
lean_dec(v_unused_823_);
v_unused_824_ = lean_ctor_get(v_impl_694_, 0);
lean_dec(v_unused_824_);
v___x_812_ = v_impl_694_;
v_isShared_813_ = v_isSharedCheck_821_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_v_810_);
lean_inc(v_k_809_);
lean_dec(v_impl_694_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_821_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_814_; lean_object* v___x_816_; 
v___x_814_ = lean_unsigned_to_nat(3u);
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 4, v_l_779_);
lean_ctor_set(v___x_812_, 2, v_v_686_);
lean_ctor_set(v___x_812_, 1, v_k_685_);
lean_ctor_set(v___x_812_, 0, v___x_695_);
v___x_816_ = v___x_812_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_695_);
lean_ctor_set(v_reuseFailAlloc_820_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_820_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_820_, 3, v_l_779_);
lean_ctor_set(v_reuseFailAlloc_820_, 4, v_l_779_);
v___x_816_ = v_reuseFailAlloc_820_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
lean_object* v___x_818_; 
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v_r_808_);
lean_ctor_set(v___x_690_, 3, v___x_816_);
lean_ctor_set(v___x_690_, 2, v_v_810_);
lean_ctor_set(v___x_690_, 1, v_k_809_);
lean_ctor_set(v___x_690_, 0, v___x_814_);
v___x_818_ = v___x_690_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v___x_814_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v_k_809_);
lean_ctor_set(v_reuseFailAlloc_819_, 2, v_v_810_);
lean_ctor_set(v_reuseFailAlloc_819_, 3, v___x_816_);
lean_ctor_set(v_reuseFailAlloc_819_, 4, v_r_808_);
v___x_818_ = v_reuseFailAlloc_819_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
return v___x_818_;
}
}
}
}
else
{
lean_object* v___x_825_; lean_object* v___x_827_; 
v___x_825_ = lean_unsigned_to_nat(2u);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v_impl_694_);
lean_ctor_set(v___x_690_, 3, v_r_808_);
lean_ctor_set(v___x_690_, 0, v___x_825_);
v___x_827_ = v___x_690_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v___x_825_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_828_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_828_, 3, v_r_808_);
lean_ctor_set(v_reuseFailAlloc_828_, 4, v_impl_694_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
}
else
{
lean_object* v___x_830_; 
lean_dec(v_v_686_);
lean_dec(v_k_685_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 2, v_v_682_);
lean_ctor_set(v___x_690_, 1, v_k_681_);
v___x_830_ = v___x_690_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v_size_684_);
lean_ctor_set(v_reuseFailAlloc_831_, 1, v_k_681_);
lean_ctor_set(v_reuseFailAlloc_831_, 2, v_v_682_);
lean_ctor_set(v_reuseFailAlloc_831_, 3, v_l_687_);
lean_ctor_set(v_reuseFailAlloc_831_, 4, v_r_688_);
v___x_830_ = v_reuseFailAlloc_831_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
return v___x_830_;
}
}
}
else
{
lean_object* v_impl_832_; lean_object* v___x_833_; 
lean_dec(v_size_684_);
v_impl_832_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v_k_681_, v_v_682_, v_l_687_);
v___x_833_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_688_))
{
lean_object* v_size_834_; lean_object* v_size_835_; lean_object* v_k_836_; lean_object* v_v_837_; lean_object* v_l_838_; lean_object* v_r_839_; lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v___x_842_; 
v_size_834_ = lean_ctor_get(v_r_688_, 0);
v_size_835_ = lean_ctor_get(v_impl_832_, 0);
v_k_836_ = lean_ctor_get(v_impl_832_, 1);
v_v_837_ = lean_ctor_get(v_impl_832_, 2);
v_l_838_ = lean_ctor_get(v_impl_832_, 3);
v_r_839_ = lean_ctor_get(v_impl_832_, 4);
lean_inc(v_r_839_);
v___x_840_ = lean_unsigned_to_nat(3u);
v___x_841_ = lean_nat_mul(v___x_840_, v_size_834_);
v___x_842_ = lean_nat_dec_lt(v___x_841_, v_size_835_);
lean_dec(v___x_841_);
if (v___x_842_ == 0)
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_846_; 
lean_dec(v_r_839_);
v___x_843_ = lean_nat_add(v___x_833_, v_size_835_);
v___x_844_ = lean_nat_add(v___x_843_, v_size_834_);
lean_dec(v___x_843_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 3, v_impl_832_);
lean_ctor_set(v___x_690_, 0, v___x_844_);
v___x_846_ = v___x_690_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_844_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_847_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_847_, 3, v_impl_832_);
lean_ctor_set(v_reuseFailAlloc_847_, 4, v_r_688_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
else
{
lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_913_; 
lean_inc(v_l_838_);
lean_inc(v_v_837_);
lean_inc(v_k_836_);
lean_inc(v_size_835_);
v_isSharedCheck_913_ = !lean_is_exclusive(v_impl_832_);
if (v_isSharedCheck_913_ == 0)
{
lean_object* v_unused_914_; lean_object* v_unused_915_; lean_object* v_unused_916_; lean_object* v_unused_917_; lean_object* v_unused_918_; 
v_unused_914_ = lean_ctor_get(v_impl_832_, 4);
lean_dec(v_unused_914_);
v_unused_915_ = lean_ctor_get(v_impl_832_, 3);
lean_dec(v_unused_915_);
v_unused_916_ = lean_ctor_get(v_impl_832_, 2);
lean_dec(v_unused_916_);
v_unused_917_ = lean_ctor_get(v_impl_832_, 1);
lean_dec(v_unused_917_);
v_unused_918_ = lean_ctor_get(v_impl_832_, 0);
lean_dec(v_unused_918_);
v___x_849_ = v_impl_832_;
v_isShared_850_ = v_isSharedCheck_913_;
goto v_resetjp_848_;
}
else
{
lean_dec(v_impl_832_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_913_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v_size_851_; lean_object* v_size_852_; lean_object* v_k_853_; lean_object* v_v_854_; lean_object* v_l_855_; lean_object* v_r_856_; lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v_size_851_ = lean_ctor_get(v_l_838_, 0);
v_size_852_ = lean_ctor_get(v_r_839_, 0);
v_k_853_ = lean_ctor_get(v_r_839_, 1);
v_v_854_ = lean_ctor_get(v_r_839_, 2);
v_l_855_ = lean_ctor_get(v_r_839_, 3);
v_r_856_ = lean_ctor_get(v_r_839_, 4);
v___x_857_ = lean_unsigned_to_nat(2u);
v___x_858_ = lean_nat_mul(v___x_857_, v_size_851_);
v___x_859_ = lean_nat_dec_lt(v_size_852_, v___x_858_);
lean_dec(v___x_858_);
if (v___x_859_ == 0)
{
lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_888_; 
lean_inc(v_r_856_);
lean_inc(v_l_855_);
lean_inc(v_v_854_);
lean_inc(v_k_853_);
v_isSharedCheck_888_ = !lean_is_exclusive(v_r_839_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; lean_object* v_unused_890_; lean_object* v_unused_891_; lean_object* v_unused_892_; lean_object* v_unused_893_; 
v_unused_889_ = lean_ctor_get(v_r_839_, 4);
lean_dec(v_unused_889_);
v_unused_890_ = lean_ctor_get(v_r_839_, 3);
lean_dec(v_unused_890_);
v_unused_891_ = lean_ctor_get(v_r_839_, 2);
lean_dec(v_unused_891_);
v_unused_892_ = lean_ctor_get(v_r_839_, 1);
lean_dec(v_unused_892_);
v_unused_893_ = lean_ctor_get(v_r_839_, 0);
lean_dec(v_unused_893_);
v___x_861_ = v_r_839_;
v_isShared_862_ = v_isSharedCheck_888_;
goto v_resetjp_860_;
}
else
{
lean_dec(v_r_839_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_888_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___y_866_; lean_object* v___y_867_; lean_object* v___y_868_; lean_object* v___x_876_; lean_object* v___y_878_; 
v___x_863_ = lean_nat_add(v___x_833_, v_size_835_);
lean_dec(v_size_835_);
v___x_864_ = lean_nat_add(v___x_863_, v_size_834_);
lean_dec(v___x_863_);
v___x_876_ = lean_nat_add(v___x_833_, v_size_851_);
if (!lean_is_scalar(v_l_855_))
{
lean_object* v_size_886_; 
v_size_886_ = lean_ctor_get(v_l_855_, 0);
lean_inc(v_size_886_);
v___y_878_ = v_size_886_;
goto v___jp_877_;
}
else
{
lean_object* v___x_887_; 
v___x_887_ = lean_unsigned_to_nat(0u);
v___y_878_ = v___x_887_;
goto v___jp_877_;
}
v___jp_865_:
{
lean_object* v___x_869_; lean_object* v___x_871_; 
v___x_869_ = lean_nat_add(v___y_867_, v___y_868_);
lean_dec(v___y_868_);
lean_dec(v___y_867_);
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 4, v_r_688_);
lean_ctor_set(v___x_861_, 3, v_r_856_);
lean_ctor_set(v___x_861_, 2, v_v_686_);
lean_ctor_set(v___x_861_, 1, v_k_685_);
lean_ctor_set(v___x_861_, 0, v___x_869_);
v___x_871_ = v___x_861_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_875_; 
v_reuseFailAlloc_875_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_875_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_875_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_875_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_875_, 3, v_r_856_);
lean_ctor_set(v_reuseFailAlloc_875_, 4, v_r_688_);
v___x_871_ = v_reuseFailAlloc_875_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
lean_object* v___x_873_; 
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 4, v___x_871_);
lean_ctor_set(v___x_849_, 3, v___y_866_);
lean_ctor_set(v___x_849_, 2, v_v_854_);
lean_ctor_set(v___x_849_, 1, v_k_853_);
lean_ctor_set(v___x_849_, 0, v___x_864_);
v___x_873_ = v___x_849_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_k_853_);
lean_ctor_set(v_reuseFailAlloc_874_, 2, v_v_854_);
lean_ctor_set(v_reuseFailAlloc_874_, 3, v___y_866_);
lean_ctor_set(v_reuseFailAlloc_874_, 4, v___x_871_);
v___x_873_ = v_reuseFailAlloc_874_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
return v___x_873_;
}
}
}
v___jp_877_:
{
lean_object* v___x_879_; lean_object* v___x_881_; 
v___x_879_ = lean_nat_add(v___x_876_, v___y_878_);
lean_dec(v___y_878_);
lean_dec(v___x_876_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v_l_855_);
lean_ctor_set(v___x_690_, 3, v_l_838_);
lean_ctor_set(v___x_690_, 2, v_v_837_);
lean_ctor_set(v___x_690_, 1, v_k_836_);
lean_ctor_set(v___x_690_, 0, v___x_879_);
v___x_881_ = v___x_690_;
goto v_reusejp_880_;
}
else
{
lean_object* v_reuseFailAlloc_885_; 
v_reuseFailAlloc_885_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_885_, 0, v___x_879_);
lean_ctor_set(v_reuseFailAlloc_885_, 1, v_k_836_);
lean_ctor_set(v_reuseFailAlloc_885_, 2, v_v_837_);
lean_ctor_set(v_reuseFailAlloc_885_, 3, v_l_838_);
lean_ctor_set(v_reuseFailAlloc_885_, 4, v_l_855_);
v___x_881_ = v_reuseFailAlloc_885_;
goto v_reusejp_880_;
}
v_reusejp_880_:
{
lean_object* v___x_882_; 
v___x_882_ = lean_nat_add(v___x_833_, v_size_834_);
if (!lean_is_scalar(v_r_856_))
{
lean_object* v_size_883_; 
v_size_883_ = lean_ctor_get(v_r_856_, 0);
lean_inc(v_size_883_);
v___y_866_ = v___x_881_;
v___y_867_ = v___x_882_;
v___y_868_ = v_size_883_;
goto v___jp_865_;
}
else
{
lean_object* v___x_884_; 
v___x_884_ = lean_unsigned_to_nat(0u);
v___y_866_ = v___x_881_;
v___y_867_ = v___x_882_;
v___y_868_ = v___x_884_;
goto v___jp_865_;
}
}
}
}
}
else
{
lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_899_; 
lean_del_object(v___x_690_);
v___x_894_ = lean_nat_add(v___x_833_, v_size_835_);
lean_dec(v_size_835_);
v___x_895_ = lean_nat_add(v___x_894_, v_size_834_);
lean_dec(v___x_894_);
v___x_896_ = lean_nat_add(v___x_833_, v_size_834_);
v___x_897_ = lean_nat_add(v___x_896_, v_size_852_);
lean_dec(v___x_896_);
lean_inc_ref(v_r_688_);
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 4, v_r_688_);
lean_ctor_set(v___x_849_, 3, v_r_839_);
lean_ctor_set(v___x_849_, 2, v_v_686_);
lean_ctor_set(v___x_849_, 1, v_k_685_);
lean_ctor_set(v___x_849_, 0, v___x_897_);
v___x_899_ = v___x_849_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v___x_897_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_912_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_912_, 3, v_r_839_);
lean_ctor_set(v_reuseFailAlloc_912_, 4, v_r_688_);
v___x_899_ = v_reuseFailAlloc_912_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_906_; 
v_isSharedCheck_906_ = !lean_is_exclusive(v_r_688_);
if (v_isSharedCheck_906_ == 0)
{
lean_object* v_unused_907_; lean_object* v_unused_908_; lean_object* v_unused_909_; lean_object* v_unused_910_; lean_object* v_unused_911_; 
v_unused_907_ = lean_ctor_get(v_r_688_, 4);
lean_dec(v_unused_907_);
v_unused_908_ = lean_ctor_get(v_r_688_, 3);
lean_dec(v_unused_908_);
v_unused_909_ = lean_ctor_get(v_r_688_, 2);
lean_dec(v_unused_909_);
v_unused_910_ = lean_ctor_get(v_r_688_, 1);
lean_dec(v_unused_910_);
v_unused_911_ = lean_ctor_get(v_r_688_, 0);
lean_dec(v_unused_911_);
v___x_901_ = v_r_688_;
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
else
{
lean_dec(v_r_688_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
lean_ctor_set(v___x_901_, 4, v___x_899_);
lean_ctor_set(v___x_901_, 3, v_l_838_);
lean_ctor_set(v___x_901_, 2, v_v_837_);
lean_ctor_set(v___x_901_, 1, v_k_836_);
lean_ctor_set(v___x_901_, 0, v___x_895_);
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v___x_895_);
lean_ctor_set(v_reuseFailAlloc_905_, 1, v_k_836_);
lean_ctor_set(v_reuseFailAlloc_905_, 2, v_v_837_);
lean_ctor_set(v_reuseFailAlloc_905_, 3, v_l_838_);
lean_ctor_set(v_reuseFailAlloc_905_, 4, v___x_899_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_919_; 
v_l_919_ = lean_ctor_get(v_impl_832_, 3);
if (!lean_is_scalar(v_l_919_))
{
lean_object* v_r_920_; lean_object* v_k_921_; lean_object* v_v_922_; lean_object* v___x_924_; uint8_t v_isShared_925_; uint8_t v_isSharedCheck_933_; 
lean_inc_ref(v_l_919_);
v_r_920_ = lean_ctor_get(v_impl_832_, 4);
v_k_921_ = lean_ctor_get(v_impl_832_, 1);
v_v_922_ = lean_ctor_get(v_impl_832_, 2);
v_isSharedCheck_933_ = !lean_is_exclusive(v_impl_832_);
if (v_isSharedCheck_933_ == 0)
{
lean_object* v_unused_934_; lean_object* v_unused_935_; 
v_unused_934_ = lean_ctor_get(v_impl_832_, 3);
lean_dec(v_unused_934_);
v_unused_935_ = lean_ctor_get(v_impl_832_, 0);
lean_dec(v_unused_935_);
v___x_924_ = v_impl_832_;
v_isShared_925_ = v_isSharedCheck_933_;
goto v_resetjp_923_;
}
else
{
lean_inc(v_r_920_);
lean_inc(v_v_922_);
lean_inc(v_k_921_);
lean_dec(v_impl_832_);
v___x_924_ = lean_box(0);
v_isShared_925_ = v_isSharedCheck_933_;
goto v_resetjp_923_;
}
v_resetjp_923_:
{
lean_object* v___x_926_; lean_object* v___x_928_; 
v___x_926_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_920_);
if (v_isShared_925_ == 0)
{
lean_ctor_set(v___x_924_, 3, v_r_920_);
lean_ctor_set(v___x_924_, 2, v_v_686_);
lean_ctor_set(v___x_924_, 1, v_k_685_);
lean_ctor_set(v___x_924_, 0, v___x_833_);
v___x_928_ = v___x_924_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_932_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_932_, 3, v_r_920_);
lean_ctor_set(v_reuseFailAlloc_932_, 4, v_r_920_);
v___x_928_ = v_reuseFailAlloc_932_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
lean_object* v___x_930_; 
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v___x_928_);
lean_ctor_set(v___x_690_, 3, v_l_919_);
lean_ctor_set(v___x_690_, 2, v_v_922_);
lean_ctor_set(v___x_690_, 1, v_k_921_);
lean_ctor_set(v___x_690_, 0, v___x_926_);
v___x_930_ = v___x_690_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_926_);
lean_ctor_set(v_reuseFailAlloc_931_, 1, v_k_921_);
lean_ctor_set(v_reuseFailAlloc_931_, 2, v_v_922_);
lean_ctor_set(v_reuseFailAlloc_931_, 3, v_l_919_);
lean_ctor_set(v_reuseFailAlloc_931_, 4, v___x_928_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
}
else
{
lean_object* v_r_936_; 
v_r_936_ = lean_ctor_get(v_impl_832_, 4);
lean_inc(v_r_936_);
if (!lean_is_scalar(v_r_936_))
{
lean_object* v_k_937_; lean_object* v_v_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_961_; 
lean_inc(v_l_919_);
v_k_937_ = lean_ctor_get(v_impl_832_, 1);
v_v_938_ = lean_ctor_get(v_impl_832_, 2);
v_isSharedCheck_961_ = !lean_is_exclusive(v_impl_832_);
if (v_isSharedCheck_961_ == 0)
{
lean_object* v_unused_962_; lean_object* v_unused_963_; lean_object* v_unused_964_; 
v_unused_962_ = lean_ctor_get(v_impl_832_, 4);
lean_dec(v_unused_962_);
v_unused_963_ = lean_ctor_get(v_impl_832_, 3);
lean_dec(v_unused_963_);
v_unused_964_ = lean_ctor_get(v_impl_832_, 0);
lean_dec(v_unused_964_);
v___x_940_ = v_impl_832_;
v_isShared_941_ = v_isSharedCheck_961_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_v_938_);
lean_inc(v_k_937_);
lean_dec(v_impl_832_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_961_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v_k_942_; lean_object* v_v_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_957_; 
v_k_942_ = lean_ctor_get(v_r_936_, 1);
v_v_943_ = lean_ctor_get(v_r_936_, 2);
v_isSharedCheck_957_ = !lean_is_exclusive(v_r_936_);
if (v_isSharedCheck_957_ == 0)
{
lean_object* v_unused_958_; lean_object* v_unused_959_; lean_object* v_unused_960_; 
v_unused_958_ = lean_ctor_get(v_r_936_, 4);
lean_dec(v_unused_958_);
v_unused_959_ = lean_ctor_get(v_r_936_, 3);
lean_dec(v_unused_959_);
v_unused_960_ = lean_ctor_get(v_r_936_, 0);
lean_dec(v_unused_960_);
v___x_945_ = v_r_936_;
v_isShared_946_ = v_isSharedCheck_957_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_v_943_);
lean_inc(v_k_942_);
lean_dec(v_r_936_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_957_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
lean_object* v___x_947_; lean_object* v___x_949_; 
v___x_947_ = lean_unsigned_to_nat(3u);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 4, v_l_919_);
lean_ctor_set(v___x_945_, 3, v_l_919_);
lean_ctor_set(v___x_945_, 2, v_v_938_);
lean_ctor_set(v___x_945_, 1, v_k_937_);
lean_ctor_set(v___x_945_, 0, v___x_833_);
v___x_949_ = v___x_945_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v_k_937_);
lean_ctor_set(v_reuseFailAlloc_956_, 2, v_v_938_);
lean_ctor_set(v_reuseFailAlloc_956_, 3, v_l_919_);
lean_ctor_set(v_reuseFailAlloc_956_, 4, v_l_919_);
v___x_949_ = v_reuseFailAlloc_956_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
lean_object* v___x_951_; 
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 4, v_l_919_);
lean_ctor_set(v___x_940_, 2, v_v_686_);
lean_ctor_set(v___x_940_, 1, v_k_685_);
lean_ctor_set(v___x_940_, 0, v___x_833_);
v___x_951_ = v___x_940_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_955_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_955_, 3, v_l_919_);
lean_ctor_set(v_reuseFailAlloc_955_, 4, v_l_919_);
v___x_951_ = v_reuseFailAlloc_955_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
lean_object* v___x_953_; 
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v___x_951_);
lean_ctor_set(v___x_690_, 3, v___x_949_);
lean_ctor_set(v___x_690_, 2, v_v_943_);
lean_ctor_set(v___x_690_, 1, v_k_942_);
lean_ctor_set(v___x_690_, 0, v___x_947_);
v___x_953_ = v___x_690_;
goto v_reusejp_952_;
}
else
{
lean_object* v_reuseFailAlloc_954_; 
v_reuseFailAlloc_954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_954_, 0, v___x_947_);
lean_ctor_set(v_reuseFailAlloc_954_, 1, v_k_942_);
lean_ctor_set(v_reuseFailAlloc_954_, 2, v_v_943_);
lean_ctor_set(v_reuseFailAlloc_954_, 3, v___x_949_);
lean_ctor_set(v_reuseFailAlloc_954_, 4, v___x_951_);
v___x_953_ = v_reuseFailAlloc_954_;
goto v_reusejp_952_;
}
v_reusejp_952_:
{
return v___x_953_;
}
}
}
}
}
}
else
{
lean_object* v___x_965_; lean_object* v___x_967_; 
v___x_965_ = lean_unsigned_to_nat(2u);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 4, v_r_936_);
lean_ctor_set(v___x_690_, 3, v_impl_832_);
lean_ctor_set(v___x_690_, 0, v___x_965_);
v___x_967_ = v___x_690_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v___x_965_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_k_685_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_v_686_);
lean_ctor_set(v_reuseFailAlloc_968_, 3, v_impl_832_);
lean_ctor_set(v_reuseFailAlloc_968_, 4, v_r_936_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = lean_unsigned_to_nat(1u);
v___x_971_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_971_, 0, v___x_970_);
lean_ctor_set(v___x_971_, 1, v_k_681_);
lean_ctor_set(v___x_971_, 2, v_v_682_);
lean_ctor_set(v___x_971_, 3, v_t_683_);
lean_ctor_set(v___x_971_, 4, v_t_683_);
return v___x_971_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(lean_object* v_k_972_, lean_object* v_t_973_){
_start:
{
if (!lean_is_scalar(v_t_973_))
{
lean_object* v_k_974_; lean_object* v_l_975_; lean_object* v_r_976_; uint8_t v___x_977_; 
v_k_974_ = lean_ctor_get(v_t_973_, 1);
v_l_975_ = lean_ctor_get(v_t_973_, 3);
v_r_976_ = lean_ctor_get(v_t_973_, 4);
v___x_977_ = lean_nat_dec_lt(v_k_972_, v_k_974_);
if (v___x_977_ == 0)
{
uint8_t v___x_978_; 
v___x_978_ = lean_nat_dec_eq(v_k_972_, v_k_974_);
if (v___x_978_ == 0)
{
v_t_973_ = v_r_976_;
goto _start;
}
else
{
return v___x_978_;
}
}
else
{
v_t_973_ = v_l_975_;
goto _start;
}
}
else
{
uint8_t v___x_981_; 
v___x_981_ = 0;
return v___x_981_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg___boxed(lean_object* v_k_982_, lean_object* v_t_983_){
_start:
{
uint8_t v_res_984_; lean_object* v_r_985_; 
v_res_984_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v_k_982_, v_t_983_);
lean_dec(v_t_983_);
lean_dec(v_k_982_);
v_r_985_ = lean_box(v_res_984_);
return v_r_985_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5(lean_object* v_xs_986_, lean_object* v_v_987_, lean_object* v_i_988_){
_start:
{
lean_object* v___x_989_; uint8_t v___x_990_; 
v___x_989_ = lean_array_get_size(v_xs_986_);
v___x_990_ = lean_nat_dec_lt(v_i_988_, v___x_989_);
if (v___x_990_ == 0)
{
lean_object* v___x_991_; 
lean_dec(v_i_988_);
v___x_991_ = lean_box(0);
return v___x_991_;
}
else
{
lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_992_ = lean_array_fget_borrowed(v_xs_986_, v_i_988_);
v___x_993_ = lean_name_eq(v___x_992_, v_v_987_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_994_ = lean_unsigned_to_nat(1u);
v___x_995_ = lean_nat_add(v_i_988_, v___x_994_);
lean_dec(v_i_988_);
v_i_988_ = v___x_995_;
goto _start;
}
else
{
lean_object* v___x_997_; 
v___x_997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_997_, 0, v_i_988_);
return v___x_997_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5___boxed(lean_object* v_xs_998_, lean_object* v_v_999_, lean_object* v_i_1000_){
_start:
{
lean_object* v_res_1001_; 
v_res_1001_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5(v_xs_998_, v_v_999_, v_i_1000_);
lean_dec(v_v_999_);
lean_dec_ref(v_xs_998_);
return v_res_1001_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(lean_object* v_xs_1002_, lean_object* v_v_1003_){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = lean_unsigned_to_nat(0u);
v___x_1005_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5(v_xs_1002_, v_v_1003_, v___x_1004_);
return v___x_1005_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4___boxed(lean_object* v_xs_1006_, lean_object* v_v_1007_){
_start:
{
lean_object* v_res_1008_; 
v_res_1008_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_xs_1006_, v_v_1007_);
lean_dec(v_v_1007_);
lean_dec_ref(v_xs_1006_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(uint8_t v_add_1009_, lean_object* v_val_1010_, lean_object* v_old_x3f_1011_){
_start:
{
lean_object* v___y_1013_; lean_object* v___y_1017_; 
if (!lean_is_scalar(v_old_x3f_1011_))
{
lean_object* v_val_1025_; 
v_val_1025_ = lean_ctor_get(v_old_x3f_1011_, 0);
lean_inc(v_val_1025_);
lean_dec_ref_known(v_old_x3f_1011_, 1);
v___y_1017_ = v_val_1025_;
goto v___jp_1016_;
}
else
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_box(1);
v___y_1017_ = v___x_1024_;
goto v___jp_1016_;
}
v___jp_1012_:
{
if (!lean_is_scalar(v___y_1013_))
{
lean_object* v___x_1014_; 
v___x_1014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1014_, 0, v___y_1013_);
return v___x_1014_;
}
else
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_box(0);
return v___x_1015_;
}
}
v___jp_1016_:
{
if (v_add_1009_ == 0)
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = l_Lean_LocalDecl_index(v_val_1010_);
v___x_1019_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v___x_1018_, v___y_1017_);
lean_dec(v___x_1018_);
v___y_1013_ = v___x_1019_;
goto v___jp_1012_;
}
else
{
lean_object* v___x_1020_; uint8_t v___x_1021_; 
v___x_1020_ = l_Lean_LocalDecl_index(v_val_1010_);
v___x_1021_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_1020_, v___y_1017_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1022_ = lean_box(0);
v___x_1023_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_1020_, v___x_1022_, v___y_1017_);
v___y_1013_ = v___x_1023_;
goto v___jp_1012_;
}
else
{
lean_dec(v___x_1020_);
v___y_1013_ = v___y_1017_;
goto v___jp_1012_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0___boxed(lean_object* v_add_1026_, lean_object* v_val_1027_, lean_object* v_old_x3f_1028_){
_start:
{
uint8_t v_add_boxed_1029_; lean_object* v_res_1030_; 
v_add_boxed_1029_ = lean_unbox(v_add_1026_);
v_res_1030_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_boxed_1029_, v_val_1027_, v_old_x3f_1028_);
lean_dec_ref(v_val_1027_);
return v_res_1030_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(lean_object* v_x_1031_, lean_object* v_x_1032_, lean_object* v_x_1033_, lean_object* v_x_1034_){
_start:
{
lean_object* v_ks_1035_; lean_object* v_vs_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1060_; 
v_ks_1035_ = lean_ctor_get(v_x_1031_, 0);
v_vs_1036_ = lean_ctor_get(v_x_1031_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_x_1031_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1038_ = v_x_1031_;
v_isShared_1039_ = v_isSharedCheck_1060_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_vs_1036_);
lean_inc(v_ks_1035_);
lean_dec(v_x_1031_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1060_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v___x_1040_; uint8_t v___x_1041_; 
v___x_1040_ = lean_array_get_size(v_ks_1035_);
v___x_1041_ = lean_nat_dec_lt(v_x_1032_, v___x_1040_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
lean_dec(v_x_1032_);
v___x_1042_ = lean_array_push(v_ks_1035_, v_x_1033_);
v___x_1043_ = lean_array_push(v_vs_1036_, v_x_1034_);
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 1, v___x_1043_);
lean_ctor_set(v___x_1038_, 0, v___x_1042_);
v___x_1045_ = v___x_1038_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1042_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v___x_1043_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
else
{
lean_object* v_k_x27_1047_; uint8_t v___x_1048_; 
v_k_x27_1047_ = lean_array_fget_borrowed(v_ks_1035_, v_x_1032_);
v___x_1048_ = lean_name_eq(v_x_1033_, v_k_x27_1047_);
if (v___x_1048_ == 0)
{
lean_object* v___x_1050_; 
if (v_isShared_1039_ == 0)
{
v___x_1050_ = v___x_1038_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_ks_1035_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_vs_1036_);
v___x_1050_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1051_ = lean_unsigned_to_nat(1u);
v___x_1052_ = lean_nat_add(v_x_1032_, v___x_1051_);
lean_dec(v_x_1032_);
v_x_1031_ = v___x_1050_;
v_x_1032_ = v___x_1052_;
goto _start;
}
}
else
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
v___x_1055_ = lean_array_fset(v_ks_1035_, v_x_1032_, v_x_1033_);
v___x_1056_ = lean_array_fset(v_vs_1036_, v_x_1032_, v_x_1034_);
lean_dec(v_x_1032_);
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 1, v___x_1056_);
lean_ctor_set(v___x_1038_, 0, v___x_1055_);
v___x_1058_ = v___x_1038_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1055_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v___x_1056_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(lean_object* v_n_1061_, lean_object* v_k_1062_, lean_object* v_v_1063_){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1064_ = lean_unsigned_to_nat(0u);
v___x_1065_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(v_n_1061_, v___x_1064_, v_k_1062_, v_v_1063_);
return v___x_1065_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(lean_object* v_x_1067_, size_t v_x_1068_, size_t v_x_1069_, lean_object* v_x_1070_, lean_object* v_x_1071_){
_start:
{
if (lean_ptr_tag(v_x_1067_) == 0)
{
lean_object* v_es_1072_; size_t v___x_1073_; size_t v___x_1074_; lean_object* v_j_1075_; lean_object* v___x_1076_; uint8_t v___x_1077_; 
v_es_1072_ = lean_ctor_get(v_x_1067_, 0);
v___x_1073_ = ((size_t)31ULL);
v___x_1074_ = lean_usize_land(v_x_1068_, v___x_1073_);
v_j_1075_ = lean_usize_to_nat(v___x_1074_);
v___x_1076_ = lean_array_get_size(v_es_1072_);
v___x_1077_ = lean_nat_dec_lt(v_j_1075_, v___x_1076_);
if (v___x_1077_ == 0)
{
lean_dec(v_j_1075_);
lean_dec(v_x_1071_);
lean_dec(v_x_1070_);
return v_x_1067_;
}
else
{
lean_object* v___x_1079_; uint8_t v_isShared_1080_; uint8_t v_isSharedCheck_1117_; 
lean_inc_ref(v_es_1072_);
v_isSharedCheck_1117_ = !lean_is_exclusive(v_x_1067_);
if (v_isSharedCheck_1117_ == 0)
{
lean_object* v_unused_1118_; 
v_unused_1118_ = lean_ctor_get(v_x_1067_, 0);
lean_dec(v_unused_1118_);
v___x_1079_ = v_x_1067_;
v_isShared_1080_ = v_isSharedCheck_1117_;
goto v_resetjp_1078_;
}
else
{
lean_dec(v_x_1067_);
v___x_1079_ = lean_box(0);
v_isShared_1080_ = v_isSharedCheck_1117_;
goto v_resetjp_1078_;
}
v_resetjp_1078_:
{
lean_object* v_xs_1081_; lean_object* v_v_1082_; lean_object* v___x_1083_; lean_object* v_xs_x27_1084_; lean_object* v___y_1086_; 
v_xs_1081_ = lean_ensure_exclusive_array(v_es_1072_);
v_v_1082_ = lean_array_fget_borrowed(v_xs_1081_, v_j_1075_);
v___x_1083_ = lean_box(0);
v_xs_x27_1084_ = lean_array_fset_exclusive_no_dec(v_xs_1081_, v_j_1075_, v___x_1083_);
switch(lean_obj_tag(v_v_1082_))
{
case 0:
{
lean_object* v_key_1091_; lean_object* v_val_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1102_; 
v_key_1091_ = lean_ctor_get(v_v_1082_, 0);
v_val_1092_ = lean_ctor_get(v_v_1082_, 1);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_v_1082_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1094_ = v_v_1082_;
v_isShared_1095_ = v_isSharedCheck_1102_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_val_1092_);
lean_inc(v_key_1091_);
lean_dec(v_v_1082_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1102_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
uint8_t v___x_1096_; 
v___x_1096_ = lean_name_eq(v_x_1070_, v_key_1091_);
if (v___x_1096_ == 0)
{
lean_object* v___x_1097_; lean_object* v___x_1098_; 
lean_del_object(v___x_1094_);
v___x_1097_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1091_, v_val_1092_, v_x_1070_, v_x_1071_);
v___x_1098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1097_);
v___y_1086_ = v___x_1098_;
goto v___jp_1085_;
}
else
{
lean_object* v___x_1100_; 
lean_dec(v_val_1092_);
lean_dec(v_key_1091_);
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 1, v_x_1071_);
lean_ctor_set(v___x_1094_, 0, v_x_1070_);
v___x_1100_ = v___x_1094_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v_x_1070_);
lean_ctor_set(v_reuseFailAlloc_1101_, 1, v_x_1071_);
v___x_1100_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
v___y_1086_ = v___x_1100_;
goto v___jp_1085_;
}
}
}
}
case 1:
{
lean_object* v_node_1103_; lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1115_; 
v_node_1103_ = lean_ctor_get(v_v_1082_, 0);
v_isSharedCheck_1115_ = !lean_is_exclusive(v_v_1082_);
if (v_isSharedCheck_1115_ == 0)
{
v___x_1105_ = v_v_1082_;
v_isShared_1106_ = v_isSharedCheck_1115_;
goto v_resetjp_1104_;
}
else
{
lean_inc(v_node_1103_);
lean_dec(v_v_1082_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1115_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
size_t v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; size_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1113_; 
v___x_1107_ = ((size_t)5ULL);
v___x_1108_ = lean_usize_shift_right(v_x_1068_, v___x_1107_);
v___x_1109_ = ((size_t)1ULL);
v___x_1110_ = lean_usize_add(v_x_1069_, v___x_1109_);
v___x_1111_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_node_1103_, v___x_1108_, v___x_1110_, v_x_1070_, v_x_1071_);
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 0, v___x_1111_);
v___x_1113_ = v___x_1105_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v___x_1111_);
v___x_1113_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
v___y_1086_ = v___x_1113_;
goto v___jp_1085_;
}
}
}
case 2:
{
lean_object* v___x_1116_; 
v___x_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1116_, 0, v_x_1070_);
lean_ctor_set(v___x_1116_, 1, v_x_1071_);
v___y_1086_ = v___x_1116_;
goto v___jp_1085_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1085_:
{
lean_object* v___x_1087_; lean_object* v___x_1089_; 
v___x_1087_ = lean_array_fset(v_xs_x27_1084_, v_j_1075_, v___y_1086_);
lean_dec(v_j_1075_);
if (v_isShared_1080_ == 0)
{
lean_ctor_set(v___x_1079_, 0, v___x_1087_);
v___x_1089_ = v___x_1079_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v___x_1087_);
v___x_1089_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
return v___x_1089_;
}
}
}
}
}
else
{
lean_object* v_ks_1119_; lean_object* v_vs_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1138_; 
v_ks_1119_ = lean_ctor_get(v_x_1067_, 0);
v_vs_1120_ = lean_ctor_get(v_x_1067_, 1);
v_isSharedCheck_1138_ = !lean_is_exclusive(v_x_1067_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1122_ = v_x_1067_;
v_isShared_1123_ = v_isSharedCheck_1138_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_vs_1120_);
lean_inc(v_ks_1119_);
lean_dec(v_x_1067_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1138_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v___x_1125_; 
if (v_isShared_1123_ == 0)
{
v___x_1125_ = v___x_1122_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v_ks_1119_);
lean_ctor_set(v_reuseFailAlloc_1137_, 1, v_vs_1120_);
v___x_1125_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
lean_object* v_newNode_1126_; size_t v___x_1127_; uint8_t v___x_1128_; 
v_newNode_1126_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(v___x_1125_, v_x_1070_, v_x_1071_);
v___x_1127_ = ((size_t)7ULL);
v___x_1128_ = lean_usize_dec_le(v___x_1127_, v_x_1069_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; lean_object* v___x_1130_; uint8_t v___x_1131_; 
v___x_1129_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1126_);
v___x_1130_ = lean_unsigned_to_nat(4u);
v___x_1131_ = lean_nat_dec_lt(v___x_1129_, v___x_1130_);
lean_dec(v___x_1129_);
if (v___x_1131_ == 0)
{
lean_object* v_ks_1132_; lean_object* v_vs_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; 
v_ks_1132_ = lean_ctor_get(v_newNode_1126_, 0);
lean_inc_ref(v_ks_1132_);
v_vs_1133_ = lean_ctor_get(v_newNode_1126_, 1);
lean_inc_ref(v_vs_1133_);
lean_dec_ref(v_newNode_1126_);
v___x_1134_ = lean_unsigned_to_nat(0u);
v___x_1135_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0);
v___x_1136_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_x_1069_, v_ks_1132_, v_vs_1133_, v___x_1134_, v___x_1135_);
lean_dec_ref(v_vs_1133_);
lean_dec_ref(v_ks_1132_);
return v___x_1136_;
}
else
{
return v_newNode_1126_;
}
}
else
{
return v_newNode_1126_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(size_t v_depth_1139_, lean_object* v_keys_1140_, lean_object* v_vals_1141_, lean_object* v_i_1142_, lean_object* v_entries_1143_){
_start:
{
lean_object* v___x_1144_; uint8_t v___x_1145_; 
v___x_1144_ = lean_array_get_size(v_keys_1140_);
v___x_1145_ = lean_nat_dec_lt(v_i_1142_, v___x_1144_);
if (v___x_1145_ == 0)
{
lean_dec(v_i_1142_);
return v_entries_1143_;
}
else
{
lean_object* v_k_1146_; lean_object* v_v_1147_; uint64_t v___y_1149_; 
v_k_1146_ = lean_array_fget_borrowed(v_keys_1140_, v_i_1142_);
v_v_1147_ = lean_array_fget_borrowed(v_vals_1141_, v_i_1142_);
if (lean_obj_tag(v_k_1146_) == 0)
{
uint64_t v___x_1160_; 
v___x_1160_ = 1723ULL;
v___y_1149_ = v___x_1160_;
goto v___jp_1148_;
}
else
{
uint64_t v_hash_1161_; 
v_hash_1161_ = lean_ctor_get_uint64(v_k_1146_, sizeof(void*)*2);
v___y_1149_ = v_hash_1161_;
goto v___jp_1148_;
}
v___jp_1148_:
{
size_t v_h_1150_; size_t v___x_1151_; lean_object* v___x_1152_; size_t v___x_1153_; size_t v___x_1154_; size_t v___x_1155_; size_t v_h_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v_h_1150_ = lean_uint64_to_usize(v___y_1149_);
v___x_1151_ = ((size_t)5ULL);
v___x_1152_ = lean_unsigned_to_nat(1u);
v___x_1153_ = ((size_t)1ULL);
v___x_1154_ = lean_usize_sub(v_depth_1139_, v___x_1153_);
v___x_1155_ = lean_usize_mul(v___x_1151_, v___x_1154_);
v_h_1156_ = lean_usize_shift_right(v_h_1150_, v___x_1155_);
v___x_1157_ = lean_nat_add(v_i_1142_, v___x_1152_);
lean_dec(v_i_1142_);
lean_inc(v_v_1147_);
lean_inc(v_k_1146_);
v___x_1158_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_entries_1143_, v_h_1156_, v_depth_1139_, v_k_1146_, v_v_1147_);
v_i_1142_ = v___x_1157_;
v_entries_1143_ = v___x_1158_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v_depth_1162_, lean_object* v_keys_1163_, lean_object* v_vals_1164_, lean_object* v_i_1165_, lean_object* v_entries_1166_){
_start:
{
size_t v_depth_boxed_1167_; lean_object* v_res_1168_; 
v_depth_boxed_1167_ = lean_unbox_usize(v_depth_1162_);
lean_dec(v_depth_1162_);
v_res_1168_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_depth_boxed_1167_, v_keys_1163_, v_vals_1164_, v_i_1165_, v_entries_1166_);
lean_dec_ref(v_vals_1164_);
lean_dec_ref(v_keys_1163_);
return v_res_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___boxed(lean_object* v_x_1169_, lean_object* v_x_1170_, lean_object* v_x_1171_, lean_object* v_x_1172_, lean_object* v_x_1173_){
_start:
{
size_t v_x_6235__boxed_1174_; size_t v_x_6236__boxed_1175_; lean_object* v_res_1176_; 
v_x_6235__boxed_1174_ = lean_unbox_usize(v_x_1170_);
lean_dec(v_x_1170_);
v_x_6236__boxed_1175_ = lean_unbox_usize(v_x_1171_);
lean_dec(v_x_1171_);
v_res_1176_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_x_1169_, v_x_6235__boxed_1174_, v_x_6236__boxed_1175_, v_x_1172_, v_x_1173_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(uint8_t v_add_1177_, lean_object* v_val_1178_, lean_object* v_x_1179_, size_t v_x_1180_, size_t v_x_1181_, lean_object* v_x_1182_){
_start:
{
if (lean_ptr_tag(v_x_1179_) == 0)
{
lean_object* v_es_1183_; size_t v___x_1184_; size_t v___x_1185_; lean_object* v_j_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v_es_1183_ = lean_ctor_get(v_x_1179_, 0);
v___x_1184_ = ((size_t)31ULL);
v___x_1185_ = lean_usize_land(v_x_1180_, v___x_1184_);
v_j_1186_ = lean_usize_to_nat(v___x_1185_);
v___x_1187_ = lean_array_get_size(v_es_1183_);
v___x_1188_ = lean_nat_dec_lt(v_j_1186_, v___x_1187_);
if (v___x_1188_ == 0)
{
lean_dec(v_j_1186_);
lean_dec(v_x_1182_);
return v_x_1179_;
}
else
{
lean_object* v___x_1190_; uint8_t v_isShared_1191_; uint8_t v_isSharedCheck_1257_; 
lean_inc_ref(v_es_1183_);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_x_1179_);
if (v_isSharedCheck_1257_ == 0)
{
lean_object* v_unused_1258_; 
v_unused_1258_ = lean_ctor_get(v_x_1179_, 0);
lean_dec(v_unused_1258_);
v___x_1190_ = v_x_1179_;
v_isShared_1191_ = v_isSharedCheck_1257_;
goto v_resetjp_1189_;
}
else
{
lean_dec(v_x_1179_);
v___x_1190_ = lean_box(0);
v_isShared_1191_ = v_isSharedCheck_1257_;
goto v_resetjp_1189_;
}
v_resetjp_1189_:
{
lean_object* v_xs_1192_; lean_object* v_v_1193_; lean_object* v___x_1194_; lean_object* v_xs_x27_1195_; lean_object* v___y_1197_; 
v_xs_1192_ = lean_ensure_exclusive_array(v_es_1183_);
v_v_1193_ = lean_array_fget_borrowed(v_xs_1192_, v_j_1186_);
v___x_1194_ = lean_box(0);
v_xs_x27_1195_ = lean_array_fset_exclusive_no_dec(v_xs_1192_, v_j_1186_, v___x_1194_);
switch(lean_obj_tag(v_v_1193_))
{
case 0:
{
lean_object* v_key_1202_; lean_object* v_val_1203_; uint8_t v___x_1204_; 
v_key_1202_ = lean_ctor_get(v_v_1193_, 0);
v_val_1203_ = lean_ctor_get(v_v_1193_, 1);
v___x_1204_ = lean_name_eq(v_x_1182_, v_key_1202_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1205_ = lean_box(0);
v___x_1206_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1177_, v_val_1178_, v___x_1205_);
if (!lean_is_scalar(v___x_1206_))
{
lean_object* v_val_1207_; lean_object* v___x_1209_; uint8_t v_isShared_1210_; uint8_t v_isSharedCheck_1215_; 
lean_inc(v_val_1203_);
lean_inc(v_key_1202_);
lean_dec_ref_known(v_v_1193_, 2);
v_val_1207_ = lean_ctor_get(v___x_1206_, 0);
v_isSharedCheck_1215_ = !lean_is_exclusive(v___x_1206_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1209_ = v___x_1206_;
v_isShared_1210_ = v_isSharedCheck_1215_;
goto v_resetjp_1208_;
}
else
{
lean_inc(v_val_1207_);
lean_dec(v___x_1206_);
v___x_1209_ = lean_box(0);
v_isShared_1210_ = v_isSharedCheck_1215_;
goto v_resetjp_1208_;
}
v_resetjp_1208_:
{
lean_object* v___x_1211_; lean_object* v___x_1213_; 
v___x_1211_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1202_, v_val_1203_, v_x_1182_, v_val_1207_);
if (v_isShared_1210_ == 0)
{
lean_ctor_set(v___x_1209_, 0, v___x_1211_);
v___x_1213_ = v___x_1209_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v___x_1211_);
v___x_1213_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
v___y_1197_ = v___x_1213_;
goto v___jp_1196_;
}
}
}
else
{
lean_dec(v_x_1182_);
v___y_1197_ = v_v_1193_;
goto v___jp_1196_;
}
}
else
{
lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1226_; 
lean_inc(v_val_1203_);
v_isSharedCheck_1226_ = !lean_is_exclusive(v_v_1193_);
if (v_isSharedCheck_1226_ == 0)
{
lean_object* v_unused_1227_; lean_object* v_unused_1228_; 
v_unused_1227_ = lean_ctor_get(v_v_1193_, 1);
lean_dec(v_unused_1227_);
v_unused_1228_ = lean_ctor_get(v_v_1193_, 0);
lean_dec(v_unused_1228_);
v___x_1217_ = v_v_1193_;
v_isShared_1218_ = v_isSharedCheck_1226_;
goto v_resetjp_1216_;
}
else
{
lean_dec(v_v_1193_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1226_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1219_, 0, v_val_1203_);
v___x_1220_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1177_, v_val_1178_, v___x_1219_);
if (!lean_is_scalar(v___x_1220_))
{
lean_object* v_val_1222_; lean_object* v___x_1224_; 
v_val_1222_ = lean_ctor_get(v___x_1220_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v___x_1220_, 1);
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 1, v_val_1222_);
lean_ctor_set(v___x_1217_, 0, v_x_1182_);
v___x_1224_ = v___x_1217_;
goto v_reusejp_1223_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v_x_1182_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_val_1222_);
v___x_1224_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1223_;
}
v_reusejp_1223_:
{
v___y_1197_ = v___x_1224_;
goto v___jp_1196_;
}
}
else
{
lean_object* v___x_1221_; 
lean_del_object(v___x_1217_);
lean_dec(v_x_1182_);
v___x_1221_ = lean_box(2);
v___y_1197_ = v___x_1221_;
goto v___jp_1196_;
}
}
}
}
case 1:
{
lean_object* v_node_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1252_; 
v_node_1229_ = lean_ctor_get(v_v_1193_, 0);
v_isSharedCheck_1252_ = !lean_is_exclusive(v_v_1193_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1231_ = v_v_1193_;
v_isShared_1232_ = v_isSharedCheck_1252_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_node_1229_);
lean_dec(v_v_1193_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1252_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
size_t v___x_1233_; size_t v___x_1234_; size_t v___x_1235_; size_t v___x_1236_; lean_object* v_newNode_1237_; lean_object* v___x_1238_; 
v___x_1233_ = ((size_t)5ULL);
v___x_1234_ = lean_usize_shift_right(v_x_1180_, v___x_1233_);
v___x_1235_ = ((size_t)1ULL);
v___x_1236_ = lean_usize_add(v_x_1181_, v___x_1235_);
v_newNode_1237_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_1177_, v_val_1178_, v_node_1229_, v___x_1234_, v___x_1236_, v_x_1182_);
lean_inc_ref(v_newNode_1237_);
v___x_1238_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1237_);
if (!lean_is_scalar(v___x_1238_))
{
lean_object* v_val_1242_; lean_object* v_fst_1243_; lean_object* v_snd_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1251_; 
lean_dec_ref(v_newNode_1237_);
lean_del_object(v___x_1231_);
v_val_1242_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_val_1242_);
lean_dec_ref_known(v___x_1238_, 1);
v_fst_1243_ = lean_ctor_get(v_val_1242_, 0);
v_snd_1244_ = lean_ctor_get(v_val_1242_, 1);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_val_1242_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1246_ = v_val_1242_;
v_isShared_1247_ = v_isSharedCheck_1251_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_snd_1244_);
lean_inc(v_fst_1243_);
lean_dec(v_val_1242_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1251_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
if (v_isShared_1247_ == 0)
{
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_fst_1243_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v_snd_1244_);
v___x_1249_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
v___y_1197_ = v___x_1249_;
goto v___jp_1196_;
}
}
}
else
{
lean_object* v___x_1240_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 0, v_newNode_1237_);
v___x_1240_ = v___x_1231_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_newNode_1237_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
v___y_1197_ = v___x_1240_;
goto v___jp_1196_;
}
}
}
}
case 2:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1253_ = lean_box(0);
v___x_1254_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1177_, v_val_1178_, v___x_1253_);
if (!lean_is_scalar(v___x_1254_))
{
lean_object* v_val_1255_; lean_object* v___x_1256_; 
v_val_1255_ = lean_ctor_get(v___x_1254_, 0);
lean_inc(v_val_1255_);
lean_dec_ref_known(v___x_1254_, 1);
v___x_1256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1256_, 0, v_x_1182_);
lean_ctor_set(v___x_1256_, 1, v_val_1255_);
v___y_1197_ = v___x_1256_;
goto v___jp_1196_;
}
else
{
lean_dec(v_x_1182_);
v___y_1197_ = v_v_1193_;
goto v___jp_1196_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1196_:
{
lean_object* v___x_1198_; lean_object* v___x_1200_; 
v___x_1198_ = lean_array_fset(v_xs_x27_1195_, v_j_1186_, v___y_1197_);
lean_dec(v_j_1186_);
if (v_isShared_1191_ == 0)
{
lean_ctor_set(v___x_1190_, 0, v___x_1198_);
v___x_1200_ = v___x_1190_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
}
}
}
}
}
else
{
lean_object* v_ks_1259_; lean_object* v_vs_1260_; lean_object* v___x_1262_; uint8_t v_isShared_1263_; uint8_t v_isSharedCheck_1293_; 
v_ks_1259_ = lean_ctor_get(v_x_1179_, 0);
v_vs_1260_ = lean_ctor_get(v_x_1179_, 1);
v_isSharedCheck_1293_ = !lean_is_exclusive(v_x_1179_);
if (v_isSharedCheck_1293_ == 0)
{
v___x_1262_ = v_x_1179_;
v_isShared_1263_ = v_isSharedCheck_1293_;
goto v_resetjp_1261_;
}
else
{
lean_inc(v_vs_1260_);
lean_inc(v_ks_1259_);
lean_dec(v_x_1179_);
v___x_1262_ = lean_box(0);
v_isShared_1263_ = v_isSharedCheck_1293_;
goto v_resetjp_1261_;
}
v_resetjp_1261_:
{
lean_object* v___x_1264_; 
v___x_1264_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_ks_1259_, v_x_1182_);
if (!lean_is_scalar(v___x_1264_))
{
lean_object* v_val_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1292_; 
v_val_1272_ = lean_ctor_get(v___x_1264_, 0);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___x_1264_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1274_ = v___x_1264_;
v_isShared_1275_ = v_isSharedCheck_1292_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_val_1272_);
lean_dec(v___x_1264_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1292_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v_v_x27_1276_; lean_object* v_keys_1277_; lean_object* v_vals_1278_; lean_object* v___x_1280_; 
v_v_x27_1276_ = lean_array_fget(v_vs_1260_, v_val_1272_);
lean_inc(v_val_1272_);
v_keys_1277_ = l_Array_eraseIdx___redArg(v_ks_1259_, v_val_1272_);
v_vals_1278_ = l_Array_eraseIdx___redArg(v_vs_1260_, v_val_1272_);
if (v_isShared_1275_ == 0)
{
lean_ctor_set(v___x_1274_, 0, v_v_x27_1276_);
v___x_1280_ = v___x_1274_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v_v_x27_1276_);
v___x_1280_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v___x_1281_; 
v___x_1281_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1177_, v_val_1178_, v___x_1280_);
if (!lean_is_scalar(v___x_1281_))
{
lean_object* v_val_1285_; lean_object* v_keys_1286_; lean_object* v_vals_1287_; lean_object* v___x_1289_; 
v_val_1285_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_val_1285_);
lean_dec_ref_known(v___x_1281_, 1);
v_keys_1286_ = lean_array_push(v_keys_1277_, v_x_1182_);
v_vals_1287_ = lean_array_push(v_vals_1278_, v_val_1285_);
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 1, v_vals_1287_);
lean_ctor_set(v___x_1262_, 0, v_keys_1286_);
v___x_1289_ = v___x_1262_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v_keys_1286_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v_vals_1287_);
v___x_1289_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
return v___x_1289_;
}
}
else
{
lean_object* v___x_1283_; 
lean_dec(v_x_1182_);
if (v_isShared_1263_ == 0)
{
lean_ctor_set(v___x_1262_, 1, v_vals_1278_);
lean_ctor_set(v___x_1262_, 0, v_keys_1277_);
v___x_1283_ = v___x_1262_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v_keys_1277_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v_vals_1278_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
}
}
else
{
lean_object* v___x_1266_; 
if (v_isShared_1263_ == 0)
{
v___x_1266_ = v___x_1262_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1271_; 
v_reuseFailAlloc_1271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1271_, 0, v_ks_1259_);
lean_ctor_set(v_reuseFailAlloc_1271_, 1, v_vs_1260_);
v___x_1266_ = v_reuseFailAlloc_1271_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = lean_box(0);
v___x_1268_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1177_, v_val_1178_, v___x_1267_);
if (!lean_is_scalar(v___x_1268_))
{
lean_object* v_val_1269_; lean_object* v___x_1270_; 
v_val_1269_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_val_1269_);
lean_dec_ref_known(v___x_1268_, 1);
v___x_1270_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v___x_1266_, v_x_1180_, v_x_1181_, v_x_1182_, v_val_1269_);
return v___x_1270_;
}
else
{
lean_dec(v_x_1182_);
return v___x_1266_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3___boxed(lean_object* v_add_1294_, lean_object* v_val_1295_, lean_object* v_x_1296_, lean_object* v_x_1297_, lean_object* v_x_1298_, lean_object* v_x_1299_){
_start:
{
uint8_t v_add_boxed_1300_; size_t v_x_6392__boxed_1301_; size_t v_x_6393__boxed_1302_; lean_object* v_res_1303_; 
v_add_boxed_1300_ = lean_unbox(v_add_1294_);
v_x_6392__boxed_1301_ = lean_unbox_usize(v_x_1297_);
lean_dec(v_x_1297_);
v_x_6393__boxed_1302_ = lean_unbox_usize(v_x_1298_);
lean_dec(v_x_1298_);
v_res_1303_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_boxed_1300_, v_val_1295_, v_x_1296_, v_x_6392__boxed_1301_, v_x_6393__boxed_1302_, v_x_1299_);
lean_dec_ref(v_val_1295_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(uint8_t v_add_1304_, lean_object* v_val_1305_, lean_object* v_x_1306_, size_t v_x_1307_, size_t v_x_1308_, lean_object* v_x_1309_){
_start:
{
if (lean_ptr_tag(v_x_1306_) == 0)
{
lean_object* v_es_1310_; size_t v___x_1311_; size_t v___x_1312_; lean_object* v_j_1313_; lean_object* v___x_1314_; uint8_t v___x_1315_; 
v_es_1310_ = lean_ctor_get(v_x_1306_, 0);
v___x_1311_ = ((size_t)31ULL);
v___x_1312_ = lean_usize_land(v_x_1307_, v___x_1311_);
v_j_1313_ = lean_usize_to_nat(v___x_1312_);
v___x_1314_ = lean_array_get_size(v_es_1310_);
v___x_1315_ = lean_nat_dec_lt(v_j_1313_, v___x_1314_);
if (v___x_1315_ == 0)
{
lean_dec(v_j_1313_);
lean_dec(v_x_1309_);
return v_x_1306_;
}
else
{
lean_object* v___x_1317_; uint8_t v_isShared_1318_; uint8_t v_isSharedCheck_1384_; 
lean_inc_ref(v_es_1310_);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_x_1306_);
if (v_isSharedCheck_1384_ == 0)
{
lean_object* v_unused_1385_; 
v_unused_1385_ = lean_ctor_get(v_x_1306_, 0);
lean_dec(v_unused_1385_);
v___x_1317_ = v_x_1306_;
v_isShared_1318_ = v_isSharedCheck_1384_;
goto v_resetjp_1316_;
}
else
{
lean_dec(v_x_1306_);
v___x_1317_ = lean_box(0);
v_isShared_1318_ = v_isSharedCheck_1384_;
goto v_resetjp_1316_;
}
v_resetjp_1316_:
{
lean_object* v_xs_1319_; lean_object* v_v_1320_; lean_object* v___x_1321_; lean_object* v_xs_x27_1322_; lean_object* v___y_1324_; 
v_xs_1319_ = lean_ensure_exclusive_array(v_es_1310_);
v_v_1320_ = lean_array_fget_borrowed(v_xs_1319_, v_j_1313_);
v___x_1321_ = lean_box(0);
v_xs_x27_1322_ = lean_array_fset_exclusive_no_dec(v_xs_1319_, v_j_1313_, v___x_1321_);
switch(lean_obj_tag(v_v_1320_))
{
case 0:
{
lean_object* v_key_1329_; lean_object* v_val_1330_; uint8_t v___x_1331_; 
v_key_1329_ = lean_ctor_get(v_v_1320_, 0);
v_val_1330_ = lean_ctor_get(v_v_1320_, 1);
v___x_1331_ = lean_name_eq(v_x_1309_, v_key_1329_);
if (v___x_1331_ == 0)
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = lean_box(0);
v___x_1333_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1304_, v_val_1305_, v___x_1332_);
if (!lean_is_scalar(v___x_1333_))
{
lean_object* v_val_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1342_; 
lean_inc(v_val_1330_);
lean_inc(v_key_1329_);
lean_dec_ref_known(v_v_1320_, 2);
v_val_1334_ = lean_ctor_get(v___x_1333_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v___x_1333_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1336_ = v___x_1333_;
v_isShared_1337_ = v_isSharedCheck_1342_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_val_1334_);
lean_dec(v___x_1333_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1342_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1338_; lean_object* v___x_1340_; 
v___x_1338_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1329_, v_val_1330_, v_x_1309_, v_val_1334_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v___x_1338_);
v___x_1340_ = v___x_1336_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v___x_1338_);
v___x_1340_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
v___y_1324_ = v___x_1340_;
goto v___jp_1323_;
}
}
}
else
{
lean_dec(v_x_1309_);
v___y_1324_ = v_v_1320_;
goto v___jp_1323_;
}
}
else
{
lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1353_; 
lean_inc(v_val_1330_);
v_isSharedCheck_1353_ = !lean_is_exclusive(v_v_1320_);
if (v_isSharedCheck_1353_ == 0)
{
lean_object* v_unused_1354_; lean_object* v_unused_1355_; 
v_unused_1354_ = lean_ctor_get(v_v_1320_, 1);
lean_dec(v_unused_1354_);
v_unused_1355_ = lean_ctor_get(v_v_1320_, 0);
lean_dec(v_unused_1355_);
v___x_1344_ = v_v_1320_;
v_isShared_1345_ = v_isSharedCheck_1353_;
goto v_resetjp_1343_;
}
else
{
lean_dec(v_v_1320_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1353_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1346_, 0, v_val_1330_);
v___x_1347_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1304_, v_val_1305_, v___x_1346_);
if (!lean_is_scalar(v___x_1347_))
{
lean_object* v_val_1349_; lean_object* v___x_1351_; 
v_val_1349_ = lean_ctor_get(v___x_1347_, 0);
lean_inc(v_val_1349_);
lean_dec_ref_known(v___x_1347_, 1);
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 1, v_val_1349_);
lean_ctor_set(v___x_1344_, 0, v_x_1309_);
v___x_1351_ = v___x_1344_;
goto v_reusejp_1350_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v_x_1309_);
lean_ctor_set(v_reuseFailAlloc_1352_, 1, v_val_1349_);
v___x_1351_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1350_;
}
v_reusejp_1350_:
{
v___y_1324_ = v___x_1351_;
goto v___jp_1323_;
}
}
else
{
lean_object* v___x_1348_; 
lean_del_object(v___x_1344_);
lean_dec(v_x_1309_);
v___x_1348_ = lean_box(2);
v___y_1324_ = v___x_1348_;
goto v___jp_1323_;
}
}
}
}
case 1:
{
lean_object* v_node_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1379_; 
v_node_1356_ = lean_ctor_get(v_v_1320_, 0);
v_isSharedCheck_1379_ = !lean_is_exclusive(v_v_1320_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1358_ = v_v_1320_;
v_isShared_1359_ = v_isSharedCheck_1379_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_node_1356_);
lean_dec(v_v_1320_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1379_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
size_t v___x_1360_; size_t v___x_1361_; size_t v___x_1362_; size_t v___x_1363_; lean_object* v_newNode_1364_; lean_object* v___x_1365_; 
v___x_1360_ = ((size_t)5ULL);
v___x_1361_ = lean_usize_shift_right(v_x_1307_, v___x_1360_);
v___x_1362_ = ((size_t)1ULL);
v___x_1363_ = lean_usize_add(v_x_1308_, v___x_1362_);
v_newNode_1364_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_1304_, v_val_1305_, v_node_1356_, v___x_1361_, v___x_1363_, v_x_1309_);
lean_inc_ref(v_newNode_1364_);
v___x_1365_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1364_);
if (!lean_is_scalar(v___x_1365_))
{
lean_object* v_val_1369_; lean_object* v_fst_1370_; lean_object* v_snd_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1378_; 
lean_dec_ref(v_newNode_1364_);
lean_del_object(v___x_1358_);
v_val_1369_ = lean_ctor_get(v___x_1365_, 0);
lean_inc(v_val_1369_);
lean_dec_ref_known(v___x_1365_, 1);
v_fst_1370_ = lean_ctor_get(v_val_1369_, 0);
v_snd_1371_ = lean_ctor_get(v_val_1369_, 1);
v_isSharedCheck_1378_ = !lean_is_exclusive(v_val_1369_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1373_ = v_val_1369_;
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_snd_1371_);
lean_inc(v_fst_1370_);
lean_dec(v_val_1369_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1376_; 
if (v_isShared_1374_ == 0)
{
v___x_1376_ = v___x_1373_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_fst_1370_);
lean_ctor_set(v_reuseFailAlloc_1377_, 1, v_snd_1371_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
v___y_1324_ = v___x_1376_;
goto v___jp_1323_;
}
}
}
else
{
lean_object* v___x_1367_; 
if (v_isShared_1359_ == 0)
{
lean_ctor_set(v___x_1358_, 0, v_newNode_1364_);
v___x_1367_ = v___x_1358_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_newNode_1364_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
v___y_1324_ = v___x_1367_;
goto v___jp_1323_;
}
}
}
}
case 2:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1380_ = lean_box(0);
v___x_1381_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1304_, v_val_1305_, v___x_1380_);
if (!lean_is_scalar(v___x_1381_))
{
lean_object* v_val_1382_; lean_object* v___x_1383_; 
v_val_1382_ = lean_ctor_get(v___x_1381_, 0);
lean_inc(v_val_1382_);
lean_dec_ref_known(v___x_1381_, 1);
v___x_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1383_, 0, v_x_1309_);
lean_ctor_set(v___x_1383_, 1, v_val_1382_);
v___y_1324_ = v___x_1383_;
goto v___jp_1323_;
}
else
{
lean_dec(v_x_1309_);
v___y_1324_ = v_v_1320_;
goto v___jp_1323_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1323_:
{
lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___x_1325_ = lean_array_fset(v_xs_x27_1322_, v_j_1313_, v___y_1324_);
lean_dec(v_j_1313_);
if (v_isShared_1318_ == 0)
{
lean_ctor_set(v___x_1317_, 0, v___x_1325_);
v___x_1327_ = v___x_1317_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1325_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
}
}
}
else
{
lean_object* v_ks_1386_; lean_object* v_vs_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1420_; 
v_ks_1386_ = lean_ctor_get(v_x_1306_, 0);
v_vs_1387_ = lean_ctor_get(v_x_1306_, 1);
v_isSharedCheck_1420_ = !lean_is_exclusive(v_x_1306_);
if (v_isSharedCheck_1420_ == 0)
{
v___x_1389_ = v_x_1306_;
v_isShared_1390_ = v_isSharedCheck_1420_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_vs_1387_);
lean_inc(v_ks_1386_);
lean_dec(v_x_1306_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1420_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
lean_object* v___x_1391_; 
v___x_1391_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_ks_1386_, v_x_1309_);
if (!lean_is_scalar(v___x_1391_))
{
lean_object* v_val_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1419_; 
v_val_1399_ = lean_ctor_get(v___x_1391_, 0);
v_isSharedCheck_1419_ = !lean_is_exclusive(v___x_1391_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1401_ = v___x_1391_;
v_isShared_1402_ = v_isSharedCheck_1419_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_val_1399_);
lean_dec(v___x_1391_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1419_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v_v_x27_1403_; lean_object* v_keys_1404_; lean_object* v_vals_1405_; lean_object* v___x_1407_; 
v_v_x27_1403_ = lean_array_fget(v_vs_1387_, v_val_1399_);
lean_inc(v_val_1399_);
v_keys_1404_ = l_Array_eraseIdx___redArg(v_ks_1386_, v_val_1399_);
v_vals_1405_ = l_Array_eraseIdx___redArg(v_vs_1387_, v_val_1399_);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 0, v_v_x27_1403_);
v___x_1407_ = v___x_1401_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v_v_x27_1403_);
v___x_1407_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
lean_object* v___x_1408_; 
v___x_1408_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1304_, v_val_1305_, v___x_1407_);
if (!lean_is_scalar(v___x_1408_))
{
lean_object* v_val_1412_; lean_object* v_keys_1413_; lean_object* v_vals_1414_; lean_object* v___x_1416_; 
v_val_1412_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_val_1412_);
lean_dec_ref_known(v___x_1408_, 1);
v_keys_1413_ = lean_array_push(v_keys_1404_, v_x_1309_);
v_vals_1414_ = lean_array_push(v_vals_1405_, v_val_1412_);
if (v_isShared_1390_ == 0)
{
lean_ctor_set(v___x_1389_, 1, v_vals_1414_);
lean_ctor_set(v___x_1389_, 0, v_keys_1413_);
v___x_1416_ = v___x_1389_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v_keys_1413_);
lean_ctor_set(v_reuseFailAlloc_1417_, 1, v_vals_1414_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
return v___x_1416_;
}
}
else
{
lean_object* v___x_1410_; 
lean_dec(v_x_1309_);
if (v_isShared_1390_ == 0)
{
lean_ctor_set(v___x_1389_, 1, v_vals_1405_);
lean_ctor_set(v___x_1389_, 0, v_keys_1404_);
v___x_1410_ = v___x_1389_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_keys_1404_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v_vals_1405_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
}
}
}
}
}
else
{
lean_object* v___x_1393_; 
if (v_isShared_1390_ == 0)
{
v___x_1393_ = v___x_1389_;
goto v_reusejp_1392_;
}
else
{
lean_object* v_reuseFailAlloc_1398_; 
v_reuseFailAlloc_1398_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1398_, 0, v_ks_1386_);
lean_ctor_set(v_reuseFailAlloc_1398_, 1, v_vs_1387_);
v___x_1393_ = v_reuseFailAlloc_1398_;
goto v_reusejp_1392_;
}
v_reusejp_1392_:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1394_ = lean_box(0);
v___x_1395_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1304_, v_val_1305_, v___x_1394_);
if (!lean_is_scalar(v___x_1395_))
{
lean_object* v_val_1396_; lean_object* v___x_1397_; 
v_val_1396_ = lean_ctor_get(v___x_1395_, 0);
lean_inc(v_val_1396_);
lean_dec_ref_known(v___x_1395_, 1);
v___x_1397_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v___x_1393_, v_x_1307_, v_x_1308_, v_x_1309_, v_val_1396_);
return v___x_1397_;
}
else
{
lean_dec(v_x_1309_);
return v___x_1393_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___boxed(lean_object* v_add_1421_, lean_object* v_val_1422_, lean_object* v_x_1423_, lean_object* v_x_1424_, lean_object* v_x_1425_, lean_object* v_x_1426_){
_start:
{
uint8_t v_add_boxed_1427_; size_t v_x_6611__boxed_1428_; size_t v_x_6612__boxed_1429_; lean_object* v_res_1430_; 
v_add_boxed_1427_ = lean_unbox(v_add_1421_);
v_x_6611__boxed_1428_ = lean_unbox_usize(v_x_1424_);
lean_dec(v_x_1424_);
v_x_6612__boxed_1429_ = lean_unbox_usize(v_x_1425_);
lean_dec(v_x_1425_);
v_res_1430_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(v_add_boxed_1427_, v_val_1422_, v_x_1423_, v_x_6611__boxed_1428_, v_x_6612__boxed_1429_, v_x_1426_);
lean_dec_ref(v_val_1422_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(uint8_t v_add_1431_, lean_object* v_idx_1432_, lean_object* v_decl_x3f_1433_){
_start:
{
if (lean_obj_tag(v_decl_x3f_1433_) == 1)
{
lean_object* v_val_1434_; uint8_t v___x_1435_; 
v_val_1434_ = lean_ctor_get(v_decl_x3f_1433_, 0);
v___x_1435_ = l_Lean_LocalDecl_isAuxDecl(v_val_1434_);
if (v___x_1435_ == 0)
{
lean_object* v_root_1436_; size_t v_shift_1437_; lean_object* v_ordinary_1438_; lean_object* v_aux_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1454_; 
v_root_1436_ = lean_ctor_get(v_idx_1432_, 0);
v_shift_1437_ = lean_ctor_get_usize(v_idx_1432_, 3);
v_ordinary_1438_ = lean_ctor_get(v_idx_1432_, 1);
v_aux_1439_ = lean_ctor_get(v_idx_1432_, 2);
v_isSharedCheck_1454_ = !lean_is_exclusive(v_idx_1432_);
if (v_isSharedCheck_1454_ == 0)
{
v___x_1441_ = v_idx_1432_;
v_isShared_1442_ = v_isSharedCheck_1454_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_aux_1439_);
lean_inc(v_ordinary_1438_);
lean_inc(v_root_1436_);
lean_dec(v_idx_1432_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1454_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v___x_1443_; uint64_t v___y_1445_; 
v___x_1443_ = l_Lean_LocalDecl_userName(v_val_1434_);
if (lean_obj_tag(v___x_1443_) == 0)
{
uint64_t v___x_1452_; 
v___x_1452_ = 1723ULL;
v___y_1445_ = v___x_1452_;
goto v___jp_1444_;
}
else
{
uint64_t v_hash_1453_; 
v_hash_1453_ = lean_ctor_get_uint64(v___x_1443_, sizeof(void*)*2);
v___y_1445_ = v_hash_1453_;
goto v___jp_1444_;
}
v___jp_1444_:
{
size_t v_h_1446_; size_t v___x_1447_; lean_object* v_ordinary_1448_; lean_object* v___x_1450_; 
v_h_1446_ = lean_uint64_to_usize(v___y_1445_);
v___x_1447_ = ((size_t)1ULL);
v_ordinary_1448_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(v_add_1431_, v_val_1434_, v_ordinary_1438_, v_h_1446_, v___x_1447_, v___x_1443_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 1, v_ordinary_1448_);
v___x_1450_ = v___x_1441_;
goto v_reusejp_1449_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v_root_1436_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v_ordinary_1448_);
lean_ctor_set(v_reuseFailAlloc_1451_, 2, v_aux_1439_);
lean_ctor_set_usize(v_reuseFailAlloc_1451_, 3, v_shift_1437_);
v___x_1450_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1449_;
}
v_reusejp_1449_:
{
return v___x_1450_;
}
}
}
}
else
{
if (v_add_1431_ == 0)
{
lean_object* v_root_1455_; size_t v_shift_1456_; lean_object* v_ordinary_1457_; lean_object* v_aux_1458_; lean_object* v___x_1460_; uint8_t v_isShared_1461_; uint8_t v_isSharedCheck_1467_; 
v_root_1455_ = lean_ctor_get(v_idx_1432_, 0);
v_shift_1456_ = lean_ctor_get_usize(v_idx_1432_, 3);
v_ordinary_1457_ = lean_ctor_get(v_idx_1432_, 1);
v_aux_1458_ = lean_ctor_get(v_idx_1432_, 2);
v_isSharedCheck_1467_ = !lean_is_exclusive(v_idx_1432_);
if (v_isSharedCheck_1467_ == 0)
{
v___x_1460_ = v_idx_1432_;
v_isShared_1461_ = v_isSharedCheck_1467_;
goto v_resetjp_1459_;
}
else
{
lean_inc(v_aux_1458_);
lean_inc(v_ordinary_1457_);
lean_inc(v_root_1455_);
lean_dec(v_idx_1432_);
v___x_1460_ = lean_box(0);
v_isShared_1461_ = v_isSharedCheck_1467_;
goto v_resetjp_1459_;
}
v_resetjp_1459_:
{
lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1465_; 
v___x_1462_ = l_Lean_LocalDecl_index(v_val_1434_);
v___x_1463_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v___x_1462_, v_aux_1458_);
lean_dec(v___x_1462_);
if (v_isShared_1461_ == 0)
{
lean_ctor_set(v___x_1460_, 2, v___x_1463_);
v___x_1465_ = v___x_1460_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v_root_1455_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v_ordinary_1457_);
lean_ctor_set(v_reuseFailAlloc_1466_, 2, v___x_1463_);
lean_ctor_set_usize(v_reuseFailAlloc_1466_, 3, v_shift_1456_);
v___x_1465_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
return v___x_1465_;
}
}
}
else
{
lean_object* v_root_1468_; size_t v_shift_1469_; lean_object* v_ordinary_1470_; lean_object* v_aux_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v_root_1468_ = lean_ctor_get(v_idx_1432_, 0);
v_shift_1469_ = lean_ctor_get_usize(v_idx_1432_, 3);
v_ordinary_1470_ = lean_ctor_get(v_idx_1432_, 1);
v_aux_1471_ = lean_ctor_get(v_idx_1432_, 2);
v___x_1472_ = l_Lean_LocalDecl_index(v_val_1434_);
v___x_1473_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_1472_, v_aux_1471_);
if (v___x_1473_ == 0)
{
lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1482_; 
lean_inc(v_aux_1471_);
lean_inc_ref(v_ordinary_1470_);
lean_inc_ref(v_root_1468_);
v_isSharedCheck_1482_ = !lean_is_exclusive(v_idx_1432_);
if (v_isSharedCheck_1482_ == 0)
{
lean_object* v_unused_1483_; lean_object* v_unused_1484_; lean_object* v_unused_1485_; 
v_unused_1483_ = lean_ctor_get(v_idx_1432_, 2);
lean_dec(v_unused_1483_);
v_unused_1484_ = lean_ctor_get(v_idx_1432_, 1);
lean_dec(v_unused_1484_);
v_unused_1485_ = lean_ctor_get(v_idx_1432_, 0);
lean_dec(v_unused_1485_);
v___x_1475_ = v_idx_1432_;
v_isShared_1476_ = v_isSharedCheck_1482_;
goto v_resetjp_1474_;
}
else
{
lean_dec(v_idx_1432_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1482_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1480_; 
v___x_1477_ = lean_box(0);
v___x_1478_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_1472_, v___x_1477_, v_aux_1471_);
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 2, v___x_1478_);
v___x_1480_ = v___x_1475_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v_root_1468_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v_ordinary_1470_);
lean_ctor_set(v_reuseFailAlloc_1481_, 2, v___x_1478_);
lean_ctor_set_usize(v_reuseFailAlloc_1481_, 3, v_shift_1469_);
v___x_1480_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
return v___x_1480_;
}
}
}
else
{
lean_dec(v___x_1472_);
return v_idx_1432_;
}
}
}
}
else
{
return v_idx_1432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl___boxed(lean_object* v_add_1486_, lean_object* v_idx_1487_, lean_object* v_decl_x3f_1488_){
_start:
{
uint8_t v_add_boxed_1489_; lean_object* v_res_1490_; 
v_add_boxed_1489_ = lean_unbox(v_add_1486_);
v_res_1490_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(v_add_boxed_1489_, v_idx_1487_, v_decl_x3f_1488_);
lean_dec(v_decl_x3f_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0(lean_object* v_00_u03b2_1491_, lean_object* v_k_1492_, lean_object* v_t_1493_, lean_object* v_h_1494_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_1492_, v_t_1493_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___boxed(lean_object* v_00_u03b2_1496_, lean_object* v_k_1497_, lean_object* v_t_1498_, lean_object* v_h_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0(v_00_u03b2_1496_, v_k_1497_, v_t_1498_, v_h_1499_);
lean_dec(v_k_1497_);
return v_res_1500_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1(lean_object* v_00_u03b2_1501_, lean_object* v_k_1502_, lean_object* v_t_1503_){
_start:
{
uint8_t v___x_1504_; 
v___x_1504_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v_k_1502_, v_t_1503_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___boxed(lean_object* v_00_u03b2_1505_, lean_object* v_k_1506_, lean_object* v_t_1507_){
_start:
{
uint8_t v_res_1508_; lean_object* v_r_1509_; 
v_res_1508_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1(v_00_u03b2_1505_, v_k_1506_, v_t_1507_);
lean_dec(v_t_1507_);
lean_dec(v_k_1506_);
v_r_1509_ = lean_box(v_res_1508_);
return v_r_1509_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2(lean_object* v_00_u03b2_1510_, lean_object* v_k_1511_, lean_object* v_v_1512_, lean_object* v_t_1513_, lean_object* v_hl_1514_){
_start:
{
lean_object* v___x_1515_; 
v___x_1515_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v_k_1511_, v_v_1512_, v_t_1513_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5(lean_object* v_00_u03b2_1516_, lean_object* v_x_1517_, size_t v_x_1518_, size_t v_x_1519_, lean_object* v_x_1520_, lean_object* v_x_1521_){
_start:
{
lean_object* v___x_1522_; 
v___x_1522_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_x_1517_, v_x_1518_, v_x_1519_, v_x_1520_, v_x_1521_);
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___boxed(lean_object* v_00_u03b2_1523_, lean_object* v_x_1524_, lean_object* v_x_1525_, lean_object* v_x_1526_, lean_object* v_x_1527_, lean_object* v_x_1528_){
_start:
{
size_t v_x_6909__boxed_1529_; size_t v_x_6910__boxed_1530_; lean_object* v_res_1531_; 
v_x_6909__boxed_1529_ = lean_unbox_usize(v_x_1525_);
lean_dec(v_x_1525_);
v_x_6910__boxed_1530_ = lean_unbox_usize(v_x_1526_);
lean_dec(v_x_1526_);
v_res_1531_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5(v_00_u03b2_1523_, v_x_1524_, v_x_6909__boxed_1529_, v_x_6910__boxed_1530_, v_x_1527_, v_x_1528_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7(lean_object* v_00_u03b2_1532_, lean_object* v_n_1533_, lean_object* v_k_1534_, lean_object* v_v_1535_){
_start:
{
lean_object* v___x_1536_; 
v___x_1536_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(v_n_1533_, v_k_1534_, v_v_1535_);
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8(lean_object* v_00_u03b2_1537_, size_t v_depth_1538_, lean_object* v_keys_1539_, lean_object* v_vals_1540_, lean_object* v_heq_1541_, lean_object* v_i_1542_, lean_object* v_entries_1543_){
_start:
{
lean_object* v___x_1544_; 
v___x_1544_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_depth_1538_, v_keys_1539_, v_vals_1540_, v_i_1542_, v_entries_1543_);
return v___x_1544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___boxed(lean_object* v_00_u03b2_1545_, lean_object* v_depth_1546_, lean_object* v_keys_1547_, lean_object* v_vals_1548_, lean_object* v_heq_1549_, lean_object* v_i_1550_, lean_object* v_entries_1551_){
_start:
{
size_t v_depth_boxed_1552_; lean_object* v_res_1553_; 
v_depth_boxed_1552_ = lean_unbox_usize(v_depth_1546_);
lean_dec(v_depth_1546_);
v_res_1553_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8(v_00_u03b2_1545_, v_depth_boxed_1552_, v_keys_1547_, v_vals_1548_, v_heq_1549_, v_i_1550_, v_entries_1551_);
lean_dec_ref(v_vals_1548_);
lean_dec_ref(v_keys_1547_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8(lean_object* v_00_u03b2_1554_, lean_object* v_x_1555_, lean_object* v_x_1556_, lean_object* v_x_1557_, lean_object* v_x_1558_){
_start:
{
lean_object* v___x_1559_; 
v___x_1559_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(v_x_1555_, v_x_1556_, v_x_1557_, v_x_1558_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(uint8_t v_add_1560_, lean_object* v_as_1561_, size_t v_i_1562_, size_t v_stop_1563_, lean_object* v_b_1564_){
_start:
{
uint8_t v___x_1565_; 
v___x_1565_ = lean_usize_dec_eq(v_i_1562_, v_stop_1563_);
if (v___x_1565_ == 0)
{
lean_object* v___x_1566_; lean_object* v___x_1567_; size_t v___x_1568_; size_t v___x_1569_; 
v___x_1566_ = lean_array_uget_borrowed(v_as_1561_, v_i_1562_);
v___x_1567_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(v_add_1560_, v_b_1564_, v___x_1566_);
v___x_1568_ = ((size_t)1ULL);
v___x_1569_ = lean_usize_add(v_i_1562_, v___x_1568_);
v_i_1562_ = v___x_1569_;
v_b_1564_ = v___x_1567_;
goto _start;
}
else
{
return v_b_1564_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1___boxed(lean_object* v_add_1571_, lean_object* v_as_1572_, lean_object* v_i_1573_, lean_object* v_stop_1574_, lean_object* v_b_1575_){
_start:
{
uint8_t v_add_boxed_1576_; size_t v_i_boxed_1577_; size_t v_stop_boxed_1578_; lean_object* v_res_1579_; 
v_add_boxed_1576_ = lean_unbox(v_add_1571_);
v_i_boxed_1577_ = lean_unbox_usize(v_i_1573_);
lean_dec(v_i_1573_);
v_stop_boxed_1578_ = lean_unbox_usize(v_stop_1574_);
lean_dec(v_stop_1574_);
v_res_1579_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(v_add_boxed_1576_, v_as_1572_, v_i_boxed_1577_, v_stop_boxed_1578_, v_b_1575_);
lean_dec_ref(v_as_1572_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(uint8_t v_add_1580_, lean_object* v_idx_1581_, lean_object* v_t_1582_){
_start:
{
if (lean_ptr_tag(v_t_1582_) == 0)
{
lean_object* v_cs_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; uint8_t v___x_1586_; 
v_cs_1583_ = lean_ctor_get(v_t_1582_, 0);
v___x_1584_ = lean_unsigned_to_nat(0u);
v___x_1585_ = lean_array_get_size(v_cs_1583_);
v___x_1586_ = lean_nat_dec_lt(v___x_1584_, v___x_1585_);
if (v___x_1586_ == 0)
{
return v_idx_1581_;
}
else
{
size_t v___x_1587_; size_t v___x_1588_; lean_object* v___x_1589_; 
v___x_1587_ = ((size_t)0ULL);
v___x_1588_ = lean_usize_of_nat(v___x_1585_);
v___x_1589_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(v_add_1580_, v_cs_1583_, v___x_1587_, v___x_1588_, v_idx_1581_);
return v___x_1589_;
}
}
else
{
lean_object* v_vs_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; 
v_vs_1590_ = lean_ctor_get(v_t_1582_, 0);
v___x_1591_ = lean_unsigned_to_nat(0u);
v___x_1592_ = lean_array_get_size(v_vs_1590_);
v___x_1593_ = lean_nat_dec_lt(v___x_1591_, v___x_1592_);
if (v___x_1593_ == 0)
{
return v_idx_1581_;
}
else
{
size_t v___x_1594_; size_t v___x_1595_; lean_object* v___x_1596_; 
v___x_1594_ = ((size_t)0ULL);
v___x_1595_ = lean_usize_of_nat(v___x_1592_);
v___x_1596_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(v_add_1580_, v_vs_1590_, v___x_1594_, v___x_1595_, v_idx_1581_);
return v___x_1596_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(uint8_t v_add_1597_, lean_object* v_as_1598_, size_t v_i_1599_, size_t v_stop_1600_, lean_object* v_b_1601_){
_start:
{
uint8_t v___x_1602_; 
v___x_1602_ = lean_usize_dec_eq(v_i_1599_, v_stop_1600_);
if (v___x_1602_ == 0)
{
lean_object* v___x_1603_; lean_object* v___x_1604_; size_t v___x_1605_; size_t v___x_1606_; 
v___x_1603_ = lean_array_uget_borrowed(v_as_1598_, v_i_1599_);
v___x_1604_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v_add_1597_, v_b_1601_, v___x_1603_);
v___x_1605_ = ((size_t)1ULL);
v___x_1606_ = lean_usize_add(v_i_1599_, v___x_1605_);
v_i_1599_ = v___x_1606_;
v_b_1601_ = v___x_1604_;
goto _start;
}
else
{
return v_b_1601_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0___boxed(lean_object* v_add_1608_, lean_object* v_as_1609_, lean_object* v_i_1610_, lean_object* v_stop_1611_, lean_object* v_b_1612_){
_start:
{
uint8_t v_add_boxed_1613_; size_t v_i_boxed_1614_; size_t v_stop_boxed_1615_; lean_object* v_res_1616_; 
v_add_boxed_1613_ = lean_unbox(v_add_1608_);
v_i_boxed_1614_ = lean_unbox_usize(v_i_1610_);
lean_dec(v_i_1610_);
v_stop_boxed_1615_ = lean_unbox_usize(v_stop_1611_);
lean_dec(v_stop_1611_);
v_res_1616_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(v_add_boxed_1613_, v_as_1609_, v_i_boxed_1614_, v_stop_boxed_1615_, v_b_1612_);
lean_dec_ref(v_as_1609_);
return v_res_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree___boxed(lean_object* v_add_1617_, lean_object* v_idx_1618_, lean_object* v_t_1619_){
_start:
{
uint8_t v_add_boxed_1620_; lean_object* v_res_1621_; 
v_add_boxed_1620_ = lean_unbox(v_add_1617_);
v_res_1621_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v_add_boxed_1620_, v_idx_1618_, v_t_1619_);
lean_dec_ref(v_t_1619_);
return v_res_1621_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1(lean_object* v_old_1622_, lean_object* v_new_1623_){
_start:
{
size_t v___x_1624_; size_t v___x_1625_; uint8_t v___x_1626_; 
v___x_1624_ = lean_ptr_addr(v_old_1622_);
v___x_1625_ = lean_ptr_addr(v_new_1623_);
v___x_1626_ = lean_usize_dec_eq(v___x_1624_, v___x_1625_);
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1___boxed(lean_object* v_old_1627_, lean_object* v_new_1628_){
_start:
{
uint8_t v_res_1629_; lean_object* v_r_1630_; 
v_res_1629_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1(v_old_1627_, v_new_1628_);
lean_dec_ref(v_new_1628_);
lean_dec_ref(v_old_1627_);
v_r_1630_ = lean_box(v_res_1629_);
return v_r_1630_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(lean_object* v_cs_1631_, lean_object* v_cs_1632_, size_t v___x_1633_, size_t v___x_1634_, lean_object* v_range_1635_, lean_object* v_b_1636_, lean_object* v_i_1637_){
_start:
{
lean_object* v_stop_1638_; lean_object* v_step_1639_; lean_object* v_a_1641_; uint8_t v___x_1644_; 
v_stop_1638_ = lean_ctor_get(v_range_1635_, 1);
v_step_1639_ = lean_ctor_get(v_range_1635_, 2);
v___x_1644_ = lean_nat_dec_lt(v_i_1637_, v_stop_1638_);
if (v___x_1644_ == 0)
{
lean_dec(v_i_1637_);
return v_b_1636_;
}
else
{
lean_object* v___x_1645_; uint8_t v___x_1646_; 
v___x_1645_ = lean_array_get_size(v_cs_1631_);
v___x_1646_ = lean_nat_dec_lt(v_i_1637_, v___x_1645_);
if (v___x_1646_ == 0)
{
lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = lean_array_get_size(v_cs_1632_);
v___x_1648_ = lean_nat_dec_lt(v_i_1637_, v___x_1647_);
if (v___x_1648_ == 0)
{
v_a_1641_ = v_b_1636_;
goto v___jp_1640_;
}
else
{
lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1649_ = lean_array_fget_borrowed(v_cs_1632_, v_i_1637_);
v___x_1650_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1648_, v_b_1636_, v___x_1649_);
v_a_1641_ = v___x_1650_;
goto v___jp_1640_;
}
}
else
{
lean_object* v___x_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; 
v___x_1651_ = lean_array_fget_borrowed(v_cs_1631_, v_i_1637_);
v___x_1652_ = lean_array_get_size(v_cs_1632_);
v___x_1653_ = lean_nat_dec_lt(v_i_1637_, v___x_1652_);
if (v___x_1653_ == 0)
{
uint8_t v___x_1654_; lean_object* v___x_1655_; 
v___x_1654_ = lean_usize_dec_eq(v___x_1633_, v___x_1634_);
v___x_1655_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1654_, v_b_1636_, v___x_1651_);
v_a_1641_ = v___x_1655_;
goto v___jp_1640_;
}
else
{
lean_object* v___x_1656_; lean_object* v___x_1657_; 
v___x_1656_ = lean_array_fget_borrowed(v_cs_1632_, v_i_1637_);
v___x_1657_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_b_1636_, v___x_1651_, v___x_1656_);
v_a_1641_ = v___x_1657_;
goto v___jp_1640_;
}
}
}
v___jp_1640_:
{
lean_object* v___x_1642_; 
v___x_1642_ = lean_nat_add(v_i_1637_, v_step_1639_);
lean_dec(v_i_1637_);
v_b_1636_ = v_a_1641_;
v_i_1637_ = v___x_1642_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(lean_object* v_idx_1658_, lean_object* v_old_1659_, lean_object* v_new_1660_){
_start:
{
size_t v___x_1661_; size_t v___x_1662_; uint8_t v___x_1663_; 
v___x_1661_ = lean_ptr_addr(v_old_1659_);
v___x_1662_ = lean_ptr_addr(v_new_1660_);
v___x_1663_ = lean_usize_dec_eq(v___x_1661_, v___x_1662_);
if (v___x_1663_ == 0)
{
uint8_t v___x_1664_; 
v___x_1664_ = 1;
if (lean_ptr_tag(v_old_1659_) == 0)
{
if (lean_ptr_tag(v_new_1660_) == 0)
{
lean_object* v_cs_1668_; lean_object* v_cs_1669_; lean_object* v___x_1670_; lean_object* v___y_1672_; lean_object* v___x_1676_; lean_object* v___x_1677_; uint8_t v___x_1678_; 
v_cs_1668_ = lean_ctor_get(v_old_1659_, 0);
v_cs_1669_ = lean_ctor_get(v_new_1660_, 0);
v___x_1670_ = lean_unsigned_to_nat(0u);
v___x_1676_ = lean_array_get_size(v_cs_1668_);
v___x_1677_ = lean_array_get_size(v_cs_1669_);
v___x_1678_ = lean_nat_dec_le(v___x_1676_, v___x_1677_);
if (v___x_1678_ == 0)
{
v___y_1672_ = v___x_1676_;
goto v___jp_1671_;
}
else
{
v___y_1672_ = v___x_1677_;
goto v___jp_1671_;
}
v___jp_1671_:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1673_ = lean_unsigned_to_nat(1u);
v___x_1674_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1670_);
lean_ctor_set(v___x_1674_, 1, v___y_1672_);
lean_ctor_set(v___x_1674_, 2, v___x_1673_);
v___x_1675_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1668_, v_cs_1669_, v___x_1661_, v___x_1662_, v___x_1674_, v_idx_1658_, v___x_1670_);
lean_dec_ref_known(v___x_1674_, 3);
return v___x_1675_;
}
}
else
{
goto v___jp_1665_;
}
}
else
{
goto v___jp_1665_;
}
v___jp_1665_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1663_, v_idx_1658_, v_old_1659_);
v___x_1667_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1664_, v___x_1666_, v_new_1660_);
return v___x_1667_;
}
}
else
{
return v_idx_1658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update___boxed(lean_object* v_idx_1679_, lean_object* v_old_1680_, lean_object* v_new_1681_){
_start:
{
lean_object* v_res_1682_; 
v_res_1682_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_idx_1679_, v_old_1680_, v_new_1681_);
lean_dec_ref(v_new_1681_);
lean_dec_ref(v_old_1680_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg___boxed(lean_object* v_cs_1683_, lean_object* v_cs_1684_, lean_object* v___x_1685_, lean_object* v___x_1686_, lean_object* v_range_1687_, lean_object* v_b_1688_, lean_object* v_i_1689_){
_start:
{
size_t v___x_616__boxed_1690_; size_t v___x_617__boxed_1691_; lean_object* v_res_1692_; 
v___x_616__boxed_1690_ = lean_unbox_usize(v___x_1685_);
lean_dec(v___x_1685_);
v___x_617__boxed_1691_ = lean_unbox_usize(v___x_1686_);
lean_dec(v___x_1686_);
v_res_1692_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1683_, v_cs_1684_, v___x_616__boxed_1690_, v___x_617__boxed_1691_, v_range_1687_, v_b_1688_, v_i_1689_);
lean_dec_ref(v_range_1687_);
lean_dec_ref(v_cs_1684_);
lean_dec_ref(v_cs_1683_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0(lean_object* v_cs_1693_, lean_object* v_cs_1694_, size_t v___x_1695_, size_t v___x_1696_, lean_object* v_range_1697_, lean_object* v_b_1698_, lean_object* v_i_1699_, lean_object* v_hs_1700_, lean_object* v_hl_1701_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1693_, v_cs_1694_, v___x_1695_, v___x_1696_, v_range_1697_, v_b_1698_, v_i_1699_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___boxed(lean_object* v_cs_1703_, lean_object* v_cs_1704_, lean_object* v___x_1705_, lean_object* v___x_1706_, lean_object* v_range_1707_, lean_object* v_b_1708_, lean_object* v_i_1709_, lean_object* v_hs_1710_, lean_object* v_hl_1711_){
_start:
{
size_t v___x_682__boxed_1712_; size_t v___x_683__boxed_1713_; lean_object* v_res_1714_; 
v___x_682__boxed_1712_ = lean_unbox_usize(v___x_1705_);
lean_dec(v___x_1705_);
v___x_683__boxed_1713_ = lean_unbox_usize(v___x_1706_);
lean_dec(v___x_1706_);
v_res_1714_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0(v_cs_1703_, v_cs_1704_, v___x_682__boxed_1712_, v___x_683__boxed_1713_, v_range_1707_, v_b_1708_, v_i_1709_, v_hs_1710_, v_hl_1711_);
lean_dec_ref(v_range_1707_);
lean_dec_ref(v_cs_1704_);
lean_dec_ref(v_cs_1703_);
return v_res_1714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Term_LocalNameIndex_refresh_spec__0(lean_object* v_x_1715_, lean_object* v_x_1716_){
_start:
{
lean_object* v_zero_1717_; uint8_t v_isZero_1718_; 
v_zero_1717_ = lean_unsigned_to_nat(0u);
v_isZero_1718_ = lean_nat_dec_eq(v_x_1715_, v_zero_1717_);
if (v_isZero_1718_ == 1)
{
lean_dec(v_x_1715_);
return v_x_1716_;
}
else
{
lean_object* v_one_1719_; lean_object* v_n_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; 
v_one_1719_ = lean_unsigned_to_nat(1u);
v_n_1720_ = lean_nat_sub(v_x_1715_, v_one_1719_);
lean_dec(v_x_1715_);
v___x_1721_ = lean_mk_empty_array_with_capacity(v_one_1719_);
v___x_1722_ = lean_array_push(v___x_1721_, v_x_1716_);
v___x_1723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1723_, 0, v___x_1722_);
v_x_1715_ = v_n_1720_;
v_x_1716_ = v___x_1723_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(size_t v_shift_1725_, size_t v_shift_1726_, lean_object* v_root_1727_, size_t v_shift_1728_){
_start:
{
size_t v___y_1730_; uint8_t v___x_1736_; 
v___x_1736_ = lean_usize_dec_le(v_shift_1725_, v_shift_1726_);
if (v___x_1736_ == 0)
{
v___y_1730_ = v_shift_1725_;
goto v___jp_1729_;
}
else
{
v___y_1730_ = v_shift_1726_;
goto v___jp_1729_;
}
v___jp_1729_:
{
size_t v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v_levels_1734_; lean_object* v___x_1735_; 
v___x_1731_ = lean_usize_sub(v___y_1730_, v_shift_1728_);
v___x_1732_ = lean_usize_to_nat(v___x_1731_);
v___x_1733_ = lean_unsigned_to_nat(5u);
v_levels_1734_ = lean_nat_div(v___x_1732_, v___x_1733_);
lean_dec(v___x_1732_);
v___x_1735_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Term_LocalNameIndex_refresh_spec__0(v_levels_1734_, v_root_1727_);
return v___x_1735_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0___boxed(lean_object* v_shift_1737_, lean_object* v_shift_1738_, lean_object* v_root_1739_, lean_object* v_shift_1740_){
_start:
{
size_t v_shift_boxed_1741_; size_t v_shift_boxed_1742_; size_t v_shift_boxed_1743_; lean_object* v_res_1744_; 
v_shift_boxed_1741_ = lean_unbox_usize(v_shift_1737_);
lean_dec(v_shift_1737_);
v_shift_boxed_1742_ = lean_unbox_usize(v_shift_1738_);
lean_dec(v_shift_1738_);
v_shift_boxed_1743_ = lean_unbox_usize(v_shift_1740_);
lean_dec(v_shift_1740_);
v_res_1744_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_boxed_1741_, v_shift_boxed_1742_, v_root_1739_, v_shift_boxed_1743_);
return v_res_1744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh(lean_object* v_idx_1745_, lean_object* v_decls_1746_){
_start:
{
lean_object* v_root_1747_; size_t v_shift_1748_; lean_object* v_root_1749_; size_t v_shift_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v_idx_1753_; lean_object* v_ordinary_1754_; lean_object* v_aux_1755_; lean_object* v___x_1757_; uint8_t v_isShared_1758_; uint8_t v_isSharedCheck_1762_; 
v_root_1747_ = lean_ctor_get(v_idx_1745_, 0);
v_shift_1748_ = lean_ctor_get_usize(v_idx_1745_, 3);
v_root_1749_ = lean_ctor_get(v_decls_1746_, 0);
lean_inc_ref_n(v_root_1749_, 2);
v_shift_1750_ = lean_ctor_get_usize(v_decls_1746_, 4);
lean_dec_ref(v_decls_1746_);
lean_inc_ref(v_root_1747_);
v___x_1751_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_1748_, v_shift_1750_, v_root_1747_, v_shift_1748_);
v___x_1752_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_1748_, v_shift_1750_, v_root_1749_, v_shift_1750_);
v_idx_1753_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_idx_1745_, v___x_1751_, v___x_1752_);
lean_dec_ref(v___x_1752_);
lean_dec_ref(v___x_1751_);
v_ordinary_1754_ = lean_ctor_get(v_idx_1753_, 1);
v_aux_1755_ = lean_ctor_get(v_idx_1753_, 2);
v_isSharedCheck_1762_ = !lean_is_exclusive(v_idx_1753_);
if (v_isSharedCheck_1762_ == 0)
{
lean_object* v_unused_1763_; 
v_unused_1763_ = lean_ctor_get(v_idx_1753_, 0);
lean_dec(v_unused_1763_);
v___x_1757_ = v_idx_1753_;
v_isShared_1758_ = v_isSharedCheck_1762_;
goto v_resetjp_1756_;
}
else
{
lean_inc(v_aux_1755_);
lean_inc(v_ordinary_1754_);
lean_dec(v_idx_1753_);
v___x_1757_ = lean_box(0);
v_isShared_1758_ = v_isSharedCheck_1762_;
goto v_resetjp_1756_;
}
v_resetjp_1756_:
{
lean_object* v___x_1760_; 
if (v_isShared_1758_ == 0)
{
lean_ctor_set(v___x_1757_, 0, v_root_1749_);
v___x_1760_ = v___x_1757_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v_root_1749_);
lean_ctor_set(v_reuseFailAlloc_1761_, 1, v_ordinary_1754_);
lean_ctor_set(v_reuseFailAlloc_1761_, 2, v_aux_1755_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_ctor_set_usize(v___x_1760_, 3, v_shift_1750_);
return v___x_1760_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(lean_object* v_lctx_1764_, lean_object* v_init_1765_, lean_object* v_x_1766_){
_start:
{
if (!lean_is_scalar(v_x_1766_))
{
lean_object* v_k_1767_; lean_object* v_l_1768_; lean_object* v_r_1769_; lean_object* v___x_1770_; lean_object* v_a_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v_k_1767_ = lean_ctor_get(v_x_1766_, 1);
v_l_1768_ = lean_ctor_get(v_x_1766_, 3);
v_r_1769_ = lean_ctor_get(v_x_1766_, 4);
v___x_1770_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1764_, v_init_1765_, v_l_1768_);
v_a_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc(v_a_1771_);
lean_dec_ref(v___x_1770_);
v___x_1772_ = l_Lean_LocalContext_getAt_x3f(v_lctx_1764_, v_k_1767_);
v___x_1773_ = l_Lean_PersistentArray_push___redArg(v_a_1771_, v___x_1772_);
v_init_1765_ = v___x_1773_;
v_x_1766_ = v_r_1769_;
goto _start;
}
else
{
lean_object* v___x_1775_; 
v___x_1775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1775_, 0, v_init_1765_);
return v___x_1775_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3___boxed(lean_object* v_lctx_1776_, lean_object* v_init_1777_, lean_object* v_x_1778_){
_start:
{
lean_object* v_res_1779_; 
v_res_1779_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1776_, v_init_1777_, v_x_1778_);
lean_dec(v_x_1778_);
lean_dec_ref(v_lctx_1776_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(lean_object* v_snd_1780_, lean_object* v_____r_1781_, lean_object* v_positions_1782_){
_start:
{
lean_object* v_name_1783_; 
v_name_1783_ = lean_ctor_get(v_snd_1780_, 0);
if (lean_obj_tag(v_name_1783_) == 1)
{
lean_object* v_imported_1784_; lean_object* v_ctx_1785_; lean_object* v_scopes_1786_; lean_object* v___x_1788_; uint8_t v_isShared_1789_; uint8_t v_isSharedCheck_1796_; 
lean_inc_ref(v_name_1783_);
v_imported_1784_ = lean_ctor_get(v_snd_1780_, 1);
v_ctx_1785_ = lean_ctor_get(v_snd_1780_, 2);
v_scopes_1786_ = lean_ctor_get(v_snd_1780_, 3);
v_isSharedCheck_1796_ = !lean_is_exclusive(v_snd_1780_);
if (v_isSharedCheck_1796_ == 0)
{
lean_object* v_unused_1797_; 
v_unused_1797_ = lean_ctor_get(v_snd_1780_, 0);
lean_dec(v_unused_1797_);
v___x_1788_ = v_snd_1780_;
v_isShared_1789_ = v_isSharedCheck_1796_;
goto v_resetjp_1787_;
}
else
{
lean_inc(v_scopes_1786_);
lean_inc(v_ctx_1785_);
lean_inc(v_imported_1784_);
lean_dec(v_snd_1780_);
v___x_1788_ = lean_box(0);
v_isShared_1789_ = v_isSharedCheck_1796_;
goto v_resetjp_1787_;
}
v_resetjp_1787_:
{
lean_object* v_pre_1790_; lean_object* v___x_1792_; 
v_pre_1790_ = lean_ctor_get(v_name_1783_, 0);
lean_inc(v_pre_1790_);
lean_dec_ref_known(v_name_1783_, 2);
if (v_isShared_1789_ == 0)
{
lean_ctor_set(v___x_1788_, 0, v_pre_1790_);
v___x_1792_ = v___x_1788_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v_pre_1790_);
lean_ctor_set(v_reuseFailAlloc_1795_, 1, v_imported_1784_);
lean_ctor_set(v_reuseFailAlloc_1795_, 2, v_ctx_1785_);
lean_ctor_set(v_reuseFailAlloc_1795_, 3, v_scopes_1786_);
v___x_1792_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1793_, 0, v_positions_1782_);
lean_ctor_set(v___x_1793_, 1, v___x_1792_);
v___x_1794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1793_);
return v___x_1794_;
}
}
}
else
{
lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1798_, 0, v_positions_1782_);
lean_ctor_set(v___x_1798_, 1, v_snd_1780_);
v___x_1799_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1798_);
return v___x_1799_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1800_, lean_object* v_vals_1801_, lean_object* v_k_1802_, lean_object* v_miss_1803_, size_t v_i_1804_){
_start:
{
size_t v___x_1805_; uint8_t v___x_1806_; 
v___x_1805_ = lean_array_size(v_keys_1800_);
v___x_1806_ = lean_usize_dec_lt(v_i_1804_, v___x_1805_);
if (v___x_1806_ == 0)
{
lean_inc(v_miss_1803_);
return v_miss_1803_;
}
else
{
lean_object* v_key_1807_; uint8_t v___x_1808_; 
v_key_1807_ = lean_array_uget_borrowed(v_keys_1800_, v_i_1804_);
v___x_1808_ = lean_name_eq(v_k_1802_, v_key_1807_);
if (v___x_1808_ == 0)
{
size_t v___x_1809_; size_t v___x_1810_; 
v___x_1809_ = ((size_t)1ULL);
v___x_1810_ = lean_usize_add(v_i_1804_, v___x_1809_);
v_i_1804_ = v___x_1810_;
goto _start;
}
else
{
lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1812_ = lean_array_uget_borrowed(v_vals_1801_, v_i_1804_);
lean_inc(v___x_1812_);
v___x_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1812_);
return v___x_1813_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1814_, lean_object* v_vals_1815_, lean_object* v_k_1816_, lean_object* v_miss_1817_, lean_object* v_i_1818_){
_start:
{
size_t v_i_boxed_1819_; lean_object* v_res_1820_; 
v_i_boxed_1819_ = lean_unbox_usize(v_i_1818_);
lean_dec(v_i_1818_);
v_res_1820_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_keys_1814_, v_vals_1815_, v_k_1816_, v_miss_1817_, v_i_boxed_1819_);
lean_dec(v_miss_1817_);
lean_dec(v_k_1816_);
lean_dec_ref(v_vals_1815_);
lean_dec_ref(v_keys_1814_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(lean_object* v_x_1821_, size_t v_x_1822_, lean_object* v_x_1823_){
_start:
{
if (lean_ptr_tag(v_x_1821_) == 0)
{
lean_object* v_es_1824_; lean_object* v___x_1825_; size_t v___x_1826_; size_t v___x_1827_; lean_object* v_j_1828_; lean_object* v___x_1829_; 
v_es_1824_ = lean_ctor_get(v_x_1821_, 0);
v___x_1825_ = lean_box(2);
v___x_1826_ = ((size_t)31ULL);
v___x_1827_ = lean_usize_land(v_x_1822_, v___x_1826_);
v_j_1828_ = lean_usize_to_nat(v___x_1827_);
v___x_1829_ = lean_array_get_borrowed(v___x_1825_, v_es_1824_, v_j_1828_);
lean_dec(v_j_1828_);
switch(lean_obj_tag(v___x_1829_))
{
case 0:
{
lean_object* v_key_1830_; lean_object* v_val_1831_; uint8_t v___x_1832_; 
v_key_1830_ = lean_ctor_get(v___x_1829_, 0);
v_val_1831_ = lean_ctor_get(v___x_1829_, 1);
v___x_1832_ = lean_name_eq(v_x_1823_, v_key_1830_);
if (v___x_1832_ == 0)
{
lean_object* v___x_1833_; 
v___x_1833_ = lean_box(0);
return v___x_1833_;
}
else
{
lean_object* v___x_1834_; 
lean_inc(v_val_1831_);
v___x_1834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1834_, 0, v_val_1831_);
return v___x_1834_;
}
}
case 1:
{
lean_object* v_node_1835_; size_t v___x_1836_; size_t v___x_1837_; 
v_node_1835_ = lean_ctor_get(v___x_1829_, 0);
v___x_1836_ = ((size_t)5ULL);
v___x_1837_ = lean_usize_shift_right(v_x_1822_, v___x_1836_);
v_x_1821_ = v_node_1835_;
v_x_1822_ = v___x_1837_;
goto _start;
}
case 2:
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_box(0);
return v___x_1839_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1840_; lean_object* v_vs_1841_; lean_object* v___x_1842_; size_t v_i_1843_; lean_object* v___x_1844_; 
v_ks_1840_ = lean_ctor_get(v_x_1821_, 0);
v_vs_1841_ = lean_ctor_get(v_x_1821_, 1);
v___x_1842_ = lean_box(0);
v_i_1843_ = ((size_t)0ULL);
v___x_1844_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_ks_1840_, v_vs_1841_, v_x_1823_, v___x_1842_, v_i_1843_);
return v___x_1844_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg___boxed(lean_object* v_x_1845_, lean_object* v_x_1846_, lean_object* v_x_1847_){
_start:
{
size_t v_x_1262__boxed_1848_; lean_object* v_res_1849_; 
v_x_1262__boxed_1848_ = lean_unbox_usize(v_x_1846_);
lean_dec(v_x_1846_);
v_res_1849_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1845_, v_x_1262__boxed_1848_, v_x_1847_);
lean_dec(v_x_1847_);
lean_dec_ref(v_x_1845_);
return v_res_1849_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(lean_object* v_x_1850_, lean_object* v_x_1851_){
_start:
{
uint64_t v___y_1853_; 
if (lean_obj_tag(v_x_1851_) == 0)
{
uint64_t v___x_1856_; 
v___x_1856_ = 1723ULL;
v___y_1853_ = v___x_1856_;
goto v___jp_1852_;
}
else
{
uint64_t v_hash_1857_; 
v_hash_1857_ = lean_ctor_get_uint64(v_x_1851_, sizeof(void*)*2);
v___y_1853_ = v_hash_1857_;
goto v___jp_1852_;
}
v___jp_1852_:
{
size_t v___x_1854_; lean_object* v___x_1855_; 
v___x_1854_ = lean_uint64_to_usize(v___y_1853_);
v___x_1855_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1850_, v___x_1854_, v_x_1851_);
return v___x_1855_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg___boxed(lean_object* v_x_1858_, lean_object* v_x_1859_){
_start:
{
lean_object* v_res_1860_; 
v_res_1860_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_x_1858_, v_x_1859_);
lean_dec(v_x_1859_);
lean_dec_ref(v_x_1858_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(lean_object* v_idx_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v___y_1864_; lean_object* v_fst_1868_; lean_object* v_snd_1869_; lean_object* v_ordinary_1870_; lean_object* v___y_1872_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v_fst_1868_ = lean_ctor_get(v_a_1862_, 0);
lean_inc(v_fst_1868_);
v_snd_1869_ = lean_ctor_get(v_a_1862_, 1);
lean_inc_n(v_snd_1869_, 2);
lean_dec_ref(v_a_1862_);
v_ordinary_1870_ = lean_ctor_get(v_idx_1861_, 1);
v___x_1875_ = l_Lean_MacroScopesView_review(v_snd_1869_);
v___x_1876_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_ordinary_1870_, v___x_1875_);
lean_dec(v___x_1875_);
if (lean_obj_tag(v___x_1876_) == 1)
{
lean_object* v_val_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; uint8_t v___x_1880_; 
v_val_1877_ = lean_ctor_get(v___x_1876_, 0);
lean_inc(v_val_1877_);
lean_dec_ref_known(v___x_1876_, 1);
v___x_1878_ = lean_unsigned_to_nat(0u);
v___x_1879_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(v___x_1878_, v_val_1877_);
lean_dec(v_val_1877_);
v___x_1880_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_1879_, v_fst_1868_);
if (v___x_1880_ == 0)
{
lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1881_ = lean_box(0);
v___x_1882_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_1879_, v___x_1881_, v_fst_1868_);
v___y_1872_ = v___x_1882_;
goto v___jp_1871_;
}
else
{
lean_dec(v___x_1879_);
v___y_1872_ = v_fst_1868_;
goto v___jp_1871_;
}
}
else
{
lean_object* v___x_1883_; lean_object* v___x_1884_; 
lean_dec(v___x_1876_);
v___x_1883_ = lean_box(0);
v___x_1884_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(v_snd_1869_, v___x_1883_, v_fst_1868_);
v___y_1864_ = v___x_1884_;
goto v___jp_1863_;
}
v___jp_1863_:
{
if (lean_ptr_tag(v___y_1864_) == 0)
{
lean_object* v_a_1865_; 
v_a_1865_ = lean_ctor_get(v___y_1864_, 0);
lean_inc(v_a_1865_);
lean_dec_ref_known(v___y_1864_, 1);
return v_a_1865_;
}
else
{
lean_object* v_a_1866_; 
v_a_1866_ = lean_ctor_get(v___y_1864_, 0);
lean_inc(v_a_1866_);
lean_dec_ref_known(v___y_1864_, 1);
v_a_1862_ = v_a_1866_;
goto _start;
}
}
v___jp_1871_:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; 
v___x_1873_ = lean_box(0);
v___x_1874_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(v_snd_1869_, v___x_1873_, v___y_1872_);
v___y_1864_ = v___x_1874_;
goto v___jp_1863_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___boxed(lean_object* v_idx_1885_, lean_object* v_a_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1885_, v_a_1886_);
lean_dec_ref(v_idx_1885_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(lean_object* v_as_1888_, size_t v_i_1889_, size_t v_stop_1890_, lean_object* v_b_1891_){
_start:
{
uint8_t v___x_1892_; 
v___x_1892_ = lean_usize_dec_eq(v_i_1889_, v_stop_1890_);
if (v___x_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v___x_1894_; size_t v___x_1895_; size_t v___x_1896_; 
v___x_1893_ = lean_array_uget_borrowed(v_as_1888_, v_i_1889_);
lean_inc(v___x_1893_);
v___x_1894_ = l_Lean_PersistentArray_push___redArg(v_b_1891_, v___x_1893_);
v___x_1895_ = ((size_t)1ULL);
v___x_1896_ = lean_usize_add(v_i_1889_, v___x_1895_);
v_i_1889_ = v___x_1896_;
v_b_1891_ = v___x_1894_;
goto _start;
}
else
{
return v_b_1891_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2___boxed(lean_object* v_as_1898_, lean_object* v_i_1899_, lean_object* v_stop_1900_, lean_object* v_b_1901_){
_start:
{
size_t v_i_boxed_1902_; size_t v_stop_boxed_1903_; lean_object* v_res_1904_; 
v_i_boxed_1902_ = lean_unbox_usize(v_i_1899_);
lean_dec(v_i_1899_);
v_stop_boxed_1903_ = lean_unbox_usize(v_stop_1900_);
lean_dec(v_stop_1900_);
v_res_1904_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(v_as_1898_, v_i_boxed_1902_, v_stop_boxed_1903_, v_b_1901_);
lean_dec_ref(v_as_1898_);
return v_res_1904_;
}
}
static lean_object* _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1905_ = lean_unsigned_to_nat(32u);
v___x_1906_ = lean_mk_empty_array_with_capacity(v___x_1905_);
v___x_1907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1906_);
return v___x_1907_;
}
}
static lean_object* _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1(void){
_start:
{
size_t v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1908_ = ((size_t)5ULL);
v___x_1909_ = lean_unsigned_to_nat(0u);
v___x_1910_ = lean_unsigned_to_nat(32u);
v___x_1911_ = lean_mk_empty_array_with_capacity(v___x_1910_);
v___x_1912_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0);
v___x_1913_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
lean_ctor_set(v___x_1913_, 1, v___x_1911_);
lean_ctor_set(v___x_1913_, 2, v___x_1909_);
lean_ctor_set(v___x_1913_, 3, v___x_1909_);
lean_ctor_set_usize(v___x_1913_, 4, v___x_1908_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates(lean_object* v_idx_1914_, lean_object* v_lctx_1915_, lean_object* v_view_1916_){
_start:
{
lean_object* v_aux_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v_decls_1920_; lean_object* v_fst_1921_; 
v_aux_1917_ = lean_ctor_get(v_idx_1914_, 2);
lean_inc(v_aux_1917_);
v___x_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1918_, 0, v_aux_1917_);
lean_ctor_set(v___x_1918_, 1, v_view_1916_);
v___x_1919_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1914_, v___x_1918_);
v_decls_1920_ = lean_ctor_get(v_lctx_1915_, 1);
lean_inc_ref(v_decls_1920_);
v_fst_1921_ = lean_ctor_get(v___x_1919_, 0);
lean_inc(v_fst_1921_);
lean_dec_ref(v___x_1919_);
if (!lean_is_scalar(v_fst_1921_))
{
lean_object* v_tail_1922_; lean_object* v___x_1923_; lean_object* v___y_1925_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v_a_1933_; 
v_tail_1922_ = lean_ctor_get(v_decls_1920_, 1);
lean_inc_ref(v_tail_1922_);
lean_dec_ref(v_decls_1920_);
v___x_1923_ = lean_unsigned_to_nat(0u);
v___x_1931_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1);
v___x_1932_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1915_, v___x_1931_, v_fst_1921_);
lean_dec_ref_known(v_fst_1921_, 5);
lean_dec_ref(v_lctx_1915_);
v_a_1933_ = lean_ctor_get(v___x_1932_, 0);
lean_inc(v_a_1933_);
lean_dec_ref(v___x_1932_);
v___y_1925_ = v_a_1933_;
goto v___jp_1924_;
v___jp_1924_:
{
lean_object* v___x_1926_; uint8_t v___x_1927_; 
v___x_1926_ = lean_array_get_size(v_tail_1922_);
v___x_1927_ = lean_nat_dec_lt(v___x_1923_, v___x_1926_);
if (v___x_1927_ == 0)
{
lean_dec_ref(v_tail_1922_);
return v___y_1925_;
}
else
{
size_t v___x_1928_; size_t v___x_1929_; lean_object* v___x_1930_; 
v___x_1928_ = ((size_t)0ULL);
v___x_1929_ = lean_usize_of_nat(v___x_1926_);
v___x_1930_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(v_tail_1922_, v___x_1928_, v___x_1929_, v___y_1925_);
lean_dec_ref(v_tail_1922_);
return v___x_1930_;
}
}
}
else
{
lean_object* v_tail_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1945_; 
lean_dec_ref(v_lctx_1915_);
v_tail_1934_ = lean_ctor_get(v_decls_1920_, 1);
v_isSharedCheck_1945_ = !lean_is_exclusive(v_decls_1920_);
if (v_isSharedCheck_1945_ == 0)
{
lean_object* v_unused_1946_; lean_object* v_unused_1947_; lean_object* v_unused_1948_; 
v_unused_1946_ = lean_ctor_get(v_decls_1920_, 3);
lean_dec(v_unused_1946_);
v_unused_1947_ = lean_ctor_get(v_decls_1920_, 2);
lean_dec(v_unused_1947_);
v_unused_1948_ = lean_ctor_get(v_decls_1920_, 0);
lean_dec(v_unused_1948_);
v___x_1936_ = v_decls_1920_;
v_isShared_1937_ = v_isSharedCheck_1945_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_tail_1934_);
lean_dec(v_decls_1920_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1945_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; size_t v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1943_; 
v___x_1938_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0);
v___x_1939_ = lean_array_get_size(v_tail_1934_);
v___x_1940_ = ((size_t)5ULL);
v___x_1941_ = lean_unsigned_to_nat(0u);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 3, v___x_1941_);
lean_ctor_set(v___x_1936_, 2, v___x_1939_);
lean_ctor_set(v___x_1936_, 0, v___x_1938_);
v___x_1943_ = v___x_1936_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v___x_1938_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v_tail_1934_);
lean_ctor_set(v_reuseFailAlloc_1944_, 2, v___x_1939_);
lean_ctor_set(v_reuseFailAlloc_1944_, 3, v___x_1941_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
lean_ctor_set_usize(v___x_1943_, 4, v___x_1940_);
return v___x_1943_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates___boxed(lean_object* v_idx_1949_, lean_object* v_lctx_1950_, lean_object* v_view_1951_){
_start:
{
lean_object* v_res_1952_; 
v_res_1952_ = l_Lean_Elab_Term_LocalNameIndex_candidates(v_idx_1949_, v_lctx_1950_, v_view_1951_);
lean_dec_ref(v_idx_1949_);
return v_res_1952_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0(lean_object* v_00_u03b2_1953_, lean_object* v_x_1954_, lean_object* v_x_1955_){
_start:
{
lean_object* v___x_1956_; 
v___x_1956_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_x_1954_, v_x_1955_);
return v___x_1956_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___boxed(lean_object* v_00_u03b2_1957_, lean_object* v_x_1958_, lean_object* v_x_1959_){
_start:
{
lean_object* v_res_1960_; 
v_res_1960_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0(v_00_u03b2_1957_, v_x_1958_, v_x_1959_);
lean_dec(v_x_1959_);
lean_dec_ref(v_x_1958_);
return v_res_1960_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1(lean_object* v_idx_1961_, lean_object* v_inst_1962_, lean_object* v_a_1963_){
_start:
{
lean_object* v___x_1964_; 
v___x_1964_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1961_, v_a_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___boxed(lean_object* v_idx_1965_, lean_object* v_inst_1966_, lean_object* v_a_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1(v_idx_1965_, v_inst_1966_, v_a_1967_);
lean_dec_ref(v_idx_1965_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0(lean_object* v_00_u03b2_1969_, lean_object* v_x_1970_, size_t v_x_1971_, lean_object* v_x_1972_){
_start:
{
lean_object* v___x_1973_; 
v___x_1973_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1970_, v_x_1971_, v_x_1972_);
return v___x_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1974_, lean_object* v_x_1975_, lean_object* v_x_1976_, lean_object* v_x_1977_){
_start:
{
size_t v_x_1480__boxed_1978_; lean_object* v_res_1979_; 
v_x_1480__boxed_1978_ = lean_unbox_usize(v_x_1976_);
lean_dec(v_x_1976_);
v_res_1979_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0(v_00_u03b2_1974_, v_x_1975_, v_x_1480__boxed_1978_, v_x_1977_);
lean_dec(v_x_1977_);
lean_dec_ref(v_x_1975_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1980_, lean_object* v_keys_1981_, lean_object* v_vals_1982_, lean_object* v_heq_1983_, lean_object* v_k_1984_, lean_object* v_miss_1985_, size_t v_i_1986_){
_start:
{
lean_object* v___x_1987_; 
v___x_1987_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_keys_1981_, v_vals_1982_, v_k_1984_, v_miss_1985_, v_i_1986_);
return v___x_1987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1988_, lean_object* v_keys_1989_, lean_object* v_vals_1990_, lean_object* v_heq_1991_, lean_object* v_k_1992_, lean_object* v_miss_1993_, lean_object* v_i_1994_){
_start:
{
size_t v_i_boxed_1995_; lean_object* v_res_1996_; 
v_i_boxed_1995_ = lean_unbox_usize(v_i_1994_);
lean_dec(v_i_1994_);
v_res_1996_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(v_00_u03b2_1988_, v_keys_1989_, v_vals_1990_, v_heq_1991_, v_k_1992_, v_miss_1993_, v_i_boxed_1995_);
lean_dec(v_miss_1993_);
lean_dec(v_k_1992_);
lean_dec_ref(v_vals_1990_);
lean_dec_ref(v_keys_1989_);
return v_res_1996_;
}
}
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Lean_LocalContext(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_TreeSet_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Term_LocalNameIndex(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_LocalContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_TreeSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Term_instInhabitedLocalNameIndex_default = _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex_default();
lean_mark_persistent(l_Lean_Elab_Term_instInhabitedLocalNameIndex_default);
l_Lean_Elab_Term_instInhabitedLocalNameIndex = _init_l_Lean_Elab_Term_instInhabitedLocalNameIndex();
lean_mark_persistent(l_Lean_Elab_Term_instInhabitedLocalNameIndex);
l_Lean_Elab_Term_LocalNameIndex_empty = _init_l_Lean_Elab_Term_LocalNameIndex_empty();
lean_mark_persistent(l_Lean_Elab_Term_LocalNameIndex_empty);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Term_LocalNameIndex(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Lean_LocalContext(uint8_t builtin);
lean_object* initialize_Std_Data_TreeSet_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Term_LocalNameIndex(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_LocalContext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_TreeSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Term_LocalNameIndex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Term_LocalNameIndex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Term_LocalNameIndex(builtin);
}
#ifdef __cplusplus
}
#endif
