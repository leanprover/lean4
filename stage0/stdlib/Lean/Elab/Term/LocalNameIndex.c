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
lean_object* v_k_18_; lean_object* v_v_19_; lean_object* v_l_20_; lean_object* v_r_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_649_; 
v_k_18_ = lean_ctor_get(v_t_17_, 1);
v_v_19_ = lean_ctor_get(v_t_17_, 2);
v_l_20_ = lean_ctor_get(v_t_17_, 3);
v_r_21_ = lean_ctor_get(v_t_17_, 4);
v_isSharedCheck_649_ = !lean_is_exclusive(v_t_17_);
if (v_isSharedCheck_649_ == 0)
{
lean_object* v_unused_650_; 
v_unused_650_ = lean_ctor_get(v_t_17_, 0);
lean_dec(v_unused_650_);
v___x_23_ = v_t_17_;
v_isShared_24_ = v_isSharedCheck_649_;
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
v_isShared_24_ = v_isSharedCheck_649_;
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
lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_99_; 
lean_inc(v_l_33_);
lean_inc(v_v_32_);
lean_inc(v_k_31_);
lean_inc(v_size_30_);
v_isSharedCheck_99_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_99_ == 0)
{
lean_object* v_unused_100_; lean_object* v_unused_101_; lean_object* v_unused_102_; lean_object* v_unused_103_; lean_object* v_unused_104_; 
v_unused_100_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_100_);
v_unused_101_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_101_);
v_unused_102_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_102_);
v_unused_103_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_103_);
v_unused_104_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_104_);
v___x_44_ = v_l_20_;
v_isShared_45_ = v_isSharedCheck_99_;
goto v_resetjp_43_;
}
else
{
lean_dec(v_l_20_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_99_;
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
v___x_89_ = lean_nat_add(v___x_28_, v_size_30_);
lean_dec(v_size_30_);
v___x_90_ = lean_nat_add(v___x_89_, v_size_29_);
lean_dec(v___x_89_);
v___x_91_ = lean_nat_add(v___x_28_, v_size_29_);
v___x_92_ = lean_nat_add(v___x_91_, v_size_47_);
lean_dec(v___x_91_);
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
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_92_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_98_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_98_, 3, v_r_34_);
lean_ctor_set(v_reuseFailAlloc_98_, 4, v_impl_27_);
v___x_94_ = v_reuseFailAlloc_98_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
lean_object* v___x_96_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_94_);
lean_ctor_set(v___x_23_, 3, v_l_33_);
lean_ctor_set(v___x_23_, 2, v_v_32_);
lean_ctor_set(v___x_23_, 1, v_k_31_);
lean_ctor_set(v___x_23_, 0, v___x_90_);
v___x_96_ = v___x_23_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v___x_90_);
lean_ctor_set(v_reuseFailAlloc_97_, 1, v_k_31_);
lean_ctor_set(v_reuseFailAlloc_97_, 2, v_v_32_);
lean_ctor_set(v_reuseFailAlloc_97_, 3, v_l_33_);
lean_ctor_set(v_reuseFailAlloc_97_, 4, v___x_94_);
v___x_96_ = v_reuseFailAlloc_97_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
return v___x_96_;
}
}
}
}
}
}
else
{
lean_object* v_size_105_; lean_object* v___x_106_; lean_object* v___x_108_; 
v_size_105_ = lean_ctor_get(v_impl_27_, 0);
v___x_106_ = lean_nat_add(v___x_28_, v_size_105_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_impl_27_);
lean_ctor_set(v___x_23_, 0, v___x_106_);
v___x_108_ = v___x_23_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v___x_106_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_109_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_109_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_109_, 4, v_impl_27_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
return v___x_108_;
}
}
}
else
{
if (!lean_is_scalar(v_l_20_))
{
lean_object* v_l_110_; 
v_l_110_ = lean_ctor_get(v_l_20_, 3);
if (!lean_is_scalar(v_l_110_))
{
lean_object* v_r_111_; 
lean_inc_ref(v_l_110_);
v_r_111_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_111_);
if (!lean_is_scalar(v_r_111_))
{
lean_object* v_size_112_; lean_object* v_k_113_; lean_object* v_v_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_127_; 
v_size_112_ = lean_ctor_get(v_l_20_, 0);
v_k_113_ = lean_ctor_get(v_l_20_, 1);
v_v_114_ = lean_ctor_get(v_l_20_, 2);
v_isSharedCheck_127_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_127_ == 0)
{
lean_object* v_unused_128_; lean_object* v_unused_129_; 
v_unused_128_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_128_);
v_unused_129_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_129_);
v___x_116_ = v_l_20_;
v_isShared_117_ = v_isSharedCheck_127_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_v_114_);
lean_inc(v_k_113_);
lean_inc(v_size_112_);
lean_dec(v_l_20_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_127_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
lean_object* v_size_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_122_; 
v_size_118_ = lean_ctor_get(v_r_111_, 0);
v___x_119_ = lean_nat_add(v___x_28_, v_size_112_);
lean_dec(v_size_112_);
v___x_120_ = lean_nat_add(v___x_28_, v_size_118_);
if (v_isShared_117_ == 0)
{
lean_ctor_set(v___x_116_, 4, v_impl_27_);
lean_ctor_set(v___x_116_, 3, v_r_111_);
lean_ctor_set(v___x_116_, 2, v_v_19_);
lean_ctor_set(v___x_116_, 1, v_k_18_);
lean_ctor_set(v___x_116_, 0, v___x_120_);
v___x_122_ = v___x_116_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_120_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_126_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_126_, 3, v_r_111_);
lean_ctor_set(v_reuseFailAlloc_126_, 4, v_impl_27_);
v___x_122_ = v_reuseFailAlloc_126_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
lean_object* v___x_124_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_122_);
lean_ctor_set(v___x_23_, 3, v_l_110_);
lean_ctor_set(v___x_23_, 2, v_v_114_);
lean_ctor_set(v___x_23_, 1, v_k_113_);
lean_ctor_set(v___x_23_, 0, v___x_119_);
v___x_124_ = v___x_23_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_k_113_);
lean_ctor_set(v_reuseFailAlloc_125_, 2, v_v_114_);
lean_ctor_set(v_reuseFailAlloc_125_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_125_, 4, v___x_122_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
}
}
else
{
lean_object* v_k_130_; lean_object* v_v_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_142_; 
v_k_130_ = lean_ctor_get(v_l_20_, 1);
v_v_131_ = lean_ctor_get(v_l_20_, 2);
v_isSharedCheck_142_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_142_ == 0)
{
lean_object* v_unused_143_; lean_object* v_unused_144_; lean_object* v_unused_145_; 
v_unused_143_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_143_);
v_unused_144_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_144_);
v_unused_145_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_145_);
v___x_133_ = v_l_20_;
v_isShared_134_ = v_isSharedCheck_142_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_v_131_);
lean_inc(v_k_130_);
lean_dec(v_l_20_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_142_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v___x_135_; lean_object* v___x_137_; 
v___x_135_ = lean_unsigned_to_nat(3u);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 3, v_r_111_);
lean_ctor_set(v___x_133_, 2, v_v_19_);
lean_ctor_set(v___x_133_, 1, v_k_18_);
lean_ctor_set(v___x_133_, 0, v___x_28_);
v___x_137_ = v___x_133_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_141_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_141_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_141_, 3, v_r_111_);
lean_ctor_set(v_reuseFailAlloc_141_, 4, v_r_111_);
v___x_137_ = v_reuseFailAlloc_141_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
lean_object* v___x_139_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_137_);
lean_ctor_set(v___x_23_, 3, v_l_110_);
lean_ctor_set(v___x_23_, 2, v_v_131_);
lean_ctor_set(v___x_23_, 1, v_k_130_);
lean_ctor_set(v___x_23_, 0, v___x_135_);
v___x_139_ = v___x_23_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_135_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_k_130_);
lean_ctor_set(v_reuseFailAlloc_140_, 2, v_v_131_);
lean_ctor_set(v_reuseFailAlloc_140_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_140_, 4, v___x_137_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
return v___x_139_;
}
}
}
}
}
else
{
lean_object* v_r_146_; 
v_r_146_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_146_);
if (!lean_is_scalar(v_r_146_))
{
lean_object* v_k_147_; lean_object* v_v_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_171_; 
lean_inc(v_l_110_);
v_k_147_ = lean_ctor_get(v_l_20_, 1);
v_v_148_ = lean_ctor_get(v_l_20_, 2);
v_isSharedCheck_171_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_171_ == 0)
{
lean_object* v_unused_172_; lean_object* v_unused_173_; lean_object* v_unused_174_; 
v_unused_172_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_172_);
v_unused_173_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_173_);
v_unused_174_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_174_);
v___x_150_ = v_l_20_;
v_isShared_151_ = v_isSharedCheck_171_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_v_148_);
lean_inc(v_k_147_);
lean_dec(v_l_20_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_171_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_k_152_; lean_object* v_v_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_167_; 
v_k_152_ = lean_ctor_get(v_r_146_, 1);
v_v_153_ = lean_ctor_get(v_r_146_, 2);
v_isSharedCheck_167_ = !lean_is_exclusive(v_r_146_);
if (v_isSharedCheck_167_ == 0)
{
lean_object* v_unused_168_; lean_object* v_unused_169_; lean_object* v_unused_170_; 
v_unused_168_ = lean_ctor_get(v_r_146_, 4);
lean_dec(v_unused_168_);
v_unused_169_ = lean_ctor_get(v_r_146_, 3);
lean_dec(v_unused_169_);
v_unused_170_ = lean_ctor_get(v_r_146_, 0);
lean_dec(v_unused_170_);
v___x_155_ = v_r_146_;
v_isShared_156_ = v_isSharedCheck_167_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_v_153_);
lean_inc(v_k_152_);
lean_dec(v_r_146_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_167_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_157_; lean_object* v___x_159_; 
v___x_157_ = lean_unsigned_to_nat(3u);
if (v_isShared_156_ == 0)
{
lean_ctor_set(v___x_155_, 4, v_l_110_);
lean_ctor_set(v___x_155_, 3, v_l_110_);
lean_ctor_set(v___x_155_, 2, v_v_148_);
lean_ctor_set(v___x_155_, 1, v_k_147_);
lean_ctor_set(v___x_155_, 0, v___x_28_);
v___x_159_ = v___x_155_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_166_, 1, v_k_147_);
lean_ctor_set(v_reuseFailAlloc_166_, 2, v_v_148_);
lean_ctor_set(v_reuseFailAlloc_166_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_166_, 4, v_l_110_);
v___x_159_ = v_reuseFailAlloc_166_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
lean_object* v___x_161_; 
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 4, v_l_110_);
lean_ctor_set(v___x_150_, 2, v_v_19_);
lean_ctor_set(v___x_150_, 1, v_k_18_);
lean_ctor_set(v___x_150_, 0, v___x_28_);
v___x_161_ = v___x_150_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_165_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_165_, 3, v_l_110_);
lean_ctor_set(v_reuseFailAlloc_165_, 4, v_l_110_);
v___x_161_ = v_reuseFailAlloc_165_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
lean_object* v___x_163_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_161_);
lean_ctor_set(v___x_23_, 3, v___x_159_);
lean_ctor_set(v___x_23_, 2, v_v_153_);
lean_ctor_set(v___x_23_, 1, v_k_152_);
lean_ctor_set(v___x_23_, 0, v___x_157_);
v___x_163_ = v___x_23_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_157_);
lean_ctor_set(v_reuseFailAlloc_164_, 1, v_k_152_);
lean_ctor_set(v_reuseFailAlloc_164_, 2, v_v_153_);
lean_ctor_set(v_reuseFailAlloc_164_, 3, v___x_159_);
lean_ctor_set(v_reuseFailAlloc_164_, 4, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
}
}
}
else
{
lean_object* v___x_175_; lean_object* v___x_177_; 
v___x_175_ = lean_unsigned_to_nat(2u);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_r_146_);
lean_ctor_set(v___x_23_, 0, v___x_175_);
v___x_177_ = v___x_23_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v___x_175_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_178_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_178_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_178_, 4, v_r_146_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
return v___x_177_;
}
}
}
}
else
{
lean_object* v___x_180_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_l_20_);
lean_ctor_set(v___x_23_, 0, v___x_28_);
v___x_180_ = v___x_23_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v___x_28_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_181_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_181_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_181_, 4, v_l_20_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
return v___x_180_;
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
lean_object* v_size_182_; lean_object* v_k_183_; lean_object* v_v_184_; lean_object* v_l_185_; lean_object* v_r_186_; lean_object* v_size_187_; lean_object* v_k_188_; lean_object* v_v_189_; lean_object* v_l_190_; lean_object* v_r_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v_size_182_ = lean_ctor_get(v_l_20_, 0);
v_k_183_ = lean_ctor_get(v_l_20_, 1);
v_v_184_ = lean_ctor_get(v_l_20_, 2);
v_l_185_ = lean_ctor_get(v_l_20_, 3);
v_r_186_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_186_);
v_size_187_ = lean_ctor_get(v_r_21_, 0);
v_k_188_ = lean_ctor_get(v_r_21_, 1);
v_v_189_ = lean_ctor_get(v_r_21_, 2);
v_l_190_ = lean_ctor_get(v_r_21_, 3);
lean_inc(v_l_190_);
v_r_191_ = lean_ctor_get(v_r_21_, 4);
v___x_192_ = lean_unsigned_to_nat(1u);
v___x_193_ = lean_nat_dec_lt(v_size_182_, v_size_187_);
if (v___x_193_ == 0)
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_329_; 
lean_inc(v_l_185_);
lean_inc(v_v_184_);
lean_inc(v_k_183_);
v_isSharedCheck_329_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_329_ == 0)
{
lean_object* v_unused_330_; lean_object* v_unused_331_; lean_object* v_unused_332_; lean_object* v_unused_333_; lean_object* v_unused_334_; 
v_unused_330_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_330_);
v_unused_331_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_331_);
v_unused_332_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_332_);
v_unused_333_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_333_);
v_unused_334_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_334_);
v___x_195_ = v_l_20_;
v_isShared_196_ = v_isSharedCheck_329_;
goto v_resetjp_194_;
}
else
{
lean_dec(v_l_20_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_329_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v_tree_198_; 
v___x_197_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_183_, v_v_184_, v_l_185_, v_r_186_);
v_tree_198_ = lean_ctor_get(v___x_197_, 2);
if (!lean_is_scalar(v_tree_198_))
{
lean_object* v_k_199_; lean_object* v_v_200_; lean_object* v_size_201_; lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
lean_inc_ref(v_tree_198_);
v_k_199_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_k_199_);
v_v_200_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_v_200_);
lean_dec_ref(v___x_197_);
v_size_201_ = lean_ctor_get(v_tree_198_, 0);
v___x_202_ = lean_unsigned_to_nat(3u);
v___x_203_ = lean_nat_mul(v___x_202_, v_size_201_);
v___x_204_ = lean_nat_dec_lt(v___x_203_, v_size_187_);
lean_dec(v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_208_; 
lean_dec(v_l_190_);
v___x_205_ = lean_nat_add(v___x_192_, v_size_201_);
v___x_206_ = lean_nat_add(v___x_205_, v_size_187_);
lean_dec(v___x_205_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_r_21_);
lean_ctor_set(v___x_195_, 3, v_tree_198_);
lean_ctor_set(v___x_195_, 2, v_v_200_);
lean_ctor_set(v___x_195_, 1, v_k_199_);
lean_ctor_set(v___x_195_, 0, v___x_206_);
v___x_208_ = v___x_195_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_206_);
lean_ctor_set(v_reuseFailAlloc_209_, 1, v_k_199_);
lean_ctor_set(v_reuseFailAlloc_209_, 2, v_v_200_);
lean_ctor_set(v_reuseFailAlloc_209_, 3, v_tree_198_);
lean_ctor_set(v_reuseFailAlloc_209_, 4, v_r_21_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
else
{
lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_264_; 
lean_inc(v_r_191_);
lean_inc(v_v_189_);
lean_inc(v_k_188_);
lean_inc(v_size_187_);
v_isSharedCheck_264_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_264_ == 0)
{
lean_object* v_unused_265_; lean_object* v_unused_266_; lean_object* v_unused_267_; lean_object* v_unused_268_; lean_object* v_unused_269_; 
v_unused_265_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_265_);
v_unused_266_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_269_);
v___x_211_ = v_r_21_;
v_isShared_212_ = v_isSharedCheck_264_;
goto v_resetjp_210_;
}
else
{
lean_dec(v_r_21_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_264_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v_size_213_; lean_object* v_k_214_; lean_object* v_v_215_; lean_object* v_l_216_; lean_object* v_r_217_; lean_object* v_size_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v_size_213_ = lean_ctor_get(v_l_190_, 0);
v_k_214_ = lean_ctor_get(v_l_190_, 1);
v_v_215_ = lean_ctor_get(v_l_190_, 2);
v_l_216_ = lean_ctor_get(v_l_190_, 3);
v_r_217_ = lean_ctor_get(v_l_190_, 4);
v_size_218_ = lean_ctor_get(v_r_191_, 0);
v___x_219_ = lean_unsigned_to_nat(2u);
v___x_220_ = lean_nat_mul(v___x_219_, v_size_218_);
v___x_221_ = lean_nat_dec_lt(v_size_213_, v___x_220_);
lean_dec(v___x_220_);
if (v___x_221_ == 0)
{
lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_249_; 
lean_inc(v_r_217_);
lean_inc(v_l_216_);
lean_inc(v_v_215_);
lean_inc(v_k_214_);
v_isSharedCheck_249_ = !lean_is_exclusive(v_l_190_);
if (v_isSharedCheck_249_ == 0)
{
lean_object* v_unused_250_; lean_object* v_unused_251_; lean_object* v_unused_252_; lean_object* v_unused_253_; lean_object* v_unused_254_; 
v_unused_250_ = lean_ctor_get(v_l_190_, 4);
lean_dec(v_unused_250_);
v_unused_251_ = lean_ctor_get(v_l_190_, 3);
lean_dec(v_unused_251_);
v_unused_252_ = lean_ctor_get(v_l_190_, 2);
lean_dec(v_unused_252_);
v_unused_253_ = lean_ctor_get(v_l_190_, 1);
lean_dec(v_unused_253_);
v_unused_254_ = lean_ctor_get(v_l_190_, 0);
lean_dec(v_unused_254_);
v___x_223_ = v_l_190_;
v_isShared_224_ = v_isSharedCheck_249_;
goto v_resetjp_222_;
}
else
{
lean_dec(v_l_190_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_249_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___y_228_; lean_object* v___y_229_; lean_object* v___y_230_; lean_object* v___y_239_; 
v___x_225_ = lean_nat_add(v___x_192_, v_size_201_);
v___x_226_ = lean_nat_add(v___x_225_, v_size_187_);
lean_dec(v_size_187_);
if (!lean_is_scalar(v_l_216_))
{
lean_object* v_size_247_; 
v_size_247_ = lean_ctor_get(v_l_216_, 0);
lean_inc(v_size_247_);
v___y_239_ = v_size_247_;
goto v___jp_238_;
}
else
{
lean_object* v___x_248_; 
v___x_248_ = lean_unsigned_to_nat(0u);
v___y_239_ = v___x_248_;
goto v___jp_238_;
}
v___jp_227_:
{
lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_231_ = lean_nat_add(v___y_228_, v___y_230_);
lean_dec(v___y_230_);
lean_dec(v___y_228_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 4, v_r_191_);
lean_ctor_set(v___x_223_, 3, v_r_217_);
lean_ctor_set(v___x_223_, 2, v_v_189_);
lean_ctor_set(v___x_223_, 1, v_k_188_);
lean_ctor_set(v___x_223_, 0, v___x_231_);
v___x_233_ = v___x_223_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_k_188_);
lean_ctor_set(v_reuseFailAlloc_237_, 2, v_v_189_);
lean_ctor_set(v_reuseFailAlloc_237_, 3, v_r_217_);
lean_ctor_set(v_reuseFailAlloc_237_, 4, v_r_191_);
v___x_233_ = v_reuseFailAlloc_237_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_235_; 
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 4, v___x_233_);
lean_ctor_set(v___x_211_, 3, v___y_229_);
lean_ctor_set(v___x_211_, 2, v_v_215_);
lean_ctor_set(v___x_211_, 1, v_k_214_);
lean_ctor_set(v___x_211_, 0, v___x_226_);
v___x_235_ = v___x_211_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_k_214_);
lean_ctor_set(v_reuseFailAlloc_236_, 2, v_v_215_);
lean_ctor_set(v_reuseFailAlloc_236_, 3, v___y_229_);
lean_ctor_set(v_reuseFailAlloc_236_, 4, v___x_233_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
}
v___jp_238_:
{
lean_object* v___x_240_; lean_object* v___x_242_; 
v___x_240_ = lean_nat_add(v___x_225_, v___y_239_);
lean_dec(v___y_239_);
lean_dec(v___x_225_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_l_216_);
lean_ctor_set(v___x_195_, 3, v_tree_198_);
lean_ctor_set(v___x_195_, 2, v_v_200_);
lean_ctor_set(v___x_195_, 1, v_k_199_);
lean_ctor_set(v___x_195_, 0, v___x_240_);
v___x_242_ = v___x_195_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_240_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_k_199_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_v_200_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v_tree_198_);
lean_ctor_set(v_reuseFailAlloc_246_, 4, v_l_216_);
v___x_242_ = v_reuseFailAlloc_246_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
lean_object* v___x_243_; 
v___x_243_ = lean_nat_add(v___x_192_, v_size_218_);
if (!lean_is_scalar(v_r_217_))
{
lean_object* v_size_244_; 
v_size_244_ = lean_ctor_get(v_r_217_, 0);
lean_inc(v_size_244_);
v___y_228_ = v___x_243_;
v___y_229_ = v___x_242_;
v___y_230_ = v_size_244_;
goto v___jp_227_;
}
else
{
lean_object* v___x_245_; 
v___x_245_ = lean_unsigned_to_nat(0u);
v___y_228_ = v___x_243_;
v___y_229_ = v___x_242_;
v___y_230_ = v___x_245_;
goto v___jp_227_;
}
}
}
}
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_255_ = lean_nat_add(v___x_192_, v_size_201_);
v___x_256_ = lean_nat_add(v___x_255_, v_size_187_);
lean_dec(v_size_187_);
v___x_257_ = lean_nat_add(v___x_255_, v_size_213_);
lean_dec(v___x_255_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 4, v_l_190_);
lean_ctor_set(v___x_211_, 3, v_tree_198_);
lean_ctor_set(v___x_211_, 2, v_v_200_);
lean_ctor_set(v___x_211_, 1, v_k_199_);
lean_ctor_set(v___x_211_, 0, v___x_257_);
v___x_259_ = v___x_211_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_k_199_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v_v_200_);
lean_ctor_set(v_reuseFailAlloc_263_, 3, v_tree_198_);
lean_ctor_set(v_reuseFailAlloc_263_, 4, v_l_190_);
v___x_259_ = v_reuseFailAlloc_263_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_261_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_r_191_);
lean_ctor_set(v___x_195_, 3, v___x_259_);
lean_ctor_set(v___x_195_, 2, v_v_189_);
lean_ctor_set(v___x_195_, 1, v_k_188_);
lean_ctor_set(v___x_195_, 0, v___x_256_);
v___x_261_ = v___x_195_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_256_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_k_188_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_v_189_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_262_, 4, v_r_191_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
return v___x_261_;
}
}
}
}
}
}
else
{
lean_object* v___x_271_; uint8_t v_isShared_272_; uint8_t v_isSharedCheck_323_; 
lean_inc(v_r_191_);
lean_inc(v_v_189_);
lean_inc(v_k_188_);
lean_inc(v_size_187_);
v_isSharedCheck_323_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_323_ == 0)
{
lean_object* v_unused_324_; lean_object* v_unused_325_; lean_object* v_unused_326_; lean_object* v_unused_327_; lean_object* v_unused_328_; 
v_unused_324_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_324_);
v_unused_325_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_325_);
v_unused_326_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_326_);
v_unused_327_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_327_);
v_unused_328_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_328_);
v___x_271_ = v_r_21_;
v_isShared_272_ = v_isSharedCheck_323_;
goto v_resetjp_270_;
}
else
{
lean_dec(v_r_21_);
v___x_271_ = lean_box(0);
v_isShared_272_ = v_isSharedCheck_323_;
goto v_resetjp_270_;
}
v_resetjp_270_:
{
if (!lean_is_scalar(v_l_190_))
{
if (!lean_is_scalar(v_r_191_))
{
lean_object* v_k_273_; lean_object* v_v_274_; lean_object* v_size_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
lean_inc(v_tree_198_);
v_k_273_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_k_273_);
v_v_274_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_v_274_);
lean_dec_ref(v___x_197_);
v_size_275_ = lean_ctor_get(v_l_190_, 0);
v___x_276_ = lean_nat_add(v___x_192_, v_size_187_);
lean_dec(v_size_187_);
v___x_277_ = lean_nat_add(v___x_192_, v_size_275_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 4, v_l_190_);
lean_ctor_set(v___x_271_, 3, v_tree_198_);
lean_ctor_set(v___x_271_, 2, v_v_274_);
lean_ctor_set(v___x_271_, 1, v_k_273_);
lean_ctor_set(v___x_271_, 0, v___x_277_);
v___x_279_ = v___x_271_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_277_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_k_273_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v_v_274_);
lean_ctor_set(v_reuseFailAlloc_283_, 3, v_tree_198_);
lean_ctor_set(v_reuseFailAlloc_283_, 4, v_l_190_);
v___x_279_ = v_reuseFailAlloc_283_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
lean_object* v___x_281_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_r_191_);
lean_ctor_set(v___x_195_, 3, v___x_279_);
lean_ctor_set(v___x_195_, 2, v_v_189_);
lean_ctor_set(v___x_195_, 1, v_k_188_);
lean_ctor_set(v___x_195_, 0, v___x_276_);
v___x_281_ = v___x_195_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_276_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v_k_188_);
lean_ctor_set(v_reuseFailAlloc_282_, 2, v_v_189_);
lean_ctor_set(v_reuseFailAlloc_282_, 3, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_282_, 4, v_r_191_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
else
{
lean_object* v_k_284_; lean_object* v_v_285_; lean_object* v_k_286_; lean_object* v_v_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_301_; 
lean_dec(v_size_187_);
v_k_284_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_k_284_);
v_v_285_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_v_285_);
lean_dec_ref(v___x_197_);
v_k_286_ = lean_ctor_get(v_l_190_, 1);
v_v_287_ = lean_ctor_get(v_l_190_, 2);
v_isSharedCheck_301_ = !lean_is_exclusive(v_l_190_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; lean_object* v_unused_303_; lean_object* v_unused_304_; 
v_unused_302_ = lean_ctor_get(v_l_190_, 4);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v_l_190_, 3);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v_l_190_, 0);
lean_dec(v_unused_304_);
v___x_289_ = v_l_190_;
v_isShared_290_ = v_isSharedCheck_301_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_v_287_);
lean_inc(v_k_286_);
lean_dec(v_l_190_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_301_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_291_; lean_object* v___x_293_; 
v___x_291_ = lean_unsigned_to_nat(3u);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 4, v_r_191_);
lean_ctor_set(v___x_289_, 3, v_r_191_);
lean_ctor_set(v___x_289_, 2, v_v_285_);
lean_ctor_set(v___x_289_, 1, v_k_284_);
lean_ctor_set(v___x_289_, 0, v___x_192_);
v___x_293_ = v___x_289_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_k_284_);
lean_ctor_set(v_reuseFailAlloc_300_, 2, v_v_285_);
lean_ctor_set(v_reuseFailAlloc_300_, 3, v_r_191_);
lean_ctor_set(v_reuseFailAlloc_300_, 4, v_r_191_);
v___x_293_ = v_reuseFailAlloc_300_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
lean_object* v___x_295_; 
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 3, v_r_191_);
lean_ctor_set(v___x_271_, 0, v___x_192_);
v___x_295_ = v___x_271_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_k_188_);
lean_ctor_set(v_reuseFailAlloc_299_, 2, v_v_189_);
lean_ctor_set(v_reuseFailAlloc_299_, 3, v_r_191_);
lean_ctor_set(v_reuseFailAlloc_299_, 4, v_r_191_);
v___x_295_ = v_reuseFailAlloc_299_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_297_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v___x_295_);
lean_ctor_set(v___x_195_, 3, v___x_293_);
lean_ctor_set(v___x_195_, 2, v_v_287_);
lean_ctor_set(v___x_195_, 1, v_k_286_);
lean_ctor_set(v___x_195_, 0, v___x_291_);
v___x_297_ = v___x_195_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_291_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_k_286_);
lean_ctor_set(v_reuseFailAlloc_298_, 2, v_v_287_);
lean_ctor_set(v_reuseFailAlloc_298_, 3, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_298_, 4, v___x_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_191_))
{
lean_object* v_k_305_; lean_object* v_v_306_; lean_object* v___x_307_; lean_object* v___x_309_; 
lean_dec(v_size_187_);
v_k_305_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_k_305_);
v_v_306_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_v_306_);
lean_dec_ref(v___x_197_);
v___x_307_ = lean_unsigned_to_nat(3u);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 4, v_l_190_);
lean_ctor_set(v___x_271_, 2, v_v_306_);
lean_ctor_set(v___x_271_, 1, v_k_305_);
lean_ctor_set(v___x_271_, 0, v___x_192_);
v___x_309_ = v___x_271_;
goto v_reusejp_308_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_k_305_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v_v_306_);
lean_ctor_set(v_reuseFailAlloc_313_, 3, v_l_190_);
lean_ctor_set(v_reuseFailAlloc_313_, 4, v_l_190_);
v___x_309_ = v_reuseFailAlloc_313_;
goto v_reusejp_308_;
}
v_reusejp_308_:
{
lean_object* v___x_311_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_r_191_);
lean_ctor_set(v___x_195_, 3, v___x_309_);
lean_ctor_set(v___x_195_, 2, v_v_189_);
lean_ctor_set(v___x_195_, 1, v_k_188_);
lean_ctor_set(v___x_195_, 0, v___x_307_);
v___x_311_ = v___x_195_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_307_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_k_188_);
lean_ctor_set(v_reuseFailAlloc_312_, 2, v_v_189_);
lean_ctor_set(v_reuseFailAlloc_312_, 3, v___x_309_);
lean_ctor_set(v_reuseFailAlloc_312_, 4, v_r_191_);
v___x_311_ = v_reuseFailAlloc_312_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
return v___x_311_;
}
}
}
else
{
lean_object* v_k_314_; lean_object* v_v_315_; lean_object* v___x_317_; 
v_k_314_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_k_314_);
v_v_315_ = lean_ctor_get(v___x_197_, 1);
lean_inc(v_v_315_);
lean_dec_ref(v___x_197_);
if (v_isShared_272_ == 0)
{
lean_ctor_set(v___x_271_, 3, v_r_191_);
v___x_317_ = v___x_271_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_size_187_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_k_188_);
lean_ctor_set(v_reuseFailAlloc_322_, 2, v_v_189_);
lean_ctor_set(v_reuseFailAlloc_322_, 3, v_r_191_);
lean_ctor_set(v_reuseFailAlloc_322_, 4, v_r_191_);
v___x_317_ = v_reuseFailAlloc_322_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; lean_object* v___x_320_; 
v___x_318_ = lean_unsigned_to_nat(2u);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v___x_317_);
lean_ctor_set(v___x_195_, 3, v_r_191_);
lean_ctor_set(v___x_195_, 2, v_v_315_);
lean_ctor_set(v___x_195_, 1, v_k_314_);
lean_ctor_set(v___x_195_, 0, v___x_318_);
v___x_320_ = v___x_195_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_k_314_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_v_315_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v_r_191_);
lean_ctor_set(v_reuseFailAlloc_321_, 4, v___x_317_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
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
lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_478_; 
lean_inc(v_r_191_);
lean_inc(v_v_189_);
lean_inc(v_k_188_);
v_isSharedCheck_478_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; lean_object* v_unused_480_; lean_object* v_unused_481_; lean_object* v_unused_482_; lean_object* v_unused_483_; 
v_unused_479_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_479_);
v_unused_480_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_480_);
v_unused_481_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_481_);
v_unused_482_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_482_);
v_unused_483_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_483_);
v___x_336_ = v_r_21_;
v_isShared_337_ = v_isSharedCheck_478_;
goto v_resetjp_335_;
}
else
{
lean_dec(v_r_21_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_478_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v_tree_339_; 
v___x_338_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_188_, v_v_189_, v_l_190_, v_r_191_);
v_tree_339_ = lean_ctor_get(v___x_338_, 2);
if (!lean_is_scalar(v_tree_339_))
{
lean_object* v_k_340_; lean_object* v_v_341_; lean_object* v_size_342_; lean_object* v___x_343_; lean_object* v___x_344_; uint8_t v___x_345_; 
lean_inc_ref(v_tree_339_);
v_k_340_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_k_340_);
v_v_341_ = lean_ctor_get(v___x_338_, 1);
lean_inc(v_v_341_);
lean_dec_ref(v___x_338_);
v_size_342_ = lean_ctor_get(v_tree_339_, 0);
v___x_343_ = lean_unsigned_to_nat(3u);
v___x_344_ = lean_nat_mul(v___x_343_, v_size_342_);
v___x_345_ = lean_nat_dec_lt(v___x_344_, v_size_182_);
lean_dec(v___x_344_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_349_; 
lean_dec(v_r_186_);
v___x_346_ = lean_nat_add(v___x_192_, v_size_182_);
v___x_347_ = lean_nat_add(v___x_346_, v_size_342_);
lean_dec(v___x_346_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v_tree_339_);
lean_ctor_set(v___x_336_, 3, v_l_20_);
lean_ctor_set(v___x_336_, 2, v_v_341_);
lean_ctor_set(v___x_336_, 1, v_k_340_);
lean_ctor_set(v___x_336_, 0, v___x_347_);
v___x_349_ = v___x_336_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_k_340_);
lean_ctor_set(v_reuseFailAlloc_350_, 2, v_v_341_);
lean_ctor_set(v_reuseFailAlloc_350_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_350_, 4, v_tree_339_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
else
{
lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_407_; 
lean_inc(v_l_185_);
lean_inc(v_v_184_);
lean_inc(v_k_183_);
lean_inc(v_size_182_);
v_isSharedCheck_407_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_407_ == 0)
{
lean_object* v_unused_408_; lean_object* v_unused_409_; lean_object* v_unused_410_; lean_object* v_unused_411_; lean_object* v_unused_412_; 
v_unused_408_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_408_);
v_unused_409_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_409_);
v_unused_410_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_410_);
v_unused_411_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_411_);
v_unused_412_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_412_);
v___x_352_ = v_l_20_;
v_isShared_353_ = v_isSharedCheck_407_;
goto v_resetjp_351_;
}
else
{
lean_dec(v_l_20_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_407_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v_size_354_; lean_object* v_size_355_; lean_object* v_k_356_; lean_object* v_v_357_; lean_object* v_l_358_; lean_object* v_r_359_; lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v___x_362_; 
v_size_354_ = lean_ctor_get(v_l_185_, 0);
v_size_355_ = lean_ctor_get(v_r_186_, 0);
v_k_356_ = lean_ctor_get(v_r_186_, 1);
v_v_357_ = lean_ctor_get(v_r_186_, 2);
v_l_358_ = lean_ctor_get(v_r_186_, 3);
v_r_359_ = lean_ctor_get(v_r_186_, 4);
v___x_360_ = lean_unsigned_to_nat(2u);
v___x_361_ = lean_nat_mul(v___x_360_, v_size_354_);
v___x_362_ = lean_nat_dec_lt(v_size_355_, v___x_361_);
lean_dec(v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_391_; 
lean_inc(v_r_359_);
lean_inc(v_l_358_);
lean_inc(v_v_357_);
lean_inc(v_k_356_);
v_isSharedCheck_391_ = !lean_is_exclusive(v_r_186_);
if (v_isSharedCheck_391_ == 0)
{
lean_object* v_unused_392_; lean_object* v_unused_393_; lean_object* v_unused_394_; lean_object* v_unused_395_; lean_object* v_unused_396_; 
v_unused_392_ = lean_ctor_get(v_r_186_, 4);
lean_dec(v_unused_392_);
v_unused_393_ = lean_ctor_get(v_r_186_, 3);
lean_dec(v_unused_393_);
v_unused_394_ = lean_ctor_get(v_r_186_, 2);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_r_186_, 1);
lean_dec(v_unused_395_);
v_unused_396_ = lean_ctor_get(v_r_186_, 0);
lean_dec(v_unused_396_);
v___x_364_ = v_r_186_;
v_isShared_365_ = v_isSharedCheck_391_;
goto v_resetjp_363_;
}
else
{
lean_dec(v_r_186_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_391_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___y_369_; lean_object* v___y_370_; lean_object* v___y_371_; lean_object* v___x_379_; lean_object* v___y_381_; 
v___x_366_ = lean_nat_add(v___x_192_, v_size_182_);
lean_dec(v_size_182_);
v___x_367_ = lean_nat_add(v___x_366_, v_size_342_);
lean_dec(v___x_366_);
v___x_379_ = lean_nat_add(v___x_192_, v_size_354_);
if (!lean_is_scalar(v_l_358_))
{
lean_object* v_size_389_; 
v_size_389_ = lean_ctor_get(v_l_358_, 0);
lean_inc(v_size_389_);
v___y_381_ = v_size_389_;
goto v___jp_380_;
}
else
{
lean_object* v___x_390_; 
v___x_390_ = lean_unsigned_to_nat(0u);
v___y_381_ = v___x_390_;
goto v___jp_380_;
}
v___jp_368_:
{
lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_372_ = lean_nat_add(v___y_369_, v___y_371_);
lean_dec(v___y_371_);
lean_dec(v___y_369_);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 4, v_tree_339_);
lean_ctor_set(v___x_364_, 3, v_r_359_);
lean_ctor_set(v___x_364_, 2, v_v_341_);
lean_ctor_set(v___x_364_, 1, v_k_340_);
lean_ctor_set(v___x_364_, 0, v___x_372_);
v___x_374_ = v___x_364_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_372_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_k_340_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v_v_341_);
lean_ctor_set(v_reuseFailAlloc_378_, 3, v_r_359_);
lean_ctor_set(v_reuseFailAlloc_378_, 4, v_tree_339_);
v___x_374_ = v_reuseFailAlloc_378_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_376_; 
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v___x_374_);
lean_ctor_set(v___x_336_, 3, v___y_370_);
lean_ctor_set(v___x_336_, 2, v_v_357_);
lean_ctor_set(v___x_336_, 1, v_k_356_);
lean_ctor_set(v___x_336_, 0, v___x_367_);
v___x_376_ = v___x_336_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v___x_367_);
lean_ctor_set(v_reuseFailAlloc_377_, 1, v_k_356_);
lean_ctor_set(v_reuseFailAlloc_377_, 2, v_v_357_);
lean_ctor_set(v_reuseFailAlloc_377_, 3, v___y_370_);
lean_ctor_set(v_reuseFailAlloc_377_, 4, v___x_374_);
v___x_376_ = v_reuseFailAlloc_377_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
return v___x_376_;
}
}
}
v___jp_380_:
{
lean_object* v___x_382_; lean_object* v___x_384_; 
v___x_382_ = lean_nat_add(v___x_379_, v___y_381_);
lean_dec(v___y_381_);
lean_dec(v___x_379_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 4, v_l_358_);
lean_ctor_set(v___x_352_, 0, v___x_382_);
v___x_384_ = v___x_352_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_382_);
lean_ctor_set(v_reuseFailAlloc_388_, 1, v_k_183_);
lean_ctor_set(v_reuseFailAlloc_388_, 2, v_v_184_);
lean_ctor_set(v_reuseFailAlloc_388_, 3, v_l_185_);
lean_ctor_set(v_reuseFailAlloc_388_, 4, v_l_358_);
v___x_384_ = v_reuseFailAlloc_388_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
lean_object* v___x_385_; 
v___x_385_ = lean_nat_add(v___x_192_, v_size_342_);
if (!lean_is_scalar(v_r_359_))
{
lean_object* v_size_386_; 
v_size_386_ = lean_ctor_get(v_r_359_, 0);
lean_inc(v_size_386_);
v___y_369_ = v___x_385_;
v___y_370_ = v___x_384_;
v___y_371_ = v_size_386_;
goto v___jp_368_;
}
else
{
lean_object* v___x_387_; 
v___x_387_ = lean_unsigned_to_nat(0u);
v___y_369_ = v___x_385_;
v___y_370_ = v___x_384_;
v___y_371_ = v___x_387_;
goto v___jp_368_;
}
}
}
}
}
else
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_402_; 
v___x_397_ = lean_nat_add(v___x_192_, v_size_182_);
lean_dec(v_size_182_);
v___x_398_ = lean_nat_add(v___x_397_, v_size_342_);
lean_dec(v___x_397_);
v___x_399_ = lean_nat_add(v___x_192_, v_size_342_);
v___x_400_ = lean_nat_add(v___x_399_, v_size_355_);
lean_dec(v___x_399_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v_tree_339_);
lean_ctor_set(v___x_336_, 3, v_r_186_);
lean_ctor_set(v___x_336_, 2, v_v_341_);
lean_ctor_set(v___x_336_, 1, v_k_340_);
lean_ctor_set(v___x_336_, 0, v___x_400_);
v___x_402_ = v___x_336_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v___x_400_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_k_340_);
lean_ctor_set(v_reuseFailAlloc_406_, 2, v_v_341_);
lean_ctor_set(v_reuseFailAlloc_406_, 3, v_r_186_);
lean_ctor_set(v_reuseFailAlloc_406_, 4, v_tree_339_);
v___x_402_ = v_reuseFailAlloc_406_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
lean_object* v___x_404_; 
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 4, v___x_402_);
lean_ctor_set(v___x_352_, 0, v___x_398_);
v___x_404_ = v___x_352_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v_k_183_);
lean_ctor_set(v_reuseFailAlloc_405_, 2, v_v_184_);
lean_ctor_set(v_reuseFailAlloc_405_, 3, v_l_185_);
lean_ctor_set(v_reuseFailAlloc_405_, 4, v___x_402_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
return v___x_404_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_185_))
{
lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_436_; 
lean_inc_ref(v_l_185_);
lean_inc(v_v_184_);
lean_inc(v_k_183_);
lean_inc(v_size_182_);
v_isSharedCheck_436_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_436_ == 0)
{
lean_object* v_unused_437_; lean_object* v_unused_438_; lean_object* v_unused_439_; lean_object* v_unused_440_; lean_object* v_unused_441_; 
v_unused_437_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_437_);
v_unused_438_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_438_);
v_unused_439_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_439_);
v_unused_440_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_440_);
v_unused_441_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_441_);
v___x_414_ = v_l_20_;
v_isShared_415_ = v_isSharedCheck_436_;
goto v_resetjp_413_;
}
else
{
lean_dec(v_l_20_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_436_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
if (!lean_is_scalar(v_r_186_))
{
lean_object* v_k_416_; lean_object* v_v_417_; lean_object* v_size_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_422_; 
lean_inc(v_tree_339_);
v_k_416_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_k_416_);
v_v_417_ = lean_ctor_get(v___x_338_, 1);
lean_inc(v_v_417_);
lean_dec_ref(v___x_338_);
v_size_418_ = lean_ctor_get(v_r_186_, 0);
v___x_419_ = lean_nat_add(v___x_192_, v_size_182_);
lean_dec(v_size_182_);
v___x_420_ = lean_nat_add(v___x_192_, v_size_418_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v_tree_339_);
lean_ctor_set(v___x_336_, 3, v_r_186_);
lean_ctor_set(v___x_336_, 2, v_v_417_);
lean_ctor_set(v___x_336_, 1, v_k_416_);
lean_ctor_set(v___x_336_, 0, v___x_420_);
v___x_422_ = v___x_336_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_k_416_);
lean_ctor_set(v_reuseFailAlloc_426_, 2, v_v_417_);
lean_ctor_set(v_reuseFailAlloc_426_, 3, v_r_186_);
lean_ctor_set(v_reuseFailAlloc_426_, 4, v_tree_339_);
v___x_422_ = v_reuseFailAlloc_426_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
lean_object* v___x_424_; 
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 4, v___x_422_);
lean_ctor_set(v___x_414_, 0, v___x_419_);
v___x_424_ = v___x_414_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v___x_419_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_k_183_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_v_184_);
lean_ctor_set(v_reuseFailAlloc_425_, 3, v_l_185_);
lean_ctor_set(v_reuseFailAlloc_425_, 4, v___x_422_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
return v___x_424_;
}
}
}
else
{
lean_object* v_k_427_; lean_object* v_v_428_; lean_object* v___x_429_; lean_object* v___x_431_; 
lean_dec(v_size_182_);
v_k_427_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_k_427_);
v_v_428_ = lean_ctor_get(v___x_338_, 1);
lean_inc(v_v_428_);
lean_dec_ref(v___x_338_);
v___x_429_ = lean_unsigned_to_nat(3u);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v_r_186_);
lean_ctor_set(v___x_336_, 3, v_r_186_);
lean_ctor_set(v___x_336_, 2, v_v_428_);
lean_ctor_set(v___x_336_, 1, v_k_427_);
lean_ctor_set(v___x_336_, 0, v___x_192_);
v___x_431_ = v___x_336_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_k_427_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v_v_428_);
lean_ctor_set(v_reuseFailAlloc_435_, 3, v_r_186_);
lean_ctor_set(v_reuseFailAlloc_435_, 4, v_r_186_);
v___x_431_ = v_reuseFailAlloc_435_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_433_; 
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 4, v___x_431_);
lean_ctor_set(v___x_414_, 0, v___x_429_);
v___x_433_ = v___x_414_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_429_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v_k_183_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v_v_184_);
lean_ctor_set(v_reuseFailAlloc_434_, 3, v_l_185_);
lean_ctor_set(v_reuseFailAlloc_434_, 4, v___x_431_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_186_))
{
lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_466_; 
lean_inc(v_l_185_);
lean_inc(v_v_184_);
lean_inc(v_k_183_);
v_isSharedCheck_466_ = !lean_is_exclusive(v_l_20_);
if (v_isSharedCheck_466_ == 0)
{
lean_object* v_unused_467_; lean_object* v_unused_468_; lean_object* v_unused_469_; lean_object* v_unused_470_; lean_object* v_unused_471_; 
v_unused_467_ = lean_ctor_get(v_l_20_, 4);
lean_dec(v_unused_467_);
v_unused_468_ = lean_ctor_get(v_l_20_, 3);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_l_20_, 2);
lean_dec(v_unused_469_);
v_unused_470_ = lean_ctor_get(v_l_20_, 1);
lean_dec(v_unused_470_);
v_unused_471_ = lean_ctor_get(v_l_20_, 0);
lean_dec(v_unused_471_);
v___x_443_ = v_l_20_;
v_isShared_444_ = v_isSharedCheck_466_;
goto v_resetjp_442_;
}
else
{
lean_dec(v_l_20_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_466_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v_k_445_; lean_object* v_v_446_; lean_object* v_k_447_; lean_object* v_v_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_462_; 
v_k_445_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_k_445_);
v_v_446_ = lean_ctor_get(v___x_338_, 1);
lean_inc(v_v_446_);
lean_dec_ref(v___x_338_);
v_k_447_ = lean_ctor_get(v_r_186_, 1);
v_v_448_ = lean_ctor_get(v_r_186_, 2);
v_isSharedCheck_462_ = !lean_is_exclusive(v_r_186_);
if (v_isSharedCheck_462_ == 0)
{
lean_object* v_unused_463_; lean_object* v_unused_464_; lean_object* v_unused_465_; 
v_unused_463_ = lean_ctor_get(v_r_186_, 4);
lean_dec(v_unused_463_);
v_unused_464_ = lean_ctor_get(v_r_186_, 3);
lean_dec(v_unused_464_);
v_unused_465_ = lean_ctor_get(v_r_186_, 0);
lean_dec(v_unused_465_);
v___x_450_ = v_r_186_;
v_isShared_451_ = v_isSharedCheck_462_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_v_448_);
lean_inc(v_k_447_);
lean_dec(v_r_186_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_462_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_452_; lean_object* v___x_454_; 
v___x_452_ = lean_unsigned_to_nat(3u);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 4, v_l_185_);
lean_ctor_set(v___x_450_, 3, v_l_185_);
lean_ctor_set(v___x_450_, 2, v_v_184_);
lean_ctor_set(v___x_450_, 1, v_k_183_);
lean_ctor_set(v___x_450_, 0, v___x_192_);
v___x_454_ = v___x_450_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v_k_183_);
lean_ctor_set(v_reuseFailAlloc_461_, 2, v_v_184_);
lean_ctor_set(v_reuseFailAlloc_461_, 3, v_l_185_);
lean_ctor_set(v_reuseFailAlloc_461_, 4, v_l_185_);
v___x_454_ = v_reuseFailAlloc_461_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
lean_object* v___x_456_; 
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v_l_185_);
lean_ctor_set(v___x_336_, 3, v_l_185_);
lean_ctor_set(v___x_336_, 2, v_v_446_);
lean_ctor_set(v___x_336_, 1, v_k_445_);
lean_ctor_set(v___x_336_, 0, v___x_192_);
v___x_456_ = v___x_336_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v_k_445_);
lean_ctor_set(v_reuseFailAlloc_460_, 2, v_v_446_);
lean_ctor_set(v_reuseFailAlloc_460_, 3, v_l_185_);
lean_ctor_set(v_reuseFailAlloc_460_, 4, v_l_185_);
v___x_456_ = v_reuseFailAlloc_460_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
lean_object* v___x_458_; 
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 4, v___x_456_);
lean_ctor_set(v___x_443_, 3, v___x_454_);
lean_ctor_set(v___x_443_, 2, v_v_448_);
lean_ctor_set(v___x_443_, 1, v_k_447_);
lean_ctor_set(v___x_443_, 0, v___x_452_);
v___x_458_ = v___x_443_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v___x_452_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_k_447_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v_v_448_);
lean_ctor_set(v_reuseFailAlloc_459_, 3, v___x_454_);
lean_ctor_set(v_reuseFailAlloc_459_, 4, v___x_456_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
return v___x_458_;
}
}
}
}
}
}
else
{
lean_object* v_k_472_; lean_object* v_v_473_; lean_object* v___x_474_; lean_object* v___x_476_; 
v_k_472_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_k_472_);
v_v_473_ = lean_ctor_get(v___x_338_, 1);
lean_inc(v_v_473_);
lean_dec_ref(v___x_338_);
v___x_474_ = lean_unsigned_to_nat(2u);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 4, v_r_186_);
lean_ctor_set(v___x_336_, 3, v_l_20_);
lean_ctor_set(v___x_336_, 2, v_v_473_);
lean_ctor_set(v___x_336_, 1, v_k_472_);
lean_ctor_set(v___x_336_, 0, v___x_474_);
v___x_476_ = v___x_336_;
goto v_reusejp_475_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_474_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v_k_472_);
lean_ctor_set(v_reuseFailAlloc_477_, 2, v_v_473_);
lean_ctor_set(v_reuseFailAlloc_477_, 3, v_l_20_);
lean_ctor_set(v_reuseFailAlloc_477_, 4, v_r_186_);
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
lean_object* v_impl_484_; lean_object* v___x_485_; 
v_impl_484_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_16_, v_l_20_);
v___x_485_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_484_))
{
if (!lean_is_scalar(v_r_21_))
{
lean_object* v_size_486_; lean_object* v_size_487_; lean_object* v_k_488_; lean_object* v_v_489_; lean_object* v_l_490_; lean_object* v_r_491_; lean_object* v___x_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v_size_486_ = lean_ctor_get(v_impl_484_, 0);
v_size_487_ = lean_ctor_get(v_r_21_, 0);
v_k_488_ = lean_ctor_get(v_r_21_, 1);
v_v_489_ = lean_ctor_get(v_r_21_, 2);
v_l_490_ = lean_ctor_get(v_r_21_, 3);
lean_inc(v_l_490_);
v_r_491_ = lean_ctor_get(v_r_21_, 4);
v___x_492_ = lean_unsigned_to_nat(3u);
v___x_493_ = lean_nat_mul(v___x_492_, v_size_486_);
v___x_494_ = lean_nat_dec_lt(v___x_493_, v_size_487_);
lean_dec(v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_498_; 
lean_dec(v_l_490_);
v___x_495_ = lean_nat_add(v___x_485_, v_size_486_);
v___x_496_ = lean_nat_add(v___x_495_, v_size_487_);
lean_dec(v___x_495_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 3, v_impl_484_);
lean_ctor_set(v___x_23_, 0, v___x_496_);
v___x_498_ = v___x_23_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v___x_496_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_499_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_499_, 3, v_impl_484_);
lean_ctor_set(v_reuseFailAlloc_499_, 4, v_r_21_);
v___x_498_ = v_reuseFailAlloc_499_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
return v___x_498_;
}
}
else
{
lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_554_; 
lean_inc(v_r_491_);
lean_inc(v_v_489_);
lean_inc(v_k_488_);
lean_inc(v_size_487_);
v_isSharedCheck_554_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_554_ == 0)
{
lean_object* v_unused_555_; lean_object* v_unused_556_; lean_object* v_unused_557_; lean_object* v_unused_558_; lean_object* v_unused_559_; 
v_unused_555_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_555_);
v_unused_556_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_556_);
v_unused_557_ = lean_ctor_get(v_r_21_, 2);
lean_dec(v_unused_557_);
v_unused_558_ = lean_ctor_get(v_r_21_, 1);
lean_dec(v_unused_558_);
v_unused_559_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_559_);
v___x_501_ = v_r_21_;
v_isShared_502_ = v_isSharedCheck_554_;
goto v_resetjp_500_;
}
else
{
lean_dec(v_r_21_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_554_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v_size_503_; lean_object* v_k_504_; lean_object* v_v_505_; lean_object* v_l_506_; lean_object* v_r_507_; lean_object* v_size_508_; lean_object* v___x_509_; lean_object* v___x_510_; uint8_t v___x_511_; 
v_size_503_ = lean_ctor_get(v_l_490_, 0);
v_k_504_ = lean_ctor_get(v_l_490_, 1);
v_v_505_ = lean_ctor_get(v_l_490_, 2);
v_l_506_ = lean_ctor_get(v_l_490_, 3);
v_r_507_ = lean_ctor_get(v_l_490_, 4);
v_size_508_ = lean_ctor_get(v_r_491_, 0);
v___x_509_ = lean_unsigned_to_nat(2u);
v___x_510_ = lean_nat_mul(v___x_509_, v_size_508_);
v___x_511_ = lean_nat_dec_lt(v_size_503_, v___x_510_);
lean_dec(v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_539_; 
lean_inc(v_r_507_);
lean_inc(v_l_506_);
lean_inc(v_v_505_);
lean_inc(v_k_504_);
v_isSharedCheck_539_ = !lean_is_exclusive(v_l_490_);
if (v_isSharedCheck_539_ == 0)
{
lean_object* v_unused_540_; lean_object* v_unused_541_; lean_object* v_unused_542_; lean_object* v_unused_543_; lean_object* v_unused_544_; 
v_unused_540_ = lean_ctor_get(v_l_490_, 4);
lean_dec(v_unused_540_);
v_unused_541_ = lean_ctor_get(v_l_490_, 3);
lean_dec(v_unused_541_);
v_unused_542_ = lean_ctor_get(v_l_490_, 2);
lean_dec(v_unused_542_);
v_unused_543_ = lean_ctor_get(v_l_490_, 1);
lean_dec(v_unused_543_);
v_unused_544_ = lean_ctor_get(v_l_490_, 0);
lean_dec(v_unused_544_);
v___x_513_ = v_l_490_;
v_isShared_514_ = v_isSharedCheck_539_;
goto v_resetjp_512_;
}
else
{
lean_dec(v_l_490_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_539_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_520_; lean_object* v___y_529_; 
v___x_515_ = lean_nat_add(v___x_485_, v_size_486_);
v___x_516_ = lean_nat_add(v___x_515_, v_size_487_);
lean_dec(v_size_487_);
if (!lean_is_scalar(v_l_506_))
{
lean_object* v_size_537_; 
v_size_537_ = lean_ctor_get(v_l_506_, 0);
lean_inc(v_size_537_);
v___y_529_ = v_size_537_;
goto v___jp_528_;
}
else
{
lean_object* v___x_538_; 
v___x_538_ = lean_unsigned_to_nat(0u);
v___y_529_ = v___x_538_;
goto v___jp_528_;
}
v___jp_517_:
{
lean_object* v___x_521_; lean_object* v___x_523_; 
v___x_521_ = lean_nat_add(v___y_519_, v___y_520_);
lean_dec(v___y_520_);
lean_dec(v___y_519_);
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 4, v_r_491_);
lean_ctor_set(v___x_513_, 3, v_r_507_);
lean_ctor_set(v___x_513_, 2, v_v_489_);
lean_ctor_set(v___x_513_, 1, v_k_488_);
lean_ctor_set(v___x_513_, 0, v___x_521_);
v___x_523_ = v___x_513_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_521_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v_k_488_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_v_489_);
lean_ctor_set(v_reuseFailAlloc_527_, 3, v_r_507_);
lean_ctor_set(v_reuseFailAlloc_527_, 4, v_r_491_);
v___x_523_ = v_reuseFailAlloc_527_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_525_; 
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 4, v___x_523_);
lean_ctor_set(v___x_501_, 3, v___y_518_);
lean_ctor_set(v___x_501_, 2, v_v_505_);
lean_ctor_set(v___x_501_, 1, v_k_504_);
lean_ctor_set(v___x_501_, 0, v___x_516_);
v___x_525_ = v___x_501_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_k_504_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_v_505_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v___y_518_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v___x_523_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
return v___x_525_;
}
}
}
v___jp_528_:
{
lean_object* v___x_530_; lean_object* v___x_532_; 
v___x_530_ = lean_nat_add(v___x_515_, v___y_529_);
lean_dec(v___y_529_);
lean_dec(v___x_515_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_l_506_);
lean_ctor_set(v___x_23_, 3, v_impl_484_);
lean_ctor_set(v___x_23_, 0, v___x_530_);
v___x_532_ = v___x_23_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_530_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_536_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_536_, 3, v_impl_484_);
lean_ctor_set(v_reuseFailAlloc_536_, 4, v_l_506_);
v___x_532_ = v_reuseFailAlloc_536_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
lean_object* v___x_533_; 
v___x_533_ = lean_nat_add(v___x_485_, v_size_508_);
if (!lean_is_scalar(v_r_507_))
{
lean_object* v_size_534_; 
v_size_534_ = lean_ctor_get(v_r_507_, 0);
lean_inc(v_size_534_);
v___y_518_ = v___x_532_;
v___y_519_ = v___x_533_;
v___y_520_ = v_size_534_;
goto v___jp_517_;
}
else
{
lean_object* v___x_535_; 
v___x_535_ = lean_unsigned_to_nat(0u);
v___y_518_ = v___x_532_;
v___y_519_ = v___x_533_;
v___y_520_ = v___x_535_;
goto v___jp_517_;
}
}
}
}
}
else
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_549_; 
v___x_545_ = lean_nat_add(v___x_485_, v_size_486_);
v___x_546_ = lean_nat_add(v___x_545_, v_size_487_);
lean_dec(v_size_487_);
v___x_547_ = lean_nat_add(v___x_545_, v_size_503_);
lean_dec(v___x_545_);
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 4, v_l_490_);
lean_ctor_set(v___x_501_, 3, v_impl_484_);
lean_ctor_set(v___x_501_, 2, v_v_19_);
lean_ctor_set(v___x_501_, 1, v_k_18_);
lean_ctor_set(v___x_501_, 0, v___x_547_);
v___x_549_ = v___x_501_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_553_; 
v_reuseFailAlloc_553_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_553_, 0, v___x_547_);
lean_ctor_set(v_reuseFailAlloc_553_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_553_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_553_, 3, v_impl_484_);
lean_ctor_set(v_reuseFailAlloc_553_, 4, v_l_490_);
v___x_549_ = v_reuseFailAlloc_553_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
lean_object* v___x_551_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_r_491_);
lean_ctor_set(v___x_23_, 3, v___x_549_);
lean_ctor_set(v___x_23_, 2, v_v_489_);
lean_ctor_set(v___x_23_, 1, v_k_488_);
lean_ctor_set(v___x_23_, 0, v___x_546_);
v___x_551_ = v___x_23_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_546_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v_k_488_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v_v_489_);
lean_ctor_set(v_reuseFailAlloc_552_, 3, v___x_549_);
lean_ctor_set(v_reuseFailAlloc_552_, 4, v_r_491_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
}
}
}
}
else
{
lean_object* v_size_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v_size_560_ = lean_ctor_get(v_impl_484_, 0);
v___x_561_ = lean_nat_add(v___x_485_, v_size_560_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 3, v_impl_484_);
lean_ctor_set(v___x_23_, 0, v___x_561_);
v___x_563_ = v___x_23_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v___x_561_);
lean_ctor_set(v_reuseFailAlloc_564_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_564_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_564_, 3, v_impl_484_);
lean_ctor_set(v_reuseFailAlloc_564_, 4, v_r_21_);
v___x_563_ = v_reuseFailAlloc_564_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
return v___x_563_;
}
}
}
else
{
if (!lean_is_scalar(v_r_21_))
{
lean_object* v_l_565_; 
v_l_565_ = lean_ctor_get(v_r_21_, 3);
lean_inc(v_l_565_);
if (!lean_is_scalar(v_l_565_))
{
lean_object* v_r_566_; 
v_r_566_ = lean_ctor_get(v_r_21_, 4);
lean_inc(v_r_566_);
if (!lean_is_scalar(v_r_566_))
{
lean_object* v_size_567_; lean_object* v_k_568_; lean_object* v_v_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_582_; 
v_size_567_ = lean_ctor_get(v_r_21_, 0);
v_k_568_ = lean_ctor_get(v_r_21_, 1);
v_v_569_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_582_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_582_ == 0)
{
lean_object* v_unused_583_; lean_object* v_unused_584_; 
v_unused_583_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_583_);
v_unused_584_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_584_);
v___x_571_ = v_r_21_;
v_isShared_572_ = v_isSharedCheck_582_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_v_569_);
lean_inc(v_k_568_);
lean_inc(v_size_567_);
lean_dec(v_r_21_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_582_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v_size_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_577_; 
v_size_573_ = lean_ctor_get(v_l_565_, 0);
v___x_574_ = lean_nat_add(v___x_485_, v_size_567_);
lean_dec(v_size_567_);
v___x_575_ = lean_nat_add(v___x_485_, v_size_573_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 4, v_l_565_);
lean_ctor_set(v___x_571_, 3, v_impl_484_);
lean_ctor_set(v___x_571_, 2, v_v_19_);
lean_ctor_set(v___x_571_, 1, v_k_18_);
lean_ctor_set(v___x_571_, 0, v___x_575_);
v___x_577_ = v___x_571_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v___x_575_);
lean_ctor_set(v_reuseFailAlloc_581_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_581_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_581_, 3, v_impl_484_);
lean_ctor_set(v_reuseFailAlloc_581_, 4, v_l_565_);
v___x_577_ = v_reuseFailAlloc_581_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_579_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_r_566_);
lean_ctor_set(v___x_23_, 3, v___x_577_);
lean_ctor_set(v___x_23_, 2, v_v_569_);
lean_ctor_set(v___x_23_, 1, v_k_568_);
lean_ctor_set(v___x_23_, 0, v___x_574_);
v___x_579_ = v___x_23_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v___x_574_);
lean_ctor_set(v_reuseFailAlloc_580_, 1, v_k_568_);
lean_ctor_set(v_reuseFailAlloc_580_, 2, v_v_569_);
lean_ctor_set(v_reuseFailAlloc_580_, 3, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_580_, 4, v_r_566_);
v___x_579_ = v_reuseFailAlloc_580_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
return v___x_579_;
}
}
}
}
else
{
lean_object* v_k_585_; lean_object* v_v_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_609_; 
v_k_585_ = lean_ctor_get(v_r_21_, 1);
v_v_586_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_609_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_609_ == 0)
{
lean_object* v_unused_610_; lean_object* v_unused_611_; lean_object* v_unused_612_; 
v_unused_610_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_610_);
v_unused_611_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_611_);
v_unused_612_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_612_);
v___x_588_ = v_r_21_;
v_isShared_589_ = v_isSharedCheck_609_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_v_586_);
lean_inc(v_k_585_);
lean_dec(v_r_21_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_609_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
lean_object* v_k_590_; lean_object* v_v_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_605_; 
v_k_590_ = lean_ctor_get(v_l_565_, 1);
v_v_591_ = lean_ctor_get(v_l_565_, 2);
v_isSharedCheck_605_ = !lean_is_exclusive(v_l_565_);
if (v_isSharedCheck_605_ == 0)
{
lean_object* v_unused_606_; lean_object* v_unused_607_; lean_object* v_unused_608_; 
v_unused_606_ = lean_ctor_get(v_l_565_, 4);
lean_dec(v_unused_606_);
v_unused_607_ = lean_ctor_get(v_l_565_, 3);
lean_dec(v_unused_607_);
v_unused_608_ = lean_ctor_get(v_l_565_, 0);
lean_dec(v_unused_608_);
v___x_593_ = v_l_565_;
v_isShared_594_ = v_isSharedCheck_605_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_v_591_);
lean_inc(v_k_590_);
lean_dec(v_l_565_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_605_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_595_; lean_object* v___x_597_; 
v___x_595_ = lean_unsigned_to_nat(3u);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 4, v_r_566_);
lean_ctor_set(v___x_593_, 3, v_r_566_);
lean_ctor_set(v___x_593_, 2, v_v_19_);
lean_ctor_set(v___x_593_, 1, v_k_18_);
lean_ctor_set(v___x_593_, 0, v___x_485_);
v___x_597_ = v___x_593_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_604_; 
v_reuseFailAlloc_604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_604_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_604_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_604_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_604_, 3, v_r_566_);
lean_ctor_set(v_reuseFailAlloc_604_, 4, v_r_566_);
v___x_597_ = v_reuseFailAlloc_604_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
lean_object* v___x_599_; 
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 3, v_r_566_);
lean_ctor_set(v___x_588_, 0, v___x_485_);
v___x_599_ = v___x_588_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_k_585_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v_v_586_);
lean_ctor_set(v_reuseFailAlloc_603_, 3, v_r_566_);
lean_ctor_set(v_reuseFailAlloc_603_, 4, v_r_566_);
v___x_599_ = v_reuseFailAlloc_603_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
lean_object* v___x_601_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_599_);
lean_ctor_set(v___x_23_, 3, v___x_597_);
lean_ctor_set(v___x_23_, 2, v_v_591_);
lean_ctor_set(v___x_23_, 1, v_k_590_);
lean_ctor_set(v___x_23_, 0, v___x_595_);
v___x_601_ = v___x_23_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v___x_595_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_k_590_);
lean_ctor_set(v_reuseFailAlloc_602_, 2, v_v_591_);
lean_ctor_set(v_reuseFailAlloc_602_, 3, v___x_597_);
lean_ctor_set(v_reuseFailAlloc_602_, 4, v___x_599_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_613_; 
v_r_613_ = lean_ctor_get(v_r_21_, 4);
lean_inc(v_r_613_);
if (!lean_is_scalar(v_r_613_))
{
lean_object* v_k_614_; lean_object* v_v_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_626_; 
v_k_614_ = lean_ctor_get(v_r_21_, 1);
v_v_615_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_626_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_626_ == 0)
{
lean_object* v_unused_627_; lean_object* v_unused_628_; lean_object* v_unused_629_; 
v_unused_627_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_627_);
v_unused_628_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_r_21_, 0);
lean_dec(v_unused_629_);
v___x_617_ = v_r_21_;
v_isShared_618_ = v_isSharedCheck_626_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_v_615_);
lean_inc(v_k_614_);
lean_dec(v_r_21_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_626_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_619_; lean_object* v___x_621_; 
v___x_619_ = lean_unsigned_to_nat(3u);
if (v_isShared_618_ == 0)
{
lean_ctor_set(v___x_617_, 4, v_l_565_);
lean_ctor_set(v___x_617_, 2, v_v_19_);
lean_ctor_set(v___x_617_, 1, v_k_18_);
lean_ctor_set(v___x_617_, 0, v___x_485_);
v___x_621_ = v___x_617_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_625_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_625_, 3, v_l_565_);
lean_ctor_set(v_reuseFailAlloc_625_, 4, v_l_565_);
v___x_621_ = v_reuseFailAlloc_625_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
lean_object* v___x_623_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v_r_613_);
lean_ctor_set(v___x_23_, 3, v___x_621_);
lean_ctor_set(v___x_23_, 2, v_v_615_);
lean_ctor_set(v___x_23_, 1, v_k_614_);
lean_ctor_set(v___x_23_, 0, v___x_619_);
v___x_623_ = v___x_23_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_624_; 
v_reuseFailAlloc_624_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_624_, 0, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_624_, 1, v_k_614_);
lean_ctor_set(v_reuseFailAlloc_624_, 2, v_v_615_);
lean_ctor_set(v_reuseFailAlloc_624_, 3, v___x_621_);
lean_ctor_set(v_reuseFailAlloc_624_, 4, v_r_613_);
v___x_623_ = v_reuseFailAlloc_624_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
return v___x_623_;
}
}
}
}
else
{
lean_object* v_size_630_; lean_object* v_k_631_; lean_object* v_v_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_643_; 
v_size_630_ = lean_ctor_get(v_r_21_, 0);
v_k_631_ = lean_ctor_get(v_r_21_, 1);
v_v_632_ = lean_ctor_get(v_r_21_, 2);
v_isSharedCheck_643_ = !lean_is_exclusive(v_r_21_);
if (v_isSharedCheck_643_ == 0)
{
lean_object* v_unused_644_; lean_object* v_unused_645_; 
v_unused_644_ = lean_ctor_get(v_r_21_, 4);
lean_dec(v_unused_644_);
v_unused_645_ = lean_ctor_get(v_r_21_, 3);
lean_dec(v_unused_645_);
v___x_634_ = v_r_21_;
v_isShared_635_ = v_isSharedCheck_643_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_v_632_);
lean_inc(v_k_631_);
lean_inc(v_size_630_);
lean_dec(v_r_21_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_643_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_637_; 
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 3, v_r_613_);
v___x_637_ = v___x_634_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_size_630_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v_k_631_);
lean_ctor_set(v_reuseFailAlloc_642_, 2, v_v_632_);
lean_ctor_set(v_reuseFailAlloc_642_, 3, v_r_613_);
lean_ctor_set(v_reuseFailAlloc_642_, 4, v_r_613_);
v___x_637_ = v_reuseFailAlloc_642_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
lean_object* v___x_638_; lean_object* v___x_640_; 
v___x_638_ = lean_unsigned_to_nat(2u);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 4, v___x_637_);
lean_ctor_set(v___x_23_, 3, v_r_613_);
lean_ctor_set(v___x_23_, 0, v___x_638_);
v___x_640_ = v___x_23_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v___x_638_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_r_613_);
lean_ctor_set(v_reuseFailAlloc_641_, 4, v___x_637_);
v___x_640_ = v_reuseFailAlloc_641_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
return v___x_640_;
}
}
}
}
}
}
else
{
lean_object* v___x_647_; 
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 3, v_r_21_);
lean_ctor_set(v___x_23_, 0, v___x_485_);
v___x_647_ = v___x_23_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v_k_18_);
lean_ctor_set(v_reuseFailAlloc_648_, 2, v_v_19_);
lean_ctor_set(v_reuseFailAlloc_648_, 3, v_r_21_);
lean_ctor_set(v_reuseFailAlloc_648_, 4, v_r_21_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
return v___x_647_;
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
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg___boxed(lean_object* v_k_651_, lean_object* v_t_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_651_, v_t_652_);
lean_dec(v_k_651_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(lean_object* v_k_654_, lean_object* v_v_655_, lean_object* v_t_656_){
_start:
{
if (!lean_is_scalar(v_t_656_))
{
lean_object* v_size_657_; lean_object* v_k_658_; lean_object* v_v_659_; lean_object* v_l_660_; lean_object* v_r_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_924_; 
v_size_657_ = lean_ctor_get(v_t_656_, 0);
v_k_658_ = lean_ctor_get(v_t_656_, 1);
v_v_659_ = lean_ctor_get(v_t_656_, 2);
v_l_660_ = lean_ctor_get(v_t_656_, 3);
v_r_661_ = lean_ctor_get(v_t_656_, 4);
v_isSharedCheck_924_ = !lean_is_exclusive(v_t_656_);
if (v_isSharedCheck_924_ == 0)
{
v___x_663_ = v_t_656_;
v_isShared_664_ = v_isSharedCheck_924_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_r_661_);
lean_inc(v_l_660_);
lean_inc(v_v_659_);
lean_inc(v_k_658_);
lean_inc(v_size_657_);
lean_dec(v_t_656_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_924_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
uint8_t v___x_665_; 
v___x_665_ = lean_nat_dec_lt(v_k_654_, v_k_658_);
if (v___x_665_ == 0)
{
uint8_t v___x_666_; 
v___x_666_ = lean_nat_dec_eq(v_k_654_, v_k_658_);
if (v___x_666_ == 0)
{
lean_object* v_impl_667_; lean_object* v___x_668_; 
lean_dec(v_size_657_);
v_impl_667_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v_k_654_, v_v_655_, v_r_661_);
v___x_668_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_660_))
{
lean_object* v_size_669_; lean_object* v_size_670_; lean_object* v_k_671_; lean_object* v_v_672_; lean_object* v_l_673_; lean_object* v_r_674_; lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v_size_669_ = lean_ctor_get(v_l_660_, 0);
v_size_670_ = lean_ctor_get(v_impl_667_, 0);
v_k_671_ = lean_ctor_get(v_impl_667_, 1);
v_v_672_ = lean_ctor_get(v_impl_667_, 2);
v_l_673_ = lean_ctor_get(v_impl_667_, 3);
lean_inc(v_l_673_);
v_r_674_ = lean_ctor_get(v_impl_667_, 4);
v___x_675_ = lean_unsigned_to_nat(3u);
v___x_676_ = lean_nat_mul(v___x_675_, v_size_669_);
v___x_677_ = lean_nat_dec_lt(v___x_676_, v_size_670_);
lean_dec(v___x_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_681_; 
lean_dec(v_l_673_);
v___x_678_ = lean_nat_add(v___x_668_, v_size_669_);
v___x_679_ = lean_nat_add(v___x_678_, v_size_670_);
lean_dec(v___x_678_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_impl_667_);
lean_ctor_set(v___x_663_, 0, v___x_679_);
v___x_681_ = v___x_663_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v___x_679_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_682_, 3, v_l_660_);
lean_ctor_set(v_reuseFailAlloc_682_, 4, v_impl_667_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
else
{
lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_737_; 
lean_inc(v_r_674_);
lean_inc(v_v_672_);
lean_inc(v_k_671_);
lean_inc(v_size_670_);
v_isSharedCheck_737_ = !lean_is_exclusive(v_impl_667_);
if (v_isSharedCheck_737_ == 0)
{
lean_object* v_unused_738_; lean_object* v_unused_739_; lean_object* v_unused_740_; lean_object* v_unused_741_; lean_object* v_unused_742_; 
v_unused_738_ = lean_ctor_get(v_impl_667_, 4);
lean_dec(v_unused_738_);
v_unused_739_ = lean_ctor_get(v_impl_667_, 3);
lean_dec(v_unused_739_);
v_unused_740_ = lean_ctor_get(v_impl_667_, 2);
lean_dec(v_unused_740_);
v_unused_741_ = lean_ctor_get(v_impl_667_, 1);
lean_dec(v_unused_741_);
v_unused_742_ = lean_ctor_get(v_impl_667_, 0);
lean_dec(v_unused_742_);
v___x_684_ = v_impl_667_;
v_isShared_685_ = v_isSharedCheck_737_;
goto v_resetjp_683_;
}
else
{
lean_dec(v_impl_667_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_737_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v_size_686_; lean_object* v_k_687_; lean_object* v_v_688_; lean_object* v_l_689_; lean_object* v_r_690_; lean_object* v_size_691_; lean_object* v___x_692_; lean_object* v___x_693_; uint8_t v___x_694_; 
v_size_686_ = lean_ctor_get(v_l_673_, 0);
v_k_687_ = lean_ctor_get(v_l_673_, 1);
v_v_688_ = lean_ctor_get(v_l_673_, 2);
v_l_689_ = lean_ctor_get(v_l_673_, 3);
v_r_690_ = lean_ctor_get(v_l_673_, 4);
v_size_691_ = lean_ctor_get(v_r_674_, 0);
v___x_692_ = lean_unsigned_to_nat(2u);
v___x_693_ = lean_nat_mul(v___x_692_, v_size_691_);
v___x_694_ = lean_nat_dec_lt(v_size_686_, v___x_693_);
lean_dec(v___x_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_722_; 
lean_inc(v_r_690_);
lean_inc(v_l_689_);
lean_inc(v_v_688_);
lean_inc(v_k_687_);
v_isSharedCheck_722_ = !lean_is_exclusive(v_l_673_);
if (v_isSharedCheck_722_ == 0)
{
lean_object* v_unused_723_; lean_object* v_unused_724_; lean_object* v_unused_725_; lean_object* v_unused_726_; lean_object* v_unused_727_; 
v_unused_723_ = lean_ctor_get(v_l_673_, 4);
lean_dec(v_unused_723_);
v_unused_724_ = lean_ctor_get(v_l_673_, 3);
lean_dec(v_unused_724_);
v_unused_725_ = lean_ctor_get(v_l_673_, 2);
lean_dec(v_unused_725_);
v_unused_726_ = lean_ctor_get(v_l_673_, 1);
lean_dec(v_unused_726_);
v_unused_727_ = lean_ctor_get(v_l_673_, 0);
lean_dec(v_unused_727_);
v___x_696_ = v_l_673_;
v_isShared_697_ = v_isSharedCheck_722_;
goto v_resetjp_695_;
}
else
{
lean_dec(v_l_673_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_722_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_712_; 
v___x_698_ = lean_nat_add(v___x_668_, v_size_669_);
v___x_699_ = lean_nat_add(v___x_698_, v_size_670_);
lean_dec(v_size_670_);
if (!lean_is_scalar(v_l_689_))
{
lean_object* v_size_720_; 
v_size_720_ = lean_ctor_get(v_l_689_, 0);
lean_inc(v_size_720_);
v___y_712_ = v_size_720_;
goto v___jp_711_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = lean_unsigned_to_nat(0u);
v___y_712_ = v___x_721_;
goto v___jp_711_;
}
v___jp_700_:
{
lean_object* v___x_704_; lean_object* v___x_706_; 
v___x_704_ = lean_nat_add(v___y_701_, v___y_703_);
lean_dec(v___y_703_);
lean_dec(v___y_701_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 4, v_r_674_);
lean_ctor_set(v___x_696_, 3, v_r_690_);
lean_ctor_set(v___x_696_, 2, v_v_672_);
lean_ctor_set(v___x_696_, 1, v_k_671_);
lean_ctor_set(v___x_696_, 0, v___x_704_);
v___x_706_ = v___x_696_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_704_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_k_671_);
lean_ctor_set(v_reuseFailAlloc_710_, 2, v_v_672_);
lean_ctor_set(v_reuseFailAlloc_710_, 3, v_r_690_);
lean_ctor_set(v_reuseFailAlloc_710_, 4, v_r_674_);
v___x_706_ = v_reuseFailAlloc_710_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
lean_object* v___x_708_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 4, v___x_706_);
lean_ctor_set(v___x_684_, 3, v___y_702_);
lean_ctor_set(v___x_684_, 2, v_v_688_);
lean_ctor_set(v___x_684_, 1, v_k_687_);
lean_ctor_set(v___x_684_, 0, v___x_699_);
v___x_708_ = v___x_684_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___x_699_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v_k_687_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v_v_688_);
lean_ctor_set(v_reuseFailAlloc_709_, 3, v___y_702_);
lean_ctor_set(v_reuseFailAlloc_709_, 4, v___x_706_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
v___jp_711_:
{
lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_713_ = lean_nat_add(v___x_698_, v___y_712_);
lean_dec(v___y_712_);
lean_dec(v___x_698_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_l_689_);
lean_ctor_set(v___x_663_, 0, v___x_713_);
v___x_715_ = v___x_663_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_719_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_719_, 3, v_l_660_);
lean_ctor_set(v_reuseFailAlloc_719_, 4, v_l_689_);
v___x_715_ = v_reuseFailAlloc_719_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
lean_object* v___x_716_; 
v___x_716_ = lean_nat_add(v___x_668_, v_size_691_);
if (!lean_is_scalar(v_r_690_))
{
lean_object* v_size_717_; 
v_size_717_ = lean_ctor_get(v_r_690_, 0);
lean_inc(v_size_717_);
v___y_701_ = v___x_716_;
v___y_702_ = v___x_715_;
v___y_703_ = v_size_717_;
goto v___jp_700_;
}
else
{
lean_object* v___x_718_; 
v___x_718_ = lean_unsigned_to_nat(0u);
v___y_701_ = v___x_716_;
v___y_702_ = v___x_715_;
v___y_703_ = v___x_718_;
goto v___jp_700_;
}
}
}
}
}
else
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_732_; 
v___x_728_ = lean_nat_add(v___x_668_, v_size_669_);
v___x_729_ = lean_nat_add(v___x_728_, v_size_670_);
lean_dec(v_size_670_);
v___x_730_ = lean_nat_add(v___x_728_, v_size_686_);
lean_dec(v___x_728_);
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 4, v_l_673_);
lean_ctor_set(v___x_684_, 3, v_l_660_);
lean_ctor_set(v___x_684_, 2, v_v_659_);
lean_ctor_set(v___x_684_, 1, v_k_658_);
lean_ctor_set(v___x_684_, 0, v___x_730_);
v___x_732_ = v___x_684_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_730_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_736_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_736_, 3, v_l_660_);
lean_ctor_set(v_reuseFailAlloc_736_, 4, v_l_673_);
v___x_732_ = v_reuseFailAlloc_736_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
lean_object* v___x_734_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_r_674_);
lean_ctor_set(v___x_663_, 3, v___x_732_);
lean_ctor_set(v___x_663_, 2, v_v_672_);
lean_ctor_set(v___x_663_, 1, v_k_671_);
lean_ctor_set(v___x_663_, 0, v___x_729_);
v___x_734_ = v___x_663_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v___x_729_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_k_671_);
lean_ctor_set(v_reuseFailAlloc_735_, 2, v_v_672_);
lean_ctor_set(v_reuseFailAlloc_735_, 3, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_735_, 4, v_r_674_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
return v___x_734_;
}
}
}
}
}
}
else
{
lean_object* v_l_743_; 
v_l_743_ = lean_ctor_get(v_impl_667_, 3);
lean_inc(v_l_743_);
if (!lean_is_scalar(v_l_743_))
{
lean_object* v_r_744_; lean_object* v_k_745_; lean_object* v_v_746_; lean_object* v___x_748_; uint8_t v_isShared_749_; uint8_t v_isSharedCheck_769_; 
v_r_744_ = lean_ctor_get(v_impl_667_, 4);
v_k_745_ = lean_ctor_get(v_impl_667_, 1);
v_v_746_ = lean_ctor_get(v_impl_667_, 2);
v_isSharedCheck_769_ = !lean_is_exclusive(v_impl_667_);
if (v_isSharedCheck_769_ == 0)
{
lean_object* v_unused_770_; lean_object* v_unused_771_; 
v_unused_770_ = lean_ctor_get(v_impl_667_, 3);
lean_dec(v_unused_770_);
v_unused_771_ = lean_ctor_get(v_impl_667_, 0);
lean_dec(v_unused_771_);
v___x_748_ = v_impl_667_;
v_isShared_749_ = v_isSharedCheck_769_;
goto v_resetjp_747_;
}
else
{
lean_inc(v_r_744_);
lean_inc(v_v_746_);
lean_inc(v_k_745_);
lean_dec(v_impl_667_);
v___x_748_ = lean_box(0);
v_isShared_749_ = v_isSharedCheck_769_;
goto v_resetjp_747_;
}
v_resetjp_747_:
{
lean_object* v_k_750_; lean_object* v_v_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_765_; 
v_k_750_ = lean_ctor_get(v_l_743_, 1);
v_v_751_ = lean_ctor_get(v_l_743_, 2);
v_isSharedCheck_765_ = !lean_is_exclusive(v_l_743_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; lean_object* v_unused_767_; lean_object* v_unused_768_; 
v_unused_766_ = lean_ctor_get(v_l_743_, 4);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_l_743_, 3);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_l_743_, 0);
lean_dec(v_unused_768_);
v___x_753_ = v_l_743_;
v_isShared_754_ = v_isSharedCheck_765_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_v_751_);
lean_inc(v_k_750_);
lean_dec(v_l_743_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_765_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_755_; lean_object* v___x_757_; 
v___x_755_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_744_, 2);
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 4, v_r_744_);
lean_ctor_set(v___x_753_, 3, v_r_744_);
lean_ctor_set(v___x_753_, 2, v_v_659_);
lean_ctor_set(v___x_753_, 1, v_k_658_);
lean_ctor_set(v___x_753_, 0, v___x_668_);
v___x_757_ = v___x_753_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_764_, 3, v_r_744_);
lean_ctor_set(v_reuseFailAlloc_764_, 4, v_r_744_);
v___x_757_ = v_reuseFailAlloc_764_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
lean_object* v___x_759_; 
lean_inc(v_r_744_);
if (v_isShared_749_ == 0)
{
lean_ctor_set(v___x_748_, 3, v_r_744_);
lean_ctor_set(v___x_748_, 0, v___x_668_);
v___x_759_ = v___x_748_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_763_, 1, v_k_745_);
lean_ctor_set(v_reuseFailAlloc_763_, 2, v_v_746_);
lean_ctor_set(v_reuseFailAlloc_763_, 3, v_r_744_);
lean_ctor_set(v_reuseFailAlloc_763_, 4, v_r_744_);
v___x_759_ = v_reuseFailAlloc_763_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_761_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v___x_759_);
lean_ctor_set(v___x_663_, 3, v___x_757_);
lean_ctor_set(v___x_663_, 2, v_v_751_);
lean_ctor_set(v___x_663_, 1, v_k_750_);
lean_ctor_set(v___x_663_, 0, v___x_755_);
v___x_761_ = v___x_663_;
goto v_reusejp_760_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_755_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_k_750_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_v_751_);
lean_ctor_set(v_reuseFailAlloc_762_, 3, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_762_, 4, v___x_759_);
v___x_761_ = v_reuseFailAlloc_762_;
goto v_reusejp_760_;
}
v_reusejp_760_:
{
return v___x_761_;
}
}
}
}
}
}
else
{
lean_object* v_r_772_; 
v_r_772_ = lean_ctor_get(v_impl_667_, 4);
lean_inc(v_r_772_);
if (!lean_is_scalar(v_r_772_))
{
lean_object* v_k_773_; lean_object* v_v_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_785_; 
v_k_773_ = lean_ctor_get(v_impl_667_, 1);
v_v_774_ = lean_ctor_get(v_impl_667_, 2);
v_isSharedCheck_785_ = !lean_is_exclusive(v_impl_667_);
if (v_isSharedCheck_785_ == 0)
{
lean_object* v_unused_786_; lean_object* v_unused_787_; lean_object* v_unused_788_; 
v_unused_786_ = lean_ctor_get(v_impl_667_, 4);
lean_dec(v_unused_786_);
v_unused_787_ = lean_ctor_get(v_impl_667_, 3);
lean_dec(v_unused_787_);
v_unused_788_ = lean_ctor_get(v_impl_667_, 0);
lean_dec(v_unused_788_);
v___x_776_ = v_impl_667_;
v_isShared_777_ = v_isSharedCheck_785_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_v_774_);
lean_inc(v_k_773_);
lean_dec(v_impl_667_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_785_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_778_ = lean_unsigned_to_nat(3u);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 4, v_l_743_);
lean_ctor_set(v___x_776_, 2, v_v_659_);
lean_ctor_set(v___x_776_, 1, v_k_658_);
lean_ctor_set(v___x_776_, 0, v___x_668_);
v___x_780_ = v___x_776_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_784_, 3, v_l_743_);
lean_ctor_set(v_reuseFailAlloc_784_, 4, v_l_743_);
v___x_780_ = v_reuseFailAlloc_784_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_782_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_r_772_);
lean_ctor_set(v___x_663_, 3, v___x_780_);
lean_ctor_set(v___x_663_, 2, v_v_774_);
lean_ctor_set(v___x_663_, 1, v_k_773_);
lean_ctor_set(v___x_663_, 0, v___x_778_);
v___x_782_ = v___x_663_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_k_773_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v_v_774_);
lean_ctor_set(v_reuseFailAlloc_783_, 3, v___x_780_);
lean_ctor_set(v_reuseFailAlloc_783_, 4, v_r_772_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
}
else
{
lean_object* v___x_789_; lean_object* v___x_791_; 
v___x_789_ = lean_unsigned_to_nat(2u);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_impl_667_);
lean_ctor_set(v___x_663_, 3, v_r_772_);
lean_ctor_set(v___x_663_, 0, v___x_789_);
v___x_791_ = v___x_663_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v___x_789_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_792_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_792_, 3, v_r_772_);
lean_ctor_set(v_reuseFailAlloc_792_, 4, v_impl_667_);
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
}
else
{
lean_object* v___x_794_; 
lean_dec(v_v_659_);
lean_dec(v_k_658_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 2, v_v_655_);
lean_ctor_set(v___x_663_, 1, v_k_654_);
v___x_794_ = v___x_663_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v_size_657_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_k_654_);
lean_ctor_set(v_reuseFailAlloc_795_, 2, v_v_655_);
lean_ctor_set(v_reuseFailAlloc_795_, 3, v_l_660_);
lean_ctor_set(v_reuseFailAlloc_795_, 4, v_r_661_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
return v___x_794_;
}
}
}
else
{
lean_object* v_impl_796_; lean_object* v___x_797_; 
lean_dec(v_size_657_);
v_impl_796_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v_k_654_, v_v_655_, v_l_660_);
v___x_797_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_661_))
{
lean_object* v_size_798_; lean_object* v_size_799_; lean_object* v_k_800_; lean_object* v_v_801_; lean_object* v_l_802_; lean_object* v_r_803_; lean_object* v___x_804_; lean_object* v___x_805_; uint8_t v___x_806_; 
v_size_798_ = lean_ctor_get(v_r_661_, 0);
v_size_799_ = lean_ctor_get(v_impl_796_, 0);
v_k_800_ = lean_ctor_get(v_impl_796_, 1);
v_v_801_ = lean_ctor_get(v_impl_796_, 2);
v_l_802_ = lean_ctor_get(v_impl_796_, 3);
v_r_803_ = lean_ctor_get(v_impl_796_, 4);
lean_inc(v_r_803_);
v___x_804_ = lean_unsigned_to_nat(3u);
v___x_805_ = lean_nat_mul(v___x_804_, v_size_798_);
v___x_806_ = lean_nat_dec_lt(v___x_805_, v_size_799_);
lean_dec(v___x_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_810_; 
lean_dec(v_r_803_);
v___x_807_ = lean_nat_add(v___x_797_, v_size_799_);
v___x_808_ = lean_nat_add(v___x_807_, v_size_798_);
lean_dec(v___x_807_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 3, v_impl_796_);
lean_ctor_set(v___x_663_, 0, v___x_808_);
v___x_810_ = v___x_663_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_811_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_811_, 3, v_impl_796_);
lean_ctor_set(v_reuseFailAlloc_811_, 4, v_r_661_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
return v___x_810_;
}
}
else
{
lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_868_; 
lean_inc(v_l_802_);
lean_inc(v_v_801_);
lean_inc(v_k_800_);
lean_inc(v_size_799_);
v_isSharedCheck_868_ = !lean_is_exclusive(v_impl_796_);
if (v_isSharedCheck_868_ == 0)
{
lean_object* v_unused_869_; lean_object* v_unused_870_; lean_object* v_unused_871_; lean_object* v_unused_872_; lean_object* v_unused_873_; 
v_unused_869_ = lean_ctor_get(v_impl_796_, 4);
lean_dec(v_unused_869_);
v_unused_870_ = lean_ctor_get(v_impl_796_, 3);
lean_dec(v_unused_870_);
v_unused_871_ = lean_ctor_get(v_impl_796_, 2);
lean_dec(v_unused_871_);
v_unused_872_ = lean_ctor_get(v_impl_796_, 1);
lean_dec(v_unused_872_);
v_unused_873_ = lean_ctor_get(v_impl_796_, 0);
lean_dec(v_unused_873_);
v___x_813_ = v_impl_796_;
v_isShared_814_ = v_isSharedCheck_868_;
goto v_resetjp_812_;
}
else
{
lean_dec(v_impl_796_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_868_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v_size_815_; lean_object* v_size_816_; lean_object* v_k_817_; lean_object* v_v_818_; lean_object* v_l_819_; lean_object* v_r_820_; lean_object* v___x_821_; lean_object* v___x_822_; uint8_t v___x_823_; 
v_size_815_ = lean_ctor_get(v_l_802_, 0);
v_size_816_ = lean_ctor_get(v_r_803_, 0);
v_k_817_ = lean_ctor_get(v_r_803_, 1);
v_v_818_ = lean_ctor_get(v_r_803_, 2);
v_l_819_ = lean_ctor_get(v_r_803_, 3);
v_r_820_ = lean_ctor_get(v_r_803_, 4);
v___x_821_ = lean_unsigned_to_nat(2u);
v___x_822_ = lean_nat_mul(v___x_821_, v_size_815_);
v___x_823_ = lean_nat_dec_lt(v_size_816_, v___x_822_);
lean_dec(v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_852_; 
lean_inc(v_r_820_);
lean_inc(v_l_819_);
lean_inc(v_v_818_);
lean_inc(v_k_817_);
v_isSharedCheck_852_ = !lean_is_exclusive(v_r_803_);
if (v_isSharedCheck_852_ == 0)
{
lean_object* v_unused_853_; lean_object* v_unused_854_; lean_object* v_unused_855_; lean_object* v_unused_856_; lean_object* v_unused_857_; 
v_unused_853_ = lean_ctor_get(v_r_803_, 4);
lean_dec(v_unused_853_);
v_unused_854_ = lean_ctor_get(v_r_803_, 3);
lean_dec(v_unused_854_);
v_unused_855_ = lean_ctor_get(v_r_803_, 2);
lean_dec(v_unused_855_);
v_unused_856_ = lean_ctor_get(v_r_803_, 1);
lean_dec(v_unused_856_);
v_unused_857_ = lean_ctor_get(v_r_803_, 0);
lean_dec(v_unused_857_);
v___x_825_ = v_r_803_;
v_isShared_826_ = v_isSharedCheck_852_;
goto v_resetjp_824_;
}
else
{
lean_dec(v_r_803_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_852_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___x_840_; lean_object* v___y_842_; 
v___x_827_ = lean_nat_add(v___x_797_, v_size_799_);
lean_dec(v_size_799_);
v___x_828_ = lean_nat_add(v___x_827_, v_size_798_);
lean_dec(v___x_827_);
v___x_840_ = lean_nat_add(v___x_797_, v_size_815_);
if (!lean_is_scalar(v_l_819_))
{
lean_object* v_size_850_; 
v_size_850_ = lean_ctor_get(v_l_819_, 0);
lean_inc(v_size_850_);
v___y_842_ = v_size_850_;
goto v___jp_841_;
}
else
{
lean_object* v___x_851_; 
v___x_851_ = lean_unsigned_to_nat(0u);
v___y_842_ = v___x_851_;
goto v___jp_841_;
}
v___jp_829_:
{
lean_object* v___x_833_; lean_object* v___x_835_; 
v___x_833_ = lean_nat_add(v___y_831_, v___y_832_);
lean_dec(v___y_832_);
lean_dec(v___y_831_);
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 4, v_r_661_);
lean_ctor_set(v___x_825_, 3, v_r_820_);
lean_ctor_set(v___x_825_, 2, v_v_659_);
lean_ctor_set(v___x_825_, 1, v_k_658_);
lean_ctor_set(v___x_825_, 0, v___x_833_);
v___x_835_ = v___x_825_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v___x_833_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_839_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_839_, 3, v_r_820_);
lean_ctor_set(v_reuseFailAlloc_839_, 4, v_r_661_);
v___x_835_ = v_reuseFailAlloc_839_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_object* v___x_837_; 
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 4, v___x_835_);
lean_ctor_set(v___x_813_, 3, v___y_830_);
lean_ctor_set(v___x_813_, 2, v_v_818_);
lean_ctor_set(v___x_813_, 1, v_k_817_);
lean_ctor_set(v___x_813_, 0, v___x_828_);
v___x_837_ = v___x_813_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_828_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_k_817_);
lean_ctor_set(v_reuseFailAlloc_838_, 2, v_v_818_);
lean_ctor_set(v_reuseFailAlloc_838_, 3, v___y_830_);
lean_ctor_set(v_reuseFailAlloc_838_, 4, v___x_835_);
v___x_837_ = v_reuseFailAlloc_838_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
return v___x_837_;
}
}
}
v___jp_841_:
{
lean_object* v___x_843_; lean_object* v___x_845_; 
v___x_843_ = lean_nat_add(v___x_840_, v___y_842_);
lean_dec(v___y_842_);
lean_dec(v___x_840_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_l_819_);
lean_ctor_set(v___x_663_, 3, v_l_802_);
lean_ctor_set(v___x_663_, 2, v_v_801_);
lean_ctor_set(v___x_663_, 1, v_k_800_);
lean_ctor_set(v___x_663_, 0, v___x_843_);
v___x_845_ = v___x_663_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_k_800_);
lean_ctor_set(v_reuseFailAlloc_849_, 2, v_v_801_);
lean_ctor_set(v_reuseFailAlloc_849_, 3, v_l_802_);
lean_ctor_set(v_reuseFailAlloc_849_, 4, v_l_819_);
v___x_845_ = v_reuseFailAlloc_849_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
lean_object* v___x_846_; 
v___x_846_ = lean_nat_add(v___x_797_, v_size_798_);
if (!lean_is_scalar(v_r_820_))
{
lean_object* v_size_847_; 
v_size_847_ = lean_ctor_get(v_r_820_, 0);
lean_inc(v_size_847_);
v___y_830_ = v___x_845_;
v___y_831_ = v___x_846_;
v___y_832_ = v_size_847_;
goto v___jp_829_;
}
else
{
lean_object* v___x_848_; 
v___x_848_ = lean_unsigned_to_nat(0u);
v___y_830_ = v___x_845_;
v___y_831_ = v___x_846_;
v___y_832_ = v___x_848_;
goto v___jp_829_;
}
}
}
}
}
else
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_863_; 
v___x_858_ = lean_nat_add(v___x_797_, v_size_799_);
lean_dec(v_size_799_);
v___x_859_ = lean_nat_add(v___x_858_, v_size_798_);
lean_dec(v___x_858_);
v___x_860_ = lean_nat_add(v___x_797_, v_size_798_);
v___x_861_ = lean_nat_add(v___x_860_, v_size_816_);
lean_dec(v___x_860_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 4, v_r_661_);
lean_ctor_set(v___x_813_, 3, v_r_803_);
lean_ctor_set(v___x_813_, 2, v_v_659_);
lean_ctor_set(v___x_813_, 1, v_k_658_);
lean_ctor_set(v___x_813_, 0, v___x_861_);
v___x_863_ = v___x_813_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v___x_861_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_867_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_867_, 3, v_r_803_);
lean_ctor_set(v_reuseFailAlloc_867_, 4, v_r_661_);
v___x_863_ = v_reuseFailAlloc_867_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
lean_object* v___x_865_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v___x_863_);
lean_ctor_set(v___x_663_, 3, v_l_802_);
lean_ctor_set(v___x_663_, 2, v_v_801_);
lean_ctor_set(v___x_663_, 1, v_k_800_);
lean_ctor_set(v___x_663_, 0, v___x_859_);
v___x_865_ = v___x_663_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v___x_859_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v_k_800_);
lean_ctor_set(v_reuseFailAlloc_866_, 2, v_v_801_);
lean_ctor_set(v_reuseFailAlloc_866_, 3, v_l_802_);
lean_ctor_set(v_reuseFailAlloc_866_, 4, v___x_863_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
}
}
}
}
}
}
else
{
lean_object* v_l_874_; 
v_l_874_ = lean_ctor_get(v_impl_796_, 3);
if (!lean_is_scalar(v_l_874_))
{
lean_object* v_r_875_; lean_object* v_k_876_; lean_object* v_v_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_888_; 
lean_inc_ref(v_l_874_);
v_r_875_ = lean_ctor_get(v_impl_796_, 4);
v_k_876_ = lean_ctor_get(v_impl_796_, 1);
v_v_877_ = lean_ctor_get(v_impl_796_, 2);
v_isSharedCheck_888_ = !lean_is_exclusive(v_impl_796_);
if (v_isSharedCheck_888_ == 0)
{
lean_object* v_unused_889_; lean_object* v_unused_890_; 
v_unused_889_ = lean_ctor_get(v_impl_796_, 3);
lean_dec(v_unused_889_);
v_unused_890_ = lean_ctor_get(v_impl_796_, 0);
lean_dec(v_unused_890_);
v___x_879_ = v_impl_796_;
v_isShared_880_ = v_isSharedCheck_888_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_r_875_);
lean_inc(v_v_877_);
lean_inc(v_k_876_);
lean_dec(v_impl_796_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_888_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_881_; lean_object* v___x_883_; 
v___x_881_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_875_);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 3, v_r_875_);
lean_ctor_set(v___x_879_, 2, v_v_659_);
lean_ctor_set(v___x_879_, 1, v_k_658_);
lean_ctor_set(v___x_879_, 0, v___x_797_);
v___x_883_ = v___x_879_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_887_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_887_, 3, v_r_875_);
lean_ctor_set(v_reuseFailAlloc_887_, 4, v_r_875_);
v___x_883_ = v_reuseFailAlloc_887_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
lean_object* v___x_885_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v___x_883_);
lean_ctor_set(v___x_663_, 3, v_l_874_);
lean_ctor_set(v___x_663_, 2, v_v_877_);
lean_ctor_set(v___x_663_, 1, v_k_876_);
lean_ctor_set(v___x_663_, 0, v___x_881_);
v___x_885_ = v___x_663_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v___x_881_);
lean_ctor_set(v_reuseFailAlloc_886_, 1, v_k_876_);
lean_ctor_set(v_reuseFailAlloc_886_, 2, v_v_877_);
lean_ctor_set(v_reuseFailAlloc_886_, 3, v_l_874_);
lean_ctor_set(v_reuseFailAlloc_886_, 4, v___x_883_);
v___x_885_ = v_reuseFailAlloc_886_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
return v___x_885_;
}
}
}
}
else
{
lean_object* v_r_891_; 
v_r_891_ = lean_ctor_get(v_impl_796_, 4);
lean_inc(v_r_891_);
if (!lean_is_scalar(v_r_891_))
{
lean_object* v_k_892_; lean_object* v_v_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_916_; 
lean_inc(v_l_874_);
v_k_892_ = lean_ctor_get(v_impl_796_, 1);
v_v_893_ = lean_ctor_get(v_impl_796_, 2);
v_isSharedCheck_916_ = !lean_is_exclusive(v_impl_796_);
if (v_isSharedCheck_916_ == 0)
{
lean_object* v_unused_917_; lean_object* v_unused_918_; lean_object* v_unused_919_; 
v_unused_917_ = lean_ctor_get(v_impl_796_, 4);
lean_dec(v_unused_917_);
v_unused_918_ = lean_ctor_get(v_impl_796_, 3);
lean_dec(v_unused_918_);
v_unused_919_ = lean_ctor_get(v_impl_796_, 0);
lean_dec(v_unused_919_);
v___x_895_ = v_impl_796_;
v_isShared_896_ = v_isSharedCheck_916_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_v_893_);
lean_inc(v_k_892_);
lean_dec(v_impl_796_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_916_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v_k_897_; lean_object* v_v_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_912_; 
v_k_897_ = lean_ctor_get(v_r_891_, 1);
v_v_898_ = lean_ctor_get(v_r_891_, 2);
v_isSharedCheck_912_ = !lean_is_exclusive(v_r_891_);
if (v_isSharedCheck_912_ == 0)
{
lean_object* v_unused_913_; lean_object* v_unused_914_; lean_object* v_unused_915_; 
v_unused_913_ = lean_ctor_get(v_r_891_, 4);
lean_dec(v_unused_913_);
v_unused_914_ = lean_ctor_get(v_r_891_, 3);
lean_dec(v_unused_914_);
v_unused_915_ = lean_ctor_get(v_r_891_, 0);
lean_dec(v_unused_915_);
v___x_900_ = v_r_891_;
v_isShared_901_ = v_isSharedCheck_912_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_v_898_);
lean_inc(v_k_897_);
lean_dec(v_r_891_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_912_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_902_; lean_object* v___x_904_; 
v___x_902_ = lean_unsigned_to_nat(3u);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 4, v_l_874_);
lean_ctor_set(v___x_900_, 3, v_l_874_);
lean_ctor_set(v___x_900_, 2, v_v_893_);
lean_ctor_set(v___x_900_, 1, v_k_892_);
lean_ctor_set(v___x_900_, 0, v___x_797_);
v___x_904_ = v___x_900_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v_k_892_);
lean_ctor_set(v_reuseFailAlloc_911_, 2, v_v_893_);
lean_ctor_set(v_reuseFailAlloc_911_, 3, v_l_874_);
lean_ctor_set(v_reuseFailAlloc_911_, 4, v_l_874_);
v___x_904_ = v_reuseFailAlloc_911_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
lean_object* v___x_906_; 
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 4, v_l_874_);
lean_ctor_set(v___x_895_, 2, v_v_659_);
lean_ctor_set(v___x_895_, 1, v_k_658_);
lean_ctor_set(v___x_895_, 0, v___x_797_);
v___x_906_ = v___x_895_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_797_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_910_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_910_, 3, v_l_874_);
lean_ctor_set(v_reuseFailAlloc_910_, 4, v_l_874_);
v___x_906_ = v_reuseFailAlloc_910_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
lean_object* v___x_908_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v___x_906_);
lean_ctor_set(v___x_663_, 3, v___x_904_);
lean_ctor_set(v___x_663_, 2, v_v_898_);
lean_ctor_set(v___x_663_, 1, v_k_897_);
lean_ctor_set(v___x_663_, 0, v___x_902_);
v___x_908_ = v___x_663_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_909_; 
v_reuseFailAlloc_909_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_909_, 0, v___x_902_);
lean_ctor_set(v_reuseFailAlloc_909_, 1, v_k_897_);
lean_ctor_set(v_reuseFailAlloc_909_, 2, v_v_898_);
lean_ctor_set(v_reuseFailAlloc_909_, 3, v___x_904_);
lean_ctor_set(v_reuseFailAlloc_909_, 4, v___x_906_);
v___x_908_ = v_reuseFailAlloc_909_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
return v___x_908_;
}
}
}
}
}
}
else
{
lean_object* v___x_920_; lean_object* v___x_922_; 
v___x_920_ = lean_unsigned_to_nat(2u);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 4, v_r_891_);
lean_ctor_set(v___x_663_, 3, v_impl_796_);
lean_ctor_set(v___x_663_, 0, v___x_920_);
v___x_922_ = v___x_663_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_923_; 
v_reuseFailAlloc_923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_923_, 0, v___x_920_);
lean_ctor_set(v_reuseFailAlloc_923_, 1, v_k_658_);
lean_ctor_set(v_reuseFailAlloc_923_, 2, v_v_659_);
lean_ctor_set(v_reuseFailAlloc_923_, 3, v_impl_796_);
lean_ctor_set(v_reuseFailAlloc_923_, 4, v_r_891_);
v___x_922_ = v_reuseFailAlloc_923_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
return v___x_922_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_925_; lean_object* v___x_926_; 
v___x_925_ = lean_unsigned_to_nat(1u);
v___x_926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_926_, 0, v___x_925_);
lean_ctor_set(v___x_926_, 1, v_k_654_);
lean_ctor_set(v___x_926_, 2, v_v_655_);
lean_ctor_set(v___x_926_, 3, v_t_656_);
lean_ctor_set(v___x_926_, 4, v_t_656_);
return v___x_926_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(lean_object* v_k_927_, lean_object* v_t_928_){
_start:
{
if (!lean_is_scalar(v_t_928_))
{
lean_object* v_k_929_; lean_object* v_l_930_; lean_object* v_r_931_; uint8_t v___x_932_; 
v_k_929_ = lean_ctor_get(v_t_928_, 1);
v_l_930_ = lean_ctor_get(v_t_928_, 3);
v_r_931_ = lean_ctor_get(v_t_928_, 4);
v___x_932_ = lean_nat_dec_lt(v_k_927_, v_k_929_);
if (v___x_932_ == 0)
{
uint8_t v___x_933_; 
v___x_933_ = lean_nat_dec_eq(v_k_927_, v_k_929_);
if (v___x_933_ == 0)
{
v_t_928_ = v_r_931_;
goto _start;
}
else
{
return v___x_933_;
}
}
else
{
v_t_928_ = v_l_930_;
goto _start;
}
}
else
{
uint8_t v___x_936_; 
v___x_936_ = 0;
return v___x_936_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg___boxed(lean_object* v_k_937_, lean_object* v_t_938_){
_start:
{
uint8_t v_res_939_; lean_object* v_r_940_; 
v_res_939_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v_k_937_, v_t_938_);
lean_dec(v_t_938_);
lean_dec(v_k_937_);
v_r_940_ = lean_box(v_res_939_);
return v_r_940_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5(lean_object* v_xs_941_, lean_object* v_v_942_, lean_object* v_i_943_){
_start:
{
lean_object* v___x_944_; uint8_t v___x_945_; 
v___x_944_ = lean_array_get_size(v_xs_941_);
v___x_945_ = lean_nat_dec_lt(v_i_943_, v___x_944_);
if (v___x_945_ == 0)
{
lean_object* v___x_946_; 
lean_dec(v_i_943_);
v___x_946_ = lean_box(0);
return v___x_946_;
}
else
{
lean_object* v___x_947_; uint8_t v___x_948_; 
v___x_947_ = lean_array_fget_borrowed(v_xs_941_, v_i_943_);
v___x_948_ = lean_name_eq(v___x_947_, v_v_942_);
if (v___x_948_ == 0)
{
lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_949_ = lean_unsigned_to_nat(1u);
v___x_950_ = lean_nat_add(v_i_943_, v___x_949_);
lean_dec(v_i_943_);
v_i_943_ = v___x_950_;
goto _start;
}
else
{
lean_object* v___x_952_; 
v___x_952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_952_, 0, v_i_943_);
return v___x_952_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5___boxed(lean_object* v_xs_953_, lean_object* v_v_954_, lean_object* v_i_955_){
_start:
{
lean_object* v_res_956_; 
v_res_956_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5(v_xs_953_, v_v_954_, v_i_955_);
lean_dec(v_v_954_);
lean_dec_ref(v_xs_953_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(lean_object* v_xs_957_, lean_object* v_v_958_){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = lean_unsigned_to_nat(0u);
v___x_960_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4_spec__5(v_xs_957_, v_v_958_, v___x_959_);
return v___x_960_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4___boxed(lean_object* v_xs_961_, lean_object* v_v_962_){
_start:
{
lean_object* v_res_963_; 
v_res_963_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_xs_961_, v_v_962_);
lean_dec(v_v_962_);
lean_dec_ref(v_xs_961_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(uint8_t v_add_964_, lean_object* v_val_965_, lean_object* v_old_x3f_966_){
_start:
{
lean_object* v___y_968_; lean_object* v___y_972_; 
if (!lean_is_scalar(v_old_x3f_966_))
{
lean_object* v_val_980_; 
v_val_980_ = lean_ctor_get(v_old_x3f_966_, 0);
lean_inc(v_val_980_);
lean_dec_ref_known(v_old_x3f_966_, 1);
v___y_972_ = v_val_980_;
goto v___jp_971_;
}
else
{
lean_object* v___x_979_; 
v___x_979_ = lean_box(1);
v___y_972_ = v___x_979_;
goto v___jp_971_;
}
v___jp_967_:
{
if (!lean_is_scalar(v___y_968_))
{
lean_object* v___x_969_; 
v___x_969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_969_, 0, v___y_968_);
return v___x_969_;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = lean_box(0);
return v___x_970_;
}
}
v___jp_971_:
{
if (v_add_964_ == 0)
{
lean_object* v___x_973_; lean_object* v___x_974_; 
v___x_973_ = l_Lean_LocalDecl_index(v_val_965_);
v___x_974_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v___x_973_, v___y_972_);
lean_dec(v___x_973_);
v___y_968_ = v___x_974_;
goto v___jp_967_;
}
else
{
lean_object* v___x_975_; uint8_t v___x_976_; 
v___x_975_ = l_Lean_LocalDecl_index(v_val_965_);
v___x_976_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_975_, v___y_972_);
if (v___x_976_ == 0)
{
lean_object* v___x_977_; lean_object* v___x_978_; 
v___x_977_ = lean_box(0);
v___x_978_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_975_, v___x_977_, v___y_972_);
v___y_968_ = v___x_978_;
goto v___jp_967_;
}
else
{
lean_dec(v___x_975_);
v___y_968_ = v___y_972_;
goto v___jp_967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0___boxed(lean_object* v_add_981_, lean_object* v_val_982_, lean_object* v_old_x3f_983_){
_start:
{
uint8_t v_add_boxed_984_; lean_object* v_res_985_; 
v_add_boxed_984_ = lean_unbox(v_add_981_);
v_res_985_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_boxed_984_, v_val_982_, v_old_x3f_983_);
lean_dec_ref(v_val_982_);
return v_res_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(lean_object* v_x_986_, lean_object* v_x_987_, lean_object* v_x_988_, lean_object* v_x_989_){
_start:
{
lean_object* v_ks_990_; lean_object* v_vs_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1015_; 
v_ks_990_ = lean_ctor_get(v_x_986_, 0);
v_vs_991_ = lean_ctor_get(v_x_986_, 1);
v_isSharedCheck_1015_ = !lean_is_exclusive(v_x_986_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_993_ = v_x_986_;
v_isShared_994_ = v_isSharedCheck_1015_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_vs_991_);
lean_inc(v_ks_990_);
lean_dec(v_x_986_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1015_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; uint8_t v___x_996_; 
v___x_995_ = lean_array_get_size(v_ks_990_);
v___x_996_ = lean_nat_dec_lt(v_x_987_, v___x_995_);
if (v___x_996_ == 0)
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_1000_; 
lean_dec(v_x_987_);
v___x_997_ = lean_array_push(v_ks_990_, v_x_988_);
v___x_998_ = lean_array_push(v_vs_991_, v_x_989_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v___x_998_);
lean_ctor_set(v___x_993_, 0, v___x_997_);
v___x_1000_ = v___x_993_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___x_997_);
lean_ctor_set(v_reuseFailAlloc_1001_, 1, v___x_998_);
v___x_1000_ = v_reuseFailAlloc_1001_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
return v___x_1000_;
}
}
else
{
lean_object* v_k_x27_1002_; uint8_t v___x_1003_; 
v_k_x27_1002_ = lean_array_fget_borrowed(v_ks_990_, v_x_987_);
v___x_1003_ = lean_name_eq(v_x_988_, v_k_x27_1002_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1005_; 
if (v_isShared_994_ == 0)
{
v___x_1005_ = v___x_993_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v_ks_990_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v_vs_991_);
v___x_1005_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = lean_unsigned_to_nat(1u);
v___x_1007_ = lean_nat_add(v_x_987_, v___x_1006_);
lean_dec(v_x_987_);
v_x_986_ = v___x_1005_;
v_x_987_ = v___x_1007_;
goto _start;
}
}
else
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1013_; 
v___x_1010_ = lean_array_fset(v_ks_990_, v_x_987_, v_x_988_);
v___x_1011_ = lean_array_fset(v_vs_991_, v_x_987_, v_x_989_);
lean_dec(v_x_987_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v___x_1011_);
lean_ctor_set(v___x_993_, 0, v___x_1010_);
v___x_1013_ = v___x_993_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v___x_1010_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v___x_1011_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(lean_object* v_n_1016_, lean_object* v_k_1017_, lean_object* v_v_1018_){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
v___x_1019_ = lean_unsigned_to_nat(0u);
v___x_1020_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(v_n_1016_, v___x_1019_, v_k_1017_, v_v_1018_);
return v___x_1020_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(lean_object* v_x_1022_, size_t v_x_1023_, size_t v_x_1024_, lean_object* v_x_1025_, lean_object* v_x_1026_){
_start:
{
if (lean_ptr_tag(v_x_1022_) == 0)
{
lean_object* v_es_1027_; size_t v___x_1028_; size_t v___x_1029_; lean_object* v_j_1030_; lean_object* v___x_1031_; uint8_t v___x_1032_; 
v_es_1027_ = lean_ctor_get(v_x_1022_, 0);
v___x_1028_ = ((size_t)31ULL);
v___x_1029_ = lean_usize_land(v_x_1023_, v___x_1028_);
v_j_1030_ = lean_usize_to_nat(v___x_1029_);
v___x_1031_ = lean_array_get_size(v_es_1027_);
v___x_1032_ = lean_nat_dec_lt(v_j_1030_, v___x_1031_);
if (v___x_1032_ == 0)
{
lean_dec(v_j_1030_);
lean_dec(v_x_1026_);
lean_dec(v_x_1025_);
return v_x_1022_;
}
else
{
lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1072_; 
lean_inc_ref(v_es_1027_);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_x_1022_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v_x_1022_, 0);
lean_dec(v_unused_1073_);
v___x_1034_ = v_x_1022_;
v_isShared_1035_ = v_isSharedCheck_1072_;
goto v_resetjp_1033_;
}
else
{
lean_dec(v_x_1022_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1072_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v_xs_1036_; lean_object* v_v_1037_; lean_object* v___x_1038_; lean_object* v_xs_x27_1039_; lean_object* v___y_1041_; 
v_xs_1036_ = lean_ensure_exclusive_array(v_es_1027_);
v_v_1037_ = lean_array_fget_borrowed(v_xs_1036_, v_j_1030_);
v___x_1038_ = lean_box(0);
v_xs_x27_1039_ = lean_array_fset_exclusive_no_dec(v_xs_1036_, v_j_1030_, v___x_1038_);
switch(lean_obj_tag(v_v_1037_))
{
case 0:
{
lean_object* v_key_1046_; lean_object* v_val_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1057_; 
v_key_1046_ = lean_ctor_get(v_v_1037_, 0);
v_val_1047_ = lean_ctor_get(v_v_1037_, 1);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_v_1037_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1049_ = v_v_1037_;
v_isShared_1050_ = v_isSharedCheck_1057_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_val_1047_);
lean_inc(v_key_1046_);
lean_dec(v_v_1037_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1057_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
uint8_t v___x_1051_; 
v___x_1051_ = lean_name_eq(v_x_1025_, v_key_1046_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
lean_del_object(v___x_1049_);
v___x_1052_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1046_, v_val_1047_, v_x_1025_, v_x_1026_);
v___x_1053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1052_);
v___y_1041_ = v___x_1053_;
goto v___jp_1040_;
}
else
{
lean_object* v___x_1055_; 
lean_dec(v_val_1047_);
lean_dec(v_key_1046_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set(v___x_1049_, 1, v_x_1026_);
lean_ctor_set(v___x_1049_, 0, v_x_1025_);
v___x_1055_ = v___x_1049_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_x_1025_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v_x_1026_);
v___x_1055_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
v___y_1041_ = v___x_1055_;
goto v___jp_1040_;
}
}
}
}
case 1:
{
lean_object* v_node_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1070_; 
v_node_1058_ = lean_ctor_get(v_v_1037_, 0);
v_isSharedCheck_1070_ = !lean_is_exclusive(v_v_1037_);
if (v_isSharedCheck_1070_ == 0)
{
v___x_1060_ = v_v_1037_;
v_isShared_1061_ = v_isSharedCheck_1070_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_node_1058_);
lean_dec(v_v_1037_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1070_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
size_t v___x_1062_; size_t v___x_1063_; size_t v___x_1064_; size_t v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1068_; 
v___x_1062_ = ((size_t)5ULL);
v___x_1063_ = lean_usize_shift_right(v_x_1023_, v___x_1062_);
v___x_1064_ = ((size_t)1ULL);
v___x_1065_ = lean_usize_add(v_x_1024_, v___x_1064_);
v___x_1066_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_node_1058_, v___x_1063_, v___x_1065_, v_x_1025_, v_x_1026_);
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 0, v___x_1066_);
v___x_1068_ = v___x_1060_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v___x_1066_);
v___x_1068_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
v___y_1041_ = v___x_1068_;
goto v___jp_1040_;
}
}
}
case 2:
{
lean_object* v___x_1071_; 
v___x_1071_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1071_, 0, v_x_1025_);
lean_ctor_set(v___x_1071_, 1, v_x_1026_);
v___y_1041_ = v___x_1071_;
goto v___jp_1040_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1040_:
{
lean_object* v___x_1042_; lean_object* v___x_1044_; 
v___x_1042_ = lean_array_fset(v_xs_x27_1039_, v_j_1030_, v___y_1041_);
lean_dec(v_j_1030_);
if (v_isShared_1035_ == 0)
{
lean_ctor_set(v___x_1034_, 0, v___x_1042_);
v___x_1044_ = v___x_1034_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1042_);
v___x_1044_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
return v___x_1044_;
}
}
}
}
}
else
{
lean_object* v_ks_1074_; lean_object* v_vs_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1093_; 
v_ks_1074_ = lean_ctor_get(v_x_1022_, 0);
v_vs_1075_ = lean_ctor_get(v_x_1022_, 1);
v_isSharedCheck_1093_ = !lean_is_exclusive(v_x_1022_);
if (v_isSharedCheck_1093_ == 0)
{
v___x_1077_ = v_x_1022_;
v_isShared_1078_ = v_isSharedCheck_1093_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_vs_1075_);
lean_inc(v_ks_1074_);
lean_dec(v_x_1022_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1093_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1080_; 
if (v_isShared_1078_ == 0)
{
v___x_1080_ = v___x_1077_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1092_; 
v_reuseFailAlloc_1092_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1092_, 0, v_ks_1074_);
lean_ctor_set(v_reuseFailAlloc_1092_, 1, v_vs_1075_);
v___x_1080_ = v_reuseFailAlloc_1092_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
lean_object* v_newNode_1081_; size_t v___x_1082_; uint8_t v___x_1083_; 
v_newNode_1081_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(v___x_1080_, v_x_1025_, v_x_1026_);
v___x_1082_ = ((size_t)7ULL);
v___x_1083_ = lean_usize_dec_le(v___x_1082_, v_x_1024_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1084_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1081_);
v___x_1085_ = lean_unsigned_to_nat(4u);
v___x_1086_ = lean_nat_dec_lt(v___x_1084_, v___x_1085_);
lean_dec(v___x_1084_);
if (v___x_1086_ == 0)
{
lean_object* v_ks_1087_; lean_object* v_vs_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v_ks_1087_ = lean_ctor_get(v_newNode_1081_, 0);
lean_inc_ref(v_ks_1087_);
v_vs_1088_ = lean_ctor_get(v_newNode_1081_, 1);
lean_inc_ref(v_vs_1088_);
lean_dec_ref(v_newNode_1081_);
v___x_1089_ = lean_unsigned_to_nat(0u);
v___x_1090_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0);
v___x_1091_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_x_1024_, v_ks_1087_, v_vs_1088_, v___x_1089_, v___x_1090_);
lean_dec_ref(v_vs_1088_);
lean_dec_ref(v_ks_1087_);
return v___x_1091_;
}
else
{
return v_newNode_1081_;
}
}
else
{
return v_newNode_1081_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(size_t v_depth_1094_, lean_object* v_keys_1095_, lean_object* v_vals_1096_, lean_object* v_i_1097_, lean_object* v_entries_1098_){
_start:
{
lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1099_ = lean_array_get_size(v_keys_1095_);
v___x_1100_ = lean_nat_dec_lt(v_i_1097_, v___x_1099_);
if (v___x_1100_ == 0)
{
lean_dec(v_i_1097_);
return v_entries_1098_;
}
else
{
lean_object* v_k_1101_; lean_object* v_v_1102_; uint64_t v___y_1104_; 
v_k_1101_ = lean_array_fget_borrowed(v_keys_1095_, v_i_1097_);
v_v_1102_ = lean_array_fget_borrowed(v_vals_1096_, v_i_1097_);
if (lean_obj_tag(v_k_1101_) == 0)
{
uint64_t v___x_1115_; 
v___x_1115_ = 1723ULL;
v___y_1104_ = v___x_1115_;
goto v___jp_1103_;
}
else
{
uint64_t v_hash_1116_; 
v_hash_1116_ = lean_ctor_get_uint64(v_k_1101_, sizeof(void*)*2);
v___y_1104_ = v_hash_1116_;
goto v___jp_1103_;
}
v___jp_1103_:
{
size_t v_h_1105_; size_t v___x_1106_; lean_object* v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; size_t v___x_1110_; size_t v_h_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_h_1105_ = lean_uint64_to_usize(v___y_1104_);
v___x_1106_ = ((size_t)5ULL);
v___x_1107_ = lean_unsigned_to_nat(1u);
v___x_1108_ = ((size_t)1ULL);
v___x_1109_ = lean_usize_sub(v_depth_1094_, v___x_1108_);
v___x_1110_ = lean_usize_mul(v___x_1106_, v___x_1109_);
v_h_1111_ = lean_usize_shift_right(v_h_1105_, v___x_1110_);
v___x_1112_ = lean_nat_add(v_i_1097_, v___x_1107_);
lean_dec(v_i_1097_);
lean_inc(v_v_1102_);
lean_inc(v_k_1101_);
v___x_1113_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_entries_1098_, v_h_1111_, v_depth_1094_, v_k_1101_, v_v_1102_);
v_i_1097_ = v___x_1112_;
v_entries_1098_ = v___x_1113_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v_depth_1117_, lean_object* v_keys_1118_, lean_object* v_vals_1119_, lean_object* v_i_1120_, lean_object* v_entries_1121_){
_start:
{
size_t v_depth_boxed_1122_; lean_object* v_res_1123_; 
v_depth_boxed_1122_ = lean_unbox_usize(v_depth_1117_);
lean_dec(v_depth_1117_);
v_res_1123_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_depth_boxed_1122_, v_keys_1118_, v_vals_1119_, v_i_1120_, v_entries_1121_);
lean_dec_ref(v_vals_1119_);
lean_dec_ref(v_keys_1118_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___boxed(lean_object* v_x_1124_, lean_object* v_x_1125_, lean_object* v_x_1126_, lean_object* v_x_1127_, lean_object* v_x_1128_){
_start:
{
size_t v_x_6145__boxed_1129_; size_t v_x_6146__boxed_1130_; lean_object* v_res_1131_; 
v_x_6145__boxed_1129_ = lean_unbox_usize(v_x_1125_);
lean_dec(v_x_1125_);
v_x_6146__boxed_1130_ = lean_unbox_usize(v_x_1126_);
lean_dec(v_x_1126_);
v_res_1131_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_x_1124_, v_x_6145__boxed_1129_, v_x_6146__boxed_1130_, v_x_1127_, v_x_1128_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(uint8_t v_add_1132_, lean_object* v_val_1133_, lean_object* v_x_1134_, size_t v_x_1135_, size_t v_x_1136_, lean_object* v_x_1137_){
_start:
{
if (lean_ptr_tag(v_x_1134_) == 0)
{
lean_object* v_es_1138_; size_t v___x_1139_; size_t v___x_1140_; lean_object* v_j_1141_; lean_object* v___x_1142_; uint8_t v___x_1143_; 
v_es_1138_ = lean_ctor_get(v_x_1134_, 0);
v___x_1139_ = ((size_t)31ULL);
v___x_1140_ = lean_usize_land(v_x_1135_, v___x_1139_);
v_j_1141_ = lean_usize_to_nat(v___x_1140_);
v___x_1142_ = lean_array_get_size(v_es_1138_);
v___x_1143_ = lean_nat_dec_lt(v_j_1141_, v___x_1142_);
if (v___x_1143_ == 0)
{
lean_dec(v_j_1141_);
lean_dec(v_x_1137_);
return v_x_1134_;
}
else
{
lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1212_; 
lean_inc_ref(v_es_1138_);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_x_1134_);
if (v_isSharedCheck_1212_ == 0)
{
lean_object* v_unused_1213_; 
v_unused_1213_ = lean_ctor_get(v_x_1134_, 0);
lean_dec(v_unused_1213_);
v___x_1145_ = v_x_1134_;
v_isShared_1146_ = v_isSharedCheck_1212_;
goto v_resetjp_1144_;
}
else
{
lean_dec(v_x_1134_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1212_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v_xs_1147_; lean_object* v_v_1148_; lean_object* v___x_1149_; lean_object* v_xs_x27_1150_; lean_object* v___y_1152_; 
v_xs_1147_ = lean_ensure_exclusive_array(v_es_1138_);
v_v_1148_ = lean_array_fget_borrowed(v_xs_1147_, v_j_1141_);
v___x_1149_ = lean_box(0);
v_xs_x27_1150_ = lean_array_fset_exclusive_no_dec(v_xs_1147_, v_j_1141_, v___x_1149_);
switch(lean_obj_tag(v_v_1148_))
{
case 0:
{
lean_object* v_key_1157_; lean_object* v_val_1158_; uint8_t v___x_1159_; 
v_key_1157_ = lean_ctor_get(v_v_1148_, 0);
v_val_1158_ = lean_ctor_get(v_v_1148_, 1);
v___x_1159_ = lean_name_eq(v_x_1137_, v_key_1157_);
if (v___x_1159_ == 0)
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1160_ = lean_box(0);
v___x_1161_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1132_, v_val_1133_, v___x_1160_);
if (!lean_is_scalar(v___x_1161_))
{
lean_object* v_val_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1170_; 
lean_inc(v_val_1158_);
lean_inc(v_key_1157_);
lean_dec_ref_known(v_v_1148_, 2);
v_val_1162_ = lean_ctor_get(v___x_1161_, 0);
v_isSharedCheck_1170_ = !lean_is_exclusive(v___x_1161_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1164_ = v___x_1161_;
v_isShared_1165_ = v_isSharedCheck_1170_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_val_1162_);
lean_dec(v___x_1161_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1170_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v___x_1166_; lean_object* v___x_1168_; 
v___x_1166_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1157_, v_val_1158_, v_x_1137_, v_val_1162_);
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 0, v___x_1166_);
v___x_1168_ = v___x_1164_;
goto v_reusejp_1167_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v___x_1166_);
v___x_1168_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1167_;
}
v_reusejp_1167_:
{
v___y_1152_ = v___x_1168_;
goto v___jp_1151_;
}
}
}
else
{
lean_dec(v_x_1137_);
v___y_1152_ = v_v_1148_;
goto v___jp_1151_;
}
}
else
{
lean_object* v___x_1172_; uint8_t v_isShared_1173_; uint8_t v_isSharedCheck_1181_; 
lean_inc(v_val_1158_);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_v_1148_);
if (v_isSharedCheck_1181_ == 0)
{
lean_object* v_unused_1182_; lean_object* v_unused_1183_; 
v_unused_1182_ = lean_ctor_get(v_v_1148_, 1);
lean_dec(v_unused_1182_);
v_unused_1183_ = lean_ctor_get(v_v_1148_, 0);
lean_dec(v_unused_1183_);
v___x_1172_ = v_v_1148_;
v_isShared_1173_ = v_isSharedCheck_1181_;
goto v_resetjp_1171_;
}
else
{
lean_dec(v_v_1148_);
v___x_1172_ = lean_box(0);
v_isShared_1173_ = v_isSharedCheck_1181_;
goto v_resetjp_1171_;
}
v_resetjp_1171_:
{
lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1174_, 0, v_val_1158_);
v___x_1175_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1132_, v_val_1133_, v___x_1174_);
if (!lean_is_scalar(v___x_1175_))
{
lean_object* v_val_1177_; lean_object* v___x_1179_; 
v_val_1177_ = lean_ctor_get(v___x_1175_, 0);
lean_inc(v_val_1177_);
lean_dec_ref_known(v___x_1175_, 1);
if (v_isShared_1173_ == 0)
{
lean_ctor_set(v___x_1172_, 1, v_val_1177_);
lean_ctor_set(v___x_1172_, 0, v_x_1137_);
v___x_1179_ = v___x_1172_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v_x_1137_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v_val_1177_);
v___x_1179_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
v___y_1152_ = v___x_1179_;
goto v___jp_1151_;
}
}
else
{
lean_object* v___x_1176_; 
lean_del_object(v___x_1172_);
lean_dec(v_x_1137_);
v___x_1176_ = lean_box(2);
v___y_1152_ = v___x_1176_;
goto v___jp_1151_;
}
}
}
}
case 1:
{
lean_object* v_node_1184_; lean_object* v___x_1186_; uint8_t v_isShared_1187_; uint8_t v_isSharedCheck_1207_; 
v_node_1184_ = lean_ctor_get(v_v_1148_, 0);
v_isSharedCheck_1207_ = !lean_is_exclusive(v_v_1148_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1186_ = v_v_1148_;
v_isShared_1187_ = v_isSharedCheck_1207_;
goto v_resetjp_1185_;
}
else
{
lean_inc(v_node_1184_);
lean_dec(v_v_1148_);
v___x_1186_ = lean_box(0);
v_isShared_1187_ = v_isSharedCheck_1207_;
goto v_resetjp_1185_;
}
v_resetjp_1185_:
{
size_t v___x_1188_; size_t v___x_1189_; size_t v___x_1190_; size_t v___x_1191_; lean_object* v_newNode_1192_; lean_object* v___x_1193_; 
v___x_1188_ = ((size_t)5ULL);
v___x_1189_ = lean_usize_shift_right(v_x_1135_, v___x_1188_);
v___x_1190_ = ((size_t)1ULL);
v___x_1191_ = lean_usize_add(v_x_1136_, v___x_1190_);
v_newNode_1192_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_1132_, v_val_1133_, v_node_1184_, v___x_1189_, v___x_1191_, v_x_1137_);
lean_inc_ref(v_newNode_1192_);
v___x_1193_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1192_);
if (!lean_is_scalar(v___x_1193_))
{
lean_object* v_val_1197_; lean_object* v_fst_1198_; lean_object* v_snd_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1206_; 
lean_dec_ref(v_newNode_1192_);
lean_del_object(v___x_1186_);
v_val_1197_ = lean_ctor_get(v___x_1193_, 0);
lean_inc(v_val_1197_);
lean_dec_ref_known(v___x_1193_, 1);
v_fst_1198_ = lean_ctor_get(v_val_1197_, 0);
v_snd_1199_ = lean_ctor_get(v_val_1197_, 1);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_val_1197_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1201_ = v_val_1197_;
v_isShared_1202_ = v_isSharedCheck_1206_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_snd_1199_);
lean_inc(v_fst_1198_);
lean_dec(v_val_1197_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1206_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v___x_1204_; 
if (v_isShared_1202_ == 0)
{
v___x_1204_ = v___x_1201_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v_fst_1198_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v_snd_1199_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
v___y_1152_ = v___x_1204_;
goto v___jp_1151_;
}
}
}
else
{
lean_object* v___x_1195_; 
if (v_isShared_1187_ == 0)
{
lean_ctor_set(v___x_1186_, 0, v_newNode_1192_);
v___x_1195_ = v___x_1186_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_newNode_1192_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
v___y_1152_ = v___x_1195_;
goto v___jp_1151_;
}
}
}
}
case 2:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_box(0);
v___x_1209_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1132_, v_val_1133_, v___x_1208_);
if (!lean_is_scalar(v___x_1209_))
{
lean_object* v_val_1210_; lean_object* v___x_1211_; 
v_val_1210_ = lean_ctor_get(v___x_1209_, 0);
lean_inc(v_val_1210_);
lean_dec_ref_known(v___x_1209_, 1);
v___x_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1211_, 0, v_x_1137_);
lean_ctor_set(v___x_1211_, 1, v_val_1210_);
v___y_1152_ = v___x_1211_;
goto v___jp_1151_;
}
else
{
lean_dec(v_x_1137_);
v___y_1152_ = v_v_1148_;
goto v___jp_1151_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1151_:
{
lean_object* v___x_1153_; lean_object* v___x_1155_; 
v___x_1153_ = lean_array_fset(v_xs_x27_1150_, v_j_1141_, v___y_1152_);
lean_dec(v_j_1141_);
if (v_isShared_1146_ == 0)
{
lean_ctor_set(v___x_1145_, 0, v___x_1153_);
v___x_1155_ = v___x_1145_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v___x_1153_);
v___x_1155_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
return v___x_1155_;
}
}
}
}
}
else
{
lean_object* v_ks_1214_; lean_object* v_vs_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1248_; 
v_ks_1214_ = lean_ctor_get(v_x_1134_, 0);
v_vs_1215_ = lean_ctor_get(v_x_1134_, 1);
v_isSharedCheck_1248_ = !lean_is_exclusive(v_x_1134_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_1217_ = v_x_1134_;
v_isShared_1218_ = v_isSharedCheck_1248_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_vs_1215_);
lean_inc(v_ks_1214_);
lean_dec(v_x_1134_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1248_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1219_; 
v___x_1219_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_ks_1214_, v_x_1137_);
if (!lean_is_scalar(v___x_1219_))
{
lean_object* v_val_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1247_; 
v_val_1227_ = lean_ctor_get(v___x_1219_, 0);
v_isSharedCheck_1247_ = !lean_is_exclusive(v___x_1219_);
if (v_isSharedCheck_1247_ == 0)
{
v___x_1229_ = v___x_1219_;
v_isShared_1230_ = v_isSharedCheck_1247_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_val_1227_);
lean_dec(v___x_1219_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1247_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v_v_x27_1231_; lean_object* v_keys_1232_; lean_object* v_vals_1233_; lean_object* v___x_1235_; 
v_v_x27_1231_ = lean_array_fget(v_vs_1215_, v_val_1227_);
lean_inc(v_val_1227_);
v_keys_1232_ = l_Array_eraseIdx___redArg(v_ks_1214_, v_val_1227_);
v_vals_1233_ = l_Array_eraseIdx___redArg(v_vs_1215_, v_val_1227_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v_v_x27_1231_);
v___x_1235_ = v___x_1229_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_v_x27_1231_);
v___x_1235_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
lean_object* v___x_1236_; 
v___x_1236_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1132_, v_val_1133_, v___x_1235_);
if (!lean_is_scalar(v___x_1236_))
{
lean_object* v_val_1240_; lean_object* v_keys_1241_; lean_object* v_vals_1242_; lean_object* v___x_1244_; 
v_val_1240_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_val_1240_);
lean_dec_ref_known(v___x_1236_, 1);
v_keys_1241_ = lean_array_push(v_keys_1232_, v_x_1137_);
v_vals_1242_ = lean_array_push(v_vals_1233_, v_val_1240_);
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 1, v_vals_1242_);
lean_ctor_set(v___x_1217_, 0, v_keys_1241_);
v___x_1244_ = v___x_1217_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1245_; 
v_reuseFailAlloc_1245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1245_, 0, v_keys_1241_);
lean_ctor_set(v_reuseFailAlloc_1245_, 1, v_vals_1242_);
v___x_1244_ = v_reuseFailAlloc_1245_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
return v___x_1244_;
}
}
else
{
lean_object* v___x_1238_; 
lean_dec(v_x_1137_);
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 1, v_vals_1233_);
lean_ctor_set(v___x_1217_, 0, v_keys_1232_);
v___x_1238_ = v___x_1217_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_keys_1232_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_vals_1233_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
return v___x_1238_;
}
}
}
}
}
else
{
lean_object* v___x_1221_; 
if (v_isShared_1218_ == 0)
{
v___x_1221_ = v___x_1217_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1226_; 
v_reuseFailAlloc_1226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1226_, 0, v_ks_1214_);
lean_ctor_set(v_reuseFailAlloc_1226_, 1, v_vs_1215_);
v___x_1221_ = v_reuseFailAlloc_1226_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1222_ = lean_box(0);
v___x_1223_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1132_, v_val_1133_, v___x_1222_);
if (!lean_is_scalar(v___x_1223_))
{
lean_object* v_val_1224_; lean_object* v___x_1225_; 
v_val_1224_ = lean_ctor_get(v___x_1223_, 0);
lean_inc(v_val_1224_);
lean_dec_ref_known(v___x_1223_, 1);
v___x_1225_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v___x_1221_, v_x_1135_, v_x_1136_, v_x_1137_, v_val_1224_);
return v___x_1225_;
}
else
{
lean_dec(v_x_1137_);
return v___x_1221_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3___boxed(lean_object* v_add_1249_, lean_object* v_val_1250_, lean_object* v_x_1251_, lean_object* v_x_1252_, lean_object* v_x_1253_, lean_object* v_x_1254_){
_start:
{
uint8_t v_add_boxed_1255_; size_t v_x_6302__boxed_1256_; size_t v_x_6303__boxed_1257_; lean_object* v_res_1258_; 
v_add_boxed_1255_ = lean_unbox(v_add_1249_);
v_x_6302__boxed_1256_ = lean_unbox_usize(v_x_1252_);
lean_dec(v_x_1252_);
v_x_6303__boxed_1257_ = lean_unbox_usize(v_x_1253_);
lean_dec(v_x_1253_);
v_res_1258_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_boxed_1255_, v_val_1250_, v_x_1251_, v_x_6302__boxed_1256_, v_x_6303__boxed_1257_, v_x_1254_);
lean_dec_ref(v_val_1250_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(uint8_t v_add_1259_, lean_object* v_val_1260_, lean_object* v_x_1261_, size_t v_x_1262_, size_t v_x_1263_, lean_object* v_x_1264_){
_start:
{
if (lean_ptr_tag(v_x_1261_) == 0)
{
lean_object* v_es_1265_; size_t v___x_1266_; size_t v___x_1267_; lean_object* v_j_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; 
v_es_1265_ = lean_ctor_get(v_x_1261_, 0);
v___x_1266_ = ((size_t)31ULL);
v___x_1267_ = lean_usize_land(v_x_1262_, v___x_1266_);
v_j_1268_ = lean_usize_to_nat(v___x_1267_);
v___x_1269_ = lean_array_get_size(v_es_1265_);
v___x_1270_ = lean_nat_dec_lt(v_j_1268_, v___x_1269_);
if (v___x_1270_ == 0)
{
lean_dec(v_j_1268_);
lean_dec(v_x_1264_);
return v_x_1261_;
}
else
{
lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1339_; 
lean_inc_ref(v_es_1265_);
v_isSharedCheck_1339_ = !lean_is_exclusive(v_x_1261_);
if (v_isSharedCheck_1339_ == 0)
{
lean_object* v_unused_1340_; 
v_unused_1340_ = lean_ctor_get(v_x_1261_, 0);
lean_dec(v_unused_1340_);
v___x_1272_ = v_x_1261_;
v_isShared_1273_ = v_isSharedCheck_1339_;
goto v_resetjp_1271_;
}
else
{
lean_dec(v_x_1261_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1339_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v_xs_1274_; lean_object* v_v_1275_; lean_object* v___x_1276_; lean_object* v_xs_x27_1277_; lean_object* v___y_1279_; 
v_xs_1274_ = lean_ensure_exclusive_array(v_es_1265_);
v_v_1275_ = lean_array_fget_borrowed(v_xs_1274_, v_j_1268_);
v___x_1276_ = lean_box(0);
v_xs_x27_1277_ = lean_array_fset_exclusive_no_dec(v_xs_1274_, v_j_1268_, v___x_1276_);
switch(lean_obj_tag(v_v_1275_))
{
case 0:
{
lean_object* v_key_1284_; lean_object* v_val_1285_; uint8_t v___x_1286_; 
v_key_1284_ = lean_ctor_get(v_v_1275_, 0);
v_val_1285_ = lean_ctor_get(v_v_1275_, 1);
v___x_1286_ = lean_name_eq(v_x_1264_, v_key_1284_);
if (v___x_1286_ == 0)
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = lean_box(0);
v___x_1288_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1259_, v_val_1260_, v___x_1287_);
if (!lean_is_scalar(v___x_1288_))
{
lean_object* v_val_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1297_; 
lean_inc(v_val_1285_);
lean_inc(v_key_1284_);
lean_dec_ref_known(v_v_1275_, 2);
v_val_1289_ = lean_ctor_get(v___x_1288_, 0);
v_isSharedCheck_1297_ = !lean_is_exclusive(v___x_1288_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1291_ = v___x_1288_;
v_isShared_1292_ = v_isSharedCheck_1297_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_val_1289_);
lean_dec(v___x_1288_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1297_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___x_1293_; lean_object* v___x_1295_; 
v___x_1293_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1284_, v_val_1285_, v_x_1264_, v_val_1289_);
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 0, v___x_1293_);
v___x_1295_ = v___x_1291_;
goto v_reusejp_1294_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v___x_1293_);
v___x_1295_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1294_;
}
v_reusejp_1294_:
{
v___y_1279_ = v___x_1295_;
goto v___jp_1278_;
}
}
}
else
{
lean_dec(v_x_1264_);
v___y_1279_ = v_v_1275_;
goto v___jp_1278_;
}
}
else
{
lean_object* v___x_1299_; uint8_t v_isShared_1300_; uint8_t v_isSharedCheck_1308_; 
lean_inc(v_val_1285_);
v_isSharedCheck_1308_ = !lean_is_exclusive(v_v_1275_);
if (v_isSharedCheck_1308_ == 0)
{
lean_object* v_unused_1309_; lean_object* v_unused_1310_; 
v_unused_1309_ = lean_ctor_get(v_v_1275_, 1);
lean_dec(v_unused_1309_);
v_unused_1310_ = lean_ctor_get(v_v_1275_, 0);
lean_dec(v_unused_1310_);
v___x_1299_ = v_v_1275_;
v_isShared_1300_ = v_isSharedCheck_1308_;
goto v_resetjp_1298_;
}
else
{
lean_dec(v_v_1275_);
v___x_1299_ = lean_box(0);
v_isShared_1300_ = v_isSharedCheck_1308_;
goto v_resetjp_1298_;
}
v_resetjp_1298_:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1301_, 0, v_val_1285_);
v___x_1302_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1259_, v_val_1260_, v___x_1301_);
if (!lean_is_scalar(v___x_1302_))
{
lean_object* v_val_1304_; lean_object* v___x_1306_; 
v_val_1304_ = lean_ctor_get(v___x_1302_, 0);
lean_inc(v_val_1304_);
lean_dec_ref_known(v___x_1302_, 1);
if (v_isShared_1300_ == 0)
{
lean_ctor_set(v___x_1299_, 1, v_val_1304_);
lean_ctor_set(v___x_1299_, 0, v_x_1264_);
v___x_1306_ = v___x_1299_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_x_1264_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_val_1304_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
v___y_1279_ = v___x_1306_;
goto v___jp_1278_;
}
}
else
{
lean_object* v___x_1303_; 
lean_del_object(v___x_1299_);
lean_dec(v_x_1264_);
v___x_1303_ = lean_box(2);
v___y_1279_ = v___x_1303_;
goto v___jp_1278_;
}
}
}
}
case 1:
{
lean_object* v_node_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1334_; 
v_node_1311_ = lean_ctor_get(v_v_1275_, 0);
v_isSharedCheck_1334_ = !lean_is_exclusive(v_v_1275_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1313_ = v_v_1275_;
v_isShared_1314_ = v_isSharedCheck_1334_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_node_1311_);
lean_dec(v_v_1275_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1334_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
size_t v___x_1315_; size_t v___x_1316_; size_t v___x_1317_; size_t v___x_1318_; lean_object* v_newNode_1319_; lean_object* v___x_1320_; 
v___x_1315_ = ((size_t)5ULL);
v___x_1316_ = lean_usize_shift_right(v_x_1262_, v___x_1315_);
v___x_1317_ = ((size_t)1ULL);
v___x_1318_ = lean_usize_add(v_x_1263_, v___x_1317_);
v_newNode_1319_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_1259_, v_val_1260_, v_node_1311_, v___x_1316_, v___x_1318_, v_x_1264_);
lean_inc_ref(v_newNode_1319_);
v___x_1320_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1319_);
if (!lean_is_scalar(v___x_1320_))
{
lean_object* v_val_1324_; lean_object* v_fst_1325_; lean_object* v_snd_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1333_; 
lean_dec_ref(v_newNode_1319_);
lean_del_object(v___x_1313_);
v_val_1324_ = lean_ctor_get(v___x_1320_, 0);
lean_inc(v_val_1324_);
lean_dec_ref_known(v___x_1320_, 1);
v_fst_1325_ = lean_ctor_get(v_val_1324_, 0);
v_snd_1326_ = lean_ctor_get(v_val_1324_, 1);
v_isSharedCheck_1333_ = !lean_is_exclusive(v_val_1324_);
if (v_isSharedCheck_1333_ == 0)
{
v___x_1328_ = v_val_1324_;
v_isShared_1329_ = v_isSharedCheck_1333_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_snd_1326_);
lean_inc(v_fst_1325_);
lean_dec(v_val_1324_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1333_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1331_; 
if (v_isShared_1329_ == 0)
{
v___x_1331_ = v___x_1328_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1332_; 
v_reuseFailAlloc_1332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1332_, 0, v_fst_1325_);
lean_ctor_set(v_reuseFailAlloc_1332_, 1, v_snd_1326_);
v___x_1331_ = v_reuseFailAlloc_1332_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
v___y_1279_ = v___x_1331_;
goto v___jp_1278_;
}
}
}
else
{
lean_object* v___x_1322_; 
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 0, v_newNode_1319_);
v___x_1322_ = v___x_1313_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_newNode_1319_);
v___x_1322_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
v___y_1279_ = v___x_1322_;
goto v___jp_1278_;
}
}
}
}
case 2:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = lean_box(0);
v___x_1336_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1259_, v_val_1260_, v___x_1335_);
if (!lean_is_scalar(v___x_1336_))
{
lean_object* v_val_1337_; lean_object* v___x_1338_; 
v_val_1337_ = lean_ctor_get(v___x_1336_, 0);
lean_inc(v_val_1337_);
lean_dec_ref_known(v___x_1336_, 1);
v___x_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1338_, 0, v_x_1264_);
lean_ctor_set(v___x_1338_, 1, v_val_1337_);
v___y_1279_ = v___x_1338_;
goto v___jp_1278_;
}
else
{
lean_dec(v_x_1264_);
v___y_1279_ = v_v_1275_;
goto v___jp_1278_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1278_:
{
lean_object* v___x_1280_; lean_object* v___x_1282_; 
v___x_1280_ = lean_array_fset(v_xs_x27_1277_, v_j_1268_, v___y_1279_);
lean_dec(v_j_1268_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v___x_1280_);
v___x_1282_ = v___x_1272_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v___x_1280_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
return v___x_1282_;
}
}
}
}
}
else
{
lean_object* v_ks_1341_; lean_object* v_vs_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1375_; 
v_ks_1341_ = lean_ctor_get(v_x_1261_, 0);
v_vs_1342_ = lean_ctor_get(v_x_1261_, 1);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_x_1261_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1344_ = v_x_1261_;
v_isShared_1345_ = v_isSharedCheck_1375_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_vs_1342_);
lean_inc(v_ks_1341_);
lean_dec(v_x_1261_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1375_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_ks_1341_, v_x_1264_);
if (!lean_is_scalar(v___x_1346_))
{
lean_object* v_val_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1374_; 
v_val_1354_ = lean_ctor_get(v___x_1346_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1346_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1356_ = v___x_1346_;
v_isShared_1357_ = v_isSharedCheck_1374_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_val_1354_);
lean_dec(v___x_1346_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1374_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v_v_x27_1358_; lean_object* v_keys_1359_; lean_object* v_vals_1360_; lean_object* v___x_1362_; 
v_v_x27_1358_ = lean_array_fget(v_vs_1342_, v_val_1354_);
lean_inc(v_val_1354_);
v_keys_1359_ = l_Array_eraseIdx___redArg(v_ks_1341_, v_val_1354_);
v_vals_1360_ = l_Array_eraseIdx___redArg(v_vs_1342_, v_val_1354_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v_v_x27_1358_);
v___x_1362_ = v___x_1356_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_v_x27_1358_);
v___x_1362_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
lean_object* v___x_1363_; 
v___x_1363_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1259_, v_val_1260_, v___x_1362_);
if (!lean_is_scalar(v___x_1363_))
{
lean_object* v_val_1367_; lean_object* v_keys_1368_; lean_object* v_vals_1369_; lean_object* v___x_1371_; 
v_val_1367_ = lean_ctor_get(v___x_1363_, 0);
lean_inc(v_val_1367_);
lean_dec_ref_known(v___x_1363_, 1);
v_keys_1368_ = lean_array_push(v_keys_1359_, v_x_1264_);
v_vals_1369_ = lean_array_push(v_vals_1360_, v_val_1367_);
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 1, v_vals_1369_);
lean_ctor_set(v___x_1344_, 0, v_keys_1368_);
v___x_1371_ = v___x_1344_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_keys_1368_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_vals_1369_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
else
{
lean_object* v___x_1365_; 
lean_dec(v_x_1264_);
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 1, v_vals_1360_);
lean_ctor_set(v___x_1344_, 0, v_keys_1359_);
v___x_1365_ = v___x_1344_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v_keys_1359_);
lean_ctor_set(v_reuseFailAlloc_1366_, 1, v_vals_1360_);
v___x_1365_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
return v___x_1365_;
}
}
}
}
}
else
{
lean_object* v___x_1348_; 
if (v_isShared_1345_ == 0)
{
v___x_1348_ = v___x_1344_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_ks_1341_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v_vs_1342_);
v___x_1348_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1349_ = lean_box(0);
v___x_1350_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1259_, v_val_1260_, v___x_1349_);
if (!lean_is_scalar(v___x_1350_))
{
lean_object* v_val_1351_; lean_object* v___x_1352_; 
v_val_1351_ = lean_ctor_get(v___x_1350_, 0);
lean_inc(v_val_1351_);
lean_dec_ref_known(v___x_1350_, 1);
v___x_1352_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v___x_1348_, v_x_1262_, v_x_1263_, v_x_1264_, v_val_1351_);
return v___x_1352_;
}
else
{
lean_dec(v_x_1264_);
return v___x_1348_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___boxed(lean_object* v_add_1376_, lean_object* v_val_1377_, lean_object* v_x_1378_, lean_object* v_x_1379_, lean_object* v_x_1380_, lean_object* v_x_1381_){
_start:
{
uint8_t v_add_boxed_1382_; size_t v_x_6521__boxed_1383_; size_t v_x_6522__boxed_1384_; lean_object* v_res_1385_; 
v_add_boxed_1382_ = lean_unbox(v_add_1376_);
v_x_6521__boxed_1383_ = lean_unbox_usize(v_x_1379_);
lean_dec(v_x_1379_);
v_x_6522__boxed_1384_ = lean_unbox_usize(v_x_1380_);
lean_dec(v_x_1380_);
v_res_1385_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(v_add_boxed_1382_, v_val_1377_, v_x_1378_, v_x_6521__boxed_1383_, v_x_6522__boxed_1384_, v_x_1381_);
lean_dec_ref(v_val_1377_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(uint8_t v_add_1386_, lean_object* v_idx_1387_, lean_object* v_decl_x3f_1388_){
_start:
{
if (lean_obj_tag(v_decl_x3f_1388_) == 1)
{
lean_object* v_val_1389_; uint8_t v___x_1390_; 
v_val_1389_ = lean_ctor_get(v_decl_x3f_1388_, 0);
v___x_1390_ = l_Lean_LocalDecl_isAuxDecl(v_val_1389_);
if (v___x_1390_ == 0)
{
lean_object* v_root_1391_; size_t v_shift_1392_; lean_object* v_ordinary_1393_; lean_object* v_aux_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1409_; 
v_root_1391_ = lean_ctor_get(v_idx_1387_, 0);
v_shift_1392_ = lean_ctor_get_usize(v_idx_1387_, 3);
v_ordinary_1393_ = lean_ctor_get(v_idx_1387_, 1);
v_aux_1394_ = lean_ctor_get(v_idx_1387_, 2);
v_isSharedCheck_1409_ = !lean_is_exclusive(v_idx_1387_);
if (v_isSharedCheck_1409_ == 0)
{
v___x_1396_ = v_idx_1387_;
v_isShared_1397_ = v_isSharedCheck_1409_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_aux_1394_);
lean_inc(v_ordinary_1393_);
lean_inc(v_root_1391_);
lean_dec(v_idx_1387_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1409_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; uint64_t v___y_1400_; 
v___x_1398_ = l_Lean_LocalDecl_userName(v_val_1389_);
if (lean_obj_tag(v___x_1398_) == 0)
{
uint64_t v___x_1407_; 
v___x_1407_ = 1723ULL;
v___y_1400_ = v___x_1407_;
goto v___jp_1399_;
}
else
{
uint64_t v_hash_1408_; 
v_hash_1408_ = lean_ctor_get_uint64(v___x_1398_, sizeof(void*)*2);
v___y_1400_ = v_hash_1408_;
goto v___jp_1399_;
}
v___jp_1399_:
{
size_t v_h_1401_; size_t v___x_1402_; lean_object* v_ordinary_1403_; lean_object* v___x_1405_; 
v_h_1401_ = lean_uint64_to_usize(v___y_1400_);
v___x_1402_ = ((size_t)1ULL);
v_ordinary_1403_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(v_add_1386_, v_val_1389_, v_ordinary_1393_, v_h_1401_, v___x_1402_, v___x_1398_);
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 1, v_ordinary_1403_);
v___x_1405_ = v___x_1396_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_root_1391_);
lean_ctor_set(v_reuseFailAlloc_1406_, 1, v_ordinary_1403_);
lean_ctor_set(v_reuseFailAlloc_1406_, 2, v_aux_1394_);
lean_ctor_set_usize(v_reuseFailAlloc_1406_, 3, v_shift_1392_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
}
}
else
{
if (v_add_1386_ == 0)
{
lean_object* v_root_1410_; size_t v_shift_1411_; lean_object* v_ordinary_1412_; lean_object* v_aux_1413_; lean_object* v___x_1415_; uint8_t v_isShared_1416_; uint8_t v_isSharedCheck_1422_; 
v_root_1410_ = lean_ctor_get(v_idx_1387_, 0);
v_shift_1411_ = lean_ctor_get_usize(v_idx_1387_, 3);
v_ordinary_1412_ = lean_ctor_get(v_idx_1387_, 1);
v_aux_1413_ = lean_ctor_get(v_idx_1387_, 2);
v_isSharedCheck_1422_ = !lean_is_exclusive(v_idx_1387_);
if (v_isSharedCheck_1422_ == 0)
{
v___x_1415_ = v_idx_1387_;
v_isShared_1416_ = v_isSharedCheck_1422_;
goto v_resetjp_1414_;
}
else
{
lean_inc(v_aux_1413_);
lean_inc(v_ordinary_1412_);
lean_inc(v_root_1410_);
lean_dec(v_idx_1387_);
v___x_1415_ = lean_box(0);
v_isShared_1416_ = v_isSharedCheck_1422_;
goto v_resetjp_1414_;
}
v_resetjp_1414_:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1420_; 
v___x_1417_ = l_Lean_LocalDecl_index(v_val_1389_);
v___x_1418_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v___x_1417_, v_aux_1413_);
lean_dec(v___x_1417_);
if (v_isShared_1416_ == 0)
{
lean_ctor_set(v___x_1415_, 2, v___x_1418_);
v___x_1420_ = v___x_1415_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v_root_1410_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v_ordinary_1412_);
lean_ctor_set(v_reuseFailAlloc_1421_, 2, v___x_1418_);
lean_ctor_set_usize(v_reuseFailAlloc_1421_, 3, v_shift_1411_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
}
else
{
lean_object* v_root_1423_; size_t v_shift_1424_; lean_object* v_ordinary_1425_; lean_object* v_aux_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v_root_1423_ = lean_ctor_get(v_idx_1387_, 0);
v_shift_1424_ = lean_ctor_get_usize(v_idx_1387_, 3);
v_ordinary_1425_ = lean_ctor_get(v_idx_1387_, 1);
v_aux_1426_ = lean_ctor_get(v_idx_1387_, 2);
v___x_1427_ = l_Lean_LocalDecl_index(v_val_1389_);
v___x_1428_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_1427_, v_aux_1426_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1437_; 
lean_inc(v_aux_1426_);
lean_inc_ref(v_ordinary_1425_);
lean_inc_ref(v_root_1423_);
v_isSharedCheck_1437_ = !lean_is_exclusive(v_idx_1387_);
if (v_isSharedCheck_1437_ == 0)
{
lean_object* v_unused_1438_; lean_object* v_unused_1439_; lean_object* v_unused_1440_; 
v_unused_1438_ = lean_ctor_get(v_idx_1387_, 2);
lean_dec(v_unused_1438_);
v_unused_1439_ = lean_ctor_get(v_idx_1387_, 1);
lean_dec(v_unused_1439_);
v_unused_1440_ = lean_ctor_get(v_idx_1387_, 0);
lean_dec(v_unused_1440_);
v___x_1430_ = v_idx_1387_;
v_isShared_1431_ = v_isSharedCheck_1437_;
goto v_resetjp_1429_;
}
else
{
lean_dec(v_idx_1387_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1437_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1435_; 
v___x_1432_ = lean_box(0);
v___x_1433_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_1427_, v___x_1432_, v_aux_1426_);
if (v_isShared_1431_ == 0)
{
lean_ctor_set(v___x_1430_, 2, v___x_1433_);
v___x_1435_ = v___x_1430_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_root_1423_);
lean_ctor_set(v_reuseFailAlloc_1436_, 1, v_ordinary_1425_);
lean_ctor_set(v_reuseFailAlloc_1436_, 2, v___x_1433_);
lean_ctor_set_usize(v_reuseFailAlloc_1436_, 3, v_shift_1424_);
v___x_1435_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
return v___x_1435_;
}
}
}
else
{
lean_dec(v___x_1427_);
return v_idx_1387_;
}
}
}
}
else
{
return v_idx_1387_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl___boxed(lean_object* v_add_1441_, lean_object* v_idx_1442_, lean_object* v_decl_x3f_1443_){
_start:
{
uint8_t v_add_boxed_1444_; lean_object* v_res_1445_; 
v_add_boxed_1444_ = lean_unbox(v_add_1441_);
v_res_1445_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(v_add_boxed_1444_, v_idx_1442_, v_decl_x3f_1443_);
lean_dec(v_decl_x3f_1443_);
return v_res_1445_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0(lean_object* v_00_u03b2_1446_, lean_object* v_k_1447_, lean_object* v_t_1448_, lean_object* v_h_1449_){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_1447_, v_t_1448_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___boxed(lean_object* v_00_u03b2_1451_, lean_object* v_k_1452_, lean_object* v_t_1453_, lean_object* v_h_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0(v_00_u03b2_1451_, v_k_1452_, v_t_1453_, v_h_1454_);
lean_dec(v_k_1452_);
return v_res_1455_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1(lean_object* v_00_u03b2_1456_, lean_object* v_k_1457_, lean_object* v_t_1458_){
_start:
{
uint8_t v___x_1459_; 
v___x_1459_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v_k_1457_, v_t_1458_);
return v___x_1459_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___boxed(lean_object* v_00_u03b2_1460_, lean_object* v_k_1461_, lean_object* v_t_1462_){
_start:
{
uint8_t v_res_1463_; lean_object* v_r_1464_; 
v_res_1463_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1(v_00_u03b2_1460_, v_k_1461_, v_t_1462_);
lean_dec(v_t_1462_);
lean_dec(v_k_1461_);
v_r_1464_ = lean_box(v_res_1463_);
return v_r_1464_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2(lean_object* v_00_u03b2_1465_, lean_object* v_k_1466_, lean_object* v_v_1467_, lean_object* v_t_1468_, lean_object* v_hl_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v_k_1466_, v_v_1467_, v_t_1468_);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5(lean_object* v_00_u03b2_1471_, lean_object* v_x_1472_, size_t v_x_1473_, size_t v_x_1474_, lean_object* v_x_1475_, lean_object* v_x_1476_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_x_1472_, v_x_1473_, v_x_1474_, v_x_1475_, v_x_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___boxed(lean_object* v_00_u03b2_1478_, lean_object* v_x_1479_, lean_object* v_x_1480_, lean_object* v_x_1481_, lean_object* v_x_1482_, lean_object* v_x_1483_){
_start:
{
size_t v_x_6819__boxed_1484_; size_t v_x_6820__boxed_1485_; lean_object* v_res_1486_; 
v_x_6819__boxed_1484_ = lean_unbox_usize(v_x_1480_);
lean_dec(v_x_1480_);
v_x_6820__boxed_1485_ = lean_unbox_usize(v_x_1481_);
lean_dec(v_x_1481_);
v_res_1486_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5(v_00_u03b2_1478_, v_x_1479_, v_x_6819__boxed_1484_, v_x_6820__boxed_1485_, v_x_1482_, v_x_1483_);
return v_res_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7(lean_object* v_00_u03b2_1487_, lean_object* v_n_1488_, lean_object* v_k_1489_, lean_object* v_v_1490_){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(v_n_1488_, v_k_1489_, v_v_1490_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8(lean_object* v_00_u03b2_1492_, size_t v_depth_1493_, lean_object* v_keys_1494_, lean_object* v_vals_1495_, lean_object* v_heq_1496_, lean_object* v_i_1497_, lean_object* v_entries_1498_){
_start:
{
lean_object* v___x_1499_; 
v___x_1499_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_depth_1493_, v_keys_1494_, v_vals_1495_, v_i_1497_, v_entries_1498_);
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___boxed(lean_object* v_00_u03b2_1500_, lean_object* v_depth_1501_, lean_object* v_keys_1502_, lean_object* v_vals_1503_, lean_object* v_heq_1504_, lean_object* v_i_1505_, lean_object* v_entries_1506_){
_start:
{
size_t v_depth_boxed_1507_; lean_object* v_res_1508_; 
v_depth_boxed_1507_ = lean_unbox_usize(v_depth_1501_);
lean_dec(v_depth_1501_);
v_res_1508_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8(v_00_u03b2_1500_, v_depth_boxed_1507_, v_keys_1502_, v_vals_1503_, v_heq_1504_, v_i_1505_, v_entries_1506_);
lean_dec_ref(v_vals_1503_);
lean_dec_ref(v_keys_1502_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8(lean_object* v_00_u03b2_1509_, lean_object* v_x_1510_, lean_object* v_x_1511_, lean_object* v_x_1512_, lean_object* v_x_1513_){
_start:
{
lean_object* v___x_1514_; 
v___x_1514_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(v_x_1510_, v_x_1511_, v_x_1512_, v_x_1513_);
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(uint8_t v_add_1515_, lean_object* v_as_1516_, size_t v_i_1517_, size_t v_stop_1518_, lean_object* v_b_1519_){
_start:
{
uint8_t v___x_1520_; 
v___x_1520_ = lean_usize_dec_eq(v_i_1517_, v_stop_1518_);
if (v___x_1520_ == 0)
{
lean_object* v___x_1521_; lean_object* v___x_1522_; size_t v___x_1523_; size_t v___x_1524_; 
v___x_1521_ = lean_array_uget_borrowed(v_as_1516_, v_i_1517_);
v___x_1522_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(v_add_1515_, v_b_1519_, v___x_1521_);
v___x_1523_ = ((size_t)1ULL);
v___x_1524_ = lean_usize_add(v_i_1517_, v___x_1523_);
v_i_1517_ = v___x_1524_;
v_b_1519_ = v___x_1522_;
goto _start;
}
else
{
return v_b_1519_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1___boxed(lean_object* v_add_1526_, lean_object* v_as_1527_, lean_object* v_i_1528_, lean_object* v_stop_1529_, lean_object* v_b_1530_){
_start:
{
uint8_t v_add_boxed_1531_; size_t v_i_boxed_1532_; size_t v_stop_boxed_1533_; lean_object* v_res_1534_; 
v_add_boxed_1531_ = lean_unbox(v_add_1526_);
v_i_boxed_1532_ = lean_unbox_usize(v_i_1528_);
lean_dec(v_i_1528_);
v_stop_boxed_1533_ = lean_unbox_usize(v_stop_1529_);
lean_dec(v_stop_1529_);
v_res_1534_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(v_add_boxed_1531_, v_as_1527_, v_i_boxed_1532_, v_stop_boxed_1533_, v_b_1530_);
lean_dec_ref(v_as_1527_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(uint8_t v_add_1535_, lean_object* v_idx_1536_, lean_object* v_t_1537_){
_start:
{
if (lean_ptr_tag(v_t_1537_) == 0)
{
lean_object* v_cs_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; uint8_t v___x_1541_; 
v_cs_1538_ = lean_ctor_get(v_t_1537_, 0);
v___x_1539_ = lean_unsigned_to_nat(0u);
v___x_1540_ = lean_array_get_size(v_cs_1538_);
v___x_1541_ = lean_nat_dec_lt(v___x_1539_, v___x_1540_);
if (v___x_1541_ == 0)
{
return v_idx_1536_;
}
else
{
size_t v___x_1542_; size_t v___x_1543_; lean_object* v___x_1544_; 
v___x_1542_ = ((size_t)0ULL);
v___x_1543_ = lean_usize_of_nat(v___x_1540_);
v___x_1544_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(v_add_1535_, v_cs_1538_, v___x_1542_, v___x_1543_, v_idx_1536_);
return v___x_1544_;
}
}
else
{
lean_object* v_vs_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; uint8_t v___x_1548_; 
v_vs_1545_ = lean_ctor_get(v_t_1537_, 0);
v___x_1546_ = lean_unsigned_to_nat(0u);
v___x_1547_ = lean_array_get_size(v_vs_1545_);
v___x_1548_ = lean_nat_dec_lt(v___x_1546_, v___x_1547_);
if (v___x_1548_ == 0)
{
return v_idx_1536_;
}
else
{
size_t v___x_1549_; size_t v___x_1550_; lean_object* v___x_1551_; 
v___x_1549_ = ((size_t)0ULL);
v___x_1550_ = lean_usize_of_nat(v___x_1547_);
v___x_1551_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(v_add_1535_, v_vs_1545_, v___x_1549_, v___x_1550_, v_idx_1536_);
return v___x_1551_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(uint8_t v_add_1552_, lean_object* v_as_1553_, size_t v_i_1554_, size_t v_stop_1555_, lean_object* v_b_1556_){
_start:
{
uint8_t v___x_1557_; 
v___x_1557_ = lean_usize_dec_eq(v_i_1554_, v_stop_1555_);
if (v___x_1557_ == 0)
{
lean_object* v___x_1558_; lean_object* v___x_1559_; size_t v___x_1560_; size_t v___x_1561_; 
v___x_1558_ = lean_array_uget_borrowed(v_as_1553_, v_i_1554_);
v___x_1559_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v_add_1552_, v_b_1556_, v___x_1558_);
v___x_1560_ = ((size_t)1ULL);
v___x_1561_ = lean_usize_add(v_i_1554_, v___x_1560_);
v_i_1554_ = v___x_1561_;
v_b_1556_ = v___x_1559_;
goto _start;
}
else
{
return v_b_1556_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0___boxed(lean_object* v_add_1563_, lean_object* v_as_1564_, lean_object* v_i_1565_, lean_object* v_stop_1566_, lean_object* v_b_1567_){
_start:
{
uint8_t v_add_boxed_1568_; size_t v_i_boxed_1569_; size_t v_stop_boxed_1570_; lean_object* v_res_1571_; 
v_add_boxed_1568_ = lean_unbox(v_add_1563_);
v_i_boxed_1569_ = lean_unbox_usize(v_i_1565_);
lean_dec(v_i_1565_);
v_stop_boxed_1570_ = lean_unbox_usize(v_stop_1566_);
lean_dec(v_stop_1566_);
v_res_1571_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(v_add_boxed_1568_, v_as_1564_, v_i_boxed_1569_, v_stop_boxed_1570_, v_b_1567_);
lean_dec_ref(v_as_1564_);
return v_res_1571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree___boxed(lean_object* v_add_1572_, lean_object* v_idx_1573_, lean_object* v_t_1574_){
_start:
{
uint8_t v_add_boxed_1575_; lean_object* v_res_1576_; 
v_add_boxed_1575_ = lean_unbox(v_add_1572_);
v_res_1576_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v_add_boxed_1575_, v_idx_1573_, v_t_1574_);
lean_dec_ref(v_t_1574_);
return v_res_1576_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1(lean_object* v_old_1577_, lean_object* v_new_1578_){
_start:
{
size_t v___x_1579_; size_t v___x_1580_; uint8_t v___x_1581_; 
v___x_1579_ = lean_ptr_addr(v_old_1577_);
v___x_1580_ = lean_ptr_addr(v_new_1578_);
v___x_1581_ = lean_usize_dec_eq(v___x_1579_, v___x_1580_);
return v___x_1581_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1___boxed(lean_object* v_old_1582_, lean_object* v_new_1583_){
_start:
{
uint8_t v_res_1584_; lean_object* v_r_1585_; 
v_res_1584_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1(v_old_1582_, v_new_1583_);
lean_dec_ref(v_new_1583_);
lean_dec_ref(v_old_1582_);
v_r_1585_ = lean_box(v_res_1584_);
return v_r_1585_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(lean_object* v_cs_1586_, lean_object* v_cs_1587_, size_t v___x_1588_, size_t v___x_1589_, lean_object* v_range_1590_, lean_object* v_b_1591_, lean_object* v_i_1592_){
_start:
{
lean_object* v_stop_1593_; lean_object* v_step_1594_; lean_object* v_a_1596_; uint8_t v___x_1599_; 
v_stop_1593_ = lean_ctor_get(v_range_1590_, 1);
v_step_1594_ = lean_ctor_get(v_range_1590_, 2);
v___x_1599_ = lean_nat_dec_lt(v_i_1592_, v_stop_1593_);
if (v___x_1599_ == 0)
{
lean_dec(v_i_1592_);
return v_b_1591_;
}
else
{
lean_object* v___x_1600_; uint8_t v___x_1601_; 
v___x_1600_ = lean_array_get_size(v_cs_1586_);
v___x_1601_ = lean_nat_dec_lt(v_i_1592_, v___x_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; uint8_t v___x_1603_; 
v___x_1602_ = lean_array_get_size(v_cs_1587_);
v___x_1603_ = lean_nat_dec_lt(v_i_1592_, v___x_1602_);
if (v___x_1603_ == 0)
{
v_a_1596_ = v_b_1591_;
goto v___jp_1595_;
}
else
{
lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1604_ = lean_array_fget_borrowed(v_cs_1587_, v_i_1592_);
v___x_1605_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1603_, v_b_1591_, v___x_1604_);
v_a_1596_ = v___x_1605_;
goto v___jp_1595_;
}
}
else
{
lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v___x_1608_; 
v___x_1606_ = lean_array_fget_borrowed(v_cs_1586_, v_i_1592_);
v___x_1607_ = lean_array_get_size(v_cs_1587_);
v___x_1608_ = lean_nat_dec_lt(v_i_1592_, v___x_1607_);
if (v___x_1608_ == 0)
{
uint8_t v___x_1609_; lean_object* v___x_1610_; 
v___x_1609_ = lean_usize_dec_eq(v___x_1588_, v___x_1589_);
v___x_1610_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1609_, v_b_1591_, v___x_1606_);
v_a_1596_ = v___x_1610_;
goto v___jp_1595_;
}
else
{
lean_object* v___x_1611_; lean_object* v___x_1612_; 
v___x_1611_ = lean_array_fget_borrowed(v_cs_1587_, v_i_1592_);
v___x_1612_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_b_1591_, v___x_1606_, v___x_1611_);
v_a_1596_ = v___x_1612_;
goto v___jp_1595_;
}
}
}
v___jp_1595_:
{
lean_object* v___x_1597_; 
v___x_1597_ = lean_nat_add(v_i_1592_, v_step_1594_);
lean_dec(v_i_1592_);
v_b_1591_ = v_a_1596_;
v_i_1592_ = v___x_1597_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(lean_object* v_idx_1613_, lean_object* v_old_1614_, lean_object* v_new_1615_){
_start:
{
size_t v___x_1616_; size_t v___x_1617_; uint8_t v___x_1618_; 
v___x_1616_ = lean_ptr_addr(v_old_1614_);
v___x_1617_ = lean_ptr_addr(v_new_1615_);
v___x_1618_ = lean_usize_dec_eq(v___x_1616_, v___x_1617_);
if (v___x_1618_ == 0)
{
uint8_t v___x_1619_; 
v___x_1619_ = 1;
if (lean_ptr_tag(v_old_1614_) == 0)
{
if (lean_ptr_tag(v_new_1615_) == 0)
{
lean_object* v_cs_1623_; lean_object* v_cs_1624_; lean_object* v___x_1625_; lean_object* v___y_1627_; lean_object* v___x_1631_; lean_object* v___x_1632_; uint8_t v___x_1633_; 
v_cs_1623_ = lean_ctor_get(v_old_1614_, 0);
v_cs_1624_ = lean_ctor_get(v_new_1615_, 0);
v___x_1625_ = lean_unsigned_to_nat(0u);
v___x_1631_ = lean_array_get_size(v_cs_1623_);
v___x_1632_ = lean_array_get_size(v_cs_1624_);
v___x_1633_ = lean_nat_dec_le(v___x_1631_, v___x_1632_);
if (v___x_1633_ == 0)
{
v___y_1627_ = v___x_1631_;
goto v___jp_1626_;
}
else
{
v___y_1627_ = v___x_1632_;
goto v___jp_1626_;
}
v___jp_1626_:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1628_ = lean_unsigned_to_nat(1u);
v___x_1629_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1625_);
lean_ctor_set(v___x_1629_, 1, v___y_1627_);
lean_ctor_set(v___x_1629_, 2, v___x_1628_);
v___x_1630_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1623_, v_cs_1624_, v___x_1616_, v___x_1617_, v___x_1629_, v_idx_1613_, v___x_1625_);
lean_dec_ref_known(v___x_1629_, 3);
return v___x_1630_;
}
}
else
{
goto v___jp_1620_;
}
}
else
{
goto v___jp_1620_;
}
v___jp_1620_:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; 
v___x_1621_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1618_, v_idx_1613_, v_old_1614_);
v___x_1622_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1619_, v___x_1621_, v_new_1615_);
return v___x_1622_;
}
}
else
{
return v_idx_1613_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update___boxed(lean_object* v_idx_1634_, lean_object* v_old_1635_, lean_object* v_new_1636_){
_start:
{
lean_object* v_res_1637_; 
v_res_1637_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_idx_1634_, v_old_1635_, v_new_1636_);
lean_dec_ref(v_new_1636_);
lean_dec_ref(v_old_1635_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg___boxed(lean_object* v_cs_1638_, lean_object* v_cs_1639_, lean_object* v___x_1640_, lean_object* v___x_1641_, lean_object* v_range_1642_, lean_object* v_b_1643_, lean_object* v_i_1644_){
_start:
{
size_t v___x_616__boxed_1645_; size_t v___x_617__boxed_1646_; lean_object* v_res_1647_; 
v___x_616__boxed_1645_ = lean_unbox_usize(v___x_1640_);
lean_dec(v___x_1640_);
v___x_617__boxed_1646_ = lean_unbox_usize(v___x_1641_);
lean_dec(v___x_1641_);
v_res_1647_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1638_, v_cs_1639_, v___x_616__boxed_1645_, v___x_617__boxed_1646_, v_range_1642_, v_b_1643_, v_i_1644_);
lean_dec_ref(v_range_1642_);
lean_dec_ref(v_cs_1639_);
lean_dec_ref(v_cs_1638_);
return v_res_1647_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0(lean_object* v_cs_1648_, lean_object* v_cs_1649_, size_t v___x_1650_, size_t v___x_1651_, lean_object* v_range_1652_, lean_object* v_b_1653_, lean_object* v_i_1654_, lean_object* v_hs_1655_, lean_object* v_hl_1656_){
_start:
{
lean_object* v___x_1657_; 
v___x_1657_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1648_, v_cs_1649_, v___x_1650_, v___x_1651_, v_range_1652_, v_b_1653_, v_i_1654_);
return v___x_1657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___boxed(lean_object* v_cs_1658_, lean_object* v_cs_1659_, lean_object* v___x_1660_, lean_object* v___x_1661_, lean_object* v_range_1662_, lean_object* v_b_1663_, lean_object* v_i_1664_, lean_object* v_hs_1665_, lean_object* v_hl_1666_){
_start:
{
size_t v___x_682__boxed_1667_; size_t v___x_683__boxed_1668_; lean_object* v_res_1669_; 
v___x_682__boxed_1667_ = lean_unbox_usize(v___x_1660_);
lean_dec(v___x_1660_);
v___x_683__boxed_1668_ = lean_unbox_usize(v___x_1661_);
lean_dec(v___x_1661_);
v_res_1669_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0(v_cs_1658_, v_cs_1659_, v___x_682__boxed_1667_, v___x_683__boxed_1668_, v_range_1662_, v_b_1663_, v_i_1664_, v_hs_1665_, v_hl_1666_);
lean_dec_ref(v_range_1662_);
lean_dec_ref(v_cs_1659_);
lean_dec_ref(v_cs_1658_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Term_LocalNameIndex_refresh_spec__0(lean_object* v_x_1670_, lean_object* v_x_1671_){
_start:
{
lean_object* v_zero_1672_; uint8_t v_isZero_1673_; 
v_zero_1672_ = lean_unsigned_to_nat(0u);
v_isZero_1673_ = lean_nat_dec_eq(v_x_1670_, v_zero_1672_);
if (v_isZero_1673_ == 1)
{
lean_dec(v_x_1670_);
return v_x_1671_;
}
else
{
lean_object* v_one_1674_; lean_object* v_n_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; 
v_one_1674_ = lean_unsigned_to_nat(1u);
v_n_1675_ = lean_nat_sub(v_x_1670_, v_one_1674_);
lean_dec(v_x_1670_);
v___x_1676_ = lean_mk_empty_array_with_capacity(v_one_1674_);
v___x_1677_ = lean_array_push(v___x_1676_, v_x_1671_);
v___x_1678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1677_);
v_x_1670_ = v_n_1675_;
v_x_1671_ = v___x_1678_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(size_t v_shift_1680_, size_t v_shift_1681_, lean_object* v_root_1682_, size_t v_shift_1683_){
_start:
{
size_t v___y_1685_; uint8_t v___x_1691_; 
v___x_1691_ = lean_usize_dec_le(v_shift_1680_, v_shift_1681_);
if (v___x_1691_ == 0)
{
v___y_1685_ = v_shift_1680_;
goto v___jp_1684_;
}
else
{
v___y_1685_ = v_shift_1681_;
goto v___jp_1684_;
}
v___jp_1684_:
{
size_t v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v_levels_1689_; lean_object* v___x_1690_; 
v___x_1686_ = lean_usize_sub(v___y_1685_, v_shift_1683_);
v___x_1687_ = lean_usize_to_nat(v___x_1686_);
v___x_1688_ = lean_unsigned_to_nat(5u);
v_levels_1689_ = lean_nat_div(v___x_1687_, v___x_1688_);
lean_dec(v___x_1687_);
v___x_1690_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Term_LocalNameIndex_refresh_spec__0(v_levels_1689_, v_root_1682_);
return v___x_1690_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0___boxed(lean_object* v_shift_1692_, lean_object* v_shift_1693_, lean_object* v_root_1694_, lean_object* v_shift_1695_){
_start:
{
size_t v_shift_boxed_1696_; size_t v_shift_boxed_1697_; size_t v_shift_boxed_1698_; lean_object* v_res_1699_; 
v_shift_boxed_1696_ = lean_unbox_usize(v_shift_1692_);
lean_dec(v_shift_1692_);
v_shift_boxed_1697_ = lean_unbox_usize(v_shift_1693_);
lean_dec(v_shift_1693_);
v_shift_boxed_1698_ = lean_unbox_usize(v_shift_1695_);
lean_dec(v_shift_1695_);
v_res_1699_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_boxed_1696_, v_shift_boxed_1697_, v_root_1694_, v_shift_boxed_1698_);
return v_res_1699_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh(lean_object* v_idx_1700_, lean_object* v_decls_1701_){
_start:
{
lean_object* v_root_1702_; size_t v_shift_1703_; lean_object* v_root_1704_; size_t v_shift_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v_idx_1708_; lean_object* v_ordinary_1709_; lean_object* v_aux_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1717_; 
v_root_1702_ = lean_ctor_get(v_idx_1700_, 0);
v_shift_1703_ = lean_ctor_get_usize(v_idx_1700_, 3);
v_root_1704_ = lean_ctor_get(v_decls_1701_, 0);
lean_inc_ref_n(v_root_1704_, 2);
v_shift_1705_ = lean_ctor_get_usize(v_decls_1701_, 4);
lean_dec_ref(v_decls_1701_);
lean_inc_ref(v_root_1702_);
v___x_1706_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_1703_, v_shift_1705_, v_root_1702_, v_shift_1703_);
v___x_1707_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_1703_, v_shift_1705_, v_root_1704_, v_shift_1705_);
v_idx_1708_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_idx_1700_, v___x_1706_, v___x_1707_);
lean_dec_ref(v___x_1707_);
lean_dec_ref(v___x_1706_);
v_ordinary_1709_ = lean_ctor_get(v_idx_1708_, 1);
v_aux_1710_ = lean_ctor_get(v_idx_1708_, 2);
v_isSharedCheck_1717_ = !lean_is_exclusive(v_idx_1708_);
if (v_isSharedCheck_1717_ == 0)
{
lean_object* v_unused_1718_; 
v_unused_1718_ = lean_ctor_get(v_idx_1708_, 0);
lean_dec(v_unused_1718_);
v___x_1712_ = v_idx_1708_;
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_aux_1710_);
lean_inc(v_ordinary_1709_);
lean_dec(v_idx_1708_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1717_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
lean_object* v___x_1715_; 
if (v_isShared_1713_ == 0)
{
lean_ctor_set(v___x_1712_, 0, v_root_1704_);
v___x_1715_ = v___x_1712_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1716_; 
v_reuseFailAlloc_1716_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1716_, 0, v_root_1704_);
lean_ctor_set(v_reuseFailAlloc_1716_, 1, v_ordinary_1709_);
lean_ctor_set(v_reuseFailAlloc_1716_, 2, v_aux_1710_);
v___x_1715_ = v_reuseFailAlloc_1716_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_ctor_set_usize(v___x_1715_, 3, v_shift_1705_);
return v___x_1715_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(lean_object* v_lctx_1719_, lean_object* v_init_1720_, lean_object* v_x_1721_){
_start:
{
if (!lean_is_scalar(v_x_1721_))
{
lean_object* v_k_1722_; lean_object* v_l_1723_; lean_object* v_r_1724_; lean_object* v___x_1725_; lean_object* v_a_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v_k_1722_ = lean_ctor_get(v_x_1721_, 1);
v_l_1723_ = lean_ctor_get(v_x_1721_, 3);
v_r_1724_ = lean_ctor_get(v_x_1721_, 4);
v___x_1725_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1719_, v_init_1720_, v_l_1723_);
v_a_1726_ = lean_ctor_get(v___x_1725_, 0);
lean_inc(v_a_1726_);
lean_dec_ref(v___x_1725_);
v___x_1727_ = l_Lean_LocalContext_getAt_x3f(v_lctx_1719_, v_k_1722_);
v___x_1728_ = l_Lean_PersistentArray_push___redArg(v_a_1726_, v___x_1727_);
v_init_1720_ = v___x_1728_;
v_x_1721_ = v_r_1724_;
goto _start;
}
else
{
lean_object* v___x_1730_; 
v___x_1730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1730_, 0, v_init_1720_);
return v___x_1730_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3___boxed(lean_object* v_lctx_1731_, lean_object* v_init_1732_, lean_object* v_x_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1731_, v_init_1732_, v_x_1733_);
lean_dec(v_x_1733_);
lean_dec_ref(v_lctx_1731_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(lean_object* v_snd_1735_, lean_object* v_____r_1736_, lean_object* v_positions_1737_){
_start:
{
lean_object* v_name_1738_; 
v_name_1738_ = lean_ctor_get(v_snd_1735_, 0);
if (lean_obj_tag(v_name_1738_) == 1)
{
lean_object* v_imported_1739_; lean_object* v_ctx_1740_; lean_object* v_scopes_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1751_; 
lean_inc_ref(v_name_1738_);
v_imported_1739_ = lean_ctor_get(v_snd_1735_, 1);
v_ctx_1740_ = lean_ctor_get(v_snd_1735_, 2);
v_scopes_1741_ = lean_ctor_get(v_snd_1735_, 3);
v_isSharedCheck_1751_ = !lean_is_exclusive(v_snd_1735_);
if (v_isSharedCheck_1751_ == 0)
{
lean_object* v_unused_1752_; 
v_unused_1752_ = lean_ctor_get(v_snd_1735_, 0);
lean_dec(v_unused_1752_);
v___x_1743_ = v_snd_1735_;
v_isShared_1744_ = v_isSharedCheck_1751_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_scopes_1741_);
lean_inc(v_ctx_1740_);
lean_inc(v_imported_1739_);
lean_dec(v_snd_1735_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1751_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v_pre_1745_; lean_object* v___x_1747_; 
v_pre_1745_ = lean_ctor_get(v_name_1738_, 0);
lean_inc(v_pre_1745_);
lean_dec_ref_known(v_name_1738_, 2);
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 0, v_pre_1745_);
v___x_1747_ = v___x_1743_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v_pre_1745_);
lean_ctor_set(v_reuseFailAlloc_1750_, 1, v_imported_1739_);
lean_ctor_set(v_reuseFailAlloc_1750_, 2, v_ctx_1740_);
lean_ctor_set(v_reuseFailAlloc_1750_, 3, v_scopes_1741_);
v___x_1747_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; 
v___x_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1748_, 0, v_positions_1737_);
lean_ctor_set(v___x_1748_, 1, v___x_1747_);
v___x_1749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
return v___x_1749_;
}
}
}
else
{
lean_object* v___x_1753_; lean_object* v___x_1754_; 
v___x_1753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1753_, 0, v_positions_1737_);
lean_ctor_set(v___x_1753_, 1, v_snd_1735_);
v___x_1754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1753_);
return v___x_1754_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1755_, lean_object* v_vals_1756_, lean_object* v_k_1757_, lean_object* v_miss_1758_, size_t v_i_1759_){
_start:
{
size_t v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = lean_array_size(v_keys_1755_);
v___x_1761_ = lean_usize_dec_lt(v_i_1759_, v___x_1760_);
if (v___x_1761_ == 0)
{
lean_inc(v_miss_1758_);
return v_miss_1758_;
}
else
{
lean_object* v_key_1762_; uint8_t v___x_1763_; 
v_key_1762_ = lean_array_uget_borrowed(v_keys_1755_, v_i_1759_);
v___x_1763_ = lean_name_eq(v_k_1757_, v_key_1762_);
if (v___x_1763_ == 0)
{
size_t v___x_1764_; size_t v___x_1765_; 
v___x_1764_ = ((size_t)1ULL);
v___x_1765_ = lean_usize_add(v_i_1759_, v___x_1764_);
v_i_1759_ = v___x_1765_;
goto _start;
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; 
v___x_1767_ = lean_array_uget_borrowed(v_vals_1756_, v_i_1759_);
lean_inc(v___x_1767_);
v___x_1768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
return v___x_1768_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1769_, lean_object* v_vals_1770_, lean_object* v_k_1771_, lean_object* v_miss_1772_, lean_object* v_i_1773_){
_start:
{
size_t v_i_boxed_1774_; lean_object* v_res_1775_; 
v_i_boxed_1774_ = lean_unbox_usize(v_i_1773_);
lean_dec(v_i_1773_);
v_res_1775_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_keys_1769_, v_vals_1770_, v_k_1771_, v_miss_1772_, v_i_boxed_1774_);
lean_dec(v_miss_1772_);
lean_dec(v_k_1771_);
lean_dec_ref(v_vals_1770_);
lean_dec_ref(v_keys_1769_);
return v_res_1775_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(lean_object* v_x_1776_, size_t v_x_1777_, lean_object* v_x_1778_){
_start:
{
if (lean_ptr_tag(v_x_1776_) == 0)
{
lean_object* v_es_1779_; lean_object* v___x_1780_; size_t v___x_1781_; size_t v___x_1782_; lean_object* v_j_1783_; lean_object* v___x_1784_; 
v_es_1779_ = lean_ctor_get(v_x_1776_, 0);
v___x_1780_ = lean_box(2);
v___x_1781_ = ((size_t)31ULL);
v___x_1782_ = lean_usize_land(v_x_1777_, v___x_1781_);
v_j_1783_ = lean_usize_to_nat(v___x_1782_);
v___x_1784_ = lean_array_get_borrowed(v___x_1780_, v_es_1779_, v_j_1783_);
lean_dec(v_j_1783_);
switch(lean_obj_tag(v___x_1784_))
{
case 0:
{
lean_object* v_key_1785_; lean_object* v_val_1786_; uint8_t v___x_1787_; 
v_key_1785_ = lean_ctor_get(v___x_1784_, 0);
v_val_1786_ = lean_ctor_get(v___x_1784_, 1);
v___x_1787_ = lean_name_eq(v_x_1778_, v_key_1785_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; 
v___x_1788_ = lean_box(0);
return v___x_1788_;
}
else
{
lean_object* v___x_1789_; 
lean_inc(v_val_1786_);
v___x_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1789_, 0, v_val_1786_);
return v___x_1789_;
}
}
case 1:
{
lean_object* v_node_1790_; size_t v___x_1791_; size_t v___x_1792_; 
v_node_1790_ = lean_ctor_get(v___x_1784_, 0);
v___x_1791_ = ((size_t)5ULL);
v___x_1792_ = lean_usize_shift_right(v_x_1777_, v___x_1791_);
v_x_1776_ = v_node_1790_;
v_x_1777_ = v___x_1792_;
goto _start;
}
case 2:
{
lean_object* v___x_1794_; 
v___x_1794_ = lean_box(0);
return v___x_1794_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1795_; lean_object* v_vs_1796_; lean_object* v___x_1797_; size_t v_i_1798_; lean_object* v___x_1799_; 
v_ks_1795_ = lean_ctor_get(v_x_1776_, 0);
v_vs_1796_ = lean_ctor_get(v_x_1776_, 1);
v___x_1797_ = lean_box(0);
v_i_1798_ = ((size_t)0ULL);
v___x_1799_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_ks_1795_, v_vs_1796_, v_x_1778_, v___x_1797_, v_i_1798_);
return v___x_1799_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg___boxed(lean_object* v_x_1800_, lean_object* v_x_1801_, lean_object* v_x_1802_){
_start:
{
size_t v_x_1262__boxed_1803_; lean_object* v_res_1804_; 
v_x_1262__boxed_1803_ = lean_unbox_usize(v_x_1801_);
lean_dec(v_x_1801_);
v_res_1804_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1800_, v_x_1262__boxed_1803_, v_x_1802_);
lean_dec(v_x_1802_);
lean_dec_ref(v_x_1800_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(lean_object* v_x_1805_, lean_object* v_x_1806_){
_start:
{
uint64_t v___y_1808_; 
if (lean_obj_tag(v_x_1806_) == 0)
{
uint64_t v___x_1811_; 
v___x_1811_ = 1723ULL;
v___y_1808_ = v___x_1811_;
goto v___jp_1807_;
}
else
{
uint64_t v_hash_1812_; 
v_hash_1812_ = lean_ctor_get_uint64(v_x_1806_, sizeof(void*)*2);
v___y_1808_ = v_hash_1812_;
goto v___jp_1807_;
}
v___jp_1807_:
{
size_t v___x_1809_; lean_object* v___x_1810_; 
v___x_1809_ = lean_uint64_to_usize(v___y_1808_);
v___x_1810_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1805_, v___x_1809_, v_x_1806_);
return v___x_1810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg___boxed(lean_object* v_x_1813_, lean_object* v_x_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_x_1813_, v_x_1814_);
lean_dec(v_x_1814_);
lean_dec_ref(v_x_1813_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(lean_object* v_idx_1816_, lean_object* v_a_1817_){
_start:
{
lean_object* v___y_1819_; lean_object* v_fst_1823_; lean_object* v_snd_1824_; lean_object* v_ordinary_1825_; lean_object* v___y_1827_; lean_object* v___x_1830_; lean_object* v___x_1831_; 
v_fst_1823_ = lean_ctor_get(v_a_1817_, 0);
lean_inc(v_fst_1823_);
v_snd_1824_ = lean_ctor_get(v_a_1817_, 1);
lean_inc_n(v_snd_1824_, 2);
lean_dec_ref(v_a_1817_);
v_ordinary_1825_ = lean_ctor_get(v_idx_1816_, 1);
v___x_1830_ = l_Lean_MacroScopesView_review(v_snd_1824_);
v___x_1831_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_ordinary_1825_, v___x_1830_);
lean_dec(v___x_1830_);
if (lean_obj_tag(v___x_1831_) == 1)
{
lean_object* v_val_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; uint8_t v___x_1835_; 
v_val_1832_ = lean_ctor_get(v___x_1831_, 0);
lean_inc(v_val_1832_);
lean_dec_ref_known(v___x_1831_, 1);
v___x_1833_ = lean_unsigned_to_nat(0u);
v___x_1834_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(v___x_1833_, v_val_1832_);
lean_dec(v_val_1832_);
v___x_1835_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_1834_, v_fst_1823_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1837_; 
v___x_1836_ = lean_box(0);
v___x_1837_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_1834_, v___x_1836_, v_fst_1823_);
v___y_1827_ = v___x_1837_;
goto v___jp_1826_;
}
else
{
lean_dec(v___x_1834_);
v___y_1827_ = v_fst_1823_;
goto v___jp_1826_;
}
}
else
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
lean_dec(v___x_1831_);
v___x_1838_ = lean_box(0);
v___x_1839_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(v_snd_1824_, v___x_1838_, v_fst_1823_);
v___y_1819_ = v___x_1839_;
goto v___jp_1818_;
}
v___jp_1818_:
{
if (lean_ptr_tag(v___y_1819_) == 0)
{
lean_object* v_a_1820_; 
v_a_1820_ = lean_ctor_get(v___y_1819_, 0);
lean_inc(v_a_1820_);
lean_dec_ref_known(v___y_1819_, 1);
return v_a_1820_;
}
else
{
lean_object* v_a_1821_; 
v_a_1821_ = lean_ctor_get(v___y_1819_, 0);
lean_inc(v_a_1821_);
lean_dec_ref_known(v___y_1819_, 1);
v_a_1817_ = v_a_1821_;
goto _start;
}
}
v___jp_1826_:
{
lean_object* v___x_1828_; lean_object* v___x_1829_; 
v___x_1828_ = lean_box(0);
v___x_1829_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(v_snd_1824_, v___x_1828_, v___y_1827_);
v___y_1819_ = v___x_1829_;
goto v___jp_1818_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___boxed(lean_object* v_idx_1840_, lean_object* v_a_1841_){
_start:
{
lean_object* v_res_1842_; 
v_res_1842_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1840_, v_a_1841_);
lean_dec_ref(v_idx_1840_);
return v_res_1842_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(lean_object* v_as_1843_, size_t v_i_1844_, size_t v_stop_1845_, lean_object* v_b_1846_){
_start:
{
uint8_t v___x_1847_; 
v___x_1847_ = lean_usize_dec_eq(v_i_1844_, v_stop_1845_);
if (v___x_1847_ == 0)
{
lean_object* v___x_1848_; lean_object* v___x_1849_; size_t v___x_1850_; size_t v___x_1851_; 
v___x_1848_ = lean_array_uget_borrowed(v_as_1843_, v_i_1844_);
lean_inc(v___x_1848_);
v___x_1849_ = l_Lean_PersistentArray_push___redArg(v_b_1846_, v___x_1848_);
v___x_1850_ = ((size_t)1ULL);
v___x_1851_ = lean_usize_add(v_i_1844_, v___x_1850_);
v_i_1844_ = v___x_1851_;
v_b_1846_ = v___x_1849_;
goto _start;
}
else
{
return v_b_1846_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2___boxed(lean_object* v_as_1853_, lean_object* v_i_1854_, lean_object* v_stop_1855_, lean_object* v_b_1856_){
_start:
{
size_t v_i_boxed_1857_; size_t v_stop_boxed_1858_; lean_object* v_res_1859_; 
v_i_boxed_1857_ = lean_unbox_usize(v_i_1854_);
lean_dec(v_i_1854_);
v_stop_boxed_1858_ = lean_unbox_usize(v_stop_1855_);
lean_dec(v_stop_1855_);
v_res_1859_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(v_as_1853_, v_i_boxed_1857_, v_stop_boxed_1858_, v_b_1856_);
lean_dec_ref(v_as_1853_);
return v_res_1859_;
}
}
static lean_object* _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0(void){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1860_ = lean_unsigned_to_nat(32u);
v___x_1861_ = lean_mk_empty_array_with_capacity(v___x_1860_);
v___x_1862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1861_);
return v___x_1862_;
}
}
static lean_object* _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1(void){
_start:
{
size_t v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1863_ = ((size_t)5ULL);
v___x_1864_ = lean_unsigned_to_nat(0u);
v___x_1865_ = lean_unsigned_to_nat(32u);
v___x_1866_ = lean_mk_empty_array_with_capacity(v___x_1865_);
v___x_1867_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0);
v___x_1868_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1868_, 0, v___x_1867_);
lean_ctor_set(v___x_1868_, 1, v___x_1866_);
lean_ctor_set(v___x_1868_, 2, v___x_1864_);
lean_ctor_set(v___x_1868_, 3, v___x_1864_);
lean_ctor_set_usize(v___x_1868_, 4, v___x_1863_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates(lean_object* v_idx_1869_, lean_object* v_lctx_1870_, lean_object* v_view_1871_){
_start:
{
lean_object* v_aux_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v_decls_1875_; lean_object* v_fst_1876_; 
v_aux_1872_ = lean_ctor_get(v_idx_1869_, 2);
lean_inc(v_aux_1872_);
v___x_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1873_, 0, v_aux_1872_);
lean_ctor_set(v___x_1873_, 1, v_view_1871_);
v___x_1874_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1869_, v___x_1873_);
v_decls_1875_ = lean_ctor_get(v_lctx_1870_, 1);
lean_inc_ref(v_decls_1875_);
v_fst_1876_ = lean_ctor_get(v___x_1874_, 0);
lean_inc(v_fst_1876_);
lean_dec_ref(v___x_1874_);
if (!lean_is_scalar(v_fst_1876_))
{
lean_object* v_tail_1877_; lean_object* v___x_1878_; lean_object* v___y_1880_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v_a_1888_; 
v_tail_1877_ = lean_ctor_get(v_decls_1875_, 1);
lean_inc_ref(v_tail_1877_);
lean_dec_ref(v_decls_1875_);
v___x_1878_ = lean_unsigned_to_nat(0u);
v___x_1886_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1);
v___x_1887_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1870_, v___x_1886_, v_fst_1876_);
lean_dec_ref_known(v_fst_1876_, 5);
lean_dec_ref(v_lctx_1870_);
v_a_1888_ = lean_ctor_get(v___x_1887_, 0);
lean_inc(v_a_1888_);
lean_dec_ref(v___x_1887_);
v___y_1880_ = v_a_1888_;
goto v___jp_1879_;
v___jp_1879_:
{
lean_object* v___x_1881_; uint8_t v___x_1882_; 
v___x_1881_ = lean_array_get_size(v_tail_1877_);
v___x_1882_ = lean_nat_dec_lt(v___x_1878_, v___x_1881_);
if (v___x_1882_ == 0)
{
lean_dec_ref(v_tail_1877_);
return v___y_1880_;
}
else
{
size_t v___x_1883_; size_t v___x_1884_; lean_object* v___x_1885_; 
v___x_1883_ = ((size_t)0ULL);
v___x_1884_ = lean_usize_of_nat(v___x_1881_);
v___x_1885_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(v_tail_1877_, v___x_1883_, v___x_1884_, v___y_1880_);
lean_dec_ref(v_tail_1877_);
return v___x_1885_;
}
}
}
else
{
lean_object* v_tail_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1900_; 
lean_dec_ref(v_lctx_1870_);
v_tail_1889_ = lean_ctor_get(v_decls_1875_, 1);
v_isSharedCheck_1900_ = !lean_is_exclusive(v_decls_1875_);
if (v_isSharedCheck_1900_ == 0)
{
lean_object* v_unused_1901_; lean_object* v_unused_1902_; lean_object* v_unused_1903_; 
v_unused_1901_ = lean_ctor_get(v_decls_1875_, 3);
lean_dec(v_unused_1901_);
v_unused_1902_ = lean_ctor_get(v_decls_1875_, 2);
lean_dec(v_unused_1902_);
v_unused_1903_ = lean_ctor_get(v_decls_1875_, 0);
lean_dec(v_unused_1903_);
v___x_1891_ = v_decls_1875_;
v_isShared_1892_ = v_isSharedCheck_1900_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_tail_1889_);
lean_dec(v_decls_1875_);
v___x_1891_ = lean_box(0);
v_isShared_1892_ = v_isSharedCheck_1900_;
goto v_resetjp_1890_;
}
v_resetjp_1890_:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; size_t v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1898_; 
v___x_1893_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0);
v___x_1894_ = lean_array_get_size(v_tail_1889_);
v___x_1895_ = ((size_t)5ULL);
v___x_1896_ = lean_unsigned_to_nat(0u);
if (v_isShared_1892_ == 0)
{
lean_ctor_set(v___x_1891_, 3, v___x_1896_);
lean_ctor_set(v___x_1891_, 2, v___x_1894_);
lean_ctor_set(v___x_1891_, 0, v___x_1893_);
v___x_1898_ = v___x_1891_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1893_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v_tail_1889_);
lean_ctor_set(v_reuseFailAlloc_1899_, 2, v___x_1894_);
lean_ctor_set(v_reuseFailAlloc_1899_, 3, v___x_1896_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
lean_ctor_set_usize(v___x_1898_, 4, v___x_1895_);
return v___x_1898_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates___boxed(lean_object* v_idx_1904_, lean_object* v_lctx_1905_, lean_object* v_view_1906_){
_start:
{
lean_object* v_res_1907_; 
v_res_1907_ = l_Lean_Elab_Term_LocalNameIndex_candidates(v_idx_1904_, v_lctx_1905_, v_view_1906_);
lean_dec_ref(v_idx_1904_);
return v_res_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0(lean_object* v_00_u03b2_1908_, lean_object* v_x_1909_, lean_object* v_x_1910_){
_start:
{
lean_object* v___x_1911_; 
v___x_1911_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_x_1909_, v_x_1910_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___boxed(lean_object* v_00_u03b2_1912_, lean_object* v_x_1913_, lean_object* v_x_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0(v_00_u03b2_1912_, v_x_1913_, v_x_1914_);
lean_dec(v_x_1914_);
lean_dec_ref(v_x_1913_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1(lean_object* v_idx_1916_, lean_object* v_inst_1917_, lean_object* v_a_1918_){
_start:
{
lean_object* v___x_1919_; 
v___x_1919_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1916_, v_a_1918_);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___boxed(lean_object* v_idx_1920_, lean_object* v_inst_1921_, lean_object* v_a_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1(v_idx_1920_, v_inst_1921_, v_a_1922_);
lean_dec_ref(v_idx_1920_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0(lean_object* v_00_u03b2_1924_, lean_object* v_x_1925_, size_t v_x_1926_, lean_object* v_x_1927_){
_start:
{
lean_object* v___x_1928_; 
v___x_1928_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1925_, v_x_1926_, v_x_1927_);
return v___x_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1929_, lean_object* v_x_1930_, lean_object* v_x_1931_, lean_object* v_x_1932_){
_start:
{
size_t v_x_1480__boxed_1933_; lean_object* v_res_1934_; 
v_x_1480__boxed_1933_ = lean_unbox_usize(v_x_1931_);
lean_dec(v_x_1931_);
v_res_1934_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0(v_00_u03b2_1929_, v_x_1930_, v_x_1480__boxed_1933_, v_x_1932_);
lean_dec(v_x_1932_);
lean_dec_ref(v_x_1930_);
return v_res_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1935_, lean_object* v_keys_1936_, lean_object* v_vals_1937_, lean_object* v_heq_1938_, lean_object* v_k_1939_, lean_object* v_miss_1940_, size_t v_i_1941_){
_start:
{
lean_object* v___x_1942_; 
v___x_1942_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_keys_1936_, v_vals_1937_, v_k_1939_, v_miss_1940_, v_i_1941_);
return v___x_1942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1943_, lean_object* v_keys_1944_, lean_object* v_vals_1945_, lean_object* v_heq_1946_, lean_object* v_k_1947_, lean_object* v_miss_1948_, lean_object* v_i_1949_){
_start:
{
size_t v_i_boxed_1950_; lean_object* v_res_1951_; 
v_i_boxed_1950_ = lean_unbox_usize(v_i_1949_);
lean_dec(v_i_1949_);
v_res_1951_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(v_00_u03b2_1943_, v_keys_1944_, v_vals_1945_, v_heq_1946_, v_k_1947_, v_miss_1948_, v_i_boxed_1950_);
lean_dec(v_miss_1948_);
lean_dec(v_k_1947_);
lean_dec_ref(v_vals_1945_);
lean_dec_ref(v_keys_1944_);
return v_res_1951_;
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
