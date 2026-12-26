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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
uint8_t l_Lean_LocalDecl_isAuxDecl(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_t_17_) == 0)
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
if (lean_obj_tag(v_impl_27_) == 0)
{
if (lean_obj_tag(v_l_20_) == 0)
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
if (lean_obj_tag(v_l_50_) == 0)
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
v___x_64_ = lean_nat_add(v___y_62_, v___y_63_);
lean_dec(v___y_63_);
lean_dec(v___y_62_);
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
lean_ctor_set(v___x_44_, 3, v___y_61_);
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
lean_ctor_set(v_reuseFailAlloc_69_, 3, v___y_61_);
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
if (lean_obj_tag(v_r_51_) == 0)
{
lean_object* v_size_78_; 
v_size_78_ = lean_ctor_get(v_r_51_, 0);
lean_inc(v_size_78_);
v___y_61_ = v___x_76_;
v___y_62_ = v___x_77_;
v___y_63_ = v_size_78_;
goto v___jp_60_;
}
else
{
lean_object* v___x_79_; 
v___x_79_ = lean_unsigned_to_nat(0u);
v___y_61_ = v___x_76_;
v___y_62_ = v___x_77_;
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
if (lean_obj_tag(v_l_20_) == 0)
{
lean_object* v_l_119_; 
v_l_119_ = lean_ctor_get(v_l_20_, 3);
if (lean_obj_tag(v_l_119_) == 0)
{
lean_object* v_r_120_; 
lean_inc_ref(v_l_119_);
v_r_120_ = lean_ctor_get(v_l_20_, 4);
lean_inc(v_r_120_);
if (lean_obj_tag(v_r_120_) == 0)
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
if (lean_obj_tag(v_r_155_) == 0)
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
if (lean_obj_tag(v_l_20_) == 0)
{
if (lean_obj_tag(v_r_21_) == 0)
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
if (lean_obj_tag(v_tree_207_) == 0)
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
if (lean_obj_tag(v_l_225_) == 0)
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
if (lean_obj_tag(v_r_226_) == 0)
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
if (lean_obj_tag(v_l_199_) == 0)
{
if (lean_obj_tag(v_r_200_) == 0)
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
if (lean_obj_tag(v_r_200_) == 0)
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
if (lean_obj_tag(v_tree_348_) == 0)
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
if (lean_obj_tag(v_l_367_) == 0)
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
if (lean_obj_tag(v_r_368_) == 0)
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
if (lean_obj_tag(v_l_194_) == 0)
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
if (lean_obj_tag(v_r_195_) == 0)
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
if (lean_obj_tag(v_r_195_) == 0)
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
if (lean_obj_tag(v_impl_502_) == 0)
{
if (lean_obj_tag(v_r_21_) == 0)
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
if (lean_obj_tag(v_l_524_) == 0)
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
if (lean_obj_tag(v_r_525_) == 0)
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
if (lean_obj_tag(v_r_21_) == 0)
{
lean_object* v_l_592_; 
v_l_592_ = lean_ctor_get(v_r_21_, 3);
lean_inc(v_l_592_);
if (lean_obj_tag(v_l_592_) == 0)
{
lean_object* v_r_593_; 
v_r_593_ = lean_ctor_get(v_r_21_, 4);
lean_inc(v_r_593_);
if (lean_obj_tag(v_r_593_) == 0)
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
if (lean_obj_tag(v_r_640_) == 0)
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
if (lean_obj_tag(v_t_683_) == 0)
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
if (lean_obj_tag(v_l_687_) == 0)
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
if (lean_obj_tag(v_l_716_) == 0)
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
v___x_731_ = lean_nat_add(v___y_729_, v___y_730_);
lean_dec(v___y_730_);
lean_dec(v___y_729_);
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
lean_ctor_set(v___x_711_, 3, v___y_728_);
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
lean_ctor_set(v_reuseFailAlloc_736_, 3, v___y_728_);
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
if (lean_obj_tag(v_r_717_) == 0)
{
lean_object* v_size_744_; 
v_size_744_ = lean_ctor_get(v_r_717_, 0);
lean_inc(v_size_744_);
v___y_728_ = v___x_742_;
v___y_729_ = v___x_743_;
v___y_730_ = v_size_744_;
goto v___jp_727_;
}
else
{
lean_object* v___x_745_; 
v___x_745_ = lean_unsigned_to_nat(0u);
v___y_728_ = v___x_742_;
v___y_729_ = v___x_743_;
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
if (lean_obj_tag(v_l_779_) == 0)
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
if (lean_obj_tag(v_r_808_) == 0)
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
if (lean_obj_tag(v_r_688_) == 0)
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
if (lean_obj_tag(v_l_855_) == 0)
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
if (lean_obj_tag(v_r_856_) == 0)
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
if (lean_obj_tag(v_l_919_) == 0)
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
if (lean_obj_tag(v_r_936_) == 0)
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
if (lean_obj_tag(v_t_973_) == 0)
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
if (lean_obj_tag(v_old_x3f_1011_) == 0)
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_box(1);
v___y_1017_ = v___x_1024_;
goto v___jp_1016_;
}
else
{
lean_object* v_val_1025_; 
v_val_1025_ = lean_ctor_get(v_old_x3f_1011_, 0);
lean_inc(v_val_1025_);
lean_dec_ref_known(v_old_x3f_1011_, 1);
v___y_1017_ = v_val_1025_;
goto v___jp_1016_;
}
v___jp_1012_:
{
if (lean_obj_tag(v___y_1013_) == 0)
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
if (lean_obj_tag(v_x_1067_) == 0)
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
lean_object* v___x_1079_; uint8_t v_isShared_1080_; uint8_t v_isSharedCheck_1116_; 
lean_inc_ref(v_es_1072_);
v_isSharedCheck_1116_ = !lean_is_exclusive(v_x_1067_);
if (v_isSharedCheck_1116_ == 0)
{
lean_object* v_unused_1117_; 
v_unused_1117_ = lean_ctor_get(v_x_1067_, 0);
lean_dec(v_unused_1117_);
v___x_1079_ = v_x_1067_;
v_isShared_1080_ = v_isSharedCheck_1116_;
goto v_resetjp_1078_;
}
else
{
lean_dec(v_x_1067_);
v___x_1079_ = lean_box(0);
v_isShared_1080_ = v_isSharedCheck_1116_;
goto v_resetjp_1078_;
}
v_resetjp_1078_:
{
lean_object* v_v_1081_; lean_object* v___x_1082_; lean_object* v_xs_x27_1083_; lean_object* v___y_1085_; 
v_v_1081_ = lean_array_fget(v_es_1072_, v_j_1075_);
v___x_1082_ = lean_box(0);
v_xs_x27_1083_ = lean_array_fset(v_es_1072_, v_j_1075_, v___x_1082_);
switch(lean_obj_tag(v_v_1081_))
{
case 0:
{
lean_object* v_key_1090_; lean_object* v_val_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1101_; 
v_key_1090_ = lean_ctor_get(v_v_1081_, 0);
v_val_1091_ = lean_ctor_get(v_v_1081_, 1);
v_isSharedCheck_1101_ = !lean_is_exclusive(v_v_1081_);
if (v_isSharedCheck_1101_ == 0)
{
v___x_1093_ = v_v_1081_;
v_isShared_1094_ = v_isSharedCheck_1101_;
goto v_resetjp_1092_;
}
else
{
lean_inc(v_val_1091_);
lean_inc(v_key_1090_);
lean_dec(v_v_1081_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1101_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
uint8_t v___x_1095_; 
v___x_1095_ = lean_name_eq(v_x_1070_, v_key_1090_);
if (v___x_1095_ == 0)
{
lean_object* v___x_1096_; lean_object* v___x_1097_; 
lean_del_object(v___x_1093_);
v___x_1096_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1090_, v_val_1091_, v_x_1070_, v_x_1071_);
v___x_1097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1096_);
v___y_1085_ = v___x_1097_;
goto v___jp_1084_;
}
else
{
lean_object* v___x_1099_; 
lean_dec(v_val_1091_);
lean_dec(v_key_1090_);
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 1, v_x_1071_);
lean_ctor_set(v___x_1093_, 0, v_x_1070_);
v___x_1099_ = v___x_1093_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_x_1070_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v_x_1071_);
v___x_1099_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
v___y_1085_ = v___x_1099_;
goto v___jp_1084_;
}
}
}
}
case 1:
{
lean_object* v_node_1102_; lean_object* v___x_1104_; uint8_t v_isShared_1105_; uint8_t v_isSharedCheck_1114_; 
v_node_1102_ = lean_ctor_get(v_v_1081_, 0);
v_isSharedCheck_1114_ = !lean_is_exclusive(v_v_1081_);
if (v_isSharedCheck_1114_ == 0)
{
v___x_1104_ = v_v_1081_;
v_isShared_1105_ = v_isSharedCheck_1114_;
goto v_resetjp_1103_;
}
else
{
lean_inc(v_node_1102_);
lean_dec(v_v_1081_);
v___x_1104_ = lean_box(0);
v_isShared_1105_ = v_isSharedCheck_1114_;
goto v_resetjp_1103_;
}
v_resetjp_1103_:
{
size_t v___x_1106_; size_t v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1112_; 
v___x_1106_ = ((size_t)5ULL);
v___x_1107_ = lean_usize_shift_right(v_x_1068_, v___x_1106_);
v___x_1108_ = ((size_t)1ULL);
v___x_1109_ = lean_usize_add(v_x_1069_, v___x_1108_);
v___x_1110_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_node_1102_, v___x_1107_, v___x_1109_, v_x_1070_, v_x_1071_);
if (v_isShared_1105_ == 0)
{
lean_ctor_set(v___x_1104_, 0, v___x_1110_);
v___x_1112_ = v___x_1104_;
goto v_reusejp_1111_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v___x_1110_);
v___x_1112_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1111_;
}
v_reusejp_1111_:
{
v___y_1085_ = v___x_1112_;
goto v___jp_1084_;
}
}
}
default: 
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1115_, 0, v_x_1070_);
lean_ctor_set(v___x_1115_, 1, v_x_1071_);
v___y_1085_ = v___x_1115_;
goto v___jp_1084_;
}
}
v___jp_1084_:
{
lean_object* v___x_1086_; lean_object* v___x_1088_; 
v___x_1086_ = lean_array_fset(v_xs_x27_1083_, v_j_1075_, v___y_1085_);
lean_dec(v_j_1075_);
if (v_isShared_1080_ == 0)
{
lean_ctor_set(v___x_1079_, 0, v___x_1086_);
v___x_1088_ = v___x_1079_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1089_; 
v_reuseFailAlloc_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1089_, 0, v___x_1086_);
v___x_1088_ = v_reuseFailAlloc_1089_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
return v___x_1088_;
}
}
}
}
}
else
{
lean_object* v_ks_1118_; lean_object* v_vs_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1137_; 
v_ks_1118_ = lean_ctor_get(v_x_1067_, 0);
v_vs_1119_ = lean_ctor_get(v_x_1067_, 1);
v_isSharedCheck_1137_ = !lean_is_exclusive(v_x_1067_);
if (v_isSharedCheck_1137_ == 0)
{
v___x_1121_ = v_x_1067_;
v_isShared_1122_ = v_isSharedCheck_1137_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_vs_1119_);
lean_inc(v_ks_1118_);
lean_dec(v_x_1067_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1137_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1136_; 
v_reuseFailAlloc_1136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1136_, 0, v_ks_1118_);
lean_ctor_set(v_reuseFailAlloc_1136_, 1, v_vs_1119_);
v___x_1124_ = v_reuseFailAlloc_1136_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
lean_object* v_newNode_1125_; size_t v___x_1126_; uint8_t v___x_1127_; 
v_newNode_1125_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(v___x_1124_, v_x_1070_, v_x_1071_);
v___x_1126_ = ((size_t)7ULL);
v___x_1127_ = lean_usize_dec_le(v___x_1126_, v_x_1069_);
if (v___x_1127_ == 0)
{
lean_object* v___x_1128_; lean_object* v___x_1129_; uint8_t v___x_1130_; 
v___x_1128_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1125_);
v___x_1129_ = lean_unsigned_to_nat(4u);
v___x_1130_ = lean_nat_dec_lt(v___x_1128_, v___x_1129_);
lean_dec(v___x_1128_);
if (v___x_1130_ == 0)
{
lean_object* v_ks_1131_; lean_object* v_vs_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v_ks_1131_ = lean_ctor_get(v_newNode_1125_, 0);
lean_inc_ref(v_ks_1131_);
v_vs_1132_ = lean_ctor_get(v_newNode_1125_, 1);
lean_inc_ref(v_vs_1132_);
lean_dec_ref(v_newNode_1125_);
v___x_1133_ = lean_unsigned_to_nat(0u);
v___x_1134_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___closed__0);
v___x_1135_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_x_1069_, v_ks_1131_, v_vs_1132_, v___x_1133_, v___x_1134_);
lean_dec_ref(v_vs_1132_);
lean_dec_ref(v_ks_1131_);
return v___x_1135_;
}
else
{
return v_newNode_1125_;
}
}
else
{
return v_newNode_1125_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(size_t v_depth_1138_, lean_object* v_keys_1139_, lean_object* v_vals_1140_, lean_object* v_i_1141_, lean_object* v_entries_1142_){
_start:
{
lean_object* v___x_1143_; uint8_t v___x_1144_; 
v___x_1143_ = lean_array_get_size(v_keys_1139_);
v___x_1144_ = lean_nat_dec_lt(v_i_1141_, v___x_1143_);
if (v___x_1144_ == 0)
{
lean_dec(v_i_1141_);
return v_entries_1142_;
}
else
{
lean_object* v_k_1145_; lean_object* v_v_1146_; uint64_t v___y_1148_; 
v_k_1145_ = lean_array_fget_borrowed(v_keys_1139_, v_i_1141_);
v_v_1146_ = lean_array_fget_borrowed(v_vals_1140_, v_i_1141_);
if (lean_obj_tag(v_k_1145_) == 0)
{
uint64_t v___x_1159_; 
v___x_1159_ = 1723ULL;
v___y_1148_ = v___x_1159_;
goto v___jp_1147_;
}
else
{
uint64_t v_hash_1160_; 
v_hash_1160_ = lean_ctor_get_uint64(v_k_1145_, sizeof(void*)*2);
v___y_1148_ = v_hash_1160_;
goto v___jp_1147_;
}
v___jp_1147_:
{
size_t v_h_1149_; size_t v___x_1150_; lean_object* v___x_1151_; size_t v___x_1152_; size_t v___x_1153_; size_t v___x_1154_; size_t v_h_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v_h_1149_ = lean_uint64_to_usize(v___y_1148_);
v___x_1150_ = ((size_t)5ULL);
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = ((size_t)1ULL);
v___x_1153_ = lean_usize_sub(v_depth_1138_, v___x_1152_);
v___x_1154_ = lean_usize_mul(v___x_1150_, v___x_1153_);
v_h_1155_ = lean_usize_shift_right(v_h_1149_, v___x_1154_);
v___x_1156_ = lean_nat_add(v_i_1141_, v___x_1151_);
lean_dec(v_i_1141_);
lean_inc(v_v_1146_);
lean_inc(v_k_1145_);
v___x_1157_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_entries_1142_, v_h_1155_, v_depth_1138_, v_k_1145_, v_v_1146_);
v_i_1141_ = v___x_1156_;
v_entries_1142_ = v___x_1157_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg___boxed(lean_object* v_depth_1161_, lean_object* v_keys_1162_, lean_object* v_vals_1163_, lean_object* v_i_1164_, lean_object* v_entries_1165_){
_start:
{
size_t v_depth_boxed_1166_; lean_object* v_res_1167_; 
v_depth_boxed_1166_ = lean_unbox_usize(v_depth_1161_);
lean_dec(v_depth_1161_);
v_res_1167_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_depth_boxed_1166_, v_keys_1162_, v_vals_1163_, v_i_1164_, v_entries_1165_);
lean_dec_ref(v_vals_1163_);
lean_dec_ref(v_keys_1162_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg___boxed(lean_object* v_x_1168_, lean_object* v_x_1169_, lean_object* v_x_1170_, lean_object* v_x_1171_, lean_object* v_x_1172_){
_start:
{
size_t v_x_6331__boxed_1173_; size_t v_x_6332__boxed_1174_; lean_object* v_res_1175_; 
v_x_6331__boxed_1173_ = lean_unbox_usize(v_x_1169_);
lean_dec(v_x_1169_);
v_x_6332__boxed_1174_ = lean_unbox_usize(v_x_1170_);
lean_dec(v_x_1170_);
v_res_1175_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_x_1168_, v_x_6331__boxed_1173_, v_x_6332__boxed_1174_, v_x_1171_, v_x_1172_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(uint8_t v_add_1176_, lean_object* v_val_1177_, lean_object* v_x_1178_, size_t v_x_1179_, size_t v_x_1180_, lean_object* v_x_1181_){
_start:
{
if (lean_obj_tag(v_x_1178_) == 0)
{
lean_object* v_es_1182_; size_t v___x_1183_; size_t v___x_1184_; lean_object* v_j_1185_; lean_object* v___x_1186_; uint8_t v___x_1187_; 
v_es_1182_ = lean_ctor_get(v_x_1178_, 0);
v___x_1183_ = ((size_t)31ULL);
v___x_1184_ = lean_usize_land(v_x_1179_, v___x_1183_);
v_j_1185_ = lean_usize_to_nat(v___x_1184_);
v___x_1186_ = lean_array_get_size(v_es_1182_);
v___x_1187_ = lean_nat_dec_lt(v_j_1185_, v___x_1186_);
if (v___x_1187_ == 0)
{
lean_dec(v_j_1185_);
lean_dec(v_x_1181_);
return v_x_1178_;
}
else
{
lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1255_; 
lean_inc_ref(v_es_1182_);
v_isSharedCheck_1255_ = !lean_is_exclusive(v_x_1178_);
if (v_isSharedCheck_1255_ == 0)
{
lean_object* v_unused_1256_; 
v_unused_1256_ = lean_ctor_get(v_x_1178_, 0);
lean_dec(v_unused_1256_);
v___x_1189_ = v_x_1178_;
v_isShared_1190_ = v_isSharedCheck_1255_;
goto v_resetjp_1188_;
}
else
{
lean_dec(v_x_1178_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1255_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v_v_1191_; lean_object* v___x_1192_; lean_object* v_xs_x27_1193_; lean_object* v___y_1195_; 
v_v_1191_ = lean_array_fget(v_es_1182_, v_j_1185_);
v___x_1192_ = lean_box(0);
v_xs_x27_1193_ = lean_array_fset(v_es_1182_, v_j_1185_, v___x_1192_);
switch(lean_obj_tag(v_v_1191_))
{
case 0:
{
lean_object* v_key_1200_; lean_object* v_val_1201_; uint8_t v___x_1202_; 
v_key_1200_ = lean_ctor_get(v_v_1191_, 0);
v_val_1201_ = lean_ctor_get(v_v_1191_, 1);
v___x_1202_ = lean_name_eq(v_x_1181_, v_key_1200_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1203_ = lean_box(0);
v___x_1204_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1176_, v_val_1177_, v___x_1203_);
if (lean_obj_tag(v___x_1204_) == 0)
{
lean_dec(v_x_1181_);
v___y_1195_ = v_v_1191_;
goto v___jp_1194_;
}
else
{
lean_object* v_val_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1213_; 
lean_inc(v_val_1201_);
lean_inc(v_key_1200_);
lean_dec_ref_known(v_v_1191_, 2);
v_val_1205_ = lean_ctor_get(v___x_1204_, 0);
v_isSharedCheck_1213_ = !lean_is_exclusive(v___x_1204_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_1207_ = v___x_1204_;
v_isShared_1208_ = v_isSharedCheck_1213_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_val_1205_);
lean_dec(v___x_1204_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1213_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1209_; lean_object* v___x_1211_; 
v___x_1209_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1200_, v_val_1201_, v_x_1181_, v_val_1205_);
if (v_isShared_1208_ == 0)
{
lean_ctor_set(v___x_1207_, 0, v___x_1209_);
v___x_1211_ = v___x_1207_;
goto v_reusejp_1210_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v___x_1209_);
v___x_1211_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1210_;
}
v_reusejp_1210_:
{
v___y_1195_ = v___x_1211_;
goto v___jp_1194_;
}
}
}
}
else
{
lean_object* v___x_1215_; uint8_t v_isShared_1216_; uint8_t v_isSharedCheck_1224_; 
lean_inc(v_val_1201_);
v_isSharedCheck_1224_ = !lean_is_exclusive(v_v_1191_);
if (v_isSharedCheck_1224_ == 0)
{
lean_object* v_unused_1225_; lean_object* v_unused_1226_; 
v_unused_1225_ = lean_ctor_get(v_v_1191_, 1);
lean_dec(v_unused_1225_);
v_unused_1226_ = lean_ctor_get(v_v_1191_, 0);
lean_dec(v_unused_1226_);
v___x_1215_ = v_v_1191_;
v_isShared_1216_ = v_isSharedCheck_1224_;
goto v_resetjp_1214_;
}
else
{
lean_dec(v_v_1191_);
v___x_1215_ = lean_box(0);
v_isShared_1216_ = v_isSharedCheck_1224_;
goto v_resetjp_1214_;
}
v_resetjp_1214_:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1217_, 0, v_val_1201_);
v___x_1218_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1176_, v_val_1177_, v___x_1217_);
if (lean_obj_tag(v___x_1218_) == 0)
{
lean_object* v___x_1219_; 
lean_del_object(v___x_1215_);
lean_dec(v_x_1181_);
v___x_1219_ = lean_box(2);
v___y_1195_ = v___x_1219_;
goto v___jp_1194_;
}
else
{
lean_object* v_val_1220_; lean_object* v___x_1222_; 
v_val_1220_ = lean_ctor_get(v___x_1218_, 0);
lean_inc(v_val_1220_);
lean_dec_ref_known(v___x_1218_, 1);
if (v_isShared_1216_ == 0)
{
lean_ctor_set(v___x_1215_, 1, v_val_1220_);
lean_ctor_set(v___x_1215_, 0, v_x_1181_);
v___x_1222_ = v___x_1215_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v_x_1181_);
lean_ctor_set(v_reuseFailAlloc_1223_, 1, v_val_1220_);
v___x_1222_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
v___y_1195_ = v___x_1222_;
goto v___jp_1194_;
}
}
}
}
}
case 1:
{
lean_object* v_node_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1250_; 
v_node_1227_ = lean_ctor_get(v_v_1191_, 0);
v_isSharedCheck_1250_ = !lean_is_exclusive(v_v_1191_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1229_ = v_v_1191_;
v_isShared_1230_ = v_isSharedCheck_1250_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_node_1227_);
lean_dec(v_v_1191_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1250_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
size_t v___x_1231_; size_t v___x_1232_; size_t v___x_1233_; size_t v___x_1234_; lean_object* v_newNode_1235_; lean_object* v___x_1236_; 
v___x_1231_ = ((size_t)5ULL);
v___x_1232_ = lean_usize_shift_right(v_x_1179_, v___x_1231_);
v___x_1233_ = ((size_t)1ULL);
v___x_1234_ = lean_usize_add(v_x_1180_, v___x_1233_);
v_newNode_1235_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_1176_, v_val_1177_, v_node_1227_, v___x_1232_, v___x_1234_, v_x_1181_);
lean_inc_ref(v_newNode_1235_);
v___x_1236_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1235_);
if (lean_obj_tag(v___x_1236_) == 0)
{
lean_object* v___x_1238_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v_newNode_1235_);
v___x_1238_ = v___x_1229_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_newNode_1235_);
v___x_1238_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
v___y_1195_ = v___x_1238_;
goto v___jp_1194_;
}
}
else
{
lean_object* v_val_1240_; lean_object* v_fst_1241_; lean_object* v_snd_1242_; lean_object* v___x_1244_; uint8_t v_isShared_1245_; uint8_t v_isSharedCheck_1249_; 
lean_dec_ref(v_newNode_1235_);
lean_del_object(v___x_1229_);
v_val_1240_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_val_1240_);
lean_dec_ref_known(v___x_1236_, 1);
v_fst_1241_ = lean_ctor_get(v_val_1240_, 0);
v_snd_1242_ = lean_ctor_get(v_val_1240_, 1);
v_isSharedCheck_1249_ = !lean_is_exclusive(v_val_1240_);
if (v_isSharedCheck_1249_ == 0)
{
v___x_1244_ = v_val_1240_;
v_isShared_1245_ = v_isSharedCheck_1249_;
goto v_resetjp_1243_;
}
else
{
lean_inc(v_snd_1242_);
lean_inc(v_fst_1241_);
lean_dec(v_val_1240_);
v___x_1244_ = lean_box(0);
v_isShared_1245_ = v_isSharedCheck_1249_;
goto v_resetjp_1243_;
}
v_resetjp_1243_:
{
lean_object* v___x_1247_; 
if (v_isShared_1245_ == 0)
{
v___x_1247_ = v___x_1244_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1248_; 
v_reuseFailAlloc_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1248_, 0, v_fst_1241_);
lean_ctor_set(v_reuseFailAlloc_1248_, 1, v_snd_1242_);
v___x_1247_ = v_reuseFailAlloc_1248_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
v___y_1195_ = v___x_1247_;
goto v___jp_1194_;
}
}
}
}
}
default: 
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = lean_box(0);
v___x_1252_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1176_, v_val_1177_, v___x_1251_);
if (lean_obj_tag(v___x_1252_) == 0)
{
lean_dec(v_x_1181_);
v___y_1195_ = v_v_1191_;
goto v___jp_1194_;
}
else
{
lean_object* v_val_1253_; lean_object* v___x_1254_; 
v_val_1253_ = lean_ctor_get(v___x_1252_, 0);
lean_inc(v_val_1253_);
lean_dec_ref_known(v___x_1252_, 1);
v___x_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1254_, 0, v_x_1181_);
lean_ctor_set(v___x_1254_, 1, v_val_1253_);
v___y_1195_ = v___x_1254_;
goto v___jp_1194_;
}
}
}
v___jp_1194_:
{
lean_object* v___x_1196_; lean_object* v___x_1198_; 
v___x_1196_ = lean_array_fset(v_xs_x27_1193_, v_j_1185_, v___y_1195_);
lean_dec(v_j_1185_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 0, v___x_1196_);
v___x_1198_ = v___x_1189_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1196_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
}
else
{
lean_object* v_ks_1257_; lean_object* v_vs_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1291_; 
v_ks_1257_ = lean_ctor_get(v_x_1178_, 0);
v_vs_1258_ = lean_ctor_get(v_x_1178_, 1);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_x_1178_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1260_ = v_x_1178_;
v_isShared_1261_ = v_isSharedCheck_1291_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_vs_1258_);
lean_inc(v_ks_1257_);
lean_dec(v_x_1178_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1291_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___x_1262_; 
v___x_1262_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_ks_1257_, v_x_1181_);
if (lean_obj_tag(v___x_1262_) == 0)
{
lean_object* v___x_1264_; 
if (v_isShared_1261_ == 0)
{
v___x_1264_ = v___x_1260_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1269_; 
v_reuseFailAlloc_1269_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1269_, 0, v_ks_1257_);
lean_ctor_set(v_reuseFailAlloc_1269_, 1, v_vs_1258_);
v___x_1264_ = v_reuseFailAlloc_1269_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1265_ = lean_box(0);
v___x_1266_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1176_, v_val_1177_, v___x_1265_);
if (lean_obj_tag(v___x_1266_) == 0)
{
lean_dec(v_x_1181_);
return v___x_1264_;
}
else
{
lean_object* v_val_1267_; lean_object* v___x_1268_; 
v_val_1267_ = lean_ctor_get(v___x_1266_, 0);
lean_inc(v_val_1267_);
lean_dec_ref_known(v___x_1266_, 1);
v___x_1268_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v___x_1264_, v_x_1179_, v_x_1180_, v_x_1181_, v_val_1267_);
return v___x_1268_;
}
}
}
else
{
lean_object* v_val_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1290_; 
v_val_1270_ = lean_ctor_get(v___x_1262_, 0);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1262_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1272_ = v___x_1262_;
v_isShared_1273_ = v_isSharedCheck_1290_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_val_1270_);
lean_dec(v___x_1262_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1290_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v_v_x27_1274_; lean_object* v_keys_1275_; lean_object* v_vals_1276_; lean_object* v___x_1278_; 
v_v_x27_1274_ = lean_array_fget(v_vs_1258_, v_val_1270_);
lean_inc(v_val_1270_);
v_keys_1275_ = l_Array_eraseIdx___redArg(v_ks_1257_, v_val_1270_);
v_vals_1276_ = l_Array_eraseIdx___redArg(v_vs_1258_, v_val_1270_);
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 0, v_v_x27_1274_);
v___x_1278_ = v___x_1272_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_v_x27_1274_);
v___x_1278_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
lean_object* v___x_1279_; 
v___x_1279_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1176_, v_val_1177_, v___x_1278_);
if (lean_obj_tag(v___x_1279_) == 0)
{
lean_object* v___x_1281_; 
lean_dec(v_x_1181_);
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 1, v_vals_1276_);
lean_ctor_set(v___x_1260_, 0, v_keys_1275_);
v___x_1281_ = v___x_1260_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_keys_1275_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v_vals_1276_);
v___x_1281_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
return v___x_1281_;
}
}
else
{
lean_object* v_val_1283_; lean_object* v_keys_1284_; lean_object* v_vals_1285_; lean_object* v___x_1287_; 
v_val_1283_ = lean_ctor_get(v___x_1279_, 0);
lean_inc(v_val_1283_);
lean_dec_ref_known(v___x_1279_, 1);
v_keys_1284_ = lean_array_push(v_keys_1275_, v_x_1181_);
v_vals_1285_ = lean_array_push(v_vals_1276_, v_val_1283_);
if (v_isShared_1261_ == 0)
{
lean_ctor_set(v___x_1260_, 1, v_vals_1285_);
lean_ctor_set(v___x_1260_, 0, v_keys_1284_);
v___x_1287_ = v___x_1260_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_keys_1284_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_vals_1285_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
return v___x_1287_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3___boxed(lean_object* v_add_1292_, lean_object* v_val_1293_, lean_object* v_x_1294_, lean_object* v_x_1295_, lean_object* v_x_1296_, lean_object* v_x_1297_){
_start:
{
uint8_t v_add_boxed_1298_; size_t v_x_6486__boxed_1299_; size_t v_x_6487__boxed_1300_; lean_object* v_res_1301_; 
v_add_boxed_1298_ = lean_unbox(v_add_1292_);
v_x_6486__boxed_1299_ = lean_unbox_usize(v_x_1295_);
lean_dec(v_x_1295_);
v_x_6487__boxed_1300_ = lean_unbox_usize(v_x_1296_);
lean_dec(v_x_1296_);
v_res_1301_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_boxed_1298_, v_val_1293_, v_x_1294_, v_x_6486__boxed_1299_, v_x_6487__boxed_1300_, v_x_1297_);
lean_dec_ref(v_val_1293_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(uint8_t v_add_1302_, lean_object* v_val_1303_, lean_object* v_x_1304_, size_t v_x_1305_, size_t v_x_1306_, lean_object* v_x_1307_){
_start:
{
if (lean_obj_tag(v_x_1304_) == 0)
{
lean_object* v_es_1308_; size_t v___x_1309_; size_t v___x_1310_; lean_object* v_j_1311_; lean_object* v___x_1312_; uint8_t v___x_1313_; 
v_es_1308_ = lean_ctor_get(v_x_1304_, 0);
v___x_1309_ = ((size_t)31ULL);
v___x_1310_ = lean_usize_land(v_x_1305_, v___x_1309_);
v_j_1311_ = lean_usize_to_nat(v___x_1310_);
v___x_1312_ = lean_array_get_size(v_es_1308_);
v___x_1313_ = lean_nat_dec_lt(v_j_1311_, v___x_1312_);
if (v___x_1313_ == 0)
{
lean_dec(v_j_1311_);
lean_dec(v_x_1307_);
return v_x_1304_;
}
else
{
lean_object* v___x_1315_; uint8_t v_isShared_1316_; uint8_t v_isSharedCheck_1381_; 
lean_inc_ref(v_es_1308_);
v_isSharedCheck_1381_ = !lean_is_exclusive(v_x_1304_);
if (v_isSharedCheck_1381_ == 0)
{
lean_object* v_unused_1382_; 
v_unused_1382_ = lean_ctor_get(v_x_1304_, 0);
lean_dec(v_unused_1382_);
v___x_1315_ = v_x_1304_;
v_isShared_1316_ = v_isSharedCheck_1381_;
goto v_resetjp_1314_;
}
else
{
lean_dec(v_x_1304_);
v___x_1315_ = lean_box(0);
v_isShared_1316_ = v_isSharedCheck_1381_;
goto v_resetjp_1314_;
}
v_resetjp_1314_:
{
lean_object* v_v_1317_; lean_object* v___x_1318_; lean_object* v_xs_x27_1319_; lean_object* v___y_1321_; 
v_v_1317_ = lean_array_fget(v_es_1308_, v_j_1311_);
v___x_1318_ = lean_box(0);
v_xs_x27_1319_ = lean_array_fset(v_es_1308_, v_j_1311_, v___x_1318_);
switch(lean_obj_tag(v_v_1317_))
{
case 0:
{
lean_object* v_key_1326_; lean_object* v_val_1327_; uint8_t v___x_1328_; 
v_key_1326_ = lean_ctor_get(v_v_1317_, 0);
v_val_1327_ = lean_ctor_get(v_v_1317_, 1);
v___x_1328_ = lean_name_eq(v_x_1307_, v_key_1326_);
if (v___x_1328_ == 0)
{
lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1329_ = lean_box(0);
v___x_1330_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1302_, v_val_1303_, v___x_1329_);
if (lean_obj_tag(v___x_1330_) == 0)
{
lean_dec(v_x_1307_);
v___y_1321_ = v_v_1317_;
goto v___jp_1320_;
}
else
{
lean_object* v_val_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1339_; 
lean_inc(v_val_1327_);
lean_inc(v_key_1326_);
lean_dec_ref_known(v_v_1317_, 2);
v_val_1331_ = lean_ctor_get(v___x_1330_, 0);
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1330_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1333_ = v___x_1330_;
v_isShared_1334_ = v_isSharedCheck_1339_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_val_1331_);
lean_dec(v___x_1330_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1339_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1335_; lean_object* v___x_1337_; 
v___x_1335_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1326_, v_val_1327_, v_x_1307_, v_val_1331_);
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 0, v___x_1335_);
v___x_1337_ = v___x_1333_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v___x_1335_);
v___x_1337_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
v___y_1321_ = v___x_1337_;
goto v___jp_1320_;
}
}
}
}
else
{
lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1350_; 
lean_inc(v_val_1327_);
v_isSharedCheck_1350_ = !lean_is_exclusive(v_v_1317_);
if (v_isSharedCheck_1350_ == 0)
{
lean_object* v_unused_1351_; lean_object* v_unused_1352_; 
v_unused_1351_ = lean_ctor_get(v_v_1317_, 1);
lean_dec(v_unused_1351_);
v_unused_1352_ = lean_ctor_get(v_v_1317_, 0);
lean_dec(v_unused_1352_);
v___x_1341_ = v_v_1317_;
v_isShared_1342_ = v_isSharedCheck_1350_;
goto v_resetjp_1340_;
}
else
{
lean_dec(v_v_1317_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1350_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1343_, 0, v_val_1327_);
v___x_1344_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1302_, v_val_1303_, v___x_1343_);
if (lean_obj_tag(v___x_1344_) == 0)
{
lean_object* v___x_1345_; 
lean_del_object(v___x_1341_);
lean_dec(v_x_1307_);
v___x_1345_ = lean_box(2);
v___y_1321_ = v___x_1345_;
goto v___jp_1320_;
}
else
{
lean_object* v_val_1346_; lean_object* v___x_1348_; 
v_val_1346_ = lean_ctor_get(v___x_1344_, 0);
lean_inc(v_val_1346_);
lean_dec_ref_known(v___x_1344_, 1);
if (v_isShared_1342_ == 0)
{
lean_ctor_set(v___x_1341_, 1, v_val_1346_);
lean_ctor_set(v___x_1341_, 0, v_x_1307_);
v___x_1348_ = v___x_1341_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_x_1307_);
lean_ctor_set(v_reuseFailAlloc_1349_, 1, v_val_1346_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
v___y_1321_ = v___x_1348_;
goto v___jp_1320_;
}
}
}
}
}
case 1:
{
lean_object* v_node_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1376_; 
v_node_1353_ = lean_ctor_get(v_v_1317_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v_v_1317_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1355_ = v_v_1317_;
v_isShared_1356_ = v_isSharedCheck_1376_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_node_1353_);
lean_dec(v_v_1317_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1376_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
size_t v___x_1357_; size_t v___x_1358_; size_t v___x_1359_; size_t v___x_1360_; lean_object* v_newNode_1361_; lean_object* v___x_1362_; 
v___x_1357_ = ((size_t)5ULL);
v___x_1358_ = lean_usize_shift_right(v_x_1305_, v___x_1357_);
v___x_1359_ = ((size_t)1ULL);
v___x_1360_ = lean_usize_add(v_x_1306_, v___x_1359_);
v_newNode_1361_ = l_Lean_PersistentHashMap_alterAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__3(v_add_1302_, v_val_1303_, v_node_1353_, v___x_1358_, v___x_1360_, v_x_1307_);
lean_inc_ref(v_newNode_1361_);
v___x_1362_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_1361_);
if (lean_obj_tag(v___x_1362_) == 0)
{
lean_object* v___x_1364_; 
if (v_isShared_1356_ == 0)
{
lean_ctor_set(v___x_1355_, 0, v_newNode_1361_);
v___x_1364_ = v___x_1355_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_newNode_1361_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
v___y_1321_ = v___x_1364_;
goto v___jp_1320_;
}
}
else
{
lean_object* v_val_1366_; lean_object* v_fst_1367_; lean_object* v_snd_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1375_; 
lean_dec_ref(v_newNode_1361_);
lean_del_object(v___x_1355_);
v_val_1366_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_val_1366_);
lean_dec_ref_known(v___x_1362_, 1);
v_fst_1367_ = lean_ctor_get(v_val_1366_, 0);
v_snd_1368_ = lean_ctor_get(v_val_1366_, 1);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_val_1366_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1370_ = v_val_1366_;
v_isShared_1371_ = v_isSharedCheck_1375_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_snd_1368_);
lean_inc(v_fst_1367_);
lean_dec(v_val_1366_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1375_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v___x_1373_; 
if (v_isShared_1371_ == 0)
{
v___x_1373_ = v___x_1370_;
goto v_reusejp_1372_;
}
else
{
lean_object* v_reuseFailAlloc_1374_; 
v_reuseFailAlloc_1374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1374_, 0, v_fst_1367_);
lean_ctor_set(v_reuseFailAlloc_1374_, 1, v_snd_1368_);
v___x_1373_ = v_reuseFailAlloc_1374_;
goto v_reusejp_1372_;
}
v_reusejp_1372_:
{
v___y_1321_ = v___x_1373_;
goto v___jp_1320_;
}
}
}
}
}
default: 
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = lean_box(0);
v___x_1378_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1302_, v_val_1303_, v___x_1377_);
if (lean_obj_tag(v___x_1378_) == 0)
{
lean_dec(v_x_1307_);
v___y_1321_ = v_v_1317_;
goto v___jp_1320_;
}
else
{
lean_object* v_val_1379_; lean_object* v___x_1380_; 
v_val_1379_ = lean_ctor_get(v___x_1378_, 0);
lean_inc(v_val_1379_);
lean_dec_ref_known(v___x_1378_, 1);
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v_x_1307_);
lean_ctor_set(v___x_1380_, 1, v_val_1379_);
v___y_1321_ = v___x_1380_;
goto v___jp_1320_;
}
}
}
v___jp_1320_:
{
lean_object* v___x_1322_; lean_object* v___x_1324_; 
v___x_1322_ = lean_array_fset(v_xs_x27_1319_, v_j_1311_, v___y_1321_);
lean_dec(v_j_1311_);
if (v_isShared_1316_ == 0)
{
lean_ctor_set(v___x_1315_, 0, v___x_1322_);
v___x_1324_ = v___x_1315_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___x_1322_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
}
}
else
{
lean_object* v_ks_1383_; lean_object* v_vs_1384_; lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1417_; 
v_ks_1383_ = lean_ctor_get(v_x_1304_, 0);
v_vs_1384_ = lean_ctor_get(v_x_1304_, 1);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_x_1304_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1386_ = v_x_1304_;
v_isShared_1387_ = v_isSharedCheck_1417_;
goto v_resetjp_1385_;
}
else
{
lean_inc(v_vs_1384_);
lean_inc(v_ks_1383_);
lean_dec(v_x_1304_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1417_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v___x_1388_; 
v___x_1388_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__4(v_ks_1383_, v_x_1307_);
if (lean_obj_tag(v___x_1388_) == 0)
{
lean_object* v___x_1390_; 
if (v_isShared_1387_ == 0)
{
v___x_1390_ = v___x_1386_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_ks_1383_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v_vs_1384_);
v___x_1390_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1391_ = lean_box(0);
v___x_1392_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1302_, v_val_1303_, v___x_1391_);
if (lean_obj_tag(v___x_1392_) == 0)
{
lean_dec(v_x_1307_);
return v___x_1390_;
}
else
{
lean_object* v_val_1393_; lean_object* v___x_1394_; 
v_val_1393_ = lean_ctor_get(v___x_1392_, 0);
lean_inc(v_val_1393_);
lean_dec_ref_known(v___x_1392_, 1);
v___x_1394_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v___x_1390_, v_x_1305_, v_x_1306_, v_x_1307_, v_val_1393_);
return v___x_1394_;
}
}
}
else
{
lean_object* v_val_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1416_; 
v_val_1396_ = lean_ctor_get(v___x_1388_, 0);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1398_ = v___x_1388_;
v_isShared_1399_ = v_isSharedCheck_1416_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_val_1396_);
lean_dec(v___x_1388_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1416_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v_v_x27_1400_; lean_object* v_keys_1401_; lean_object* v_vals_1402_; lean_object* v___x_1404_; 
v_v_x27_1400_ = lean_array_fget(v_vs_1384_, v_val_1396_);
lean_inc(v_val_1396_);
v_keys_1401_ = l_Array_eraseIdx___redArg(v_ks_1383_, v_val_1396_);
v_vals_1402_ = l_Array_eraseIdx___redArg(v_vs_1384_, v_val_1396_);
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 0, v_v_x27_1400_);
v___x_1404_ = v___x_1398_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_v_x27_1400_);
v___x_1404_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
lean_object* v___x_1405_; 
v___x_1405_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___lam__0(v_add_1302_, v_val_1303_, v___x_1404_);
if (lean_obj_tag(v___x_1405_) == 0)
{
lean_object* v___x_1407_; 
lean_dec(v_x_1307_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 1, v_vals_1402_);
lean_ctor_set(v___x_1386_, 0, v_keys_1401_);
v___x_1407_ = v___x_1386_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v_keys_1401_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v_vals_1402_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
return v___x_1407_;
}
}
else
{
lean_object* v_val_1409_; lean_object* v_keys_1410_; lean_object* v_vals_1411_; lean_object* v___x_1413_; 
v_val_1409_ = lean_ctor_get(v___x_1405_, 0);
lean_inc(v_val_1409_);
lean_dec_ref_known(v___x_1405_, 1);
v_keys_1410_ = lean_array_push(v_keys_1401_, v_x_1307_);
v_vals_1411_ = lean_array_push(v_vals_1402_, v_val_1409_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 1, v_vals_1411_);
lean_ctor_set(v___x_1386_, 0, v_keys_1410_);
v___x_1413_ = v___x_1386_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_keys_1410_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_vals_1411_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3___boxed(lean_object* v_add_1418_, lean_object* v_val_1419_, lean_object* v_x_1420_, lean_object* v_x_1421_, lean_object* v_x_1422_, lean_object* v_x_1423_){
_start:
{
uint8_t v_add_boxed_1424_; size_t v_x_6703__boxed_1425_; size_t v_x_6704__boxed_1426_; lean_object* v_res_1427_; 
v_add_boxed_1424_ = lean_unbox(v_add_1418_);
v_x_6703__boxed_1425_ = lean_unbox_usize(v_x_1421_);
lean_dec(v_x_1421_);
v_x_6704__boxed_1426_ = lean_unbox_usize(v_x_1422_);
lean_dec(v_x_1422_);
v_res_1427_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(v_add_boxed_1424_, v_val_1419_, v_x_1420_, v_x_6703__boxed_1425_, v_x_6704__boxed_1426_, v_x_1423_);
lean_dec_ref(v_val_1419_);
return v_res_1427_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(uint8_t v_add_1428_, lean_object* v_idx_1429_, lean_object* v_decl_x3f_1430_){
_start:
{
if (lean_obj_tag(v_decl_x3f_1430_) == 1)
{
lean_object* v_val_1431_; uint8_t v___x_1432_; 
v_val_1431_ = lean_ctor_get(v_decl_x3f_1430_, 0);
v___x_1432_ = l_Lean_LocalDecl_isAuxDecl(v_val_1431_);
if (v___x_1432_ == 0)
{
lean_object* v_root_1433_; size_t v_shift_1434_; lean_object* v_ordinary_1435_; lean_object* v_aux_1436_; lean_object* v___x_1438_; uint8_t v_isShared_1439_; uint8_t v_isSharedCheck_1451_; 
v_root_1433_ = lean_ctor_get(v_idx_1429_, 0);
v_shift_1434_ = lean_ctor_get_usize(v_idx_1429_, 3);
v_ordinary_1435_ = lean_ctor_get(v_idx_1429_, 1);
v_aux_1436_ = lean_ctor_get(v_idx_1429_, 2);
v_isSharedCheck_1451_ = !lean_is_exclusive(v_idx_1429_);
if (v_isSharedCheck_1451_ == 0)
{
v___x_1438_ = v_idx_1429_;
v_isShared_1439_ = v_isSharedCheck_1451_;
goto v_resetjp_1437_;
}
else
{
lean_inc(v_aux_1436_);
lean_inc(v_ordinary_1435_);
lean_inc(v_root_1433_);
lean_dec(v_idx_1429_);
v___x_1438_ = lean_box(0);
v_isShared_1439_ = v_isSharedCheck_1451_;
goto v_resetjp_1437_;
}
v_resetjp_1437_:
{
lean_object* v___x_1440_; uint64_t v___y_1442_; 
v___x_1440_ = l_Lean_LocalDecl_userName(v_val_1431_);
if (lean_obj_tag(v___x_1440_) == 0)
{
uint64_t v___x_1449_; 
v___x_1449_ = 1723ULL;
v___y_1442_ = v___x_1449_;
goto v___jp_1441_;
}
else
{
uint64_t v_hash_1450_; 
v_hash_1450_ = lean_ctor_get_uint64(v___x_1440_, sizeof(void*)*2);
v___y_1442_ = v_hash_1450_;
goto v___jp_1441_;
}
v___jp_1441_:
{
size_t v_h_1443_; size_t v___x_1444_; lean_object* v_ordinary_1445_; lean_object* v___x_1447_; 
v_h_1443_ = lean_uint64_to_usize(v___y_1442_);
v___x_1444_ = ((size_t)1ULL);
v_ordinary_1445_ = l_Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3(v_add_1428_, v_val_1431_, v_ordinary_1435_, v_h_1443_, v___x_1444_, v___x_1440_);
if (v_isShared_1439_ == 0)
{
lean_ctor_set(v___x_1438_, 1, v_ordinary_1445_);
v___x_1447_ = v___x_1438_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_root_1433_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v_ordinary_1445_);
lean_ctor_set(v_reuseFailAlloc_1448_, 2, v_aux_1436_);
lean_ctor_set_usize(v_reuseFailAlloc_1448_, 3, v_shift_1434_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
}
}
else
{
if (v_add_1428_ == 0)
{
lean_object* v_root_1452_; size_t v_shift_1453_; lean_object* v_ordinary_1454_; lean_object* v_aux_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1464_; 
v_root_1452_ = lean_ctor_get(v_idx_1429_, 0);
v_shift_1453_ = lean_ctor_get_usize(v_idx_1429_, 3);
v_ordinary_1454_ = lean_ctor_get(v_idx_1429_, 1);
v_aux_1455_ = lean_ctor_get(v_idx_1429_, 2);
v_isSharedCheck_1464_ = !lean_is_exclusive(v_idx_1429_);
if (v_isSharedCheck_1464_ == 0)
{
v___x_1457_ = v_idx_1429_;
v_isShared_1458_ = v_isSharedCheck_1464_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_aux_1455_);
lean_inc(v_ordinary_1454_);
lean_inc(v_root_1452_);
lean_dec(v_idx_1429_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1464_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1459_ = l_Lean_LocalDecl_index(v_val_1431_);
v___x_1460_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v___x_1459_, v_aux_1455_);
lean_dec(v___x_1459_);
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 2, v___x_1460_);
v___x_1462_ = v___x_1457_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v_root_1452_);
lean_ctor_set(v_reuseFailAlloc_1463_, 1, v_ordinary_1454_);
lean_ctor_set(v_reuseFailAlloc_1463_, 2, v___x_1460_);
lean_ctor_set_usize(v_reuseFailAlloc_1463_, 3, v_shift_1453_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
}
else
{
lean_object* v_root_1465_; size_t v_shift_1466_; lean_object* v_ordinary_1467_; lean_object* v_aux_1468_; lean_object* v___x_1469_; uint8_t v___x_1470_; 
v_root_1465_ = lean_ctor_get(v_idx_1429_, 0);
v_shift_1466_ = lean_ctor_get_usize(v_idx_1429_, 3);
v_ordinary_1467_ = lean_ctor_get(v_idx_1429_, 1);
v_aux_1468_ = lean_ctor_get(v_idx_1429_, 2);
v___x_1469_ = l_Lean_LocalDecl_index(v_val_1431_);
v___x_1470_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_1469_, v_aux_1468_);
if (v___x_1470_ == 0)
{
lean_object* v___x_1472_; uint8_t v_isShared_1473_; uint8_t v_isSharedCheck_1479_; 
lean_inc(v_aux_1468_);
lean_inc_ref(v_ordinary_1467_);
lean_inc_ref(v_root_1465_);
v_isSharedCheck_1479_ = !lean_is_exclusive(v_idx_1429_);
if (v_isSharedCheck_1479_ == 0)
{
lean_object* v_unused_1480_; lean_object* v_unused_1481_; lean_object* v_unused_1482_; 
v_unused_1480_ = lean_ctor_get(v_idx_1429_, 2);
lean_dec(v_unused_1480_);
v_unused_1481_ = lean_ctor_get(v_idx_1429_, 1);
lean_dec(v_unused_1481_);
v_unused_1482_ = lean_ctor_get(v_idx_1429_, 0);
lean_dec(v_unused_1482_);
v___x_1472_ = v_idx_1429_;
v_isShared_1473_ = v_isSharedCheck_1479_;
goto v_resetjp_1471_;
}
else
{
lean_dec(v_idx_1429_);
v___x_1472_ = lean_box(0);
v_isShared_1473_ = v_isSharedCheck_1479_;
goto v_resetjp_1471_;
}
v_resetjp_1471_:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1477_; 
v___x_1474_ = lean_box(0);
v___x_1475_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_1469_, v___x_1474_, v_aux_1468_);
if (v_isShared_1473_ == 0)
{
lean_ctor_set(v___x_1472_, 2, v___x_1475_);
v___x_1477_ = v___x_1472_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v_root_1465_);
lean_ctor_set(v_reuseFailAlloc_1478_, 1, v_ordinary_1467_);
lean_ctor_set(v_reuseFailAlloc_1478_, 2, v___x_1475_);
lean_ctor_set_usize(v_reuseFailAlloc_1478_, 3, v_shift_1466_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
}
else
{
lean_dec(v___x_1469_);
return v_idx_1429_;
}
}
}
}
else
{
return v_idx_1429_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl___boxed(lean_object* v_add_1483_, lean_object* v_idx_1484_, lean_object* v_decl_x3f_1485_){
_start:
{
uint8_t v_add_boxed_1486_; lean_object* v_res_1487_; 
v_add_boxed_1486_ = lean_unbox(v_add_1483_);
v_res_1487_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(v_add_boxed_1486_, v_idx_1484_, v_decl_x3f_1485_);
lean_dec(v_decl_x3f_1485_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0(lean_object* v_00_u03b2_1488_, lean_object* v_k_1489_, lean_object* v_t_1490_, lean_object* v_h_1491_){
_start:
{
lean_object* v___x_1492_; 
v___x_1492_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___redArg(v_k_1489_, v_t_1490_);
return v___x_1492_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0___boxed(lean_object* v_00_u03b2_1493_, lean_object* v_k_1494_, lean_object* v_t_1495_, lean_object* v_h_1496_){
_start:
{
lean_object* v_res_1497_; 
v_res_1497_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__0(v_00_u03b2_1493_, v_k_1494_, v_t_1495_, v_h_1496_);
lean_dec(v_k_1494_);
return v_res_1497_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1(lean_object* v_00_u03b2_1498_, lean_object* v_k_1499_, lean_object* v_t_1500_){
_start:
{
uint8_t v___x_1501_; 
v___x_1501_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v_k_1499_, v_t_1500_);
return v___x_1501_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___boxed(lean_object* v_00_u03b2_1502_, lean_object* v_k_1503_, lean_object* v_t_1504_){
_start:
{
uint8_t v_res_1505_; lean_object* v_r_1506_; 
v_res_1505_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1(v_00_u03b2_1502_, v_k_1503_, v_t_1504_);
lean_dec(v_t_1504_);
lean_dec(v_k_1503_);
v_r_1506_ = lean_box(v_res_1505_);
return v_r_1506_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2(lean_object* v_00_u03b2_1507_, lean_object* v_k_1508_, lean_object* v_v_1509_, lean_object* v_t_1510_, lean_object* v_hl_1511_){
_start:
{
lean_object* v___x_1512_; 
v___x_1512_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v_k_1508_, v_v_1509_, v_t_1510_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5(lean_object* v_00_u03b2_1513_, lean_object* v_x_1514_, size_t v_x_1515_, size_t v_x_1516_, lean_object* v_x_1517_, lean_object* v_x_1518_){
_start:
{
lean_object* v___x_1519_; 
v___x_1519_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___redArg(v_x_1514_, v_x_1515_, v_x_1516_, v_x_1517_, v_x_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5___boxed(lean_object* v_00_u03b2_1520_, lean_object* v_x_1521_, lean_object* v_x_1522_, lean_object* v_x_1523_, lean_object* v_x_1524_, lean_object* v_x_1525_){
_start:
{
size_t v_x_6999__boxed_1526_; size_t v_x_7000__boxed_1527_; lean_object* v_res_1528_; 
v_x_6999__boxed_1526_ = lean_unbox_usize(v_x_1522_);
lean_dec(v_x_1522_);
v_x_7000__boxed_1527_ = lean_unbox_usize(v_x_1523_);
lean_dec(v_x_1523_);
v_res_1528_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5(v_00_u03b2_1520_, v_x_1521_, v_x_6999__boxed_1526_, v_x_7000__boxed_1527_, v_x_1524_, v_x_1525_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7(lean_object* v_00_u03b2_1529_, lean_object* v_n_1530_, lean_object* v_k_1531_, lean_object* v_v_1532_){
_start:
{
lean_object* v___x_1533_; 
v___x_1533_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7___redArg(v_n_1530_, v_k_1531_, v_v_1532_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8(lean_object* v_00_u03b2_1534_, size_t v_depth_1535_, lean_object* v_keys_1536_, lean_object* v_vals_1537_, lean_object* v_heq_1538_, lean_object* v_i_1539_, lean_object* v_entries_1540_){
_start:
{
lean_object* v___x_1541_; 
v___x_1541_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___redArg(v_depth_1535_, v_keys_1536_, v_vals_1537_, v_i_1539_, v_entries_1540_);
return v___x_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8___boxed(lean_object* v_00_u03b2_1542_, lean_object* v_depth_1543_, lean_object* v_keys_1544_, lean_object* v_vals_1545_, lean_object* v_heq_1546_, lean_object* v_i_1547_, lean_object* v_entries_1548_){
_start:
{
size_t v_depth_boxed_1549_; lean_object* v_res_1550_; 
v_depth_boxed_1549_ = lean_unbox_usize(v_depth_1543_);
lean_dec(v_depth_1543_);
v_res_1550_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__8(v_00_u03b2_1542_, v_depth_boxed_1549_, v_keys_1544_, v_vals_1545_, v_heq_1546_, v_i_1547_, v_entries_1548_);
lean_dec_ref(v_vals_1545_);
lean_dec_ref(v_keys_1544_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8(lean_object* v_00_u03b2_1551_, lean_object* v_x_1552_, lean_object* v_x_1553_, lean_object* v_x_1554_, lean_object* v_x_1555_){
_start:
{
lean_object* v___x_1556_; 
v___x_1556_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_alterAux___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__3_spec__5_spec__7_spec__8___redArg(v_x_1552_, v_x_1553_, v_x_1554_, v_x_1555_);
return v___x_1556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(uint8_t v_add_1557_, lean_object* v_as_1558_, size_t v_i_1559_, size_t v_stop_1560_, lean_object* v_b_1561_){
_start:
{
uint8_t v___x_1562_; 
v___x_1562_ = lean_usize_dec_eq(v_i_1559_, v_stop_1560_);
if (v___x_1562_ == 0)
{
lean_object* v___x_1563_; lean_object* v___x_1564_; size_t v___x_1565_; size_t v___x_1566_; 
v___x_1563_ = lean_array_uget_borrowed(v_as_1558_, v_i_1559_);
v___x_1564_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl(v_add_1557_, v_b_1561_, v___x_1563_);
v___x_1565_ = ((size_t)1ULL);
v___x_1566_ = lean_usize_add(v_i_1559_, v___x_1565_);
v_i_1559_ = v___x_1566_;
v_b_1561_ = v___x_1564_;
goto _start;
}
else
{
return v_b_1561_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1___boxed(lean_object* v_add_1568_, lean_object* v_as_1569_, lean_object* v_i_1570_, lean_object* v_stop_1571_, lean_object* v_b_1572_){
_start:
{
uint8_t v_add_boxed_1573_; size_t v_i_boxed_1574_; size_t v_stop_boxed_1575_; lean_object* v_res_1576_; 
v_add_boxed_1573_ = lean_unbox(v_add_1568_);
v_i_boxed_1574_ = lean_unbox_usize(v_i_1570_);
lean_dec(v_i_1570_);
v_stop_boxed_1575_ = lean_unbox_usize(v_stop_1571_);
lean_dec(v_stop_1571_);
v_res_1576_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(v_add_boxed_1573_, v_as_1569_, v_i_boxed_1574_, v_stop_boxed_1575_, v_b_1572_);
lean_dec_ref(v_as_1569_);
return v_res_1576_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(uint8_t v_add_1577_, lean_object* v_idx_1578_, lean_object* v_t_1579_){
_start:
{
if (lean_obj_tag(v_t_1579_) == 0)
{
lean_object* v_cs_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
v_cs_1580_ = lean_ctor_get(v_t_1579_, 0);
v___x_1581_ = lean_unsigned_to_nat(0u);
v___x_1582_ = lean_array_get_size(v_cs_1580_);
v___x_1583_ = lean_nat_dec_lt(v___x_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
return v_idx_1578_;
}
else
{
size_t v___x_1584_; size_t v___x_1585_; lean_object* v___x_1586_; 
v___x_1584_ = ((size_t)0ULL);
v___x_1585_ = lean_usize_of_nat(v___x_1582_);
v___x_1586_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(v_add_1577_, v_cs_1580_, v___x_1584_, v___x_1585_, v_idx_1578_);
return v___x_1586_;
}
}
else
{
lean_object* v_vs_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v_vs_1587_ = lean_ctor_get(v_t_1579_, 0);
v___x_1588_ = lean_unsigned_to_nat(0u);
v___x_1589_ = lean_array_get_size(v_vs_1587_);
v___x_1590_ = lean_nat_dec_lt(v___x_1588_, v___x_1589_);
if (v___x_1590_ == 0)
{
return v_idx_1578_;
}
else
{
size_t v___x_1591_; size_t v___x_1592_; lean_object* v___x_1593_; 
v___x_1591_ = ((size_t)0ULL);
v___x_1592_ = lean_usize_of_nat(v___x_1589_);
v___x_1593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__1(v_add_1577_, v_vs_1587_, v___x_1591_, v___x_1592_, v_idx_1578_);
return v___x_1593_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(uint8_t v_add_1594_, lean_object* v_as_1595_, size_t v_i_1596_, size_t v_stop_1597_, lean_object* v_b_1598_){
_start:
{
uint8_t v___x_1599_; 
v___x_1599_ = lean_usize_dec_eq(v_i_1596_, v_stop_1597_);
if (v___x_1599_ == 0)
{
lean_object* v___x_1600_; lean_object* v___x_1601_; size_t v___x_1602_; size_t v___x_1603_; 
v___x_1600_ = lean_array_uget_borrowed(v_as_1595_, v_i_1596_);
v___x_1601_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v_add_1594_, v_b_1598_, v___x_1600_);
v___x_1602_ = ((size_t)1ULL);
v___x_1603_ = lean_usize_add(v_i_1596_, v___x_1602_);
v_i_1596_ = v___x_1603_;
v_b_1598_ = v___x_1601_;
goto _start;
}
else
{
return v_b_1598_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0___boxed(lean_object* v_add_1605_, lean_object* v_as_1606_, lean_object* v_i_1607_, lean_object* v_stop_1608_, lean_object* v_b_1609_){
_start:
{
uint8_t v_add_boxed_1610_; size_t v_i_boxed_1611_; size_t v_stop_boxed_1612_; lean_object* v_res_1613_; 
v_add_boxed_1610_ = lean_unbox(v_add_1605_);
v_i_boxed_1611_ = lean_unbox_usize(v_i_1607_);
lean_dec(v_i_1607_);
v_stop_boxed_1612_ = lean_unbox_usize(v_stop_1608_);
lean_dec(v_stop_1608_);
v_res_1613_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree_spec__0(v_add_boxed_1610_, v_as_1606_, v_i_boxed_1611_, v_stop_boxed_1612_, v_b_1609_);
lean_dec_ref(v_as_1606_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree___boxed(lean_object* v_add_1614_, lean_object* v_idx_1615_, lean_object* v_t_1616_){
_start:
{
uint8_t v_add_boxed_1617_; lean_object* v_res_1618_; 
v_add_boxed_1617_ = lean_unbox(v_add_1614_);
v_res_1618_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v_add_boxed_1617_, v_idx_1615_, v_t_1616_);
lean_dec_ref(v_t_1616_);
return v_res_1618_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1(lean_object* v_old_1619_, lean_object* v_new_1620_){
_start:
{
size_t v___x_1621_; size_t v___x_1622_; uint8_t v___x_1623_; 
v___x_1621_ = lean_ptr_addr(v_old_1619_);
v___x_1622_ = lean_ptr_addr(v_new_1620_);
v___x_1623_ = lean_usize_dec_eq(v___x_1621_, v___x_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1___boxed(lean_object* v_old_1624_, lean_object* v_new_1625_){
_start:
{
uint8_t v_res_1626_; lean_object* v_r_1627_; 
v_res_1626_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_unsafe__1(v_old_1624_, v_new_1625_);
lean_dec_ref(v_new_1625_);
lean_dec_ref(v_old_1624_);
v_r_1627_ = lean_box(v_res_1626_);
return v_r_1627_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(lean_object* v_cs_1628_, lean_object* v_cs_1629_, size_t v___x_1630_, size_t v___x_1631_, lean_object* v_range_1632_, lean_object* v_b_1633_, lean_object* v_i_1634_){
_start:
{
lean_object* v_stop_1635_; lean_object* v_step_1636_; lean_object* v_a_1638_; uint8_t v___x_1641_; 
v_stop_1635_ = lean_ctor_get(v_range_1632_, 1);
v_step_1636_ = lean_ctor_get(v_range_1632_, 2);
v___x_1641_ = lean_nat_dec_lt(v_i_1634_, v_stop_1635_);
if (v___x_1641_ == 0)
{
lean_dec(v_i_1634_);
return v_b_1633_;
}
else
{
lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = lean_array_get_size(v_cs_1628_);
v___x_1643_ = lean_nat_dec_lt(v_i_1634_, v___x_1642_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; uint8_t v___x_1645_; 
v___x_1644_ = lean_array_get_size(v_cs_1629_);
v___x_1645_ = lean_nat_dec_lt(v_i_1634_, v___x_1644_);
if (v___x_1645_ == 0)
{
v_a_1638_ = v_b_1633_;
goto v___jp_1637_;
}
else
{
lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1646_ = lean_array_fget_borrowed(v_cs_1629_, v_i_1634_);
v___x_1647_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1645_, v_b_1633_, v___x_1646_);
v_a_1638_ = v___x_1647_;
goto v___jp_1637_;
}
}
else
{
lean_object* v___x_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; 
v___x_1648_ = lean_array_fget_borrowed(v_cs_1628_, v_i_1634_);
v___x_1649_ = lean_array_get_size(v_cs_1629_);
v___x_1650_ = lean_nat_dec_lt(v_i_1634_, v___x_1649_);
if (v___x_1650_ == 0)
{
uint8_t v___x_1651_; lean_object* v___x_1652_; 
v___x_1651_ = lean_usize_dec_eq(v___x_1630_, v___x_1631_);
v___x_1652_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1651_, v_b_1633_, v___x_1648_);
v_a_1638_ = v___x_1652_;
goto v___jp_1637_;
}
else
{
lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1653_ = lean_array_fget_borrowed(v_cs_1629_, v_i_1634_);
v___x_1654_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_b_1633_, v___x_1648_, v___x_1653_);
v_a_1638_ = v___x_1654_;
goto v___jp_1637_;
}
}
}
v___jp_1637_:
{
lean_object* v___x_1639_; 
v___x_1639_ = lean_nat_add(v_i_1634_, v_step_1636_);
lean_dec(v_i_1634_);
v_b_1633_ = v_a_1638_;
v_i_1634_ = v___x_1639_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(lean_object* v_idx_1655_, lean_object* v_old_1656_, lean_object* v_new_1657_){
_start:
{
size_t v___x_1658_; size_t v___x_1659_; uint8_t v___x_1660_; 
v___x_1658_ = lean_ptr_addr(v_old_1656_);
v___x_1659_ = lean_ptr_addr(v_new_1657_);
v___x_1660_ = lean_usize_dec_eq(v___x_1658_, v___x_1659_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; 
v___x_1661_ = 1;
if (lean_obj_tag(v_old_1656_) == 0)
{
if (lean_obj_tag(v_new_1657_) == 0)
{
lean_object* v_cs_1665_; lean_object* v_cs_1666_; lean_object* v___x_1667_; lean_object* v___y_1669_; lean_object* v___x_1673_; lean_object* v___x_1674_; uint8_t v___x_1675_; 
v_cs_1665_ = lean_ctor_get(v_old_1656_, 0);
v_cs_1666_ = lean_ctor_get(v_new_1657_, 0);
v___x_1667_ = lean_unsigned_to_nat(0u);
v___x_1673_ = lean_array_get_size(v_cs_1665_);
v___x_1674_ = lean_array_get_size(v_cs_1666_);
v___x_1675_ = lean_nat_dec_le(v___x_1673_, v___x_1674_);
if (v___x_1675_ == 0)
{
v___y_1669_ = v___x_1673_;
goto v___jp_1668_;
}
else
{
v___y_1669_ = v___x_1674_;
goto v___jp_1668_;
}
v___jp_1668_:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___x_1670_ = lean_unsigned_to_nat(1u);
v___x_1671_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1667_);
lean_ctor_set(v___x_1671_, 1, v___y_1669_);
lean_ctor_set(v___x_1671_, 2, v___x_1670_);
v___x_1672_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1665_, v_cs_1666_, v___x_1658_, v___x_1659_, v___x_1671_, v_idx_1655_, v___x_1667_);
lean_dec_ref_known(v___x_1671_, 3);
return v___x_1672_;
}
}
else
{
goto v___jp_1662_;
}
}
else
{
goto v___jp_1662_;
}
v___jp_1662_:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1660_, v_idx_1655_, v_old_1656_);
v___x_1664_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateTree(v___x_1661_, v___x_1663_, v_new_1657_);
return v___x_1664_;
}
}
else
{
return v_idx_1655_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update___boxed(lean_object* v_idx_1676_, lean_object* v_old_1677_, lean_object* v_new_1678_){
_start:
{
lean_object* v_res_1679_; 
v_res_1679_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_idx_1676_, v_old_1677_, v_new_1678_);
lean_dec_ref(v_new_1678_);
lean_dec_ref(v_old_1677_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg___boxed(lean_object* v_cs_1680_, lean_object* v_cs_1681_, lean_object* v___x_1682_, lean_object* v___x_1683_, lean_object* v_range_1684_, lean_object* v_b_1685_, lean_object* v_i_1686_){
_start:
{
size_t v___x_971__boxed_1687_; size_t v___x_972__boxed_1688_; lean_object* v_res_1689_; 
v___x_971__boxed_1687_ = lean_unbox_usize(v___x_1682_);
lean_dec(v___x_1682_);
v___x_972__boxed_1688_ = lean_unbox_usize(v___x_1683_);
lean_dec(v___x_1683_);
v_res_1689_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1680_, v_cs_1681_, v___x_971__boxed_1687_, v___x_972__boxed_1688_, v_range_1684_, v_b_1685_, v_i_1686_);
lean_dec_ref(v_range_1684_);
lean_dec_ref(v_cs_1681_);
lean_dec_ref(v_cs_1680_);
return v_res_1689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0(lean_object* v_cs_1690_, lean_object* v_cs_1691_, size_t v___x_1692_, size_t v___x_1693_, lean_object* v_range_1694_, lean_object* v_b_1695_, lean_object* v_i_1696_, lean_object* v_hs_1697_, lean_object* v_hl_1698_){
_start:
{
lean_object* v___x_1699_; 
v___x_1699_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___redArg(v_cs_1690_, v_cs_1691_, v___x_1692_, v___x_1693_, v_range_1694_, v_b_1695_, v_i_1696_);
return v___x_1699_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0___boxed(lean_object* v_cs_1700_, lean_object* v_cs_1701_, lean_object* v___x_1702_, lean_object* v___x_1703_, lean_object* v_range_1704_, lean_object* v_b_1705_, lean_object* v_i_1706_, lean_object* v_hs_1707_, lean_object* v_hl_1708_){
_start:
{
size_t v___x_1037__boxed_1709_; size_t v___x_1038__boxed_1710_; lean_object* v_res_1711_; 
v___x_1037__boxed_1709_ = lean_unbox_usize(v___x_1702_);
lean_dec(v___x_1702_);
v___x_1038__boxed_1710_ = lean_unbox_usize(v___x_1703_);
lean_dec(v___x_1703_);
v_res_1711_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update_spec__0(v_cs_1700_, v_cs_1701_, v___x_1037__boxed_1709_, v___x_1038__boxed_1710_, v_range_1704_, v_b_1705_, v_i_1706_, v_hs_1707_, v_hl_1708_);
lean_dec_ref(v_range_1704_);
lean_dec_ref(v_cs_1701_);
lean_dec_ref(v_cs_1700_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Term_LocalNameIndex_refresh_spec__0(lean_object* v_x_1712_, lean_object* v_x_1713_){
_start:
{
lean_object* v_zero_1714_; uint8_t v_isZero_1715_; 
v_zero_1714_ = lean_unsigned_to_nat(0u);
v_isZero_1715_ = lean_nat_dec_eq(v_x_1712_, v_zero_1714_);
if (v_isZero_1715_ == 1)
{
lean_dec(v_x_1712_);
return v_x_1713_;
}
else
{
lean_object* v_one_1716_; lean_object* v_n_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v_one_1716_ = lean_unsigned_to_nat(1u);
v_n_1717_ = lean_nat_sub(v_x_1712_, v_one_1716_);
lean_dec(v_x_1712_);
v___x_1718_ = lean_mk_empty_array_with_capacity(v_one_1716_);
v___x_1719_ = lean_array_push(v___x_1718_, v_x_1713_);
v___x_1720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1720_, 0, v___x_1719_);
v_x_1712_ = v_n_1717_;
v_x_1713_ = v___x_1720_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(size_t v_shift_1722_, size_t v_shift_1723_, lean_object* v_root_1724_, size_t v_shift_1725_){
_start:
{
size_t v___y_1727_; uint8_t v___x_1733_; 
v___x_1733_ = lean_usize_dec_le(v_shift_1722_, v_shift_1723_);
if (v___x_1733_ == 0)
{
v___y_1727_ = v_shift_1722_;
goto v___jp_1726_;
}
else
{
v___y_1727_ = v_shift_1723_;
goto v___jp_1726_;
}
v___jp_1726_:
{
size_t v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v_levels_1731_; lean_object* v___x_1732_; 
v___x_1728_ = lean_usize_sub(v___y_1727_, v_shift_1725_);
v___x_1729_ = lean_usize_to_nat(v___x_1728_);
v___x_1730_ = lean_unsigned_to_nat(5u);
v_levels_1731_ = lean_nat_div(v___x_1729_, v___x_1730_);
lean_dec(v___x_1729_);
v___x_1732_ = l___private_Init_Data_Nat_Basic_0__Nat_iterateTR_loop___at___00Lean_Elab_Term_LocalNameIndex_refresh_spec__0(v_levels_1731_, v_root_1724_);
return v___x_1732_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0___boxed(lean_object* v_shift_1734_, lean_object* v_shift_1735_, lean_object* v_root_1736_, lean_object* v_shift_1737_){
_start:
{
size_t v_shift_boxed_1738_; size_t v_shift_boxed_1739_; size_t v_shift_boxed_1740_; lean_object* v_res_1741_; 
v_shift_boxed_1738_ = lean_unbox_usize(v_shift_1734_);
lean_dec(v_shift_1734_);
v_shift_boxed_1739_ = lean_unbox_usize(v_shift_1735_);
lean_dec(v_shift_1735_);
v_shift_boxed_1740_ = lean_unbox_usize(v_shift_1737_);
lean_dec(v_shift_1737_);
v_res_1741_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_boxed_1738_, v_shift_boxed_1739_, v_root_1736_, v_shift_boxed_1740_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_refresh(lean_object* v_idx_1742_, lean_object* v_decls_1743_){
_start:
{
lean_object* v_root_1744_; size_t v_shift_1745_; lean_object* v_root_1746_; size_t v_shift_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v_idx_1750_; lean_object* v_ordinary_1751_; lean_object* v_aux_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1759_; 
v_root_1744_ = lean_ctor_get(v_idx_1742_, 0);
v_shift_1745_ = lean_ctor_get_usize(v_idx_1742_, 3);
v_root_1746_ = lean_ctor_get(v_decls_1743_, 0);
lean_inc_ref_n(v_root_1746_, 2);
v_shift_1747_ = lean_ctor_get_usize(v_decls_1743_, 4);
lean_dec_ref(v_decls_1743_);
lean_inc_ref(v_root_1744_);
v___x_1748_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_1745_, v_shift_1747_, v_root_1744_, v_shift_1745_);
v___x_1749_ = l_Lean_Elab_Term_LocalNameIndex_refresh___lam__0(v_shift_1745_, v_shift_1747_, v_root_1746_, v_shift_1747_);
v_idx_1750_ = l___private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_update(v_idx_1742_, v___x_1748_, v___x_1749_);
lean_dec_ref(v___x_1749_);
lean_dec_ref(v___x_1748_);
v_ordinary_1751_ = lean_ctor_get(v_idx_1750_, 1);
v_aux_1752_ = lean_ctor_get(v_idx_1750_, 2);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_idx_1750_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; 
v_unused_1760_ = lean_ctor_get(v_idx_1750_, 0);
lean_dec(v_unused_1760_);
v___x_1754_ = v_idx_1750_;
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_aux_1752_);
lean_inc(v_ordinary_1751_);
lean_dec(v_idx_1750_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1759_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1757_; 
if (v_isShared_1755_ == 0)
{
lean_ctor_set(v___x_1754_, 0, v_root_1746_);
v___x_1757_ = v___x_1754_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(0, 3, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v_root_1746_);
lean_ctor_set(v_reuseFailAlloc_1758_, 1, v_ordinary_1751_);
lean_ctor_set(v_reuseFailAlloc_1758_, 2, v_aux_1752_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
lean_ctor_set_usize(v___x_1757_, 3, v_shift_1747_);
return v___x_1757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(lean_object* v_lctx_1761_, lean_object* v_init_1762_, lean_object* v_x_1763_){
_start:
{
if (lean_obj_tag(v_x_1763_) == 0)
{
lean_object* v_k_1764_; lean_object* v_l_1765_; lean_object* v_r_1766_; lean_object* v___x_1767_; lean_object* v_a_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; 
v_k_1764_ = lean_ctor_get(v_x_1763_, 1);
v_l_1765_ = lean_ctor_get(v_x_1763_, 3);
v_r_1766_ = lean_ctor_get(v_x_1763_, 4);
v___x_1767_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1761_, v_init_1762_, v_l_1765_);
v_a_1768_ = lean_ctor_get(v___x_1767_, 0);
lean_inc(v_a_1768_);
lean_dec_ref(v___x_1767_);
v___x_1769_ = l_Lean_LocalContext_getAt_x3f(v_lctx_1761_, v_k_1764_);
v___x_1770_ = l_Lean_PersistentArray_push___redArg(v_a_1768_, v___x_1769_);
v_init_1762_ = v___x_1770_;
v_x_1763_ = v_r_1766_;
goto _start;
}
else
{
lean_object* v___x_1772_; 
v___x_1772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1772_, 0, v_init_1762_);
return v___x_1772_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3___boxed(lean_object* v_lctx_1773_, lean_object* v_init_1774_, lean_object* v_x_1775_){
_start:
{
lean_object* v_res_1776_; 
v_res_1776_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1773_, v_init_1774_, v_x_1775_);
lean_dec(v_x_1775_);
lean_dec_ref(v_lctx_1773_);
return v_res_1776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(lean_object* v_snd_1777_, lean_object* v_____r_1778_, lean_object* v_positions_1779_){
_start:
{
lean_object* v_name_1780_; 
v_name_1780_ = lean_ctor_get(v_snd_1777_, 0);
if (lean_obj_tag(v_name_1780_) == 1)
{
lean_object* v_imported_1781_; lean_object* v_ctx_1782_; lean_object* v_scopes_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1793_; 
lean_inc_ref(v_name_1780_);
v_imported_1781_ = lean_ctor_get(v_snd_1777_, 1);
v_ctx_1782_ = lean_ctor_get(v_snd_1777_, 2);
v_scopes_1783_ = lean_ctor_get(v_snd_1777_, 3);
v_isSharedCheck_1793_ = !lean_is_exclusive(v_snd_1777_);
if (v_isSharedCheck_1793_ == 0)
{
lean_object* v_unused_1794_; 
v_unused_1794_ = lean_ctor_get(v_snd_1777_, 0);
lean_dec(v_unused_1794_);
v___x_1785_ = v_snd_1777_;
v_isShared_1786_ = v_isSharedCheck_1793_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_scopes_1783_);
lean_inc(v_ctx_1782_);
lean_inc(v_imported_1781_);
lean_dec(v_snd_1777_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1793_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v_pre_1787_; lean_object* v___x_1789_; 
v_pre_1787_ = lean_ctor_get(v_name_1780_, 0);
lean_inc(v_pre_1787_);
lean_dec_ref_known(v_name_1780_, 2);
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 0, v_pre_1787_);
v___x_1789_ = v___x_1785_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_pre_1787_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v_imported_1781_);
lean_ctor_set(v_reuseFailAlloc_1792_, 2, v_ctx_1782_);
lean_ctor_set(v_reuseFailAlloc_1792_, 3, v_scopes_1783_);
v___x_1789_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1790_, 0, v_positions_1779_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v___x_1791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1790_);
return v___x_1791_;
}
}
}
else
{
lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1795_, 0, v_positions_1779_);
lean_ctor_set(v___x_1795_, 1, v_snd_1777_);
v___x_1796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1795_);
return v___x_1796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1797_, lean_object* v_vals_1798_, lean_object* v_i_1799_, lean_object* v_k_1800_){
_start:
{
lean_object* v___x_1801_; uint8_t v___x_1802_; 
v___x_1801_ = lean_array_get_size(v_keys_1797_);
v___x_1802_ = lean_nat_dec_lt(v_i_1799_, v___x_1801_);
if (v___x_1802_ == 0)
{
lean_object* v___x_1803_; 
lean_dec(v_i_1799_);
v___x_1803_ = lean_box(0);
return v___x_1803_;
}
else
{
lean_object* v_k_x27_1804_; uint8_t v___x_1805_; 
v_k_x27_1804_ = lean_array_fget_borrowed(v_keys_1797_, v_i_1799_);
v___x_1805_ = lean_name_eq(v_k_1800_, v_k_x27_1804_);
if (v___x_1805_ == 0)
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = lean_unsigned_to_nat(1u);
v___x_1807_ = lean_nat_add(v_i_1799_, v___x_1806_);
lean_dec(v_i_1799_);
v_i_1799_ = v___x_1807_;
goto _start;
}
else
{
lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1809_ = lean_array_fget_borrowed(v_vals_1798_, v_i_1799_);
lean_dec(v_i_1799_);
lean_inc(v___x_1809_);
v___x_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1810_, 0, v___x_1809_);
return v___x_1810_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1811_, lean_object* v_vals_1812_, lean_object* v_i_1813_, lean_object* v_k_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_keys_1811_, v_vals_1812_, v_i_1813_, v_k_1814_);
lean_dec(v_k_1814_);
lean_dec_ref(v_vals_1812_);
lean_dec_ref(v_keys_1811_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(lean_object* v_x_1816_, size_t v_x_1817_, lean_object* v_x_1818_){
_start:
{
if (lean_obj_tag(v_x_1816_) == 0)
{
lean_object* v_es_1819_; lean_object* v___x_1820_; size_t v___x_1821_; size_t v___x_1822_; lean_object* v_j_1823_; lean_object* v___x_1824_; 
v_es_1819_ = lean_ctor_get(v_x_1816_, 0);
v___x_1820_ = lean_box(2);
v___x_1821_ = ((size_t)31ULL);
v___x_1822_ = lean_usize_land(v_x_1817_, v___x_1821_);
v_j_1823_ = lean_usize_to_nat(v___x_1822_);
v___x_1824_ = lean_array_get_borrowed(v___x_1820_, v_es_1819_, v_j_1823_);
lean_dec(v_j_1823_);
switch(lean_obj_tag(v___x_1824_))
{
case 0:
{
lean_object* v_key_1825_; lean_object* v_val_1826_; uint8_t v___x_1827_; 
v_key_1825_ = lean_ctor_get(v___x_1824_, 0);
v_val_1826_ = lean_ctor_get(v___x_1824_, 1);
v___x_1827_ = lean_name_eq(v_x_1818_, v_key_1825_);
if (v___x_1827_ == 0)
{
lean_object* v___x_1828_; 
v___x_1828_ = lean_box(0);
return v___x_1828_;
}
else
{
lean_object* v___x_1829_; 
lean_inc(v_val_1826_);
v___x_1829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1829_, 0, v_val_1826_);
return v___x_1829_;
}
}
case 1:
{
lean_object* v_node_1830_; size_t v___x_1831_; size_t v___x_1832_; 
v_node_1830_ = lean_ctor_get(v___x_1824_, 0);
v___x_1831_ = ((size_t)5ULL);
v___x_1832_ = lean_usize_shift_right(v_x_1817_, v___x_1831_);
v_x_1816_ = v_node_1830_;
v_x_1817_ = v___x_1832_;
goto _start;
}
default: 
{
lean_object* v___x_1834_; 
v___x_1834_ = lean_box(0);
return v___x_1834_;
}
}
}
else
{
lean_object* v_ks_1835_; lean_object* v_vs_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v_ks_1835_ = lean_ctor_get(v_x_1816_, 0);
v_vs_1836_ = lean_ctor_get(v_x_1816_, 1);
v___x_1837_ = lean_unsigned_to_nat(0u);
v___x_1838_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_ks_1835_, v_vs_1836_, v___x_1837_, v_x_1818_);
return v___x_1838_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg___boxed(lean_object* v_x_1839_, lean_object* v_x_1840_, lean_object* v_x_1841_){
_start:
{
size_t v_x_1813__boxed_1842_; lean_object* v_res_1843_; 
v_x_1813__boxed_1842_ = lean_unbox_usize(v_x_1840_);
lean_dec(v_x_1840_);
v_res_1843_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1839_, v_x_1813__boxed_1842_, v_x_1841_);
lean_dec(v_x_1841_);
lean_dec_ref(v_x_1839_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(lean_object* v_x_1844_, lean_object* v_x_1845_){
_start:
{
uint64_t v___y_1847_; 
if (lean_obj_tag(v_x_1845_) == 0)
{
uint64_t v___x_1850_; 
v___x_1850_ = 1723ULL;
v___y_1847_ = v___x_1850_;
goto v___jp_1846_;
}
else
{
uint64_t v_hash_1851_; 
v_hash_1851_ = lean_ctor_get_uint64(v_x_1845_, sizeof(void*)*2);
v___y_1847_ = v_hash_1851_;
goto v___jp_1846_;
}
v___jp_1846_:
{
size_t v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = lean_uint64_to_usize(v___y_1847_);
v___x_1849_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1844_, v___x_1848_, v_x_1845_);
return v___x_1849_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg___boxed(lean_object* v_x_1852_, lean_object* v_x_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_x_1852_, v_x_1853_);
lean_dec(v_x_1853_);
lean_dec_ref(v_x_1852_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(lean_object* v_idx_1855_, lean_object* v_a_1856_){
_start:
{
lean_object* v___y_1858_; lean_object* v_fst_1862_; lean_object* v_snd_1863_; lean_object* v_ordinary_1864_; lean_object* v___y_1866_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
v_fst_1862_ = lean_ctor_get(v_a_1856_, 0);
lean_inc(v_fst_1862_);
v_snd_1863_ = lean_ctor_get(v_a_1856_, 1);
lean_inc_n(v_snd_1863_, 2);
lean_dec_ref(v_a_1856_);
v_ordinary_1864_ = lean_ctor_get(v_idx_1855_, 1);
v___x_1869_ = l_Lean_MacroScopesView_review(v_snd_1863_);
v___x_1870_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_ordinary_1864_, v___x_1869_);
lean_dec(v___x_1869_);
if (lean_obj_tag(v___x_1870_) == 1)
{
lean_object* v_val_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; 
v_val_1871_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_val_1871_);
lean_dec_ref_known(v___x_1870_, 1);
v___x_1872_ = lean_unsigned_to_nat(0u);
v___x_1873_ = l_Std_DTreeMap_Internal_Impl_maxKey_x21___redArg(v___x_1872_, v_val_1871_);
lean_dec(v_val_1871_);
v___x_1874_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__1___redArg(v___x_1873_, v_fst_1862_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_box(0);
v___x_1876_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Elab_Term_LocalNameIndex_0__Lean_Elab_Term_LocalNameIndex_updateDecl_spec__2___redArg(v___x_1873_, v___x_1875_, v_fst_1862_);
v___y_1866_ = v___x_1876_;
goto v___jp_1865_;
}
else
{
lean_dec(v___x_1873_);
v___y_1866_ = v_fst_1862_;
goto v___jp_1865_;
}
}
else
{
lean_object* v___x_1877_; lean_object* v___x_1878_; 
lean_dec(v___x_1870_);
v___x_1877_ = lean_box(0);
v___x_1878_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(v_snd_1863_, v___x_1877_, v_fst_1862_);
v___y_1858_ = v___x_1878_;
goto v___jp_1857_;
}
v___jp_1857_:
{
if (lean_obj_tag(v___y_1858_) == 0)
{
lean_object* v_a_1859_; 
v_a_1859_ = lean_ctor_get(v___y_1858_, 0);
lean_inc(v_a_1859_);
lean_dec_ref_known(v___y_1858_, 1);
return v_a_1859_;
}
else
{
lean_object* v_a_1860_; 
v_a_1860_ = lean_ctor_get(v___y_1858_, 0);
lean_inc(v_a_1860_);
lean_dec_ref_known(v___y_1858_, 1);
v_a_1856_ = v_a_1860_;
goto _start;
}
}
v___jp_1865_:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1867_ = lean_box(0);
v___x_1868_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___lam__0(v_snd_1863_, v___x_1867_, v___y_1866_);
v___y_1858_ = v___x_1868_;
goto v___jp_1857_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg___boxed(lean_object* v_idx_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v_res_1881_; 
v_res_1881_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1879_, v_a_1880_);
lean_dec_ref(v_idx_1879_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(lean_object* v_as_1882_, size_t v_i_1883_, size_t v_stop_1884_, lean_object* v_b_1885_){
_start:
{
uint8_t v___x_1886_; 
v___x_1886_ = lean_usize_dec_eq(v_i_1883_, v_stop_1884_);
if (v___x_1886_ == 0)
{
lean_object* v___x_1887_; lean_object* v___x_1888_; size_t v___x_1889_; size_t v___x_1890_; 
v___x_1887_ = lean_array_uget_borrowed(v_as_1882_, v_i_1883_);
lean_inc(v___x_1887_);
v___x_1888_ = l_Lean_PersistentArray_push___redArg(v_b_1885_, v___x_1887_);
v___x_1889_ = ((size_t)1ULL);
v___x_1890_ = lean_usize_add(v_i_1883_, v___x_1889_);
v_i_1883_ = v___x_1890_;
v_b_1885_ = v___x_1888_;
goto _start;
}
else
{
return v_b_1885_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2___boxed(lean_object* v_as_1892_, lean_object* v_i_1893_, lean_object* v_stop_1894_, lean_object* v_b_1895_){
_start:
{
size_t v_i_boxed_1896_; size_t v_stop_boxed_1897_; lean_object* v_res_1898_; 
v_i_boxed_1896_ = lean_unbox_usize(v_i_1893_);
lean_dec(v_i_1893_);
v_stop_boxed_1897_ = lean_unbox_usize(v_stop_1894_);
lean_dec(v_stop_1894_);
v_res_1898_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(v_as_1892_, v_i_boxed_1896_, v_stop_boxed_1897_, v_b_1895_);
lean_dec_ref(v_as_1892_);
return v_res_1898_;
}
}
static lean_object* _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0(void){
_start:
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; 
v___x_1899_ = lean_unsigned_to_nat(32u);
v___x_1900_ = lean_mk_empty_array_with_capacity(v___x_1899_);
v___x_1901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1900_);
return v___x_1901_;
}
}
static lean_object* _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1(void){
_start:
{
size_t v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1902_ = ((size_t)5ULL);
v___x_1903_ = lean_unsigned_to_nat(0u);
v___x_1904_ = lean_unsigned_to_nat(32u);
v___x_1905_ = lean_mk_empty_array_with_capacity(v___x_1904_);
v___x_1906_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0);
v___x_1907_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1907_, 0, v___x_1906_);
lean_ctor_set(v___x_1907_, 1, v___x_1905_);
lean_ctor_set(v___x_1907_, 2, v___x_1903_);
lean_ctor_set(v___x_1907_, 3, v___x_1903_);
lean_ctor_set_usize(v___x_1907_, 4, v___x_1902_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates(lean_object* v_idx_1908_, lean_object* v_lctx_1909_, lean_object* v_view_1910_){
_start:
{
lean_object* v_aux_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v_decls_1914_; lean_object* v_fst_1915_; 
v_aux_1911_ = lean_ctor_get(v_idx_1908_, 2);
lean_inc(v_aux_1911_);
v___x_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1912_, 0, v_aux_1911_);
lean_ctor_set(v___x_1912_, 1, v_view_1910_);
v___x_1913_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1908_, v___x_1912_);
v_decls_1914_ = lean_ctor_get(v_lctx_1909_, 1);
lean_inc_ref(v_decls_1914_);
v_fst_1915_ = lean_ctor_get(v___x_1913_, 0);
lean_inc(v_fst_1915_);
lean_dec_ref(v___x_1913_);
if (lean_obj_tag(v_fst_1915_) == 0)
{
lean_object* v_tail_1916_; lean_object* v___x_1917_; lean_object* v___y_1919_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v_a_1927_; 
v_tail_1916_ = lean_ctor_get(v_decls_1914_, 1);
lean_inc_ref(v_tail_1916_);
lean_dec_ref(v_decls_1914_);
v___x_1917_ = lean_unsigned_to_nat(0u);
v___x_1925_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__1);
v___x_1926_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__3(v_lctx_1909_, v___x_1925_, v_fst_1915_);
lean_dec_ref_known(v_fst_1915_, 5);
lean_dec_ref(v_lctx_1909_);
v_a_1927_ = lean_ctor_get(v___x_1926_, 0);
lean_inc(v_a_1927_);
lean_dec_ref(v___x_1926_);
v___y_1919_ = v_a_1927_;
goto v___jp_1918_;
v___jp_1918_:
{
lean_object* v___x_1920_; uint8_t v___x_1921_; 
v___x_1920_ = lean_array_get_size(v_tail_1916_);
v___x_1921_ = lean_nat_dec_lt(v___x_1917_, v___x_1920_);
if (v___x_1921_ == 0)
{
lean_dec_ref(v_tail_1916_);
return v___y_1919_;
}
else
{
size_t v___x_1922_; size_t v___x_1923_; lean_object* v___x_1924_; 
v___x_1922_ = ((size_t)0ULL);
v___x_1923_ = lean_usize_of_nat(v___x_1920_);
v___x_1924_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__2(v_tail_1916_, v___x_1922_, v___x_1923_, v___y_1919_);
lean_dec_ref(v_tail_1916_);
return v___x_1924_;
}
}
}
else
{
lean_object* v_tail_1928_; lean_object* v___x_1930_; uint8_t v_isShared_1931_; uint8_t v_isSharedCheck_1939_; 
lean_dec_ref(v_lctx_1909_);
v_tail_1928_ = lean_ctor_get(v_decls_1914_, 1);
v_isSharedCheck_1939_ = !lean_is_exclusive(v_decls_1914_);
if (v_isSharedCheck_1939_ == 0)
{
lean_object* v_unused_1940_; lean_object* v_unused_1941_; lean_object* v_unused_1942_; 
v_unused_1940_ = lean_ctor_get(v_decls_1914_, 3);
lean_dec(v_unused_1940_);
v_unused_1941_ = lean_ctor_get(v_decls_1914_, 2);
lean_dec(v_unused_1941_);
v_unused_1942_ = lean_ctor_get(v_decls_1914_, 0);
lean_dec(v_unused_1942_);
v___x_1930_ = v_decls_1914_;
v_isShared_1931_ = v_isSharedCheck_1939_;
goto v_resetjp_1929_;
}
else
{
lean_inc(v_tail_1928_);
lean_dec(v_decls_1914_);
v___x_1930_ = lean_box(0);
v_isShared_1931_ = v_isSharedCheck_1939_;
goto v_resetjp_1929_;
}
v_resetjp_1929_:
{
lean_object* v___x_1932_; lean_object* v___x_1933_; size_t v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1937_; 
v___x_1932_ = lean_obj_once(&l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0, &l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0_once, _init_l_Lean_Elab_Term_LocalNameIndex_candidates___closed__0);
v___x_1933_ = lean_array_get_size(v_tail_1928_);
v___x_1934_ = ((size_t)5ULL);
v___x_1935_ = lean_unsigned_to_nat(0u);
if (v_isShared_1931_ == 0)
{
lean_ctor_set(v___x_1930_, 3, v___x_1935_);
lean_ctor_set(v___x_1930_, 2, v___x_1933_);
lean_ctor_set(v___x_1930_, 0, v___x_1932_);
v___x_1937_ = v___x_1930_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1938_; 
v_reuseFailAlloc_1938_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_1938_, 0, v___x_1932_);
lean_ctor_set(v_reuseFailAlloc_1938_, 1, v_tail_1928_);
lean_ctor_set(v_reuseFailAlloc_1938_, 2, v___x_1933_);
lean_ctor_set(v_reuseFailAlloc_1938_, 3, v___x_1935_);
v___x_1937_ = v_reuseFailAlloc_1938_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
lean_ctor_set_usize(v___x_1937_, 4, v___x_1934_);
return v___x_1937_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_LocalNameIndex_candidates___boxed(lean_object* v_idx_1943_, lean_object* v_lctx_1944_, lean_object* v_view_1945_){
_start:
{
lean_object* v_res_1946_; 
v_res_1946_ = l_Lean_Elab_Term_LocalNameIndex_candidates(v_idx_1943_, v_lctx_1944_, v_view_1945_);
lean_dec_ref(v_idx_1943_);
return v_res_1946_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0(lean_object* v_00_u03b2_1947_, lean_object* v_x_1948_, lean_object* v_x_1949_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___redArg(v_x_1948_, v_x_1949_);
return v___x_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0___boxed(lean_object* v_00_u03b2_1951_, lean_object* v_x_1952_, lean_object* v_x_1953_){
_start:
{
lean_object* v_res_1954_; 
v_res_1954_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0(v_00_u03b2_1951_, v_x_1952_, v_x_1953_);
lean_dec(v_x_1953_);
lean_dec_ref(v_x_1952_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1(lean_object* v_idx_1955_, lean_object* v_inst_1956_, lean_object* v_a_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___redArg(v_idx_1955_, v_a_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1___boxed(lean_object* v_idx_1959_, lean_object* v_inst_1960_, lean_object* v_a_1961_){
_start:
{
lean_object* v_res_1962_; 
v_res_1962_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__1(v_idx_1959_, v_inst_1960_, v_a_1961_);
lean_dec_ref(v_idx_1959_);
return v_res_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0(lean_object* v_00_u03b2_1963_, lean_object* v_x_1964_, size_t v_x_1965_, lean_object* v_x_1966_){
_start:
{
lean_object* v___x_1967_; 
v___x_1967_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___redArg(v_x_1964_, v_x_1965_, v_x_1966_);
return v___x_1967_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1968_, lean_object* v_x_1969_, lean_object* v_x_1970_, lean_object* v_x_1971_){
_start:
{
size_t v_x_2031__boxed_1972_; lean_object* v_res_1973_; 
v_x_2031__boxed_1972_ = lean_unbox_usize(v_x_1970_);
lean_dec(v_x_1970_);
v_res_1973_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0(v_00_u03b2_1968_, v_x_1969_, v_x_2031__boxed_1972_, v_x_1971_);
lean_dec(v_x_1971_);
lean_dec_ref(v_x_1969_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1974_, lean_object* v_keys_1975_, lean_object* v_vals_1976_, lean_object* v_heq_1977_, lean_object* v_i_1978_, lean_object* v_k_1979_){
_start:
{
lean_object* v___x_1980_; 
v___x_1980_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___redArg(v_keys_1975_, v_vals_1976_, v_i_1978_, v_k_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1981_, lean_object* v_keys_1982_, lean_object* v_vals_1983_, lean_object* v_heq_1984_, lean_object* v_i_1985_, lean_object* v_k_1986_){
_start:
{
lean_object* v_res_1987_; 
v_res_1987_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Elab_Term_LocalNameIndex_candidates_spec__0_spec__0_spec__1(v_00_u03b2_1981_, v_keys_1982_, v_vals_1983_, v_heq_1984_, v_i_1985_, v_k_1986_);
lean_dec(v_k_1986_);
lean_dec_ref(v_vals_1983_);
lean_dec_ref(v_keys_1982_);
return v_res_1987_;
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
