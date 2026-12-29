// Lean compiler output
// Module: Lean.ConstMap
// Imports: public import Lean.ConstTrie public import Lean.Declaration public import Lean.Data.PersistentHashMap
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
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_foldlMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_PersistentHashMap_forM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_ImportedConsts_empty___redArg();
lean_object* l_Lean_PersistentHashMap_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_imported_consts_find_entry_core(lean_object*, lean_object*);
lean_object* lean_imported_consts_find_entry_cached(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstMap_0__Lean_ImportedConsts_findConstEntryCachedImpl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstEntryCached_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstEntryCached_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstCached_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstCached_x3f___boxed(lean_object*, lean_object*);
lean_object* lean_imported_consts_find_mod_idx_cached(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstMap_0__Lean_ImportedConsts_findConstModIdxCachedImpl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstModIdxCached_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstModIdxCached_x3f___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedConstMap___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstMap___closed__0;
static lean_once_cell_t l_Lean_instInhabitedConstMap___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstMap___closed__1;
static lean_once_cell_t l_Lean_instInhabitedConstMap___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstMap___closed__2;
static lean_once_cell_t l_Lean_instInhabitedConstMap___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstMap___closed__3;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstMap;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstMap_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldStage2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldStage2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_fold(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_toList___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ConstMap_toList___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ConstMap_toList___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ConstMap_toList___closed__0 = (const lean_object*)&l_Lean_ConstMap_toList___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ConstMap_toList(lean_object*);
LEAN_EXPORT lean_object* lean_imported_consts_find_entry_core(lean_object* v_t_1_, lean_object* v_n_2_){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1_, v_n_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstMap_0__Lean_ImportedConsts_findConstEntryCachedImpl___boxed(lean_object* v_cache_x3f_7_, lean_object* v_t_8_, lean_object* v_n_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = lean_imported_consts_find_entry_cached(v_cache_x3f_7_, v_t_8_, v_n_9_);
lean_dec(v_n_9_);
lean_dec_ref(v_t_8_);
lean_dec(v_cache_x3f_7_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstEntryCached_x3f(lean_object* v_t_11_, lean_object* v_n_12_){
_start:
{
lean_object* v_cache_x3f_13_; lean_object* v___x_14_; 
v_cache_x3f_13_ = lean_ctor_get(v_t_11_, 0);
v___x_14_ = lean_imported_consts_find_entry_cached(v_cache_x3f_13_, v_t_11_, v_n_12_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstEntryCached_x3f___boxed(lean_object* v_t_15_, lean_object* v_n_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = l_Lean_ImportedConsts_findConstEntryCached_x3f(v_t_15_, v_n_16_);
lean_dec(v_n_16_);
lean_dec_ref(v_t_15_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstCached_x3f(lean_object* v_t_18_, lean_object* v_n_19_){
_start:
{
lean_object* v_cache_x3f_20_; lean_object* v___x_21_; 
v_cache_x3f_20_ = lean_ctor_get(v_t_18_, 0);
v___x_21_ = lean_imported_consts_find_entry_cached(v_cache_x3f_20_, v_t_18_, v_n_19_);
if (!lean_is_scalar(v___x_21_))
{
lean_object* v_val_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_31_; 
v_val_23_ = lean_ctor_get(v___x_21_, 0);
v_isSharedCheck_31_ = !lean_is_exclusive(v___x_21_);
if (v_isSharedCheck_31_ == 0)
{
v___x_25_ = v___x_21_;
v_isShared_26_ = v_isSharedCheck_31_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_val_23_);
lean_dec(v___x_21_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_31_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v_fst_27_; lean_object* v___x_29_; 
v_fst_27_ = lean_ctor_get(v_val_23_, 0);
lean_inc(v_fst_27_);
lean_dec(v_val_23_);
if (v_isShared_26_ == 0)
{
lean_ctor_set(v___x_25_, 0, v_fst_27_);
v___x_29_ = v___x_25_;
goto v_reusejp_28_;
}
else
{
lean_object* v_reuseFailAlloc_30_; 
v_reuseFailAlloc_30_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_30_, 0, v_fst_27_);
v___x_29_ = v_reuseFailAlloc_30_;
goto v_reusejp_28_;
}
v_reusejp_28_:
{
return v___x_29_;
}
}
}
else
{
lean_object* v___x_22_; 
v___x_22_ = lean_box(0);
return v___x_22_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstCached_x3f___boxed(lean_object* v_t_32_, lean_object* v_n_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lean_ImportedConsts_findConstCached_x3f(v_t_32_, v_n_33_);
lean_dec(v_n_33_);
lean_dec_ref(v_t_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstMap_0__Lean_ImportedConsts_findConstModIdxCachedImpl___boxed(lean_object* v_cache_x3f_38_, lean_object* v_t_39_, lean_object* v_n_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = lean_imported_consts_find_mod_idx_cached(v_cache_x3f_38_, v_t_39_, v_n_40_);
lean_dec(v_n_40_);
lean_dec_ref(v_t_39_);
lean_dec(v_cache_x3f_38_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstModIdxCached_x3f(lean_object* v_t_42_, lean_object* v_n_43_){
_start:
{
lean_object* v_cache_x3f_44_; lean_object* v___x_45_; lean_object* v_zero_46_; uint8_t v_isZero_47_; 
v_cache_x3f_44_ = lean_ctor_get(v_t_42_, 0);
v___x_45_ = lean_imported_consts_find_mod_idx_cached(v_cache_x3f_44_, v_t_42_, v_n_43_);
v_zero_46_ = lean_unsigned_to_nat(0u);
v_isZero_47_ = lean_nat_dec_eq(v___x_45_, v_zero_46_);
if (v_isZero_47_ == 1)
{
lean_object* v___x_48_; 
lean_dec(v___x_45_);
v___x_48_ = lean_box(0);
return v___x_48_;
}
else
{
lean_object* v_one_49_; lean_object* v_n_50_; lean_object* v___x_51_; 
v_one_49_ = lean_unsigned_to_nat(1u);
v_n_50_ = lean_nat_sub(v___x_45_, v_one_49_);
lean_dec(v___x_45_);
v___x_51_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_51_, 0, v_n_50_);
return v___x_51_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findConstModIdxCached_x3f___boxed(lean_object* v_t_52_, lean_object* v_n_53_){
_start:
{
lean_object* v_res_54_; 
v_res_54_ = l_Lean_ImportedConsts_findConstModIdxCached_x3f(v_t_52_, v_n_53_);
lean_dec(v_n_53_);
lean_dec_ref(v_t_52_);
return v_res_54_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstMap___closed__0(void){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_55_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstMap___closed__1(void){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_56_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstMap___closed__2(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = lean_obj_once(&l_Lean_instInhabitedConstMap___closed__1, &l_Lean_instInhabitedConstMap___closed__1_once, _init_l_Lean_instInhabitedConstMap___closed__1);
v___x_58_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
return v___x_58_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstMap___closed__3(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_59_ = lean_obj_once(&l_Lean_instInhabitedConstMap___closed__2, &l_Lean_instInhabitedConstMap___closed__2_once, _init_l_Lean_instInhabitedConstMap___closed__2);
v___x_60_ = lean_obj_once(&l_Lean_instInhabitedConstMap___closed__0, &l_Lean_instInhabitedConstMap___closed__0_once, _init_l_Lean_instInhabitedConstMap___closed__0);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v___x_59_);
return v___x_61_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstMap(void){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lean_obj_once(&l_Lean_instInhabitedConstMap___closed__3, &l_Lean_instInhabitedConstMap___closed__3_once, _init_l_Lean_instInhabitedConstMap___closed__3);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_63_, lean_object* v_vals_64_, lean_object* v_k_65_, lean_object* v_miss_66_, size_t v_i_67_){
_start:
{
size_t v___x_68_; uint8_t v___x_69_; 
v___x_68_ = lean_array_size(v_keys_63_);
v___x_69_ = lean_usize_dec_lt(v_i_67_, v___x_68_);
if (v___x_69_ == 0)
{
lean_inc(v_miss_66_);
return v_miss_66_;
}
else
{
lean_object* v_key_70_; uint8_t v___x_71_; 
v_key_70_ = lean_array_uget_borrowed(v_keys_63_, v_i_67_);
v___x_71_ = lean_name_eq(v_k_65_, v_key_70_);
if (v___x_71_ == 0)
{
size_t v___x_72_; size_t v___x_73_; 
v___x_72_ = ((size_t)1ULL);
v___x_73_ = lean_usize_add(v_i_67_, v___x_72_);
v_i_67_ = v___x_73_;
goto _start;
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = lean_array_uget_borrowed(v_vals_64_, v_i_67_);
lean_inc(v___x_75_);
v___x_76_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
return v___x_76_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_77_, lean_object* v_vals_78_, lean_object* v_k_79_, lean_object* v_miss_80_, lean_object* v_i_81_){
_start:
{
size_t v_i_boxed_82_; lean_object* v_res_83_; 
v_i_boxed_82_ = lean_unbox_usize(v_i_81_);
lean_dec(v_i_81_);
v_res_83_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_77_, v_vals_78_, v_k_79_, v_miss_80_, v_i_boxed_82_);
lean_dec(v_miss_80_);
lean_dec(v_k_79_);
lean_dec_ref(v_vals_78_);
lean_dec_ref(v_keys_77_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_84_, size_t v_x_85_, lean_object* v_x_86_){
_start:
{
if (lean_ptr_tag(v_x_84_) == 0)
{
lean_object* v_es_87_; lean_object* v___x_88_; size_t v___x_89_; size_t v___x_90_; lean_object* v_j_91_; lean_object* v___x_92_; 
v_es_87_ = lean_ctor_get(v_x_84_, 0);
v___x_88_ = lean_box(2);
v___x_89_ = ((size_t)31ULL);
v___x_90_ = lean_usize_land(v_x_85_, v___x_89_);
v_j_91_ = lean_usize_to_nat(v___x_90_);
v___x_92_ = lean_array_get_borrowed(v___x_88_, v_es_87_, v_j_91_);
lean_dec(v_j_91_);
switch(lean_obj_tag(v___x_92_))
{
case 0:
{
lean_object* v_key_93_; lean_object* v_val_94_; uint8_t v___x_95_; 
v_key_93_ = lean_ctor_get(v___x_92_, 0);
v_val_94_ = lean_ctor_get(v___x_92_, 1);
v___x_95_ = lean_name_eq(v_x_86_, v_key_93_);
if (v___x_95_ == 0)
{
lean_object* v___x_96_; 
v___x_96_ = lean_box(0);
return v___x_96_;
}
else
{
lean_object* v___x_97_; 
lean_inc(v_val_94_);
v___x_97_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_97_, 0, v_val_94_);
return v___x_97_;
}
}
case 1:
{
lean_object* v_node_98_; size_t v___x_99_; size_t v___x_100_; 
v_node_98_ = lean_ctor_get(v___x_92_, 0);
v___x_99_ = ((size_t)5ULL);
v___x_100_ = lean_usize_shift_right(v_x_85_, v___x_99_);
v_x_84_ = v_node_98_;
v_x_85_ = v___x_100_;
goto _start;
}
case 2:
{
lean_object* v___x_102_; 
v___x_102_ = lean_box(0);
return v___x_102_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_103_; lean_object* v_vs_104_; lean_object* v___x_105_; size_t v_i_106_; lean_object* v___x_107_; 
v_ks_103_ = lean_ctor_get(v_x_84_, 0);
v_vs_104_ = lean_ctor_get(v_x_84_, 1);
v___x_105_ = lean_box(0);
v_i_106_ = ((size_t)0ULL);
v___x_107_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_103_, v_vs_104_, v_x_86_, v___x_105_, v_i_106_);
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_108_, lean_object* v_x_109_, lean_object* v_x_110_){
_start:
{
size_t v_x_194__boxed_111_; lean_object* v_res_112_; 
v_x_194__boxed_111_ = lean_unbox_usize(v_x_109_);
lean_dec(v_x_109_);
v_res_112_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(v_x_108_, v_x_194__boxed_111_, v_x_110_);
lean_dec(v_x_110_);
lean_dec_ref(v_x_108_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(lean_object* v_x_113_, lean_object* v_x_114_){
_start:
{
uint64_t v___y_116_; 
if (lean_obj_tag(v_x_114_) == 0)
{
uint64_t v___x_119_; 
v___x_119_ = 1723ULL;
v___y_116_ = v___x_119_;
goto v___jp_115_;
}
else
{
uint64_t v_hash_120_; 
v_hash_120_ = lean_ctor_get_uint64(v_x_114_, sizeof(void*)*2);
v___y_116_ = v_hash_120_;
goto v___jp_115_;
}
v___jp_115_:
{
size_t v___x_117_; lean_object* v___x_118_; 
v___x_117_ = lean_uint64_to_usize(v___y_116_);
v___x_118_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(v_x_113_, v___x_117_, v_x_114_);
return v___x_118_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg___boxed(lean_object* v_x_121_, lean_object* v_x_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_x_121_, v_x_122_);
lean_dec(v_x_122_);
lean_dec_ref(v_x_121_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f(lean_object* v_m_124_, lean_object* v_n_125_){
_start:
{
lean_object* v_map_u2081_126_; lean_object* v_map_u2082_127_; lean_object* v___x_128_; 
v_map_u2081_126_ = lean_ctor_get(v_m_124_, 0);
v_map_u2082_127_ = lean_ctor_get(v_m_124_, 1);
v___x_128_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_map_u2082_127_, v_n_125_);
if (!lean_is_scalar(v___x_128_))
{
return v___x_128_;
}
else
{
lean_object* v_cache_x3f_129_; lean_object* v___x_130_; 
v_cache_x3f_129_ = lean_ctor_get(v_map_u2081_126_, 0);
v___x_130_ = lean_imported_consts_find_entry_cached(v_cache_x3f_129_, v_map_u2081_126_, v_n_125_);
if (!lean_is_scalar(v___x_130_))
{
lean_object* v_val_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_139_; 
v_val_131_ = lean_ctor_get(v___x_130_, 0);
v_isSharedCheck_139_ = !lean_is_exclusive(v___x_130_);
if (v_isSharedCheck_139_ == 0)
{
v___x_133_ = v___x_130_;
v_isShared_134_ = v_isSharedCheck_139_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_val_131_);
lean_dec(v___x_130_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_139_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v_fst_135_; lean_object* v___x_137_; 
v_fst_135_ = lean_ctor_get(v_val_131_, 0);
lean_inc(v_fst_135_);
lean_dec(v_val_131_);
if (v_isShared_134_ == 0)
{
lean_ctor_set(v___x_133_, 0, v_fst_135_);
v___x_137_ = v___x_133_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_138_; 
v_reuseFailAlloc_138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_138_, 0, v_fst_135_);
v___x_137_ = v_reuseFailAlloc_138_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
return v___x_137_;
}
}
}
else
{
return v___x_128_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f___boxed(lean_object* v_m_140_, lean_object* v_n_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_Lean_ConstMap_find_x3f(v_m_140_, v_n_141_);
lean_dec(v_n_141_);
lean_dec_ref(v_m_140_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0(lean_object* v_00_u03b2_143_, lean_object* v_x_144_, lean_object* v_x_145_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_x_144_, v_x_145_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_147_, lean_object* v_x_148_, lean_object* v_x_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0(v_00_u03b2_147_, v_x_148_, v_x_149_);
lean_dec(v_x_149_);
lean_dec_ref(v_x_148_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_151_, lean_object* v_x_152_, size_t v_x_153_, lean_object* v_x_154_){
_start:
{
lean_object* v___x_155_; 
v___x_155_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(v_x_152_, v_x_153_, v_x_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_156_, lean_object* v_x_157_, lean_object* v_x_158_, lean_object* v_x_159_){
_start:
{
size_t v_x_286__boxed_160_; lean_object* v_res_161_; 
v_x_286__boxed_160_ = lean_unbox_usize(v_x_158_);
lean_dec(v_x_158_);
v_res_161_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0(v_00_u03b2_156_, v_x_157_, v_x_286__boxed_160_, v_x_159_);
lean_dec(v_x_159_);
lean_dec_ref(v_x_157_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_162_, lean_object* v_keys_163_, lean_object* v_vals_164_, lean_object* v_heq_165_, lean_object* v_k_166_, lean_object* v_miss_167_, size_t v_i_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_163_, v_vals_164_, v_k_166_, v_miss_167_, v_i_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_170_, lean_object* v_keys_171_, lean_object* v_vals_172_, lean_object* v_heq_173_, lean_object* v_k_174_, lean_object* v_miss_175_, lean_object* v_i_176_){
_start:
{
size_t v_i_boxed_177_; lean_object* v_res_178_; 
v_i_boxed_177_ = lean_unbox_usize(v_i_176_);
lean_dec(v_i_176_);
v_res_178_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_170_, v_keys_171_, v_vals_172_, v_heq_173_, v_k_174_, v_miss_175_, v_i_boxed_177_);
lean_dec(v_miss_175_);
lean_dec(v_k_174_);
lean_dec_ref(v_vals_172_);
lean_dec_ref(v_keys_171_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27(lean_object* v_m_179_, lean_object* v_n_180_){
_start:
{
lean_object* v_map_u2081_181_; lean_object* v_map_u2082_182_; lean_object* v_cache_x3f_183_; lean_object* v___x_184_; 
v_map_u2081_181_ = lean_ctor_get(v_m_179_, 0);
v_map_u2082_182_ = lean_ctor_get(v_m_179_, 1);
v_cache_x3f_183_ = lean_ctor_get(v_map_u2081_181_, 0);
v___x_184_ = lean_imported_consts_find_entry_cached(v_cache_x3f_183_, v_map_u2081_181_, v_n_180_);
if (!lean_is_scalar(v___x_184_))
{
lean_object* v_val_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_194_; 
v_val_186_ = lean_ctor_get(v___x_184_, 0);
v_isSharedCheck_194_ = !lean_is_exclusive(v___x_184_);
if (v_isSharedCheck_194_ == 0)
{
v___x_188_ = v___x_184_;
v_isShared_189_ = v_isSharedCheck_194_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_val_186_);
lean_dec(v___x_184_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_194_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v_fst_190_; lean_object* v___x_192_; 
v_fst_190_ = lean_ctor_get(v_val_186_, 0);
lean_inc(v_fst_190_);
lean_dec(v_val_186_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 0, v_fst_190_);
v___x_192_ = v___x_188_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_fst_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
else
{
lean_object* v___x_185_; 
v___x_185_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_map_u2082_182_, v_n_180_);
return v___x_185_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27___boxed(lean_object* v_m_195_, lean_object* v_n_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_ConstMap_find_x3f_x27(v_m_195_, v_n_196_);
lean_dec(v_n_196_);
lean_dec_ref(v_m_195_);
return v_res_197_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_198_, lean_object* v_k_199_, uint8_t v_miss_200_, size_t v_i_201_){
_start:
{
size_t v___x_202_; uint8_t v___x_203_; 
v___x_202_ = lean_array_size(v_keys_198_);
v___x_203_ = lean_usize_dec_lt(v_i_201_, v___x_202_);
if (v___x_203_ == 0)
{
return v_miss_200_;
}
else
{
lean_object* v_key_204_; uint8_t v___x_205_; 
v_key_204_ = lean_array_uget_borrowed(v_keys_198_, v_i_201_);
v___x_205_ = lean_name_eq(v_k_199_, v_key_204_);
if (v___x_205_ == 0)
{
size_t v___x_206_; size_t v___x_207_; 
v___x_206_ = ((size_t)1ULL);
v___x_207_ = lean_usize_add(v_i_201_, v___x_206_);
v_i_201_ = v___x_207_;
goto _start;
}
else
{
return v___x_205_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_209_, lean_object* v_k_210_, lean_object* v_miss_211_, lean_object* v_i_212_){
_start:
{
uint8_t v_miss_boxed_213_; size_t v_i_boxed_214_; uint8_t v_res_215_; lean_object* v_r_216_; 
v_miss_boxed_213_ = lean_unbox(v_miss_211_);
v_i_boxed_214_ = lean_unbox_usize(v_i_212_);
lean_dec(v_i_212_);
v_res_215_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(v_keys_209_, v_k_210_, v_miss_boxed_213_, v_i_boxed_214_);
lean_dec(v_k_210_);
lean_dec_ref(v_keys_209_);
v_r_216_ = lean_box(v_res_215_);
return v_r_216_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(lean_object* v_x_217_, size_t v_x_218_, lean_object* v_x_219_){
_start:
{
if (lean_ptr_tag(v_x_217_) == 0)
{
lean_object* v_es_220_; lean_object* v___x_221_; size_t v___x_222_; size_t v___x_223_; lean_object* v_j_224_; lean_object* v___x_225_; 
v_es_220_ = lean_ctor_get(v_x_217_, 0);
v___x_221_ = lean_box(2);
v___x_222_ = ((size_t)31ULL);
v___x_223_ = lean_usize_land(v_x_218_, v___x_222_);
v_j_224_ = lean_usize_to_nat(v___x_223_);
v___x_225_ = lean_array_get_borrowed(v___x_221_, v_es_220_, v_j_224_);
lean_dec(v_j_224_);
switch(lean_obj_tag(v___x_225_))
{
case 0:
{
lean_object* v_key_226_; uint8_t v___x_227_; 
v_key_226_ = lean_ctor_get(v___x_225_, 0);
v___x_227_ = lean_name_eq(v_x_219_, v_key_226_);
return v___x_227_;
}
case 1:
{
lean_object* v_node_228_; size_t v___x_229_; size_t v___x_230_; 
v_node_228_ = lean_ctor_get(v___x_225_, 0);
v___x_229_ = ((size_t)5ULL);
v___x_230_ = lean_usize_shift_right(v_x_218_, v___x_229_);
v_x_217_ = v_node_228_;
v_x_218_ = v___x_230_;
goto _start;
}
case 2:
{
uint8_t v___x_232_; 
v___x_232_ = 0;
return v___x_232_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_233_; uint8_t v___x_234_; size_t v_i_235_; uint8_t v___x_236_; 
v_ks_233_ = lean_ctor_get(v_x_217_, 0);
v___x_234_ = 0;
v_i_235_ = ((size_t)0ULL);
v___x_236_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(v_ks_233_, v_x_219_, v___x_234_, v_i_235_);
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg___boxed(lean_object* v_x_237_, lean_object* v_x_238_, lean_object* v_x_239_){
_start:
{
size_t v_x_200__boxed_240_; uint8_t v_res_241_; lean_object* v_r_242_; 
v_x_200__boxed_240_ = lean_unbox_usize(v_x_238_);
lean_dec(v_x_238_);
v_res_241_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(v_x_237_, v_x_200__boxed_240_, v_x_239_);
lean_dec(v_x_239_);
lean_dec_ref(v_x_237_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(lean_object* v_x_243_, lean_object* v_x_244_){
_start:
{
uint64_t v___y_246_; 
if (lean_obj_tag(v_x_244_) == 0)
{
uint64_t v___x_249_; 
v___x_249_ = 1723ULL;
v___y_246_ = v___x_249_;
goto v___jp_245_;
}
else
{
uint64_t v_hash_250_; 
v_hash_250_ = lean_ctor_get_uint64(v_x_244_, sizeof(void*)*2);
v___y_246_ = v_hash_250_;
goto v___jp_245_;
}
v___jp_245_:
{
size_t v___x_247_; uint8_t v___x_248_; 
v___x_247_ = lean_uint64_to_usize(v___y_246_);
v___x_248_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(v_x_243_, v___x_247_, v_x_244_);
return v___x_248_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg___boxed(lean_object* v_x_251_, lean_object* v_x_252_){
_start:
{
uint8_t v_res_253_; lean_object* v_r_254_; 
v_res_253_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(v_x_251_, v_x_252_);
lean_dec(v_x_252_);
lean_dec_ref(v_x_251_);
v_r_254_ = lean_box(v_res_253_);
return v_r_254_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstMap_contains(lean_object* v_m_255_, lean_object* v_n_256_){
_start:
{
lean_object* v_map_u2081_257_; lean_object* v_map_u2082_258_; uint8_t v___x_259_; 
v_map_u2081_257_ = lean_ctor_get(v_m_255_, 0);
v_map_u2082_258_ = lean_ctor_get(v_m_255_, 1);
v___x_259_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(v_map_u2082_258_, v_n_256_);
if (v___x_259_ == 0)
{
lean_object* v_cache_x3f_260_; lean_object* v___x_261_; 
v_cache_x3f_260_ = lean_ctor_get(v_map_u2081_257_, 0);
v___x_261_ = lean_imported_consts_find_entry_cached(v_cache_x3f_260_, v_map_u2081_257_, v_n_256_);
if (!lean_is_scalar(v___x_261_))
{
uint8_t v___x_262_; 
lean_dec_ref_known(v___x_261_, 1);
v___x_262_ = 1;
return v___x_262_;
}
else
{
return v___x_259_;
}
}
else
{
return v___x_259_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_contains___boxed(lean_object* v_m_263_, lean_object* v_n_264_){
_start:
{
uint8_t v_res_265_; lean_object* v_r_266_; 
v_res_265_ = l_Lean_ConstMap_contains(v_m_263_, v_n_264_);
lean_dec(v_n_264_);
lean_dec_ref(v_m_263_);
v_r_266_ = lean_box(v_res_265_);
return v_r_266_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0(lean_object* v_00_u03b2_267_, lean_object* v_x_268_, lean_object* v_x_269_){
_start:
{
uint8_t v___x_270_; 
v___x_270_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(v_x_268_, v_x_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___boxed(lean_object* v_00_u03b2_271_, lean_object* v_x_272_, lean_object* v_x_273_){
_start:
{
uint8_t v_res_274_; lean_object* v_r_275_; 
v_res_274_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0(v_00_u03b2_271_, v_x_272_, v_x_273_);
lean_dec(v_x_273_);
lean_dec_ref(v_x_272_);
v_r_275_ = lean_box(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0(lean_object* v_00_u03b2_276_, lean_object* v_x_277_, size_t v_x_278_, lean_object* v_x_279_){
_start:
{
uint8_t v___x_280_; 
v___x_280_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(v_x_277_, v_x_278_, v_x_279_);
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___boxed(lean_object* v_00_u03b2_281_, lean_object* v_x_282_, lean_object* v_x_283_, lean_object* v_x_284_){
_start:
{
size_t v_x_272__boxed_285_; uint8_t v_res_286_; lean_object* v_r_287_; 
v_x_272__boxed_285_ = lean_unbox_usize(v_x_283_);
lean_dec(v_x_283_);
v_res_286_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0(v_00_u03b2_281_, v_x_282_, v_x_272__boxed_285_, v_x_284_);
lean_dec(v_x_284_);
lean_dec_ref(v_x_282_);
v_r_287_ = lean_box(v_res_286_);
return v_r_287_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_288_, lean_object* v_keys_289_, lean_object* v_vals_290_, lean_object* v_heq_291_, lean_object* v_k_292_, uint8_t v_miss_293_, size_t v_i_294_){
_start:
{
uint8_t v___x_295_; 
v___x_295_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(v_keys_289_, v_k_292_, v_miss_293_, v_i_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_296_, lean_object* v_keys_297_, lean_object* v_vals_298_, lean_object* v_heq_299_, lean_object* v_k_300_, lean_object* v_miss_301_, lean_object* v_i_302_){
_start:
{
uint8_t v_miss_boxed_303_; size_t v_i_boxed_304_; uint8_t v_res_305_; lean_object* v_r_306_; 
v_miss_boxed_303_ = lean_unbox(v_miss_301_);
v_i_boxed_304_ = lean_unbox_usize(v_i_302_);
lean_dec(v_i_302_);
v_res_305_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1(v_00_u03b2_296_, v_keys_297_, v_vals_298_, v_heq_299_, v_k_300_, v_miss_boxed_303_, v_i_boxed_304_);
lean_dec(v_k_300_);
lean_dec_ref(v_vals_298_);
lean_dec_ref(v_keys_297_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_307_, lean_object* v_x_308_, lean_object* v_x_309_, lean_object* v_x_310_){
_start:
{
lean_object* v_ks_311_; lean_object* v_vs_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_336_; 
v_ks_311_ = lean_ctor_get(v_x_307_, 0);
v_vs_312_ = lean_ctor_get(v_x_307_, 1);
v_isSharedCheck_336_ = !lean_is_exclusive(v_x_307_);
if (v_isSharedCheck_336_ == 0)
{
v___x_314_ = v_x_307_;
v_isShared_315_ = v_isSharedCheck_336_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_vs_312_);
lean_inc(v_ks_311_);
lean_dec(v_x_307_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_336_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_316_ = lean_array_get_size(v_ks_311_);
v___x_317_ = lean_nat_dec_lt(v_x_308_, v___x_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_321_; 
lean_dec(v_x_308_);
v___x_318_ = lean_array_push(v_ks_311_, v_x_309_);
v___x_319_ = lean_array_push(v_vs_312_, v_x_310_);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 1, v___x_319_);
lean_ctor_set(v___x_314_, 0, v___x_318_);
v___x_321_ = v___x_314_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v___x_319_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
else
{
lean_object* v_k_x27_323_; uint8_t v___x_324_; 
v_k_x27_323_ = lean_array_fget_borrowed(v_ks_311_, v_x_308_);
v___x_324_ = lean_name_eq(v_x_309_, v_k_x27_323_);
if (v___x_324_ == 0)
{
lean_object* v___x_326_; 
if (v_isShared_315_ == 0)
{
v___x_326_ = v___x_314_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_ks_311_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_vs_312_);
v___x_326_ = v_reuseFailAlloc_330_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = lean_unsigned_to_nat(1u);
v___x_328_ = lean_nat_add(v_x_308_, v___x_327_);
lean_dec(v_x_308_);
v_x_307_ = v___x_326_;
v_x_308_ = v___x_328_;
goto _start;
}
}
else
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_334_; 
v___x_331_ = lean_array_fset(v_ks_311_, v_x_308_, v_x_309_);
v___x_332_ = lean_array_fset(v_vs_312_, v_x_308_, v_x_310_);
lean_dec(v_x_308_);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 1, v___x_332_);
lean_ctor_set(v___x_314_, 0, v___x_331_);
v___x_334_ = v___x_314_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v___x_331_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v___x_332_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_n_337_, lean_object* v_k_338_, lean_object* v_v_339_){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = lean_unsigned_to_nat(0u);
v___x_341_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_n_337_, v___x_340_, v_k_338_, v_v_339_);
return v___x_341_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(lean_object* v_x_343_, size_t v_x_344_, size_t v_x_345_, lean_object* v_x_346_, lean_object* v_x_347_){
_start:
{
if (lean_ptr_tag(v_x_343_) == 0)
{
lean_object* v_es_348_; size_t v___x_349_; size_t v___x_350_; lean_object* v_j_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v_es_348_ = lean_ctor_get(v_x_343_, 0);
v___x_349_ = ((size_t)31ULL);
v___x_350_ = lean_usize_land(v_x_344_, v___x_349_);
v_j_351_ = lean_usize_to_nat(v___x_350_);
v___x_352_ = lean_array_get_size(v_es_348_);
v___x_353_ = lean_nat_dec_lt(v_j_351_, v___x_352_);
if (v___x_353_ == 0)
{
lean_dec(v_j_351_);
lean_dec(v_x_347_);
lean_dec(v_x_346_);
return v_x_343_;
}
else
{
lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_393_; 
lean_inc_ref(v_es_348_);
v_isSharedCheck_393_ = !lean_is_exclusive(v_x_343_);
if (v_isSharedCheck_393_ == 0)
{
lean_object* v_unused_394_; 
v_unused_394_ = lean_ctor_get(v_x_343_, 0);
lean_dec(v_unused_394_);
v___x_355_ = v_x_343_;
v_isShared_356_ = v_isSharedCheck_393_;
goto v_resetjp_354_;
}
else
{
lean_dec(v_x_343_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_393_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v_xs_357_; lean_object* v_v_358_; lean_object* v___x_359_; lean_object* v_xs_x27_360_; lean_object* v___y_362_; 
v_xs_357_ = lean_ensure_exclusive_array(v_es_348_);
v_v_358_ = lean_array_fget_borrowed(v_xs_357_, v_j_351_);
v___x_359_ = lean_box(0);
v_xs_x27_360_ = lean_array_fset_exclusive_no_dec(v_xs_357_, v_j_351_, v___x_359_);
switch(lean_obj_tag(v_v_358_))
{
case 0:
{
lean_object* v_key_367_; lean_object* v_val_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_378_; 
v_key_367_ = lean_ctor_get(v_v_358_, 0);
v_val_368_ = lean_ctor_get(v_v_358_, 1);
v_isSharedCheck_378_ = !lean_is_exclusive(v_v_358_);
if (v_isSharedCheck_378_ == 0)
{
v___x_370_ = v_v_358_;
v_isShared_371_ = v_isSharedCheck_378_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_val_368_);
lean_inc(v_key_367_);
lean_dec(v_v_358_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_378_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
uint8_t v___x_372_; 
v___x_372_ = lean_name_eq(v_x_346_, v_key_367_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; lean_object* v___x_374_; 
lean_del_object(v___x_370_);
v___x_373_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_367_, v_val_368_, v_x_346_, v_x_347_);
v___x_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_374_, 0, v___x_373_);
v___y_362_ = v___x_374_;
goto v___jp_361_;
}
else
{
lean_object* v___x_376_; 
lean_dec(v_val_368_);
lean_dec(v_key_367_);
if (v_isShared_371_ == 0)
{
lean_ctor_set(v___x_370_, 1, v_x_347_);
lean_ctor_set(v___x_370_, 0, v_x_346_);
v___x_376_ = v___x_370_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v_x_346_);
lean_ctor_set(v_reuseFailAlloc_377_, 1, v_x_347_);
v___x_376_ = v_reuseFailAlloc_377_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
v___y_362_ = v___x_376_;
goto v___jp_361_;
}
}
}
}
case 1:
{
lean_object* v_node_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_391_; 
v_node_379_ = lean_ctor_get(v_v_358_, 0);
v_isSharedCheck_391_ = !lean_is_exclusive(v_v_358_);
if (v_isSharedCheck_391_ == 0)
{
v___x_381_ = v_v_358_;
v_isShared_382_ = v_isSharedCheck_391_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_node_379_);
lean_dec(v_v_358_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_391_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
size_t v___x_383_; size_t v___x_384_; size_t v___x_385_; size_t v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_383_ = ((size_t)5ULL);
v___x_384_ = lean_usize_shift_right(v_x_344_, v___x_383_);
v___x_385_ = ((size_t)1ULL);
v___x_386_ = lean_usize_add(v_x_345_, v___x_385_);
v___x_387_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_node_379_, v___x_384_, v___x_386_, v_x_346_, v_x_347_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v___x_387_);
v___x_389_ = v___x_381_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_387_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
v___y_362_ = v___x_389_;
goto v___jp_361_;
}
}
}
case 2:
{
lean_object* v___x_392_; 
v___x_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_392_, 0, v_x_346_);
lean_ctor_set(v___x_392_, 1, v_x_347_);
v___y_362_ = v___x_392_;
goto v___jp_361_;
}
default: LEAN_UNREACHABLE();
}
v___jp_361_:
{
lean_object* v___x_363_; lean_object* v___x_365_; 
v___x_363_ = lean_array_fset(v_xs_x27_360_, v_j_351_, v___y_362_);
lean_dec(v_j_351_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 0, v___x_363_);
v___x_365_ = v___x_355_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_363_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
}
}
else
{
lean_object* v_ks_395_; lean_object* v_vs_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_414_; 
v_ks_395_ = lean_ctor_get(v_x_343_, 0);
v_vs_396_ = lean_ctor_get(v_x_343_, 1);
v_isSharedCheck_414_ = !lean_is_exclusive(v_x_343_);
if (v_isSharedCheck_414_ == 0)
{
v___x_398_ = v_x_343_;
v_isShared_399_ = v_isSharedCheck_414_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_vs_396_);
lean_inc(v_ks_395_);
lean_dec(v_x_343_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_414_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v___x_401_; 
if (v_isShared_399_ == 0)
{
v___x_401_ = v___x_398_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_ks_395_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v_vs_396_);
v___x_401_ = v_reuseFailAlloc_413_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
lean_object* v_newNode_402_; size_t v___x_403_; uint8_t v___x_404_; 
v_newNode_402_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1___redArg(v___x_401_, v_x_346_, v_x_347_);
v___x_403_ = ((size_t)7ULL);
v___x_404_ = lean_usize_dec_le(v___x_403_, v_x_345_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_405_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_402_);
v___x_406_ = lean_unsigned_to_nat(4u);
v___x_407_ = lean_nat_dec_lt(v___x_405_, v___x_406_);
lean_dec(v___x_405_);
if (v___x_407_ == 0)
{
lean_object* v_ks_408_; lean_object* v_vs_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v_ks_408_ = lean_ctor_get(v_newNode_402_, 0);
lean_inc_ref(v_ks_408_);
v_vs_409_ = lean_ctor_get(v_newNode_402_, 1);
lean_inc_ref(v_vs_409_);
lean_dec_ref(v_newNode_402_);
v___x_410_ = lean_unsigned_to_nat(0u);
v___x_411_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0);
v___x_412_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(v_x_345_, v_ks_408_, v_vs_409_, v___x_410_, v___x_411_);
lean_dec_ref(v_vs_409_);
lean_dec_ref(v_ks_408_);
return v___x_412_;
}
else
{
return v_newNode_402_;
}
}
else
{
return v_newNode_402_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(size_t v_depth_415_, lean_object* v_keys_416_, lean_object* v_vals_417_, lean_object* v_i_418_, lean_object* v_entries_419_){
_start:
{
lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_420_ = lean_array_get_size(v_keys_416_);
v___x_421_ = lean_nat_dec_lt(v_i_418_, v___x_420_);
if (v___x_421_ == 0)
{
lean_dec(v_i_418_);
return v_entries_419_;
}
else
{
lean_object* v_k_422_; lean_object* v_v_423_; uint64_t v___y_425_; 
v_k_422_ = lean_array_fget_borrowed(v_keys_416_, v_i_418_);
v_v_423_ = lean_array_fget_borrowed(v_vals_417_, v_i_418_);
if (lean_obj_tag(v_k_422_) == 0)
{
uint64_t v___x_436_; 
v___x_436_ = 1723ULL;
v___y_425_ = v___x_436_;
goto v___jp_424_;
}
else
{
uint64_t v_hash_437_; 
v_hash_437_ = lean_ctor_get_uint64(v_k_422_, sizeof(void*)*2);
v___y_425_ = v_hash_437_;
goto v___jp_424_;
}
v___jp_424_:
{
size_t v_h_426_; size_t v___x_427_; lean_object* v___x_428_; size_t v___x_429_; size_t v___x_430_; size_t v___x_431_; size_t v_h_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
v_h_426_ = lean_uint64_to_usize(v___y_425_);
v___x_427_ = ((size_t)5ULL);
v___x_428_ = lean_unsigned_to_nat(1u);
v___x_429_ = ((size_t)1ULL);
v___x_430_ = lean_usize_sub(v_depth_415_, v___x_429_);
v___x_431_ = lean_usize_mul(v___x_427_, v___x_430_);
v_h_432_ = lean_usize_shift_right(v_h_426_, v___x_431_);
v___x_433_ = lean_nat_add(v_i_418_, v___x_428_);
lean_dec(v_i_418_);
lean_inc(v_v_423_);
lean_inc(v_k_422_);
v___x_434_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_entries_419_, v_h_432_, v_depth_415_, v_k_422_, v_v_423_);
v_i_418_ = v___x_433_;
v_entries_419_ = v___x_434_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_438_, lean_object* v_keys_439_, lean_object* v_vals_440_, lean_object* v_i_441_, lean_object* v_entries_442_){
_start:
{
size_t v_depth_boxed_443_; lean_object* v_res_444_; 
v_depth_boxed_443_ = lean_unbox_usize(v_depth_438_);
lean_dec(v_depth_438_);
v_res_444_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(v_depth_boxed_443_, v_keys_439_, v_vals_440_, v_i_441_, v_entries_442_);
lean_dec_ref(v_vals_440_);
lean_dec_ref(v_keys_439_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___boxed(lean_object* v_x_445_, lean_object* v_x_446_, lean_object* v_x_447_, lean_object* v_x_448_, lean_object* v_x_449_){
_start:
{
size_t v_x_359__boxed_450_; size_t v_x_360__boxed_451_; lean_object* v_res_452_; 
v_x_359__boxed_450_ = lean_unbox_usize(v_x_446_);
lean_dec(v_x_446_);
v_x_360__boxed_451_ = lean_unbox_usize(v_x_447_);
lean_dec(v_x_447_);
v_res_452_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_x_445_, v_x_359__boxed_450_, v_x_360__boxed_451_, v_x_448_, v_x_449_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0___redArg(lean_object* v_x_453_, lean_object* v_x_454_, lean_object* v_x_455_){
_start:
{
uint64_t v___y_457_; 
if (lean_obj_tag(v_x_454_) == 0)
{
uint64_t v___x_461_; 
v___x_461_ = 1723ULL;
v___y_457_ = v___x_461_;
goto v___jp_456_;
}
else
{
uint64_t v_hash_462_; 
v_hash_462_ = lean_ctor_get_uint64(v_x_454_, sizeof(void*)*2);
v___y_457_ = v_hash_462_;
goto v___jp_456_;
}
v___jp_456_:
{
size_t v___x_458_; size_t v___x_459_; lean_object* v___x_460_; 
v___x_458_ = lean_uint64_to_usize(v___y_457_);
v___x_459_ = ((size_t)1ULL);
v___x_460_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_x_453_, v___x_458_, v___x_459_, v_x_454_, v_x_455_);
return v___x_460_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_insert(lean_object* v_m_463_, lean_object* v_n_464_, lean_object* v_v_465_){
_start:
{
lean_object* v_map_u2081_466_; lean_object* v_map_u2082_467_; lean_object* v___x_469_; uint8_t v_isShared_470_; uint8_t v_isSharedCheck_475_; 
v_map_u2081_466_ = lean_ctor_get(v_m_463_, 0);
v_map_u2082_467_ = lean_ctor_get(v_m_463_, 1);
v_isSharedCheck_475_ = !lean_is_exclusive(v_m_463_);
if (v_isSharedCheck_475_ == 0)
{
v___x_469_ = v_m_463_;
v_isShared_470_ = v_isSharedCheck_475_;
goto v_resetjp_468_;
}
else
{
lean_inc(v_map_u2082_467_);
lean_inc(v_map_u2081_466_);
lean_dec(v_m_463_);
v___x_469_ = lean_box(0);
v_isShared_470_ = v_isSharedCheck_475_;
goto v_resetjp_468_;
}
v_resetjp_468_:
{
lean_object* v___x_471_; lean_object* v___x_473_; 
v___x_471_ = l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0___redArg(v_map_u2082_467_, v_n_464_, v_v_465_);
if (v_isShared_470_ == 0)
{
lean_ctor_set(v___x_469_, 1, v___x_471_);
v___x_473_ = v___x_469_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v_map_u2081_466_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v___x_471_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0(lean_object* v_00_u03b2_476_, lean_object* v_x_477_, lean_object* v_x_478_, lean_object* v_x_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0___redArg(v_x_477_, v_x_478_, v_x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0(lean_object* v_00_u03b2_481_, lean_object* v_x_482_, size_t v_x_483_, size_t v_x_484_, lean_object* v_x_485_, lean_object* v_x_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_x_482_, v_x_483_, v_x_484_, v_x_485_, v_x_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_488_, lean_object* v_x_489_, lean_object* v_x_490_, lean_object* v_x_491_, lean_object* v_x_492_, lean_object* v_x_493_){
_start:
{
size_t v_x_557__boxed_494_; size_t v_x_558__boxed_495_; lean_object* v_res_496_; 
v_x_557__boxed_494_ = lean_unbox_usize(v_x_490_);
lean_dec(v_x_490_);
v_x_558__boxed_495_ = lean_unbox_usize(v_x_491_);
lean_dec(v_x_491_);
v_res_496_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0(v_00_u03b2_488_, v_x_489_, v_x_557__boxed_494_, v_x_558__boxed_495_, v_x_492_, v_x_493_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_497_, lean_object* v_n_498_, lean_object* v_k_499_, lean_object* v_v_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1___redArg(v_n_498_, v_k_499_, v_v_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_502_, size_t v_depth_503_, lean_object* v_keys_504_, lean_object* v_vals_505_, lean_object* v_heq_506_, lean_object* v_i_507_, lean_object* v_entries_508_){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(v_depth_503_, v_keys_504_, v_vals_505_, v_i_507_, v_entries_508_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_510_, lean_object* v_depth_511_, lean_object* v_keys_512_, lean_object* v_vals_513_, lean_object* v_heq_514_, lean_object* v_i_515_, lean_object* v_entries_516_){
_start:
{
size_t v_depth_boxed_517_; lean_object* v_res_518_; 
v_depth_boxed_517_ = lean_unbox_usize(v_depth_511_);
lean_dec(v_depth_511_);
v_res_518_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2(v_00_u03b2_510_, v_depth_boxed_517_, v_keys_512_, v_vals_513_, v_heq_514_, v_i_515_, v_entries_516_);
lean_dec_ref(v_vals_513_);
lean_dec_ref(v_keys_512_);
return v_res_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_519_, lean_object* v_x_520_, lean_object* v_x_521_, lean_object* v_x_522_, lean_object* v_x_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_x_520_, v_x_521_, v_x_522_, v_x_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldStage2___redArg(lean_object* v_f_525_, lean_object* v_s_526_, lean_object* v_m_527_){
_start:
{
lean_object* v_map_u2082_528_; lean_object* v___x_529_; 
v_map_u2082_528_ = lean_ctor_get(v_m_527_, 1);
lean_inc_ref(v_map_u2082_528_);
lean_dec_ref(v_m_527_);
v___x_529_ = l_Lean_PersistentHashMap_foldl___redArg(v_map_u2082_528_, v_f_525_, v_s_526_);
return v___x_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldStage2(lean_object* v_00_u03c3_530_, lean_object* v_f_531_, lean_object* v_s_532_, lean_object* v_m_533_){
_start:
{
lean_object* v_map_u2082_534_; lean_object* v___x_535_; 
v_map_u2082_534_ = lean_ctor_get(v_m_533_, 1);
lean_inc_ref(v_map_u2082_534_);
lean_dec_ref(v_m_533_);
v___x_535_ = l_Lean_PersistentHashMap_foldl___redArg(v_map_u2082_534_, v_f_531_, v_s_532_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM___redArg___lam__0(lean_object* v_inst_536_, lean_object* v_f_537_, lean_object* v_map_u2082_538_, lean_object* v_____do__lift_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_536_, v_f_537_, v_map_u2082_538_, v_____do__lift_539_);
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM___redArg(lean_object* v_inst_541_, lean_object* v_f_542_, lean_object* v_init_543_, lean_object* v_map_544_){
_start:
{
lean_object* v_toBind_545_; lean_object* v_map_u2081_546_; lean_object* v_map_u2082_547_; lean_object* v___f_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v_toBind_545_ = lean_ctor_get(v_inst_541_, 1);
lean_inc(v_toBind_545_);
v_map_u2081_546_ = lean_ctor_get(v_map_544_, 0);
lean_inc_ref(v_map_u2081_546_);
v_map_u2082_547_ = lean_ctor_get(v_map_544_, 1);
lean_inc_ref(v_map_u2082_547_);
lean_dec_ref(v_map_544_);
lean_inc(v_f_542_);
lean_inc_ref(v_inst_541_);
v___f_548_ = lean_alloc_closure((void*)(l_Lean_ConstMap_foldM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_548_, 0, v_inst_541_);
lean_closure_set(v___f_548_, 1, v_f_542_);
lean_closure_set(v___f_548_, 2, v_map_u2082_547_);
v___x_549_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_541_, v_map_u2081_546_, v_f_542_, v_init_543_);
v___x_550_ = lean_apply_4(v_toBind_545_, lean_box(0), lean_box(0), v___x_549_, v___f_548_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM(lean_object* v_00_u03c3_551_, lean_object* v_m_552_, lean_object* v_inst_553_, lean_object* v_f_554_, lean_object* v_init_555_, lean_object* v_map_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l_Lean_ConstMap_foldM___redArg(v_inst_553_, v_f_554_, v_init_555_, v_map_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___lam__0(lean_object* v_f_558_, lean_object* v_x1_559_, lean_object* v_x2_560_, lean_object* v_x3_561_){
_start:
{
lean_object* v___x_562_; 
v___x_562_ = lean_apply_3(v_f_558_, v_x1_559_, v_x2_560_, v_x3_561_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_563_, lean_object* v_keys_564_, lean_object* v_vals_565_, lean_object* v_i_566_, lean_object* v_acc_567_){
_start:
{
lean_object* v___x_568_; uint8_t v___x_569_; 
v___x_568_ = lean_array_get_size(v_keys_564_);
v___x_569_ = lean_nat_dec_lt(v_i_566_, v___x_568_);
if (v___x_569_ == 0)
{
lean_dec(v_i_566_);
lean_dec(v_f_563_);
return v_acc_567_;
}
else
{
lean_object* v_k_570_; lean_object* v_v_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; 
v_k_570_ = lean_array_fget_borrowed(v_keys_564_, v_i_566_);
v_v_571_ = lean_array_fget_borrowed(v_vals_565_, v_i_566_);
lean_inc(v_f_563_);
lean_inc(v_v_571_);
lean_inc(v_k_570_);
v___x_572_ = lean_apply_3(v_f_563_, v_acc_567_, v_k_570_, v_v_571_);
v___x_573_ = lean_unsigned_to_nat(1u);
v___x_574_ = lean_nat_add(v_i_566_, v___x_573_);
lean_dec(v_i_566_);
v_i_566_ = v___x_574_;
v_acc_567_ = v___x_572_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_576_, lean_object* v_keys_577_, lean_object* v_vals_578_, lean_object* v_i_579_, lean_object* v_acc_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(v_f_576_, v_keys_577_, v_vals_578_, v_i_579_, v_acc_580_);
lean_dec_ref(v_vals_578_);
lean_dec_ref(v_keys_577_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_582_, lean_object* v_as_583_, size_t v_i_584_, size_t v_stop_585_, lean_object* v_b_586_){
_start:
{
lean_object* v___y_588_; uint8_t v___x_592_; 
v___x_592_ = lean_usize_dec_eq(v_i_584_, v_stop_585_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
v___x_593_ = lean_array_uget_borrowed(v_as_583_, v_i_584_);
switch(lean_obj_tag(v___x_593_))
{
case 0:
{
lean_object* v_key_594_; lean_object* v_val_595_; lean_object* v___x_596_; 
v_key_594_ = lean_ctor_get(v___x_593_, 0);
v_val_595_ = lean_ctor_get(v___x_593_, 1);
lean_inc(v_f_582_);
lean_inc(v_val_595_);
lean_inc(v_key_594_);
v___x_596_ = lean_apply_3(v_f_582_, v_b_586_, v_key_594_, v_val_595_);
v___y_588_ = v___x_596_;
goto v___jp_587_;
}
case 1:
{
lean_object* v_node_597_; lean_object* v___x_598_; 
v_node_597_ = lean_ctor_get(v___x_593_, 0);
lean_inc(v_f_582_);
v___x_598_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_582_, v_node_597_, v_b_586_);
v___y_588_ = v___x_598_;
goto v___jp_587_;
}
case 2:
{
v___y_588_ = v_b_586_;
goto v___jp_587_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_582_);
return v_b_586_;
}
v___jp_587_:
{
size_t v___x_589_; size_t v___x_590_; 
v___x_589_ = ((size_t)1ULL);
v___x_590_ = lean_usize_add(v_i_584_, v___x_589_);
v_i_584_ = v___x_590_;
v_b_586_ = v___y_588_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(lean_object* v_f_599_, lean_object* v_x_600_, lean_object* v_x_601_){
_start:
{
if (lean_ptr_tag(v_x_600_) == 0)
{
lean_object* v_es_602_; lean_object* v___x_603_; lean_object* v___x_604_; uint8_t v___x_605_; 
v_es_602_ = lean_ctor_get(v_x_600_, 0);
v___x_603_ = lean_unsigned_to_nat(0u);
v___x_604_ = lean_array_get_size(v_es_602_);
v___x_605_ = lean_nat_dec_lt(v___x_603_, v___x_604_);
if (v___x_605_ == 0)
{
lean_dec(v_f_599_);
return v_x_601_;
}
else
{
size_t v___x_606_; size_t v___x_607_; lean_object* v___x_608_; 
v___x_606_ = ((size_t)0ULL);
v___x_607_ = lean_usize_of_nat(v___x_604_);
v___x_608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(v_f_599_, v_es_602_, v___x_606_, v___x_607_, v_x_601_);
return v___x_608_;
}
}
else
{
lean_object* v_ks_609_; lean_object* v_vs_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v_ks_609_ = lean_ctor_get(v_x_600_, 0);
v_vs_610_ = lean_ctor_get(v_x_600_, 1);
v___x_611_ = lean_unsigned_to_nat(0u);
v___x_612_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(v_f_599_, v_ks_609_, v_vs_610_, v___x_611_, v_x_601_);
return v___x_612_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_613_, lean_object* v_x_614_, lean_object* v_x_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_613_, v_x_614_, v_x_615_);
lean_dec_ref(v_x_614_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_617_, lean_object* v_as_618_, lean_object* v_i_619_, lean_object* v_stop_620_, lean_object* v_b_621_){
_start:
{
size_t v_i_boxed_622_; size_t v_stop_boxed_623_; lean_object* v_res_624_; 
v_i_boxed_622_ = lean_unbox_usize(v_i_619_);
lean_dec(v_i_619_);
v_stop_boxed_623_ = lean_unbox_usize(v_stop_620_);
lean_dec(v_stop_620_);
v_res_624_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(v_f_617_, v_as_618_, v_i_boxed_622_, v_stop_boxed_623_, v_b_621_);
lean_dec_ref(v_as_618_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(lean_object* v_map_625_, lean_object* v_f_626_, lean_object* v_init_627_){
_start:
{
lean_object* v___f_628_; lean_object* v___x_629_; 
v___f_628_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___lam__0), 4, 1);
lean_closure_set(v___f_628_, 0, v_f_626_);
v___x_629_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v___f_628_, v_map_625_, v_init_627_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___boxed(lean_object* v_map_630_, lean_object* v_f_631_, lean_object* v_init_632_){
_start:
{
lean_object* v_res_633_; 
v_res_633_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(v_map_630_, v_f_631_, v_init_632_);
lean_dec_ref(v_map_630_);
return v_res_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_fold___redArg(lean_object* v_f_634_, lean_object* v_init_635_, lean_object* v_m_636_){
_start:
{
lean_object* v_map_u2081_637_; lean_object* v_map_u2082_638_; lean_object* v___x_639_; lean_object* v___x_640_; 
v_map_u2081_637_ = lean_ctor_get(v_m_636_, 0);
lean_inc_ref(v_map_u2081_637_);
v_map_u2082_638_ = lean_ctor_get(v_m_636_, 1);
lean_inc_ref(v_map_u2082_638_);
lean_dec_ref(v_m_636_);
lean_inc(v_f_634_);
v___x_639_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_map_u2081_637_, v_f_634_, v_init_635_);
v___x_640_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(v_map_u2082_638_, v_f_634_, v___x_639_);
lean_dec_ref(v_map_u2082_638_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_fold(lean_object* v_00_u03c3_641_, lean_object* v_f_642_, lean_object* v_init_643_, lean_object* v_m_644_){
_start:
{
lean_object* v___x_645_; 
v___x_645_ = l_Lean_ConstMap_fold___redArg(v_f_642_, v_init_643_, v_m_644_);
return v___x_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0(lean_object* v_00_u03c3_646_, lean_object* v_00_u03b2_647_, lean_object* v_map_648_, lean_object* v_f_649_, lean_object* v_init_650_){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(v_map_648_, v_f_649_, v_init_650_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___boxed(lean_object* v_00_u03c3_652_, lean_object* v_00_u03b2_653_, lean_object* v_map_654_, lean_object* v_f_655_, lean_object* v_init_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0(v_00_u03c3_652_, v_00_u03b2_653_, v_map_654_, v_f_655_, v_init_656_);
lean_dec_ref(v_map_654_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg(lean_object* v_map_658_, lean_object* v_f_659_, lean_object* v_init_660_){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_659_, v_map_658_, v_init_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg___boxed(lean_object* v_map_662_, lean_object* v_f_663_, lean_object* v_init_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg(v_map_662_, v_f_663_, v_init_664_);
lean_dec_ref(v_map_662_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0(lean_object* v_00_u03c3_666_, lean_object* v_00_u03b2_667_, lean_object* v_map_668_, lean_object* v_f_669_, lean_object* v_init_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_669_, v_map_668_, v_init_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___boxed(lean_object* v_00_u03c3_672_, lean_object* v_00_u03b2_673_, lean_object* v_map_674_, lean_object* v_f_675_, lean_object* v_init_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0(v_00_u03c3_672_, v_00_u03b2_673_, v_map_674_, v_f_675_, v_init_676_);
lean_dec_ref(v_map_674_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_678_, lean_object* v_00_u03b1_679_, lean_object* v_00_u03b2_680_, lean_object* v_f_681_, lean_object* v_x_682_, lean_object* v_x_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_681_, v_x_682_, v_x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_685_, lean_object* v_00_u03b1_686_, lean_object* v_00_u03b2_687_, lean_object* v_f_688_, lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
lean_object* v_res_691_; 
v_res_691_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1(v_00_u03c3_685_, v_00_u03b1_686_, v_00_u03b2_687_, v_f_688_, v_x_689_, v_x_690_);
lean_dec_ref(v_x_689_);
return v_res_691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_692_, lean_object* v_00_u03b2_693_, lean_object* v_00_u03c3_694_, lean_object* v_f_695_, lean_object* v_as_696_, size_t v_i_697_, size_t v_stop_698_, lean_object* v_b_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(v_f_695_, v_as_696_, v_i_697_, v_stop_698_, v_b_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_701_, lean_object* v_00_u03b2_702_, lean_object* v_00_u03c3_703_, lean_object* v_f_704_, lean_object* v_as_705_, lean_object* v_i_706_, lean_object* v_stop_707_, lean_object* v_b_708_){
_start:
{
size_t v_i_boxed_709_; size_t v_stop_boxed_710_; lean_object* v_res_711_; 
v_i_boxed_709_ = lean_unbox_usize(v_i_706_);
lean_dec(v_i_706_);
v_stop_boxed_710_ = lean_unbox_usize(v_stop_707_);
lean_dec(v_stop_707_);
v_res_711_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_701_, v_00_u03b2_702_, v_00_u03c3_703_, v_f_704_, v_as_705_, v_i_boxed_709_, v_stop_boxed_710_, v_b_708_);
lean_dec_ref(v_as_705_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_712_, lean_object* v_00_u03b1_713_, lean_object* v_00_u03b2_714_, lean_object* v_f_715_, lean_object* v_keys_716_, lean_object* v_vals_717_, lean_object* v_heq_718_, lean_object* v_i_719_, lean_object* v_acc_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(v_f_715_, v_keys_716_, v_vals_717_, v_i_719_, v_acc_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_722_, lean_object* v_00_u03b1_723_, lean_object* v_00_u03b2_724_, lean_object* v_f_725_, lean_object* v_keys_726_, lean_object* v_vals_727_, lean_object* v_heq_728_, lean_object* v_i_729_, lean_object* v_acc_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_722_, v_00_u03b1_723_, v_00_u03b2_724_, v_f_725_, v_keys_726_, v_vals_727_, v_heq_728_, v_i_729_, v_acc_730_);
lean_dec_ref(v_vals_727_);
lean_dec_ref(v_keys_726_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___redArg___lam__0(lean_object* v_inst_732_, lean_object* v_map_u2082_733_, lean_object* v_f_734_, lean_object* v_____r_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = l_Lean_PersistentHashMap_forM___redArg(v_inst_732_, v_map_u2082_733_, v_f_734_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___redArg(lean_object* v_inst_737_, lean_object* v_map_738_, lean_object* v_f_739_){
_start:
{
lean_object* v_toBind_740_; lean_object* v_map_u2081_741_; lean_object* v_map_u2082_742_; lean_object* v___f_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v_toBind_740_ = lean_ctor_get(v_inst_737_, 1);
lean_inc(v_toBind_740_);
v_map_u2081_741_ = lean_ctor_get(v_map_738_, 0);
lean_inc_ref(v_map_u2081_741_);
v_map_u2082_742_ = lean_ctor_get(v_map_738_, 1);
lean_inc_ref(v_map_u2082_742_);
lean_dec_ref(v_map_738_);
lean_inc(v_f_739_);
lean_inc_ref(v_inst_737_);
v___f_743_ = lean_alloc_closure((void*)(l_Lean_ConstMap_forM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_743_, 0, v_inst_737_);
lean_closure_set(v___f_743_, 1, v_map_u2082_742_);
lean_closure_set(v___f_743_, 2, v_f_739_);
v___x_744_ = l_Lean_ImportedConsts_forM___redArg(v_inst_737_, v_map_u2081_741_, v_f_739_);
v___x_745_ = lean_apply_4(v_toBind_740_, lean_box(0), lean_box(0), v___x_744_, v___f_743_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM(lean_object* v_m_746_, lean_object* v_inst_747_, lean_object* v_map_748_, lean_object* v_f_749_){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = l_Lean_ConstMap_forM___redArg(v_inst_747_, v_map_748_, v_f_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__0(lean_object* v_f_751_, lean_object* v_n_752_, lean_object* v_v_753_){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v_n_752_);
lean_ctor_set(v___x_754_, 1, v_v_753_);
v___x_755_ = lean_apply_1(v_f_751_, v___x_754_);
return v___x_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__1(lean_object* v_inst_756_, lean_object* v_map_757_, lean_object* v_f_758_){
_start:
{
lean_object* v___f_759_; lean_object* v___x_760_; 
v___f_759_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_759_, 0, v_f_758_);
v___x_760_ = l_Lean_ConstMap_forM___redArg(v_inst_756_, v_map_757_, v___f_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg(lean_object* v_inst_761_){
_start:
{
lean_object* v___f_762_; 
v___f_762_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_762_, 0, v_inst_761_);
return v___f_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad(lean_object* v_m_763_, lean_object* v_inst_764_){
_start:
{
lean_object* v___f_765_; 
v___f_765_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_765_, 0, v_inst_764_);
return v___f_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__0(lean_object* v_toPure_766_, lean_object* v_____do__lift_767_){
_start:
{
if (lean_ptr_tag(v_____do__lift_767_) == 0)
{
lean_object* v_a_768_; lean_object* v___x_769_; 
v_a_768_ = lean_ctor_get(v_____do__lift_767_, 0);
lean_inc(v_a_768_);
lean_dec_ref_known(v_____do__lift_767_, 1);
v___x_769_ = lean_apply_2(v_toPure_766_, lean_box(0), v_a_768_);
return v___x_769_;
}
else
{
lean_object* v_a_770_; lean_object* v_snd_771_; lean_object* v___x_772_; 
v_a_770_ = lean_ctor_get(v_____do__lift_767_, 0);
lean_inc(v_a_770_);
lean_dec_ref_known(v_____do__lift_767_, 1);
v_snd_771_ = lean_ctor_get(v_a_770_, 1);
lean_inc(v_snd_771_);
lean_dec(v_a_770_);
v___x_772_ = lean_apply_2(v_toPure_766_, lean_box(0), v_snd_771_);
return v___x_772_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__1(lean_object* v_toPure_773_, lean_object* v_____do__lift_774_){
_start:
{
if (lean_ptr_tag(v_____do__lift_774_) == 0)
{
lean_object* v_a_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_783_; 
v_a_775_ = lean_ctor_get(v_____do__lift_774_, 0);
v_isSharedCheck_783_ = !lean_is_exclusive(v_____do__lift_774_);
if (v_isSharedCheck_783_ == 0)
{
v___x_777_ = v_____do__lift_774_;
v_isShared_778_ = v_isSharedCheck_783_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_a_775_);
lean_dec(v_____do__lift_774_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_783_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_780_; 
if (v_isShared_778_ == 0)
{
v___x_780_ = v___x_777_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v_a_775_);
v___x_780_ = v_reuseFailAlloc_782_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_object* v___x_781_; 
v___x_781_ = lean_apply_2(v_toPure_773_, lean_box(0), v___x_780_);
return v___x_781_;
}
}
}
else
{
lean_object* v_a_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_794_; 
v_a_784_ = lean_ctor_get(v_____do__lift_774_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v_____do__lift_774_);
if (v_isSharedCheck_794_ == 0)
{
v___x_786_ = v_____do__lift_774_;
v_isShared_787_ = v_isSharedCheck_794_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_a_784_);
lean_dec(v_____do__lift_774_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_794_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_791_; 
v___x_788_ = lean_box(0);
v___x_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
lean_ctor_set(v___x_789_, 1, v_a_784_);
if (v_isShared_787_ == 0)
{
lean_ctor_set(v___x_786_, 0, v___x_789_);
v___x_791_ = v___x_786_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v___x_789_);
v___x_791_ = v_reuseFailAlloc_793_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
lean_object* v___x_792_; 
v___x_792_ = lean_apply_2(v_toPure_773_, lean_box(0), v___x_791_);
return v___x_792_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__2(lean_object* v___y_795_, lean_object* v_toBind_796_, lean_object* v___f_797_, lean_object* v_n_798_, lean_object* v_v_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v_n_798_);
lean_ctor_set(v___x_801_, 1, v_v_799_);
v___x_802_ = lean_apply_2(v___y_795_, v___x_801_, v___y_800_);
v___x_803_ = lean_apply_4(v_toBind_796_, lean_box(0), lean_box(0), v___x_802_, v___f_797_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__3(lean_object* v_inst_804_, lean_object* v_00_u03b2_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
lean_object* v___f_809_; lean_object* v___f_810_; lean_object* v___f_811_; lean_object* v___f_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___f_819_; lean_object* v___f_820_; lean_object* v___f_821_; lean_object* v___f_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v_toApplicative_829_; lean_object* v_toBind_830_; lean_object* v_toPure_831_; lean_object* v___f_832_; lean_object* v___f_833_; lean_object* v___f_834_; lean_object* v___x_138__overap_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
lean_inc_ref_n(v_inst_804_, 7);
v___f_809_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_809_, 0, v_inst_804_);
v___f_810_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_810_, 0, v_inst_804_);
v___f_811_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_811_, 0, v_inst_804_);
v___f_812_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_812_, 0, v_inst_804_);
v___x_813_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_813_, 0, lean_box(0));
lean_closure_set(v___x_813_, 1, lean_box(0));
lean_closure_set(v___x_813_, 2, v_inst_804_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v___x_813_);
lean_ctor_set(v___x_814_, 1, v___f_809_);
v___x_815_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_815_, 0, lean_box(0));
lean_closure_set(v___x_815_, 1, lean_box(0));
lean_closure_set(v___x_815_, 2, v_inst_804_);
v___x_816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_816_, 0, v___x_814_);
lean_ctor_set(v___x_816_, 1, v___x_815_);
lean_ctor_set(v___x_816_, 2, v___f_810_);
lean_ctor_set(v___x_816_, 3, v___f_811_);
lean_ctor_set(v___x_816_, 4, v___f_812_);
v___x_817_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_817_, 0, lean_box(0));
lean_closure_set(v___x_817_, 1, lean_box(0));
lean_closure_set(v___x_817_, 2, v_inst_804_);
v___x_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_818_, 0, v___x_816_);
lean_ctor_set(v___x_818_, 1, v___x_817_);
lean_inc_ref_n(v___x_818_, 6);
v___f_819_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_819_, 0, v___x_818_);
v___f_820_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_820_, 0, v___x_818_);
v___f_821_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_821_, 0, v___x_818_);
v___f_822_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_822_, 0, v___x_818_);
v___x_823_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_823_, 0, lean_box(0));
lean_closure_set(v___x_823_, 1, lean_box(0));
lean_closure_set(v___x_823_, 2, v___x_818_);
v___x_824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_823_);
lean_ctor_set(v___x_824_, 1, v___f_819_);
v___x_825_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_825_, 0, lean_box(0));
lean_closure_set(v___x_825_, 1, lean_box(0));
lean_closure_set(v___x_825_, 2, v___x_818_);
v___x_826_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_826_, 0, v___x_824_);
lean_ctor_set(v___x_826_, 1, v___x_825_);
lean_ctor_set(v___x_826_, 2, v___f_820_);
lean_ctor_set(v___x_826_, 3, v___f_821_);
lean_ctor_set(v___x_826_, 4, v___f_822_);
v___x_827_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_827_, 0, lean_box(0));
lean_closure_set(v___x_827_, 1, lean_box(0));
lean_closure_set(v___x_827_, 2, v___x_818_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___x_826_);
lean_ctor_set(v___x_828_, 1, v___x_827_);
v_toApplicative_829_ = lean_ctor_get(v_inst_804_, 0);
lean_inc_ref(v_toApplicative_829_);
v_toBind_830_ = lean_ctor_get(v_inst_804_, 1);
lean_inc_n(v_toBind_830_, 2);
lean_dec_ref(v_inst_804_);
v_toPure_831_ = lean_ctor_get(v_toApplicative_829_, 1);
lean_inc_n(v_toPure_831_, 2);
lean_dec_ref(v_toApplicative_829_);
v___f_832_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_832_, 0, v_toPure_831_);
v___f_833_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_833_, 0, v_toPure_831_);
v___f_834_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_834_, 0, v___y_808_);
lean_closure_set(v___f_834_, 1, v_toBind_830_);
lean_closure_set(v___f_834_, 2, v___f_833_);
v___x_138__overap_835_ = l_Lean_ConstMap_forM___redArg(v___x_828_, v___y_806_, v___f_834_);
v___x_836_ = lean_apply_1(v___x_138__overap_835_, v___y_807_);
v___x_837_ = lean_apply_4(v_toBind_830_, lean_box(0), lean_box(0), v___x_836_, v___f_832_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg(lean_object* v_inst_838_){
_start:
{
lean_object* v___f_839_; 
v___f_839_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_839_, 0, v_inst_838_);
return v___f_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad(lean_object* v_m_840_, lean_object* v_inst_841_){
_start:
{
lean_object* v___f_842_; 
v___f_842_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_842_, 0, v_inst_841_);
return v___f_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_toList___lam__0(lean_object* v_es_843_, lean_object* v_n_844_, lean_object* v_v_845_){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_846_, 0, v_n_844_);
lean_ctor_set(v___x_846_, 1, v_v_845_);
v___x_847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_847_, 0, v___x_846_);
lean_ctor_set(v___x_847_, 1, v_es_843_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_toList(lean_object* v_m_849_){
_start:
{
lean_object* v___f_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v___f_850_ = ((lean_object*)(l_Lean_ConstMap_toList___closed__0));
v___x_851_ = lean_box(0);
v___x_852_ = l_Lean_ConstMap_fold___redArg(v___f_850_, v___x_851_, v_m_849_);
return v___x_852_;
}
}
lean_object* runtime_initialize_Lean_ConstTrie(uint8_t builtin);
lean_object* runtime_initialize_Lean_Declaration(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_PersistentHashMap(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ConstMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_ConstTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Declaration(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_PersistentHashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedConstMap = _init_l_Lean_instInhabitedConstMap();
lean_mark_persistent(l_Lean_instInhabitedConstMap);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ConstMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_ConstTrie(uint8_t builtin);
lean_object* initialize_Lean_Declaration(uint8_t builtin);
lean_object* initialize_Lean_Data_PersistentHashMap(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ConstMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_ConstTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Declaration(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_PersistentHashMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ConstMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ConstMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ConstMap(builtin);
}
#ifdef __cplusplus
}
#endif
