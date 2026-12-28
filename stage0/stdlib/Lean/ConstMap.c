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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_63_, lean_object* v_vals_64_, lean_object* v_i_65_, lean_object* v_k_66_){
_start:
{
lean_object* v___x_67_; uint8_t v___x_68_; 
v___x_67_ = lean_array_get_size(v_keys_63_);
v___x_68_ = lean_nat_dec_lt(v_i_65_, v___x_67_);
if (v___x_68_ == 0)
{
lean_object* v___x_69_; 
lean_dec(v_i_65_);
v___x_69_ = lean_box(0);
return v___x_69_;
}
else
{
lean_object* v_k_x27_70_; uint8_t v___x_71_; 
v_k_x27_70_ = lean_array_fget_borrowed(v_keys_63_, v_i_65_);
v___x_71_ = lean_name_eq(v_k_66_, v_k_x27_70_);
if (v___x_71_ == 0)
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = lean_nat_add(v_i_65_, v___x_72_);
lean_dec(v_i_65_);
v_i_65_ = v___x_73_;
goto _start;
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = lean_array_fget_borrowed(v_vals_64_, v_i_65_);
lean_dec(v_i_65_);
lean_inc(v___x_75_);
v___x_76_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
return v___x_76_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_77_, lean_object* v_vals_78_, lean_object* v_i_79_, lean_object* v_k_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_77_, v_vals_78_, v_i_79_, v_k_80_);
lean_dec(v_k_80_);
lean_dec_ref(v_vals_78_);
lean_dec_ref(v_keys_77_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(lean_object* v_x_82_, size_t v_x_83_, lean_object* v_x_84_){
_start:
{
if (lean_ptr_tag(v_x_82_) == 0)
{
lean_object* v_es_85_; lean_object* v___x_86_; size_t v___x_87_; size_t v___x_88_; lean_object* v_j_89_; lean_object* v___x_90_; 
v_es_85_ = lean_ctor_get(v_x_82_, 0);
v___x_86_ = lean_box(2);
v___x_87_ = ((size_t)31ULL);
v___x_88_ = lean_usize_land(v_x_83_, v___x_87_);
v_j_89_ = lean_usize_to_nat(v___x_88_);
v___x_90_ = lean_array_get_borrowed(v___x_86_, v_es_85_, v_j_89_);
lean_dec(v_j_89_);
switch(lean_obj_tag(v___x_90_))
{
case 0:
{
lean_object* v_key_91_; lean_object* v_val_92_; uint8_t v___x_93_; 
v_key_91_ = lean_ctor_get(v___x_90_, 0);
v_val_92_ = lean_ctor_get(v___x_90_, 1);
v___x_93_ = lean_name_eq(v_x_84_, v_key_91_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; 
v___x_94_ = lean_box(0);
return v___x_94_;
}
else
{
lean_object* v___x_95_; 
lean_inc(v_val_92_);
v___x_95_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_95_, 0, v_val_92_);
return v___x_95_;
}
}
case 1:
{
lean_object* v_node_96_; size_t v___x_97_; size_t v___x_98_; 
v_node_96_ = lean_ctor_get(v___x_90_, 0);
v___x_97_ = ((size_t)5ULL);
v___x_98_ = lean_usize_shift_right(v_x_83_, v___x_97_);
v_x_82_ = v_node_96_;
v_x_83_ = v___x_98_;
goto _start;
}
default: 
{
lean_object* v___x_100_; 
v___x_100_ = lean_box(0);
return v___x_100_;
}
}
}
else
{
lean_object* v_ks_101_; lean_object* v_vs_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v_ks_101_ = lean_ctor_get(v_x_82_, 0);
v_vs_102_ = lean_ctor_get(v_x_82_, 1);
v___x_103_ = lean_unsigned_to_nat(0u);
v___x_104_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_ks_101_, v_vs_102_, v___x_103_, v_x_84_);
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_105_, lean_object* v_x_106_, lean_object* v_x_107_){
_start:
{
size_t v_x_175__boxed_108_; lean_object* v_res_109_; 
v_x_175__boxed_108_ = lean_unbox_usize(v_x_106_);
lean_dec(v_x_106_);
v_res_109_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(v_x_105_, v_x_175__boxed_108_, v_x_107_);
lean_dec(v_x_107_);
lean_dec_ref(v_x_105_);
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(lean_object* v_x_110_, lean_object* v_x_111_){
_start:
{
uint64_t v___y_113_; 
if (lean_obj_tag(v_x_111_) == 0)
{
uint64_t v___x_116_; 
v___x_116_ = 1723ULL;
v___y_113_ = v___x_116_;
goto v___jp_112_;
}
else
{
uint64_t v_hash_117_; 
v_hash_117_ = lean_ctor_get_uint64(v_x_111_, sizeof(void*)*2);
v___y_113_ = v_hash_117_;
goto v___jp_112_;
}
v___jp_112_:
{
size_t v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_uint64_to_usize(v___y_113_);
v___x_115_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(v_x_110_, v___x_114_, v_x_111_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg___boxed(lean_object* v_x_118_, lean_object* v_x_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_x_118_, v_x_119_);
lean_dec(v_x_119_);
lean_dec_ref(v_x_118_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f(lean_object* v_m_121_, lean_object* v_n_122_){
_start:
{
lean_object* v_map_u2081_123_; lean_object* v_map_u2082_124_; lean_object* v___x_125_; 
v_map_u2081_123_ = lean_ctor_get(v_m_121_, 0);
v_map_u2082_124_ = lean_ctor_get(v_m_121_, 1);
v___x_125_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_map_u2082_124_, v_n_122_);
if (!lean_is_scalar(v___x_125_))
{
return v___x_125_;
}
else
{
lean_object* v_cache_x3f_126_; lean_object* v___x_127_; 
v_cache_x3f_126_ = lean_ctor_get(v_map_u2081_123_, 0);
v___x_127_ = lean_imported_consts_find_entry_cached(v_cache_x3f_126_, v_map_u2081_123_, v_n_122_);
if (!lean_is_scalar(v___x_127_))
{
lean_object* v_val_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_136_; 
v_val_128_ = lean_ctor_get(v___x_127_, 0);
v_isSharedCheck_136_ = !lean_is_exclusive(v___x_127_);
if (v_isSharedCheck_136_ == 0)
{
v___x_130_ = v___x_127_;
v_isShared_131_ = v_isSharedCheck_136_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_val_128_);
lean_dec(v___x_127_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_136_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v_fst_132_; lean_object* v___x_134_; 
v_fst_132_ = lean_ctor_get(v_val_128_, 0);
lean_inc(v_fst_132_);
lean_dec(v_val_128_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 0, v_fst_132_);
v___x_134_ = v___x_130_;
goto v_reusejp_133_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v_fst_132_);
v___x_134_ = v_reuseFailAlloc_135_;
goto v_reusejp_133_;
}
v_reusejp_133_:
{
return v___x_134_;
}
}
}
else
{
return v___x_125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f___boxed(lean_object* v_m_137_, lean_object* v_n_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_Lean_ConstMap_find_x3f(v_m_137_, v_n_138_);
lean_dec(v_n_138_);
lean_dec_ref(v_m_137_);
return v_res_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0(lean_object* v_00_u03b2_140_, lean_object* v_x_141_, lean_object* v_x_142_){
_start:
{
lean_object* v___x_143_; 
v___x_143_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_x_141_, v_x_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_144_, lean_object* v_x_145_, lean_object* v_x_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0(v_00_u03b2_144_, v_x_145_, v_x_146_);
lean_dec(v_x_146_);
lean_dec_ref(v_x_145_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_148_, lean_object* v_x_149_, size_t v_x_150_, lean_object* v_x_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___redArg(v_x_149_, v_x_150_, v_x_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_153_, lean_object* v_x_154_, lean_object* v_x_155_, lean_object* v_x_156_){
_start:
{
size_t v_x_267__boxed_157_; lean_object* v_res_158_; 
v_x_267__boxed_157_ = lean_unbox_usize(v_x_155_);
lean_dec(v_x_155_);
v_res_158_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0(v_00_u03b2_153_, v_x_154_, v_x_267__boxed_157_, v_x_156_);
lean_dec(v_x_156_);
lean_dec_ref(v_x_154_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_159_, lean_object* v_keys_160_, lean_object* v_vals_161_, lean_object* v_heq_162_, lean_object* v_i_163_, lean_object* v_k_164_){
_start:
{
lean_object* v___x_165_; 
v___x_165_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___redArg(v_keys_160_, v_vals_161_, v_i_163_, v_k_164_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_166_, lean_object* v_keys_167_, lean_object* v_vals_168_, lean_object* v_heq_169_, lean_object* v_i_170_, lean_object* v_k_171_){
_start:
{
lean_object* v_res_172_; 
v_res_172_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0_spec__0_spec__1(v_00_u03b2_166_, v_keys_167_, v_vals_168_, v_heq_169_, v_i_170_, v_k_171_);
lean_dec(v_k_171_);
lean_dec_ref(v_vals_168_);
lean_dec_ref(v_keys_167_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27(lean_object* v_m_173_, lean_object* v_n_174_){
_start:
{
lean_object* v_map_u2081_175_; lean_object* v_map_u2082_176_; lean_object* v_cache_x3f_177_; lean_object* v___x_178_; 
v_map_u2081_175_ = lean_ctor_get(v_m_173_, 0);
v_map_u2082_176_ = lean_ctor_get(v_m_173_, 1);
v_cache_x3f_177_ = lean_ctor_get(v_map_u2081_175_, 0);
v___x_178_ = lean_imported_consts_find_entry_cached(v_cache_x3f_177_, v_map_u2081_175_, v_n_174_);
if (!lean_is_scalar(v___x_178_))
{
lean_object* v_val_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_188_; 
v_val_180_ = lean_ctor_get(v___x_178_, 0);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_188_ == 0)
{
v___x_182_ = v___x_178_;
v_isShared_183_ = v_isSharedCheck_188_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_val_180_);
lean_dec(v___x_178_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_188_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v_fst_184_; lean_object* v___x_186_; 
v_fst_184_ = lean_ctor_get(v_val_180_, 0);
lean_inc(v_fst_184_);
lean_dec(v_val_180_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v_fst_184_);
v___x_186_ = v___x_182_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v_fst_184_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
}
else
{
lean_object* v___x_179_; 
v___x_179_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ConstMap_find_x3f_spec__0___redArg(v_map_u2082_176_, v_n_174_);
return v___x_179_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_find_x3f_x27___boxed(lean_object* v_m_189_, lean_object* v_n_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l_Lean_ConstMap_find_x3f_x27(v_m_189_, v_n_190_);
lean_dec(v_n_190_);
lean_dec_ref(v_m_189_);
return v_res_191_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_192_, lean_object* v_i_193_, lean_object* v_k_194_){
_start:
{
lean_object* v___x_195_; uint8_t v___x_196_; 
v___x_195_ = lean_array_get_size(v_keys_192_);
v___x_196_ = lean_nat_dec_lt(v_i_193_, v___x_195_);
if (v___x_196_ == 0)
{
lean_dec(v_i_193_);
return v___x_196_;
}
else
{
lean_object* v_k_x27_197_; uint8_t v___x_198_; 
v_k_x27_197_ = lean_array_fget_borrowed(v_keys_192_, v_i_193_);
v___x_198_ = lean_name_eq(v_k_194_, v_k_x27_197_);
if (v___x_198_ == 0)
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_unsigned_to_nat(1u);
v___x_200_ = lean_nat_add(v_i_193_, v___x_199_);
lean_dec(v_i_193_);
v_i_193_ = v___x_200_;
goto _start;
}
else
{
lean_dec(v_i_193_);
return v___x_196_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_202_, lean_object* v_i_203_, lean_object* v_k_204_){
_start:
{
uint8_t v_res_205_; lean_object* v_r_206_; 
v_res_205_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(v_keys_202_, v_i_203_, v_k_204_);
lean_dec(v_k_204_);
lean_dec_ref(v_keys_202_);
v_r_206_ = lean_box(v_res_205_);
return v_r_206_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(lean_object* v_x_207_, size_t v_x_208_, lean_object* v_x_209_){
_start:
{
if (lean_ptr_tag(v_x_207_) == 0)
{
lean_object* v_es_210_; lean_object* v___x_211_; size_t v___x_212_; size_t v___x_213_; lean_object* v_j_214_; lean_object* v___x_215_; 
v_es_210_ = lean_ctor_get(v_x_207_, 0);
v___x_211_ = lean_box(2);
v___x_212_ = ((size_t)31ULL);
v___x_213_ = lean_usize_land(v_x_208_, v___x_212_);
v_j_214_ = lean_usize_to_nat(v___x_213_);
v___x_215_ = lean_array_get_borrowed(v___x_211_, v_es_210_, v_j_214_);
lean_dec(v_j_214_);
switch(lean_obj_tag(v___x_215_))
{
case 0:
{
lean_object* v_key_216_; uint8_t v___x_217_; 
v_key_216_ = lean_ctor_get(v___x_215_, 0);
v___x_217_ = lean_name_eq(v_x_209_, v_key_216_);
return v___x_217_;
}
case 1:
{
lean_object* v_node_218_; size_t v___x_219_; size_t v___x_220_; 
v_node_218_ = lean_ctor_get(v___x_215_, 0);
v___x_219_ = ((size_t)5ULL);
v___x_220_ = lean_usize_shift_right(v_x_208_, v___x_219_);
v_x_207_ = v_node_218_;
v_x_208_ = v___x_220_;
goto _start;
}
default: 
{
uint8_t v___x_222_; 
v___x_222_ = 0;
return v___x_222_;
}
}
}
else
{
lean_object* v_ks_223_; lean_object* v___x_224_; uint8_t v___x_225_; 
v_ks_223_ = lean_ctor_get(v_x_207_, 0);
v___x_224_ = lean_unsigned_to_nat(0u);
v___x_225_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(v_ks_223_, v___x_224_, v_x_209_);
return v___x_225_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg___boxed(lean_object* v_x_226_, lean_object* v_x_227_, lean_object* v_x_228_){
_start:
{
size_t v_x_170__boxed_229_; uint8_t v_res_230_; lean_object* v_r_231_; 
v_x_170__boxed_229_ = lean_unbox_usize(v_x_227_);
lean_dec(v_x_227_);
v_res_230_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(v_x_226_, v_x_170__boxed_229_, v_x_228_);
lean_dec(v_x_228_);
lean_dec_ref(v_x_226_);
v_r_231_ = lean_box(v_res_230_);
return v_r_231_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(lean_object* v_x_232_, lean_object* v_x_233_){
_start:
{
uint64_t v___y_235_; 
if (lean_obj_tag(v_x_233_) == 0)
{
uint64_t v___x_238_; 
v___x_238_ = 1723ULL;
v___y_235_ = v___x_238_;
goto v___jp_234_;
}
else
{
uint64_t v_hash_239_; 
v_hash_239_ = lean_ctor_get_uint64(v_x_233_, sizeof(void*)*2);
v___y_235_ = v_hash_239_;
goto v___jp_234_;
}
v___jp_234_:
{
size_t v___x_236_; uint8_t v___x_237_; 
v___x_236_ = lean_uint64_to_usize(v___y_235_);
v___x_237_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(v_x_232_, v___x_236_, v_x_233_);
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg___boxed(lean_object* v_x_240_, lean_object* v_x_241_){
_start:
{
uint8_t v_res_242_; lean_object* v_r_243_; 
v_res_242_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(v_x_240_, v_x_241_);
lean_dec(v_x_241_);
lean_dec_ref(v_x_240_);
v_r_243_ = lean_box(v_res_242_);
return v_r_243_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstMap_contains(lean_object* v_m_244_, lean_object* v_n_245_){
_start:
{
lean_object* v_map_u2081_246_; lean_object* v_map_u2082_247_; uint8_t v___x_248_; 
v_map_u2081_246_ = lean_ctor_get(v_m_244_, 0);
v_map_u2082_247_ = lean_ctor_get(v_m_244_, 1);
v___x_248_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(v_map_u2082_247_, v_n_245_);
if (v___x_248_ == 0)
{
lean_object* v_cache_x3f_249_; lean_object* v___x_250_; 
v_cache_x3f_249_ = lean_ctor_get(v_map_u2081_246_, 0);
v___x_250_ = lean_imported_consts_find_entry_cached(v_cache_x3f_249_, v_map_u2081_246_, v_n_245_);
if (!lean_is_scalar(v___x_250_))
{
uint8_t v___x_251_; 
lean_dec_ref_known(v___x_250_, 1);
v___x_251_ = 1;
return v___x_251_;
}
else
{
return v___x_248_;
}
}
else
{
return v___x_248_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_contains___boxed(lean_object* v_m_252_, lean_object* v_n_253_){
_start:
{
uint8_t v_res_254_; lean_object* v_r_255_; 
v_res_254_ = l_Lean_ConstMap_contains(v_m_252_, v_n_253_);
lean_dec(v_n_253_);
lean_dec_ref(v_m_252_);
v_r_255_ = lean_box(v_res_254_);
return v_r_255_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0(lean_object* v_00_u03b2_256_, lean_object* v_x_257_, lean_object* v_x_258_){
_start:
{
uint8_t v___x_259_; 
v___x_259_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___redArg(v_x_257_, v_x_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0___boxed(lean_object* v_00_u03b2_260_, lean_object* v_x_261_, lean_object* v_x_262_){
_start:
{
uint8_t v_res_263_; lean_object* v_r_264_; 
v_res_263_ = l_Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0(v_00_u03b2_260_, v_x_261_, v_x_262_);
lean_dec(v_x_262_);
lean_dec_ref(v_x_261_);
v_r_264_ = lean_box(v_res_263_);
return v_r_264_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0(lean_object* v_00_u03b2_265_, lean_object* v_x_266_, size_t v_x_267_, lean_object* v_x_268_){
_start:
{
uint8_t v___x_269_; 
v___x_269_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___redArg(v_x_266_, v_x_267_, v_x_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0___boxed(lean_object* v_00_u03b2_270_, lean_object* v_x_271_, lean_object* v_x_272_, lean_object* v_x_273_){
_start:
{
size_t v_x_242__boxed_274_; uint8_t v_res_275_; lean_object* v_r_276_; 
v_x_242__boxed_274_ = lean_unbox_usize(v_x_272_);
lean_dec(v_x_272_);
v_res_275_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0(v_00_u03b2_270_, v_x_271_, v_x_242__boxed_274_, v_x_273_);
lean_dec(v_x_273_);
lean_dec_ref(v_x_271_);
v_r_276_ = lean_box(v_res_275_);
return v_r_276_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_277_, lean_object* v_keys_278_, lean_object* v_vals_279_, lean_object* v_heq_280_, lean_object* v_i_281_, lean_object* v_k_282_){
_start:
{
uint8_t v___x_283_; 
v___x_283_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___redArg(v_keys_278_, v_i_281_, v_k_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_284_, lean_object* v_keys_285_, lean_object* v_vals_286_, lean_object* v_heq_287_, lean_object* v_i_288_, lean_object* v_k_289_){
_start:
{
uint8_t v_res_290_; lean_object* v_r_291_; 
v_res_290_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_ConstMap_contains_spec__0_spec__0_spec__1(v_00_u03b2_284_, v_keys_285_, v_vals_286_, v_heq_287_, v_i_288_, v_k_289_);
lean_dec(v_k_289_);
lean_dec_ref(v_vals_286_);
lean_dec_ref(v_keys_285_);
v_r_291_ = lean_box(v_res_290_);
return v_r_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_292_, lean_object* v_x_293_, lean_object* v_x_294_, lean_object* v_x_295_){
_start:
{
lean_object* v_ks_296_; lean_object* v_vs_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_321_; 
v_ks_296_ = lean_ctor_get(v_x_292_, 0);
v_vs_297_ = lean_ctor_get(v_x_292_, 1);
v_isSharedCheck_321_ = !lean_is_exclusive(v_x_292_);
if (v_isSharedCheck_321_ == 0)
{
v___x_299_ = v_x_292_;
v_isShared_300_ = v_isSharedCheck_321_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_vs_297_);
lean_inc(v_ks_296_);
lean_dec(v_x_292_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_321_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = lean_array_get_size(v_ks_296_);
v___x_302_ = lean_nat_dec_lt(v_x_293_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_306_; 
lean_dec(v_x_293_);
v___x_303_ = lean_array_push(v_ks_296_, v_x_294_);
v___x_304_ = lean_array_push(v_vs_297_, v_x_295_);
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 1, v___x_304_);
lean_ctor_set(v___x_299_, 0, v___x_303_);
v___x_306_ = v___x_299_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v___x_303_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v___x_304_);
v___x_306_ = v_reuseFailAlloc_307_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
return v___x_306_;
}
}
else
{
lean_object* v_k_x27_308_; uint8_t v___x_309_; 
v_k_x27_308_ = lean_array_fget_borrowed(v_ks_296_, v_x_293_);
v___x_309_ = lean_name_eq(v_x_294_, v_k_x27_308_);
if (v___x_309_ == 0)
{
lean_object* v___x_311_; 
if (v_isShared_300_ == 0)
{
v___x_311_ = v___x_299_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_ks_296_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_vs_297_);
v___x_311_ = v_reuseFailAlloc_315_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = lean_unsigned_to_nat(1u);
v___x_313_ = lean_nat_add(v_x_293_, v___x_312_);
lean_dec(v_x_293_);
v_x_292_ = v___x_311_;
v_x_293_ = v___x_313_;
goto _start;
}
}
else
{
lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_316_ = lean_array_fset(v_ks_296_, v_x_293_, v_x_294_);
v___x_317_ = lean_array_fset(v_vs_297_, v_x_293_, v_x_295_);
lean_dec(v_x_293_);
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 1, v___x_317_);
lean_ctor_set(v___x_299_, 0, v___x_316_);
v___x_319_ = v___x_299_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_316_);
lean_ctor_set(v_reuseFailAlloc_320_, 1, v___x_317_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_n_322_, lean_object* v_k_323_, lean_object* v_v_324_){
_start:
{
lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_325_ = lean_unsigned_to_nat(0u);
v___x_326_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_n_322_, v___x_325_, v_k_323_, v_v_324_);
return v___x_326_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(lean_object* v_x_328_, size_t v_x_329_, size_t v_x_330_, lean_object* v_x_331_, lean_object* v_x_332_){
_start:
{
if (lean_ptr_tag(v_x_328_) == 0)
{
lean_object* v_es_333_; size_t v___x_334_; size_t v___x_335_; lean_object* v_j_336_; lean_object* v___x_337_; uint8_t v___x_338_; 
v_es_333_ = lean_ctor_get(v_x_328_, 0);
v___x_334_ = ((size_t)31ULL);
v___x_335_ = lean_usize_land(v_x_329_, v___x_334_);
v_j_336_ = lean_usize_to_nat(v___x_335_);
v___x_337_ = lean_array_get_size(v_es_333_);
v___x_338_ = lean_nat_dec_lt(v_j_336_, v___x_337_);
if (v___x_338_ == 0)
{
lean_dec(v_j_336_);
lean_dec(v_x_332_);
lean_dec(v_x_331_);
return v_x_328_;
}
else
{
lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_378_; 
lean_inc_ref(v_es_333_);
v_isSharedCheck_378_ = !lean_is_exclusive(v_x_328_);
if (v_isSharedCheck_378_ == 0)
{
lean_object* v_unused_379_; 
v_unused_379_ = lean_ctor_get(v_x_328_, 0);
lean_dec(v_unused_379_);
v___x_340_ = v_x_328_;
v_isShared_341_ = v_isSharedCheck_378_;
goto v_resetjp_339_;
}
else
{
lean_dec(v_x_328_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_378_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v_xs_342_; lean_object* v_v_343_; lean_object* v___x_344_; lean_object* v_xs_x27_345_; lean_object* v___y_347_; 
v_xs_342_ = lean_ensure_exclusive_array(v_es_333_);
v_v_343_ = lean_array_fget_borrowed(v_xs_342_, v_j_336_);
v___x_344_ = lean_box(0);
v_xs_x27_345_ = lean_array_fset_exclusive_no_dec(v_xs_342_, v_j_336_, v___x_344_);
switch(lean_obj_tag(v_v_343_))
{
case 0:
{
lean_object* v_key_352_; lean_object* v_val_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_363_; 
v_key_352_ = lean_ctor_get(v_v_343_, 0);
v_val_353_ = lean_ctor_get(v_v_343_, 1);
v_isSharedCheck_363_ = !lean_is_exclusive(v_v_343_);
if (v_isSharedCheck_363_ == 0)
{
v___x_355_ = v_v_343_;
v_isShared_356_ = v_isSharedCheck_363_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_val_353_);
lean_inc(v_key_352_);
lean_dec(v_v_343_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_363_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
uint8_t v___x_357_; 
v___x_357_ = lean_name_eq(v_x_331_, v_key_352_);
if (v___x_357_ == 0)
{
lean_object* v___x_358_; lean_object* v___x_359_; 
lean_del_object(v___x_355_);
v___x_358_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_352_, v_val_353_, v_x_331_, v_x_332_);
v___x_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
v___y_347_ = v___x_359_;
goto v___jp_346_;
}
else
{
lean_object* v___x_361_; 
lean_dec(v_val_353_);
lean_dec(v_key_352_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 1, v_x_332_);
lean_ctor_set(v___x_355_, 0, v_x_331_);
v___x_361_ = v___x_355_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_x_331_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_x_332_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
v___y_347_ = v___x_361_;
goto v___jp_346_;
}
}
}
}
case 1:
{
lean_object* v_node_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_376_; 
v_node_364_ = lean_ctor_get(v_v_343_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v_v_343_);
if (v_isSharedCheck_376_ == 0)
{
v___x_366_ = v_v_343_;
v_isShared_367_ = v_isSharedCheck_376_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_node_364_);
lean_dec(v_v_343_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_376_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
size_t v___x_368_; size_t v___x_369_; size_t v___x_370_; size_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_368_ = ((size_t)5ULL);
v___x_369_ = lean_usize_shift_right(v_x_329_, v___x_368_);
v___x_370_ = ((size_t)1ULL);
v___x_371_ = lean_usize_add(v_x_330_, v___x_370_);
v___x_372_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_node_364_, v___x_369_, v___x_371_, v_x_331_, v_x_332_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 0, v___x_372_);
v___x_374_ = v___x_366_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_372_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
v___y_347_ = v___x_374_;
goto v___jp_346_;
}
}
}
default: 
{
lean_object* v___x_377_; 
v___x_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_377_, 0, v_x_331_);
lean_ctor_set(v___x_377_, 1, v_x_332_);
v___y_347_ = v___x_377_;
goto v___jp_346_;
}
}
v___jp_346_:
{
lean_object* v___x_348_; lean_object* v___x_350_; 
v___x_348_ = lean_array_fset(v_xs_x27_345_, v_j_336_, v___y_347_);
lean_dec(v_j_336_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 0, v___x_348_);
v___x_350_ = v___x_340_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_348_);
v___x_350_ = v_reuseFailAlloc_351_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
return v___x_350_;
}
}
}
}
}
else
{
lean_object* v_ks_380_; lean_object* v_vs_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_399_; 
v_ks_380_ = lean_ctor_get(v_x_328_, 0);
v_vs_381_ = lean_ctor_get(v_x_328_, 1);
v_isSharedCheck_399_ = !lean_is_exclusive(v_x_328_);
if (v_isSharedCheck_399_ == 0)
{
v___x_383_ = v_x_328_;
v_isShared_384_ = v_isSharedCheck_399_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_vs_381_);
lean_inc(v_ks_380_);
lean_dec(v_x_328_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_399_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_386_; 
if (v_isShared_384_ == 0)
{
v___x_386_ = v___x_383_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v_ks_380_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v_vs_381_);
v___x_386_ = v_reuseFailAlloc_398_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
lean_object* v_newNode_387_; size_t v___x_388_; uint8_t v___x_389_; 
v_newNode_387_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1___redArg(v___x_386_, v_x_331_, v_x_332_);
v___x_388_ = ((size_t)7ULL);
v___x_389_ = lean_usize_dec_le(v___x_388_, v_x_330_);
if (v___x_389_ == 0)
{
lean_object* v___x_390_; lean_object* v___x_391_; uint8_t v___x_392_; 
v___x_390_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_387_);
v___x_391_ = lean_unsigned_to_nat(4u);
v___x_392_ = lean_nat_dec_lt(v___x_390_, v___x_391_);
lean_dec(v___x_390_);
if (v___x_392_ == 0)
{
lean_object* v_ks_393_; lean_object* v_vs_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v_ks_393_ = lean_ctor_get(v_newNode_387_, 0);
lean_inc_ref(v_ks_393_);
v_vs_394_ = lean_ctor_get(v_newNode_387_, 1);
lean_inc_ref(v_vs_394_);
lean_dec_ref(v_newNode_387_);
v___x_395_ = lean_unsigned_to_nat(0u);
v___x_396_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___closed__0);
v___x_397_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(v_x_330_, v_ks_393_, v_vs_394_, v___x_395_, v___x_396_);
lean_dec_ref(v_vs_394_);
lean_dec_ref(v_ks_393_);
return v___x_397_;
}
else
{
return v_newNode_387_;
}
}
else
{
return v_newNode_387_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(size_t v_depth_400_, lean_object* v_keys_401_, lean_object* v_vals_402_, lean_object* v_i_403_, lean_object* v_entries_404_){
_start:
{
lean_object* v___x_405_; uint8_t v___x_406_; 
v___x_405_ = lean_array_get_size(v_keys_401_);
v___x_406_ = lean_nat_dec_lt(v_i_403_, v___x_405_);
if (v___x_406_ == 0)
{
lean_dec(v_i_403_);
return v_entries_404_;
}
else
{
lean_object* v_k_407_; lean_object* v_v_408_; uint64_t v___y_410_; 
v_k_407_ = lean_array_fget_borrowed(v_keys_401_, v_i_403_);
v_v_408_ = lean_array_fget_borrowed(v_vals_402_, v_i_403_);
if (lean_obj_tag(v_k_407_) == 0)
{
uint64_t v___x_421_; 
v___x_421_ = 1723ULL;
v___y_410_ = v___x_421_;
goto v___jp_409_;
}
else
{
uint64_t v_hash_422_; 
v_hash_422_ = lean_ctor_get_uint64(v_k_407_, sizeof(void*)*2);
v___y_410_ = v_hash_422_;
goto v___jp_409_;
}
v___jp_409_:
{
size_t v_h_411_; size_t v___x_412_; lean_object* v___x_413_; size_t v___x_414_; size_t v___x_415_; size_t v___x_416_; size_t v_h_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v_h_411_ = lean_uint64_to_usize(v___y_410_);
v___x_412_ = ((size_t)5ULL);
v___x_413_ = lean_unsigned_to_nat(1u);
v___x_414_ = ((size_t)1ULL);
v___x_415_ = lean_usize_sub(v_depth_400_, v___x_414_);
v___x_416_ = lean_usize_mul(v___x_412_, v___x_415_);
v_h_417_ = lean_usize_shift_right(v_h_411_, v___x_416_);
v___x_418_ = lean_nat_add(v_i_403_, v___x_413_);
lean_dec(v_i_403_);
lean_inc(v_v_408_);
lean_inc(v_k_407_);
v___x_419_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_entries_404_, v_h_417_, v_depth_400_, v_k_407_, v_v_408_);
v_i_403_ = v___x_418_;
v_entries_404_ = v___x_419_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_423_, lean_object* v_keys_424_, lean_object* v_vals_425_, lean_object* v_i_426_, lean_object* v_entries_427_){
_start:
{
size_t v_depth_boxed_428_; lean_object* v_res_429_; 
v_depth_boxed_428_ = lean_unbox_usize(v_depth_423_);
lean_dec(v_depth_423_);
v_res_429_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(v_depth_boxed_428_, v_keys_424_, v_vals_425_, v_i_426_, v_entries_427_);
lean_dec_ref(v_vals_425_);
lean_dec_ref(v_keys_424_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg___boxed(lean_object* v_x_430_, lean_object* v_x_431_, lean_object* v_x_432_, lean_object* v_x_433_, lean_object* v_x_434_){
_start:
{
size_t v_x_359__boxed_435_; size_t v_x_360__boxed_436_; lean_object* v_res_437_; 
v_x_359__boxed_435_ = lean_unbox_usize(v_x_431_);
lean_dec(v_x_431_);
v_x_360__boxed_436_ = lean_unbox_usize(v_x_432_);
lean_dec(v_x_432_);
v_res_437_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_x_430_, v_x_359__boxed_435_, v_x_360__boxed_436_, v_x_433_, v_x_434_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0___redArg(lean_object* v_x_438_, lean_object* v_x_439_, lean_object* v_x_440_){
_start:
{
uint64_t v___y_442_; 
if (lean_obj_tag(v_x_439_) == 0)
{
uint64_t v___x_446_; 
v___x_446_ = 1723ULL;
v___y_442_ = v___x_446_;
goto v___jp_441_;
}
else
{
uint64_t v_hash_447_; 
v_hash_447_ = lean_ctor_get_uint64(v_x_439_, sizeof(void*)*2);
v___y_442_ = v_hash_447_;
goto v___jp_441_;
}
v___jp_441_:
{
size_t v___x_443_; size_t v___x_444_; lean_object* v___x_445_; 
v___x_443_ = lean_uint64_to_usize(v___y_442_);
v___x_444_ = ((size_t)1ULL);
v___x_445_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_x_438_, v___x_443_, v___x_444_, v_x_439_, v_x_440_);
return v___x_445_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_insert(lean_object* v_m_448_, lean_object* v_n_449_, lean_object* v_v_450_){
_start:
{
lean_object* v_map_u2081_451_; lean_object* v_map_u2082_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_460_; 
v_map_u2081_451_ = lean_ctor_get(v_m_448_, 0);
v_map_u2082_452_ = lean_ctor_get(v_m_448_, 1);
v_isSharedCheck_460_ = !lean_is_exclusive(v_m_448_);
if (v_isSharedCheck_460_ == 0)
{
v___x_454_ = v_m_448_;
v_isShared_455_ = v_isSharedCheck_460_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_map_u2082_452_);
lean_inc(v_map_u2081_451_);
lean_dec(v_m_448_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_460_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_456_; lean_object* v___x_458_; 
v___x_456_ = l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0___redArg(v_map_u2082_452_, v_n_449_, v_v_450_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 1, v___x_456_);
v___x_458_ = v___x_454_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_map_u2081_451_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v___x_456_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0(lean_object* v_00_u03b2_461_, lean_object* v_x_462_, lean_object* v_x_463_, lean_object* v_x_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l_Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0___redArg(v_x_462_, v_x_463_, v_x_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0(lean_object* v_00_u03b2_466_, lean_object* v_x_467_, size_t v_x_468_, size_t v_x_469_, lean_object* v_x_470_, lean_object* v_x_471_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___redArg(v_x_467_, v_x_468_, v_x_469_, v_x_470_, v_x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_473_, lean_object* v_x_474_, lean_object* v_x_475_, lean_object* v_x_476_, lean_object* v_x_477_, lean_object* v_x_478_){
_start:
{
size_t v_x_557__boxed_479_; size_t v_x_558__boxed_480_; lean_object* v_res_481_; 
v_x_557__boxed_479_ = lean_unbox_usize(v_x_475_);
lean_dec(v_x_475_);
v_x_558__boxed_480_ = lean_unbox_usize(v_x_476_);
lean_dec(v_x_476_);
v_res_481_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0(v_00_u03b2_473_, v_x_474_, v_x_557__boxed_479_, v_x_558__boxed_480_, v_x_477_, v_x_478_);
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_482_, lean_object* v_n_483_, lean_object* v_k_484_, lean_object* v_v_485_){
_start:
{
lean_object* v___x_486_; 
v___x_486_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1___redArg(v_n_483_, v_k_484_, v_v_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_487_, size_t v_depth_488_, lean_object* v_keys_489_, lean_object* v_vals_490_, lean_object* v_heq_491_, lean_object* v_i_492_, lean_object* v_entries_493_){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___redArg(v_depth_488_, v_keys_489_, v_vals_490_, v_i_492_, v_entries_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_495_, lean_object* v_depth_496_, lean_object* v_keys_497_, lean_object* v_vals_498_, lean_object* v_heq_499_, lean_object* v_i_500_, lean_object* v_entries_501_){
_start:
{
size_t v_depth_boxed_502_; lean_object* v_res_503_; 
v_depth_boxed_502_ = lean_unbox_usize(v_depth_496_);
lean_dec(v_depth_496_);
v_res_503_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__2(v_00_u03b2_495_, v_depth_boxed_502_, v_keys_497_, v_vals_498_, v_heq_499_, v_i_500_, v_entries_501_);
lean_dec_ref(v_vals_498_);
lean_dec_ref(v_keys_497_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_504_, lean_object* v_x_505_, lean_object* v_x_506_, lean_object* v_x_507_, lean_object* v_x_508_){
_start:
{
lean_object* v___x_509_; 
v___x_509_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ConstMap_insert_spec__0_spec__0_spec__1_spec__2___redArg(v_x_505_, v_x_506_, v_x_507_, v_x_508_);
return v___x_509_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldStage2___redArg(lean_object* v_f_510_, lean_object* v_s_511_, lean_object* v_m_512_){
_start:
{
lean_object* v_map_u2082_513_; lean_object* v___x_514_; 
v_map_u2082_513_ = lean_ctor_get(v_m_512_, 1);
lean_inc_ref(v_map_u2082_513_);
lean_dec_ref(v_m_512_);
v___x_514_ = l_Lean_PersistentHashMap_foldl___redArg(v_map_u2082_513_, v_f_510_, v_s_511_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldStage2(lean_object* v_00_u03c3_515_, lean_object* v_f_516_, lean_object* v_s_517_, lean_object* v_m_518_){
_start:
{
lean_object* v_map_u2082_519_; lean_object* v___x_520_; 
v_map_u2082_519_ = lean_ctor_get(v_m_518_, 1);
lean_inc_ref(v_map_u2082_519_);
lean_dec_ref(v_m_518_);
v___x_520_ = l_Lean_PersistentHashMap_foldl___redArg(v_map_u2082_519_, v_f_516_, v_s_517_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM___redArg___lam__0(lean_object* v_inst_521_, lean_object* v_f_522_, lean_object* v_map_u2082_523_, lean_object* v_____do__lift_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_521_, v_f_522_, v_map_u2082_523_, v_____do__lift_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM___redArg(lean_object* v_inst_526_, lean_object* v_f_527_, lean_object* v_init_528_, lean_object* v_map_529_){
_start:
{
lean_object* v_toBind_530_; lean_object* v_map_u2081_531_; lean_object* v_map_u2082_532_; lean_object* v___f_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v_toBind_530_ = lean_ctor_get(v_inst_526_, 1);
lean_inc(v_toBind_530_);
v_map_u2081_531_ = lean_ctor_get(v_map_529_, 0);
lean_inc_ref(v_map_u2081_531_);
v_map_u2082_532_ = lean_ctor_get(v_map_529_, 1);
lean_inc_ref(v_map_u2082_532_);
lean_dec_ref(v_map_529_);
lean_inc(v_f_527_);
lean_inc_ref(v_inst_526_);
v___f_533_ = lean_alloc_closure((void*)(l_Lean_ConstMap_foldM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_533_, 0, v_inst_526_);
lean_closure_set(v___f_533_, 1, v_f_527_);
lean_closure_set(v___f_533_, 2, v_map_u2082_532_);
v___x_534_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_526_, v_map_u2081_531_, v_f_527_, v_init_528_);
v___x_535_ = lean_apply_4(v_toBind_530_, lean_box(0), lean_box(0), v___x_534_, v___f_533_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_foldM(lean_object* v_00_u03c3_536_, lean_object* v_m_537_, lean_object* v_inst_538_, lean_object* v_f_539_, lean_object* v_init_540_, lean_object* v_map_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Lean_ConstMap_foldM___redArg(v_inst_538_, v_f_539_, v_init_540_, v_map_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___lam__0(lean_object* v_f_543_, lean_object* v_x1_544_, lean_object* v_x2_545_, lean_object* v_x3_546_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = lean_apply_3(v_f_543_, v_x1_544_, v_x2_545_, v_x3_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_548_, lean_object* v_keys_549_, lean_object* v_vals_550_, lean_object* v_i_551_, lean_object* v_acc_552_){
_start:
{
lean_object* v___x_553_; uint8_t v___x_554_; 
v___x_553_ = lean_array_get_size(v_keys_549_);
v___x_554_ = lean_nat_dec_lt(v_i_551_, v___x_553_);
if (v___x_554_ == 0)
{
lean_dec(v_i_551_);
lean_dec(v_f_548_);
return v_acc_552_;
}
else
{
lean_object* v_k_555_; lean_object* v_v_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v_k_555_ = lean_array_fget_borrowed(v_keys_549_, v_i_551_);
v_v_556_ = lean_array_fget_borrowed(v_vals_550_, v_i_551_);
lean_inc(v_f_548_);
lean_inc(v_v_556_);
lean_inc(v_k_555_);
v___x_557_ = lean_apply_3(v_f_548_, v_acc_552_, v_k_555_, v_v_556_);
v___x_558_ = lean_unsigned_to_nat(1u);
v___x_559_ = lean_nat_add(v_i_551_, v___x_558_);
lean_dec(v_i_551_);
v_i_551_ = v___x_559_;
v_acc_552_ = v___x_557_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_561_, lean_object* v_keys_562_, lean_object* v_vals_563_, lean_object* v_i_564_, lean_object* v_acc_565_){
_start:
{
lean_object* v_res_566_; 
v_res_566_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(v_f_561_, v_keys_562_, v_vals_563_, v_i_564_, v_acc_565_);
lean_dec_ref(v_vals_563_);
lean_dec_ref(v_keys_562_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_567_, lean_object* v_as_568_, size_t v_i_569_, size_t v_stop_570_, lean_object* v_b_571_){
_start:
{
lean_object* v___y_573_; uint8_t v___x_577_; 
v___x_577_ = lean_usize_dec_eq(v_i_569_, v_stop_570_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; 
v___x_578_ = lean_array_uget_borrowed(v_as_568_, v_i_569_);
switch(lean_obj_tag(v___x_578_))
{
case 0:
{
lean_object* v_key_579_; lean_object* v_val_580_; lean_object* v___x_581_; 
v_key_579_ = lean_ctor_get(v___x_578_, 0);
v_val_580_ = lean_ctor_get(v___x_578_, 1);
lean_inc(v_f_567_);
lean_inc(v_val_580_);
lean_inc(v_key_579_);
v___x_581_ = lean_apply_3(v_f_567_, v_b_571_, v_key_579_, v_val_580_);
v___y_573_ = v___x_581_;
goto v___jp_572_;
}
case 1:
{
lean_object* v_node_582_; lean_object* v___x_583_; 
v_node_582_ = lean_ctor_get(v___x_578_, 0);
lean_inc(v_f_567_);
v___x_583_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_567_, v_node_582_, v_b_571_);
v___y_573_ = v___x_583_;
goto v___jp_572_;
}
default: 
{
v___y_573_ = v_b_571_;
goto v___jp_572_;
}
}
}
else
{
lean_dec(v_f_567_);
return v_b_571_;
}
v___jp_572_:
{
size_t v___x_574_; size_t v___x_575_; 
v___x_574_ = ((size_t)1ULL);
v___x_575_ = lean_usize_add(v_i_569_, v___x_574_);
v_i_569_ = v___x_575_;
v_b_571_ = v___y_573_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(lean_object* v_f_584_, lean_object* v_x_585_, lean_object* v_x_586_){
_start:
{
if (lean_ptr_tag(v_x_585_) == 0)
{
lean_object* v_es_587_; lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v_es_587_ = lean_ctor_get(v_x_585_, 0);
v___x_588_ = lean_unsigned_to_nat(0u);
v___x_589_ = lean_array_get_size(v_es_587_);
v___x_590_ = lean_nat_dec_lt(v___x_588_, v___x_589_);
if (v___x_590_ == 0)
{
lean_dec(v_f_584_);
return v_x_586_;
}
else
{
size_t v___x_591_; size_t v___x_592_; lean_object* v___x_593_; 
v___x_591_ = ((size_t)0ULL);
v___x_592_ = lean_usize_of_nat(v___x_589_);
v___x_593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(v_f_584_, v_es_587_, v___x_591_, v___x_592_, v_x_586_);
return v___x_593_;
}
}
else
{
lean_object* v_ks_594_; lean_object* v_vs_595_; lean_object* v___x_596_; lean_object* v___x_597_; 
v_ks_594_ = lean_ctor_get(v_x_585_, 0);
v_vs_595_ = lean_ctor_get(v_x_585_, 1);
v___x_596_ = lean_unsigned_to_nat(0u);
v___x_597_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(v_f_584_, v_ks_594_, v_vs_595_, v___x_596_, v_x_586_);
return v___x_597_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_598_, lean_object* v_x_599_, lean_object* v_x_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_598_, v_x_599_, v_x_600_);
lean_dec_ref(v_x_599_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_602_, lean_object* v_as_603_, lean_object* v_i_604_, lean_object* v_stop_605_, lean_object* v_b_606_){
_start:
{
size_t v_i_boxed_607_; size_t v_stop_boxed_608_; lean_object* v_res_609_; 
v_i_boxed_607_ = lean_unbox_usize(v_i_604_);
lean_dec(v_i_604_);
v_stop_boxed_608_ = lean_unbox_usize(v_stop_605_);
lean_dec(v_stop_605_);
v_res_609_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(v_f_602_, v_as_603_, v_i_boxed_607_, v_stop_boxed_608_, v_b_606_);
lean_dec_ref(v_as_603_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(lean_object* v_map_610_, lean_object* v_f_611_, lean_object* v_init_612_){
_start:
{
lean_object* v___f_613_; lean_object* v___x_614_; 
v___f_613_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___lam__0), 4, 1);
lean_closure_set(v___f_613_, 0, v_f_611_);
v___x_614_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v___f_613_, v_map_610_, v_init_612_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg___boxed(lean_object* v_map_615_, lean_object* v_f_616_, lean_object* v_init_617_){
_start:
{
lean_object* v_res_618_; 
v_res_618_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(v_map_615_, v_f_616_, v_init_617_);
lean_dec_ref(v_map_615_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_fold___redArg(lean_object* v_f_619_, lean_object* v_init_620_, lean_object* v_m_621_){
_start:
{
lean_object* v_map_u2081_622_; lean_object* v_map_u2082_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v_map_u2081_622_ = lean_ctor_get(v_m_621_, 0);
lean_inc_ref(v_map_u2081_622_);
v_map_u2082_623_ = lean_ctor_get(v_m_621_, 1);
lean_inc_ref(v_map_u2082_623_);
lean_dec_ref(v_m_621_);
lean_inc(v_f_619_);
v___x_624_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_map_u2081_622_, v_f_619_, v_init_620_);
v___x_625_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(v_map_u2082_623_, v_f_619_, v___x_624_);
lean_dec_ref(v_map_u2082_623_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_fold(lean_object* v_00_u03c3_626_, lean_object* v_f_627_, lean_object* v_init_628_, lean_object* v_m_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_Lean_ConstMap_fold___redArg(v_f_627_, v_init_628_, v_m_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0(lean_object* v_00_u03c3_631_, lean_object* v_00_u03b2_632_, lean_object* v_map_633_, lean_object* v_f_634_, lean_object* v_init_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___redArg(v_map_633_, v_f_634_, v_init_635_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0___boxed(lean_object* v_00_u03c3_637_, lean_object* v_00_u03b2_638_, lean_object* v_map_639_, lean_object* v_f_640_, lean_object* v_init_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0(v_00_u03c3_637_, v_00_u03b2_638_, v_map_639_, v_f_640_, v_init_641_);
lean_dec_ref(v_map_639_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg(lean_object* v_map_643_, lean_object* v_f_644_, lean_object* v_init_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_644_, v_map_643_, v_init_645_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg___boxed(lean_object* v_map_647_, lean_object* v_f_648_, lean_object* v_init_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___redArg(v_map_647_, v_f_648_, v_init_649_);
lean_dec_ref(v_map_647_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0(lean_object* v_00_u03c3_651_, lean_object* v_00_u03b2_652_, lean_object* v_map_653_, lean_object* v_f_654_, lean_object* v_init_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_654_, v_map_653_, v_init_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0___boxed(lean_object* v_00_u03c3_657_, lean_object* v_00_u03b2_658_, lean_object* v_map_659_, lean_object* v_f_660_, lean_object* v_init_661_){
_start:
{
lean_object* v_res_662_; 
v_res_662_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0(v_00_u03c3_657_, v_00_u03b2_658_, v_map_659_, v_f_660_, v_init_661_);
lean_dec_ref(v_map_659_);
return v_res_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_663_, lean_object* v_00_u03b1_664_, lean_object* v_00_u03b2_665_, lean_object* v_f_666_, lean_object* v_x_667_, lean_object* v_x_668_){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___redArg(v_f_666_, v_x_667_, v_x_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03c3_670_, lean_object* v_00_u03b1_671_, lean_object* v_00_u03b2_672_, lean_object* v_f_673_, lean_object* v_x_674_, lean_object* v_x_675_){
_start:
{
lean_object* v_res_676_; 
v_res_676_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1(v_00_u03c3_670_, v_00_u03b1_671_, v_00_u03b2_672_, v_f_673_, v_x_674_, v_x_675_);
lean_dec_ref(v_x_674_);
return v_res_676_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_677_, lean_object* v_00_u03b2_678_, lean_object* v_00_u03c3_679_, lean_object* v_f_680_, lean_object* v_as_681_, size_t v_i_682_, size_t v_stop_683_, lean_object* v_b_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___redArg(v_f_680_, v_as_681_, v_i_682_, v_stop_683_, v_b_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_686_, lean_object* v_00_u03b2_687_, lean_object* v_00_u03c3_688_, lean_object* v_f_689_, lean_object* v_as_690_, lean_object* v_i_691_, lean_object* v_stop_692_, lean_object* v_b_693_){
_start:
{
size_t v_i_boxed_694_; size_t v_stop_boxed_695_; lean_object* v_res_696_; 
v_i_boxed_694_ = lean_unbox_usize(v_i_691_);
lean_dec(v_i_691_);
v_stop_boxed_695_ = lean_unbox_usize(v_stop_692_);
lean_dec(v_stop_692_);
v_res_696_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_686_, v_00_u03b2_687_, v_00_u03c3_688_, v_f_689_, v_as_690_, v_i_boxed_694_, v_stop_boxed_695_, v_b_693_);
lean_dec_ref(v_as_690_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_697_, lean_object* v_00_u03b1_698_, lean_object* v_00_u03b2_699_, lean_object* v_f_700_, lean_object* v_keys_701_, lean_object* v_vals_702_, lean_object* v_heq_703_, lean_object* v_i_704_, lean_object* v_acc_705_){
_start:
{
lean_object* v___x_706_; 
v___x_706_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___redArg(v_f_700_, v_keys_701_, v_vals_702_, v_i_704_, v_acc_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03c3_707_, lean_object* v_00_u03b1_708_, lean_object* v_00_u03b2_709_, lean_object* v_f_710_, lean_object* v_keys_711_, lean_object* v_vals_712_, lean_object* v_heq_713_, lean_object* v_i_714_, lean_object* v_acc_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_ConstMap_fold_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_707_, v_00_u03b1_708_, v_00_u03b2_709_, v_f_710_, v_keys_711_, v_vals_712_, v_heq_713_, v_i_714_, v_acc_715_);
lean_dec_ref(v_vals_712_);
lean_dec_ref(v_keys_711_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___redArg___lam__0(lean_object* v_inst_717_, lean_object* v_map_u2082_718_, lean_object* v_f_719_, lean_object* v_____r_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l_Lean_PersistentHashMap_forM___redArg(v_inst_717_, v_map_u2082_718_, v_f_719_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM___redArg(lean_object* v_inst_722_, lean_object* v_map_723_, lean_object* v_f_724_){
_start:
{
lean_object* v_toBind_725_; lean_object* v_map_u2081_726_; lean_object* v_map_u2082_727_; lean_object* v___f_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v_toBind_725_ = lean_ctor_get(v_inst_722_, 1);
lean_inc(v_toBind_725_);
v_map_u2081_726_ = lean_ctor_get(v_map_723_, 0);
lean_inc_ref(v_map_u2081_726_);
v_map_u2082_727_ = lean_ctor_get(v_map_723_, 1);
lean_inc_ref(v_map_u2082_727_);
lean_dec_ref(v_map_723_);
lean_inc(v_f_724_);
lean_inc_ref(v_inst_722_);
v___f_728_ = lean_alloc_closure((void*)(l_Lean_ConstMap_forM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_728_, 0, v_inst_722_);
lean_closure_set(v___f_728_, 1, v_map_u2082_727_);
lean_closure_set(v___f_728_, 2, v_f_724_);
v___x_729_ = l_Lean_ImportedConsts_forM___redArg(v_inst_722_, v_map_u2081_726_, v_f_724_);
v___x_730_ = lean_apply_4(v_toBind_725_, lean_box(0), lean_box(0), v___x_729_, v___f_728_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_forM(lean_object* v_m_731_, lean_object* v_inst_732_, lean_object* v_map_733_, lean_object* v_f_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Lean_ConstMap_forM___redArg(v_inst_732_, v_map_733_, v_f_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__0(lean_object* v_f_736_, lean_object* v_n_737_, lean_object* v_v_738_){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; 
v___x_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_739_, 0, v_n_737_);
lean_ctor_set(v___x_739_, 1, v_v_738_);
v___x_740_ = lean_apply_1(v_f_736_, v___x_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__1(lean_object* v_inst_741_, lean_object* v_map_742_, lean_object* v_f_743_){
_start:
{
lean_object* v___f_744_; lean_object* v___x_745_; 
v___f_744_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_744_, 0, v_f_743_);
v___x_745_ = l_Lean_ConstMap_forM___redArg(v_inst_741_, v_map_742_, v___f_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg(lean_object* v_inst_746_){
_start:
{
lean_object* v___f_747_; 
v___f_747_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_747_, 0, v_inst_746_);
return v___f_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad(lean_object* v_m_748_, lean_object* v_inst_749_){
_start:
{
lean_object* v___f_750_; 
v___f_750_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForMProdNameConstantInfoOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_750_, 0, v_inst_749_);
return v___f_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__0(lean_object* v_toPure_751_, lean_object* v_____do__lift_752_){
_start:
{
if (lean_ptr_tag(v_____do__lift_752_) == 0)
{
lean_object* v_a_753_; lean_object* v___x_754_; 
v_a_753_ = lean_ctor_get(v_____do__lift_752_, 0);
lean_inc(v_a_753_);
lean_dec_ref_known(v_____do__lift_752_, 1);
v___x_754_ = lean_apply_2(v_toPure_751_, lean_box(0), v_a_753_);
return v___x_754_;
}
else
{
lean_object* v_a_755_; lean_object* v_snd_756_; lean_object* v___x_757_; 
v_a_755_ = lean_ctor_get(v_____do__lift_752_, 0);
lean_inc(v_a_755_);
lean_dec_ref_known(v_____do__lift_752_, 1);
v_snd_756_ = lean_ctor_get(v_a_755_, 1);
lean_inc(v_snd_756_);
lean_dec(v_a_755_);
v___x_757_ = lean_apply_2(v_toPure_751_, lean_box(0), v_snd_756_);
return v___x_757_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__1(lean_object* v_toPure_758_, lean_object* v_____do__lift_759_){
_start:
{
if (lean_ptr_tag(v_____do__lift_759_) == 0)
{
lean_object* v_a_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_768_; 
v_a_760_ = lean_ctor_get(v_____do__lift_759_, 0);
v_isSharedCheck_768_ = !lean_is_exclusive(v_____do__lift_759_);
if (v_isSharedCheck_768_ == 0)
{
v___x_762_ = v_____do__lift_759_;
v_isShared_763_ = v_isSharedCheck_768_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_a_760_);
lean_dec(v_____do__lift_759_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_768_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_a_760_);
v___x_765_ = v_reuseFailAlloc_767_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
lean_object* v___x_766_; 
v___x_766_ = lean_apply_2(v_toPure_758_, lean_box(0), v___x_765_);
return v___x_766_;
}
}
}
else
{
lean_object* v_a_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_779_; 
v_a_769_ = lean_ctor_get(v_____do__lift_759_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v_____do__lift_759_);
if (v_isSharedCheck_779_ == 0)
{
v___x_771_ = v_____do__lift_759_;
v_isShared_772_ = v_isSharedCheck_779_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_a_769_);
lean_dec(v_____do__lift_759_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_779_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_776_; 
v___x_773_ = lean_box(0);
v___x_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
lean_ctor_set(v___x_774_, 1, v_a_769_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 0, v___x_774_);
v___x_776_ = v___x_771_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v___x_774_);
v___x_776_ = v_reuseFailAlloc_778_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; 
v___x_777_ = lean_apply_2(v_toPure_758_, lean_box(0), v___x_776_);
return v___x_777_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__2(lean_object* v___y_780_, lean_object* v_toBind_781_, lean_object* v___f_782_, lean_object* v_n_783_, lean_object* v_v_784_, lean_object* v___y_785_){
_start:
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_786_, 0, v_n_783_);
lean_ctor_set(v___x_786_, 1, v_v_784_);
v___x_787_ = lean_apply_2(v___y_780_, v___x_786_, v___y_785_);
v___x_788_ = lean_apply_4(v_toBind_781_, lean_box(0), lean_box(0), v___x_787_, v___f_782_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__3(lean_object* v_inst_789_, lean_object* v_00_u03b2_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_){
_start:
{
lean_object* v___f_794_; lean_object* v___f_795_; lean_object* v___f_796_; lean_object* v___f_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___f_804_; lean_object* v___f_805_; lean_object* v___f_806_; lean_object* v___f_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v_toApplicative_814_; lean_object* v_toBind_815_; lean_object* v_toPure_816_; lean_object* v___f_817_; lean_object* v___f_818_; lean_object* v___f_819_; lean_object* v___x_138__overap_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
lean_inc_ref_n(v_inst_789_, 7);
v___f_794_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_794_, 0, v_inst_789_);
v___f_795_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_795_, 0, v_inst_789_);
v___f_796_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_796_, 0, v_inst_789_);
v___f_797_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_797_, 0, v_inst_789_);
v___x_798_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_798_, 0, lean_box(0));
lean_closure_set(v___x_798_, 1, lean_box(0));
lean_closure_set(v___x_798_, 2, v_inst_789_);
v___x_799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_799_, 0, v___x_798_);
lean_ctor_set(v___x_799_, 1, v___f_794_);
v___x_800_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_800_, 0, lean_box(0));
lean_closure_set(v___x_800_, 1, lean_box(0));
lean_closure_set(v___x_800_, 2, v_inst_789_);
v___x_801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_801_, 0, v___x_799_);
lean_ctor_set(v___x_801_, 1, v___x_800_);
lean_ctor_set(v___x_801_, 2, v___f_795_);
lean_ctor_set(v___x_801_, 3, v___f_796_);
lean_ctor_set(v___x_801_, 4, v___f_797_);
v___x_802_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_802_, 0, lean_box(0));
lean_closure_set(v___x_802_, 1, lean_box(0));
lean_closure_set(v___x_802_, 2, v_inst_789_);
v___x_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_803_, 0, v___x_801_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
lean_inc_ref_n(v___x_803_, 6);
v___f_804_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_804_, 0, v___x_803_);
v___f_805_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_805_, 0, v___x_803_);
v___f_806_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_806_, 0, v___x_803_);
v___f_807_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_807_, 0, v___x_803_);
v___x_808_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_808_, 0, lean_box(0));
lean_closure_set(v___x_808_, 1, lean_box(0));
lean_closure_set(v___x_808_, 2, v___x_803_);
v___x_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
lean_ctor_set(v___x_809_, 1, v___f_804_);
v___x_810_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_810_, 0, lean_box(0));
lean_closure_set(v___x_810_, 1, lean_box(0));
lean_closure_set(v___x_810_, 2, v___x_803_);
v___x_811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_811_, 0, v___x_809_);
lean_ctor_set(v___x_811_, 1, v___x_810_);
lean_ctor_set(v___x_811_, 2, v___f_805_);
lean_ctor_set(v___x_811_, 3, v___f_806_);
lean_ctor_set(v___x_811_, 4, v___f_807_);
v___x_812_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_812_, 0, lean_box(0));
lean_closure_set(v___x_812_, 1, lean_box(0));
lean_closure_set(v___x_812_, 2, v___x_803_);
v___x_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_813_, 0, v___x_811_);
lean_ctor_set(v___x_813_, 1, v___x_812_);
v_toApplicative_814_ = lean_ctor_get(v_inst_789_, 0);
lean_inc_ref(v_toApplicative_814_);
v_toBind_815_ = lean_ctor_get(v_inst_789_, 1);
lean_inc_n(v_toBind_815_, 2);
lean_dec_ref(v_inst_789_);
v_toPure_816_ = lean_ctor_get(v_toApplicative_814_, 1);
lean_inc_n(v_toPure_816_, 2);
lean_dec_ref(v_toApplicative_814_);
v___f_817_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_817_, 0, v_toPure_816_);
v___f_818_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_818_, 0, v_toPure_816_);
v___f_819_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_819_, 0, v___y_793_);
lean_closure_set(v___f_819_, 1, v_toBind_815_);
lean_closure_set(v___f_819_, 2, v___f_818_);
v___x_138__overap_820_ = l_Lean_ConstMap_forM___redArg(v___x_813_, v___y_791_, v___f_819_);
v___x_821_ = lean_apply_1(v___x_138__overap_820_, v___y_792_);
v___x_822_ = lean_apply_4(v_toBind_815_, lean_box(0), lean_box(0), v___x_821_, v___f_817_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg(lean_object* v_inst_823_){
_start:
{
lean_object* v___f_824_; 
v___f_824_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_824_, 0, v_inst_823_);
return v___f_824_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad(lean_object* v_m_825_, lean_object* v_inst_826_){
_start:
{
lean_object* v___f_827_; 
v___f_827_ = lean_alloc_closure((void*)(l_Lean_ConstMap_instForInProdNameConstantInfoOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_827_, 0, v_inst_826_);
return v___f_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_toList___lam__0(lean_object* v_es_828_, lean_object* v_n_829_, lean_object* v_v_830_){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_831_, 0, v_n_829_);
lean_ctor_set(v___x_831_, 1, v_v_830_);
v___x_832_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v_es_828_);
return v___x_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstMap_toList(lean_object* v_m_834_){
_start:
{
lean_object* v___f_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v___f_835_ = ((lean_object*)(l_Lean_ConstMap_toList___closed__0));
v___x_836_ = lean_box(0);
v___x_837_ = l_Lean_ConstMap_fold___redArg(v___f_835_, v___x_836_, v_m_834_);
return v___x_837_;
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
