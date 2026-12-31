// Lean compiler output
// Module: Lean.DeclKeyedMap
// Imports: public import Lean.ResolveName import Init.Data.Array.Bootstrap import Init.Data.Array.Monadic import Init.Data.Array.QSort import Init.Data.List.Nat.Range import Init.Data.List.Range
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_pure___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_map___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_imported_consts_find_mod_idx_cached(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_PersistentHashMap_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_ImportedConsts_empty___redArg();
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Except_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_foldlMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_quickLt___boxed(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
uint8_t lean_is_reserved_name(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_instKeyName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_instKeyName___closed__0 = (const lean_object*)&l_Lean_instKeyName___closed__0_value;
static const lean_closure_object l_Lean_instKeyName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_quickLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instKeyName___closed__1 = (const lean_object*)&l_Lean_instKeyName___closed__1_value;
static const lean_ctor_object l_Lean_instKeyName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instKeyName___closed__0_value),((lean_object*)&l_Lean_instKeyName___closed__1_value)}};
static const lean_object* l_Lean_instKeyName___closed__2 = (const lean_object*)&l_Lean_instKeyName___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_instKeyName = (const lean_object*)&l_Lean_instKeyName___closed__2_value;
static lean_once_cell_t l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__0;
static const lean_array_object l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__1_value;
static lean_once_cell_t l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2;
static lean_once_cell_t l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3;
static lean_once_cell_t l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4;
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_isOwned(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_isOwned___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__1, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__0 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__0_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__1 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__1_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__2 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__2_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__3 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__3_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__4 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__4_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__5 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__5_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__6 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__6_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__7 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__7_value;
static const lean_ctor_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__1_value),((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__2_value)}};
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__8 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__8_value;
static const lean_ctor_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__8_value),((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__3_value),((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__4_value),((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__5_value),((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__6_value)}};
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__9 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__9_value;
static const lean_ctor_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__9_value),((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__7_value)}};
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10_value;
static const lean_array_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__11 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__11_value;
static const lean_ctor_object l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__11_value),((lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__11_value)}};
static const lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__12 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__0 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__0_value;
static const lean_closure_object l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__1 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0;
static const lean_array_object l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__1 = (const lean_object*)&l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_contains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0;
static lean_once_cell_t l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedDeclKeyedMap_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedDeclKeyedMap_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_contains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_DeclKeyedMap_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_DeclKeyedMap_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_toList___redArg___closed__0 = (const lean_object*)&l_Lean_DeclKeyedMap_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___closed__0_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5_value;
static const lean_ctor_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1_value)}};
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_pure___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7_value;
static const lean_ctor_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4_value)}};
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__8 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__8_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_bind___boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__9 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__9_value;
static const lean_ctor_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__8_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__9_value)}};
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__10 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__10_value;
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_isEmpty___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_7_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2(void){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_10_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3(void){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_11_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2);
v___x_12_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_12_, 0, v___x_11_);
return v___x_12_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4(void){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_13_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3);
v___x_14_ = ((lean_object*)(l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__1));
v___x_15_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__0, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__0_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__0);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v___x_14_);
lean_ctor_set(v___x_16_, 2, v___x_14_);
lean_ctor_set(v___x_16_, 3, v___x_13_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg(){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___boxed(lean_object* v___dummy_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg();
return v_res_20_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0(void){
_start:
{
lean_object* v___x_21_; 
v___x_21_ = l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg();
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default(lean_object* v_00_u03ba_22_, lean_object* v_00_u03b1_23_, lean_object* v_inst_24_, lean_object* v_inst_25_){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap_default___boxed(lean_object* v_00_u03ba_27_, lean_object* v_00_u03b1_28_, lean_object* v_inst_29_, lean_object* v_inst_30_){
_start:
{
lean_object* v_res_31_; 
v_res_31_ = l_Lean_instInhabitedImportedDeclKeyedMap_default(v_00_u03ba_27_, v_00_u03b1_28_, v_inst_29_, v_inst_30_);
lean_dec_ref(v_inst_30_);
lean_dec_ref(v_inst_29_);
return v_res_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap___redArg(){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap___redArg___boxed(lean_object* v___dummy_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l_Lean_instInhabitedImportedDeclKeyedMap___redArg();
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap(lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___closed__0);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedDeclKeyedMap___boxed(lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l_Lean_instInhabitedImportedDeclKeyedMap(v_a_41_, v_a_42_, v_a_43_, v_a_44_);
lean_dec_ref(v_a_44_);
lean_dec_ref(v_a_43_);
return v_res_45_;
}
}
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_isOwned(lean_object* v_env_46_, lean_object* v_n_47_){
_start:
{
uint8_t v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = 0;
lean_inc_ref(v_env_46_);
v___x_49_ = l_Lean_Environment_setExporting(v_env_46_, v___x_48_);
v___x_50_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_49_, v_n_47_);
lean_dec_ref(v___x_49_);
if (!lean_is_scalar(v___x_50_))
{
lean_dec_ref_known(v___x_50_, 1);
lean_dec_ref(v_env_46_);
return v___x_48_;
}
else
{
uint8_t v___x_51_; 
v___x_51_ = lean_is_reserved_name(v_env_46_, v_n_47_);
lean_dec_ref(v_env_46_);
if (v___x_51_ == 0)
{
uint8_t v___x_52_; 
v___x_52_ = 1;
return v___x_52_;
}
else
{
return v___x_48_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_isOwned___boxed(lean_object* v_env_53_, lean_object* v_n_54_){
_start:
{
uint8_t v_res_55_; lean_object* v_r_56_; 
v_res_55_ = l_Lean_ImportedDeclKeyedMap_isOwned(v_env_53_, v_n_54_);
lean_dec(v_n_54_);
v_r_56_ = lean_box(v_res_55_);
return v_r_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__0(lean_object* v_inst_57_, lean_object* v_x1_58_, lean_object* v_x2_59_){
_start:
{
lean_object* v_snd_60_; lean_object* v_fst_61_; lean_object* v_snd_62_; lean_object* v_fst_63_; lean_object* v_snd_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_81_; 
v_snd_60_ = lean_ctor_get(v_x2_59_, 1);
lean_inc(v_snd_60_);
lean_dec_ref(v_x2_59_);
v_fst_61_ = lean_ctor_get(v_x1_58_, 0);
v_snd_62_ = lean_ctor_get(v_x1_58_, 1);
v_fst_63_ = lean_ctor_get(v_snd_60_, 0);
v_snd_64_ = lean_ctor_get(v_snd_60_, 1);
v_isSharedCheck_81_ = !lean_is_exclusive(v_snd_60_);
if (v_isSharedCheck_81_ == 0)
{
v___x_66_ = v_snd_60_;
v_isShared_67_ = v_isSharedCheck_81_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_snd_64_);
lean_inc(v_fst_63_);
lean_dec(v_snd_60_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_81_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_74_ = lean_array_get_size(v_fst_61_);
v___x_75_ = lean_unsigned_to_nat(1u);
v___x_76_ = lean_nat_sub(v___x_74_, v___x_75_);
v___x_77_ = lean_nat_dec_lt(v___x_76_, v___x_74_);
if (v___x_77_ == 0)
{
lean_inc(v_snd_62_);
lean_inc(v_fst_61_);
lean_dec(v___x_76_);
lean_dec_ref(v_x1_58_);
lean_dec_ref(v_inst_57_);
goto v___jp_68_;
}
else
{
lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_78_ = lean_array_fget_borrowed(v_fst_61_, v___x_76_);
lean_dec(v___x_76_);
lean_inc(v_fst_63_);
lean_inc(v___x_78_);
v___x_79_ = lean_apply_2(v_inst_57_, v___x_78_, v_fst_63_);
v___x_80_ = lean_unbox(v___x_79_);
if (v___x_80_ == 0)
{
lean_inc(v_snd_62_);
lean_inc(v_fst_61_);
lean_dec_ref(v_x1_58_);
goto v___jp_68_;
}
else
{
lean_del_object(v___x_66_);
lean_dec(v_snd_64_);
lean_dec(v_fst_63_);
return v_x1_58_;
}
}
v___jp_68_:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_72_; 
v___x_69_ = lean_array_push(v_fst_61_, v_fst_63_);
v___x_70_ = lean_array_push(v_snd_62_, v_snd_64_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 1, v___x_70_);
lean_ctor_set(v___x_66_, 0, v___x_69_);
v___x_72_ = v___x_66_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v___x_69_);
lean_ctor_set(v_reuseFailAlloc_73_, 1, v___x_70_);
v___x_72_ = v_reuseFailAlloc_73_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
return v___x_72_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__1(lean_object* v_i_82_, lean_object* v_a_83_, lean_object* v_x_84_){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_85_, 0, v_i_82_);
lean_ctor_set(v___x_85_, 1, v_a_83_);
return v___x_85_;
}
}
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__2(lean_object* v_inst_86_, lean_object* v_inst_87_, lean_object* v_x_88_, lean_object* v_x_89_){
_start:
{
lean_object* v_snd_90_; lean_object* v_snd_91_; lean_object* v_fst_92_; lean_object* v_fst_93_; lean_object* v_fst_94_; lean_object* v_fst_95_; lean_object* v_lt_96_; lean_object* v___x_97_; uint8_t v___x_98_; 
v_snd_90_ = lean_ctor_get(v_x_88_, 1);
lean_inc(v_snd_90_);
v_snd_91_ = lean_ctor_get(v_x_89_, 1);
lean_inc(v_snd_91_);
v_fst_92_ = lean_ctor_get(v_x_88_, 0);
lean_inc(v_fst_92_);
lean_dec_ref(v_x_88_);
v_fst_93_ = lean_ctor_get(v_snd_90_, 0);
lean_inc_n(v_fst_93_, 2);
lean_dec(v_snd_90_);
v_fst_94_ = lean_ctor_get(v_x_89_, 0);
lean_inc(v_fst_94_);
lean_dec_ref(v_x_89_);
v_fst_95_ = lean_ctor_get(v_snd_91_, 0);
lean_inc_n(v_fst_95_, 2);
lean_dec(v_snd_91_);
v_lt_96_ = lean_ctor_get(v_inst_86_, 1);
lean_inc_ref(v_lt_96_);
lean_dec_ref(v_inst_86_);
v___x_97_ = lean_apply_2(v_lt_96_, v_fst_93_, v_fst_95_);
v___x_98_ = lean_unbox(v___x_97_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_99_ = lean_apply_2(v_inst_87_, v_fst_93_, v_fst_95_);
v___x_100_ = lean_unbox(v___x_99_);
if (v___x_100_ == 0)
{
uint8_t v___x_101_; 
lean_dec(v_fst_94_);
lean_dec(v_fst_92_);
v___x_101_ = lean_unbox(v___x_99_);
return v___x_101_;
}
else
{
uint8_t v___x_102_; 
v___x_102_ = lean_nat_dec_lt(v_fst_94_, v_fst_92_);
lean_dec(v_fst_92_);
lean_dec(v_fst_94_);
return v___x_102_;
}
}
else
{
uint8_t v___x_103_; 
lean_dec(v_fst_95_);
lean_dec(v_fst_94_);
lean_dec(v_fst_93_);
lean_dec(v_fst_92_);
lean_dec_ref(v_inst_87_);
v___x_103_ = lean_unbox(v___x_97_);
return v___x_103_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__2___boxed(lean_object* v_inst_104_, lean_object* v_inst_105_, lean_object* v_x_106_, lean_object* v_x_107_){
_start:
{
uint8_t v_res_108_; lean_object* v_r_109_; 
v_res_108_ = l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__2(v_inst_104_, v_inst_105_, v_x_106_, v_x_107_);
v_r_109_ = lean_box(v_res_108_);
return v_r_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned___redArg(lean_object* v_inst_134_, lean_object* v_inst_135_, lean_object* v_es_136_){
_start:
{
lean_object* v___f_137_; lean_object* v___f_138_; lean_object* v___x_139_; size_t v_sz_140_; size_t v___x_141_; lean_object* v_es_142_; lean_object* v___x_143_; lean_object* v___y_145_; lean_object* v___x_151_; uint8_t v___x_152_; 
lean_inc_ref(v_inst_134_);
v___f_137_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__0), 3, 1);
lean_closure_set(v___f_137_, 0, v_inst_134_);
v___f_138_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__0));
v___x_139_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v_sz_140_ = lean_array_size(v_es_136_);
v___x_141_ = ((size_t)0ULL);
lean_inc_ref(v_es_136_);
v_es_142_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_139_, v_es_136_, v___f_138_, v_sz_140_, v___x_141_, v_es_136_);
lean_dec_ref(v_es_136_);
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_151_ = lean_array_get_size(v_es_142_);
v___x_152_ = lean_nat_dec_eq(v___x_151_, v___x_143_);
if (v___x_152_ == 0)
{
lean_object* v___f_153_; lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___y_167_; uint8_t v___x_169_; 
v___f_153_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_153_, 0, v_inst_135_);
lean_closure_set(v___f_153_, 1, v_inst_134_);
v___x_164_ = lean_unsigned_to_nat(1u);
v___x_165_ = lean_nat_sub(v___x_151_, v___x_164_);
v___x_169_ = lean_nat_dec_le(v___x_143_, v___x_165_);
if (v___x_169_ == 0)
{
lean_inc(v___x_165_);
v___y_167_ = v___x_165_;
goto v___jp_166_;
}
else
{
v___y_167_ = v___x_143_;
goto v___jp_166_;
}
v___jp_154_:
{
size_t v___x_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_157_ = lean_usize_of_nat(v___x_151_);
v___x_158_ = lean_usize_to_nat(v___x_157_);
v___x_159_ = lean_nat_dec_eq(v___x_158_, v___x_151_);
lean_dec(v___x_158_);
if (v___x_159_ == 0)
{
lean_object* v___x_160_; 
v___x_160_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_153_, v___x_151_, v_es_142_, v___y_155_, v___y_156_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_156_);
v___y_145_ = v___x_160_;
goto v___jp_144_;
}
else
{
size_t v_lo_161_; size_t v_hi_162_; lean_object* v___x_163_; 
v_lo_161_ = lean_usize_of_nat(v___y_155_);
lean_dec(v___y_155_);
v_hi_162_ = lean_usize_of_nat(v___y_156_);
lean_dec(v___y_156_);
v___x_163_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_153_, v___x_151_, v_es_142_, v_lo_161_, v_hi_162_, v_lo_161_, v_lo_161_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
v___y_145_ = v___x_163_;
goto v___jp_144_;
}
}
v___jp_166_:
{
uint8_t v___x_168_; 
v___x_168_ = lean_nat_dec_le(v___y_167_, v___x_165_);
if (v___x_168_ == 0)
{
lean_dec(v___x_165_);
lean_inc(v___y_167_);
v___y_155_ = v___y_167_;
v___y_156_ = v___y_167_;
goto v___jp_154_;
}
else
{
v___y_155_ = v___y_167_;
v___y_156_ = v___x_165_;
goto v___jp_154_;
}
}
}
else
{
lean_dec_ref(v_inst_135_);
lean_dec_ref(v_inst_134_);
v___y_145_ = v_es_142_;
goto v___jp_144_;
}
v___jp_144_:
{
lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_146_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__12));
v___x_147_ = lean_array_get_size(v___y_145_);
v___x_148_ = lean_nat_dec_lt(v___x_143_, v___x_147_);
if (v___x_148_ == 0)
{
lean_dec_ref(v___y_145_);
lean_dec_ref(v___f_137_);
return v___x_146_;
}
else
{
size_t v___x_149_; lean_object* v___x_150_; 
v___x_149_ = lean_usize_of_nat(v___x_147_);
v___x_150_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_139_, v___f_137_, v___y_145_, v___x_141_, v___x_149_, v___x_146_);
return v___x_150_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned(lean_object* v_00_u03ba_170_, lean_object* v_00_u03b1_171_, lean_object* v_inst_172_, lean_object* v_inst_173_, lean_object* v_es_174_){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = l_Lean_ImportedDeclKeyedMap_sortOwned___redArg(v_inst_172_, v_inst_173_, v_es_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(lean_object* v_inst_176_, lean_object* v_ks_177_, lean_object* v_k_178_, lean_object* v_lo_179_, lean_object* v_hi_180_){
_start:
{
uint8_t v___x_181_; 
v___x_181_ = lean_nat_dec_lt(v_lo_179_, v_hi_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; 
lean_dec(v_hi_180_);
lean_dec(v_lo_179_);
lean_dec(v_k_178_);
lean_dec_ref(v_inst_176_);
v___x_182_ = lean_box(0);
return v___x_182_;
}
else
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v_mid_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_183_ = lean_nat_add(v_lo_179_, v_hi_180_);
v___x_184_ = lean_unsigned_to_nat(1u);
v_mid_185_ = lean_nat_shiftr(v___x_183_, v___x_184_);
lean_dec(v___x_183_);
v___x_186_ = lean_array_get_size(v_ks_177_);
v___x_187_ = lean_nat_dec_lt(v_mid_185_, v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; 
lean_dec(v_mid_185_);
lean_dec(v_hi_180_);
lean_dec(v_lo_179_);
lean_dec(v_k_178_);
lean_dec_ref(v_inst_176_);
v___x_188_ = lean_box(0);
return v___x_188_;
}
else
{
lean_object* v_lt_189_; lean_object* v_k_x27_190_; lean_object* v___x_191_; uint8_t v___x_192_; 
v_lt_189_ = lean_ctor_get(v_inst_176_, 1);
v_k_x27_190_ = lean_array_fget_borrowed(v_ks_177_, v_mid_185_);
lean_inc_ref(v_lt_189_);
lean_inc(v_k_178_);
lean_inc(v_k_x27_190_);
v___x_191_ = lean_apply_2(v_lt_189_, v_k_x27_190_, v_k_178_);
v___x_192_ = lean_unbox(v___x_191_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; uint8_t v___x_194_; 
lean_dec(v_hi_180_);
lean_inc_ref(v_lt_189_);
lean_inc(v_k_x27_190_);
lean_inc(v_k_178_);
v___x_193_ = lean_apply_2(v_lt_189_, v_k_178_, v_k_x27_190_);
v___x_194_ = lean_unbox(v___x_193_);
if (v___x_194_ == 0)
{
lean_object* v___x_195_; 
lean_dec(v_lo_179_);
lean_dec(v_k_178_);
lean_dec_ref(v_inst_176_);
v___x_195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_195_, 0, v_mid_185_);
return v___x_195_;
}
else
{
v_hi_180_ = v_mid_185_;
goto _start;
}
}
else
{
lean_object* v___x_197_; 
lean_dec(v_lo_179_);
v___x_197_ = lean_nat_add(v_mid_185_, v___x_184_);
lean_dec(v_mid_185_);
v_lo_179_ = v___x_197_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg___boxed(lean_object* v_inst_199_, lean_object* v_ks_200_, lean_object* v_k_201_, lean_object* v_lo_202_, lean_object* v_hi_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(v_inst_199_, v_ks_200_, v_k_201_, v_lo_202_, v_hi_203_);
lean_dec_ref(v_ks_200_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go(lean_object* v_00_u03ba_205_, lean_object* v_inst_206_, lean_object* v_ks_207_, lean_object* v_k_208_, lean_object* v_lo_209_, lean_object* v_hi_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(v_inst_206_, v_ks_207_, v_k_208_, v_lo_209_, v_hi_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___boxed(lean_object* v_00_u03ba_212_, lean_object* v_inst_213_, lean_object* v_ks_214_, lean_object* v_k_215_, lean_object* v_lo_216_, lean_object* v_hi_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go(v_00_u03ba_212_, v_inst_213_, v_ks_214_, v_k_215_, v_lo_216_, v_hi_217_);
lean_dec_ref(v_ks_214_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(lean_object* v_inst_219_, lean_object* v_ks_220_, lean_object* v_k_221_){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_222_ = lean_unsigned_to_nat(0u);
v___x_223_ = lean_array_get_size(v_ks_220_);
v___x_224_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(v_inst_219_, v_ks_220_, v_k_221_, v___x_222_, v___x_223_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg___boxed(lean_object* v_inst_225_, lean_object* v_ks_226_, lean_object* v_k_227_){
_start:
{
lean_object* v_res_228_; 
v_res_228_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(v_inst_225_, v_ks_226_, v_k_227_);
lean_dec_ref(v_ks_226_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f(lean_object* v_00_u03ba_229_, lean_object* v_inst_230_, lean_object* v_ks_231_, lean_object* v_k_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(v_inst_230_, v_ks_231_, v_k_232_);
return v___x_233_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___boxed(lean_object* v_00_u03ba_234_, lean_object* v_inst_235_, lean_object* v_ks_236_, lean_object* v_k_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f(v_00_u03ba_234_, v_inst_235_, v_ks_236_, v_k_237_);
lean_dec_ref(v_ks_236_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg(lean_object* v_inst_239_, lean_object* v_vs_240_, lean_object* v_j_241_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_242_ = lean_array_get_size(v_vs_240_);
v___x_243_ = lean_unsigned_to_nat(0u);
v___x_244_ = lean_nat_dec_eq(v___x_242_, v___x_243_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; 
v___x_245_ = lean_array_get_borrowed(v_inst_239_, v_vs_240_, v_j_241_);
lean_inc(v___x_245_);
return v___x_245_;
}
else
{
lean_inc(v_inst_239_);
return v_inst_239_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg___boxed(lean_object* v_inst_246_, lean_object* v_vs_247_, lean_object* v_j_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg(v_inst_246_, v_vs_247_, v_j_248_);
lean_dec(v_j_248_);
lean_dec_ref(v_vs_247_);
lean_dec(v_inst_246_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt(lean_object* v_00_u03b1_250_, lean_object* v_inst_251_, lean_object* v_vs_252_, lean_object* v_j_253_){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v___x_256_; 
v___x_254_ = lean_array_get_size(v_vs_252_);
v___x_255_ = lean_unsigned_to_nat(0u);
v___x_256_ = lean_nat_dec_eq(v___x_254_, v___x_255_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; 
v___x_257_ = lean_array_get_borrowed(v_inst_251_, v_vs_252_, v_j_253_);
lean_inc(v___x_257_);
return v___x_257_;
}
else
{
lean_inc(v_inst_251_);
return v_inst_251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___boxed(lean_object* v_00_u03b1_258_, lean_object* v_inst_259_, lean_object* v_vs_260_, lean_object* v_j_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt(v_00_u03b1_258_, v_inst_259_, v_vs_260_, v_j_261_);
lean_dec(v_j_261_);
lean_dec_ref(v_vs_260_);
lean_dec(v_inst_259_);
return v_res_262_;
}
}
static lean_object* _init_l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Array_instInhabited___redArg();
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(lean_object* v_inst_264_, lean_object* v_inst_265_, lean_object* v_m_266_, lean_object* v_k_267_){
_start:
{
lean_object* v_consts_268_; lean_object* v_ownedKeys_269_; lean_object* v_ownedVals_270_; lean_object* v___x_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v_consts_268_ = lean_ctor_get(v_m_266_, 0);
v_ownedKeys_269_ = lean_ctor_get(v_m_266_, 1);
v_ownedVals_270_ = lean_ctor_get(v_m_266_, 2);
v___x_271_ = lean_array_get_size(v_ownedKeys_269_);
v___x_272_ = lean_unsigned_to_nat(0u);
v___x_273_ = lean_nat_dec_eq(v___x_271_, v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v_declName_274_; lean_object* v_cache_x3f_275_; lean_object* v___x_276_; lean_object* v___x_277_; uint8_t v_isZero_278_; 
v_declName_274_ = lean_ctor_get(v_inst_264_, 0);
v_cache_x3f_275_ = lean_ctor_get(v_consts_268_, 0);
lean_inc_ref(v_declName_274_);
lean_inc(v_k_267_);
v___x_276_ = lean_apply_1(v_declName_274_, v_k_267_);
v___x_277_ = lean_imported_consts_find_mod_idx_cached(v_cache_x3f_275_, v_consts_268_, v___x_276_);
lean_dec(v___x_276_);
v_isZero_278_ = lean_nat_dec_eq(v___x_277_, v___x_272_);
if (v_isZero_278_ == 1)
{
lean_object* v___x_279_; 
lean_dec(v___x_277_);
lean_dec(v_k_267_);
lean_dec(v_inst_265_);
lean_dec_ref(v_inst_264_);
v___x_279_ = lean_box(0);
return v___x_279_;
}
else
{
lean_object* v___x_280_; lean_object* v_one_281_; lean_object* v_n_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_280_ = lean_obj_once(&l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0, &l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0_once, _init_l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0);
v_one_281_ = lean_unsigned_to_nat(1u);
v_n_282_ = lean_nat_sub(v___x_277_, v_one_281_);
lean_dec(v___x_277_);
v___x_283_ = lean_array_get_borrowed(v___x_280_, v_ownedKeys_269_, v_n_282_);
v___x_284_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(v_inst_264_, v___x_283_, v_k_267_);
if (!lean_is_scalar(v___x_284_))
{
lean_object* v_val_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_300_; 
v_val_286_ = lean_ctor_get(v___x_284_, 0);
v_isSharedCheck_300_ = !lean_is_exclusive(v___x_284_);
if (v_isSharedCheck_300_ == 0)
{
v___x_288_ = v___x_284_;
v_isShared_289_ = v_isSharedCheck_300_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_val_286_);
lean_dec(v___x_284_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_300_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_290_ = lean_array_get_borrowed(v___x_280_, v_ownedVals_270_, v_n_282_);
lean_dec(v_n_282_);
v___x_291_ = lean_array_get_size(v___x_290_);
v___x_292_ = lean_nat_dec_eq(v___x_291_, v___x_272_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = lean_array_get(v_inst_265_, v___x_290_, v_val_286_);
lean_dec(v_val_286_);
lean_dec(v_inst_265_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v___x_293_);
v___x_295_ = v___x_288_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
else
{
lean_object* v___x_298_; 
lean_dec(v_val_286_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v_inst_265_);
v___x_298_ = v___x_288_;
goto v_reusejp_297_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_inst_265_);
v___x_298_ = v_reuseFailAlloc_299_;
goto v_reusejp_297_;
}
v_reusejp_297_:
{
return v___x_298_;
}
}
}
}
else
{
lean_object* v___x_285_; 
lean_dec(v_n_282_);
lean_dec(v_inst_265_);
v___x_285_ = lean_box(0);
return v___x_285_;
}
}
}
else
{
lean_object* v___x_301_; 
lean_dec(v_k_267_);
lean_dec(v_inst_265_);
lean_dec_ref(v_inst_264_);
v___x_301_ = lean_box(0);
return v___x_301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___boxed(lean_object* v_inst_302_, lean_object* v_inst_303_, lean_object* v_m_304_, lean_object* v_k_305_){
_start:
{
lean_object* v_res_306_; 
v_res_306_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(v_inst_302_, v_inst_303_, v_m_304_, v_k_305_);
lean_dec_ref(v_m_304_);
return v_res_306_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f(lean_object* v_00_u03ba_307_, lean_object* v_00_u03b1_308_, lean_object* v_inst_309_, lean_object* v_inst_310_, lean_object* v_inst_311_, lean_object* v_inst_312_, lean_object* v_m_313_, lean_object* v_k_314_){
_start:
{
lean_object* v___x_315_; 
v___x_315_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(v_inst_311_, v_inst_312_, v_m_313_, v_k_314_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___boxed(lean_object* v_00_u03ba_316_, lean_object* v_00_u03b1_317_, lean_object* v_inst_318_, lean_object* v_inst_319_, lean_object* v_inst_320_, lean_object* v_inst_321_, lean_object* v_m_322_, lean_object* v_k_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f(v_00_u03ba_316_, v_00_u03b1_317_, v_inst_318_, v_inst_319_, v_inst_320_, v_inst_321_, v_m_322_, v_k_323_);
lean_dec_ref(v_m_322_);
lean_dec_ref(v_inst_319_);
lean_dec_ref(v_inst_318_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0(lean_object* v_x_325_){
_start:
{
lean_object* v_fst_326_; 
v_fst_326_ = lean_ctor_get(v_x_325_, 0);
lean_inc(v_fst_326_);
return v_fst_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0___boxed(lean_object* v_x_327_){
_start:
{
lean_object* v_res_328_; 
v_res_328_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0(v_x_327_);
lean_dec_ref(v_x_327_);
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1(lean_object* v_x_329_){
_start:
{
lean_object* v_snd_330_; 
v_snd_330_ = lean_ctor_get(v_x_329_, 1);
lean_inc(v_snd_330_);
return v_snd_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1___boxed(lean_object* v_x_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1(v_x_331_);
lean_dec_ref(v_x_331_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2(lean_object* v_fst_333_, lean_object* v_inst_334_, lean_object* v_inst_335_, lean_object* v_snd_336_, lean_object* v_inst_337_, lean_object* v_j_338_, lean_object* v_h_339_, lean_object* v_____s_340_){
_start:
{
lean_object* v_consts_341_; lean_object* v_ownedKeys_342_; lean_object* v_ownedVals_343_; lean_object* v_foreign_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_360_; 
v_consts_341_ = lean_ctor_get(v_____s_340_, 0);
v_ownedKeys_342_ = lean_ctor_get(v_____s_340_, 1);
v_ownedVals_343_ = lean_ctor_get(v_____s_340_, 2);
v_foreign_344_ = lean_ctor_get(v_____s_340_, 3);
v_isSharedCheck_360_ = !lean_is_exclusive(v_____s_340_);
if (v_isSharedCheck_360_ == 0)
{
v___x_346_ = v_____s_340_;
v_isShared_347_ = v_isSharedCheck_360_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_foreign_344_);
lean_inc(v_ownedVals_343_);
lean_inc(v_ownedKeys_342_);
lean_inc(v_consts_341_);
lean_dec(v_____s_340_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_360_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_348_; lean_object* v___y_350_; lean_object* v___x_356_; lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_348_ = lean_array_fget_borrowed(v_fst_333_, v_j_338_);
v___x_356_ = lean_array_get_size(v_snd_336_);
v___x_357_ = lean_unsigned_to_nat(0u);
v___x_358_ = lean_nat_dec_eq(v___x_356_, v___x_357_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; 
v___x_359_ = lean_array_get(v_inst_337_, v_snd_336_, v_j_338_);
lean_dec(v_inst_337_);
v___y_350_ = v___x_359_;
goto v___jp_349_;
}
else
{
v___y_350_ = v_inst_337_;
goto v___jp_349_;
}
v___jp_349_:
{
lean_object* v___x_351_; lean_object* v___x_353_; 
lean_inc(v___x_348_);
v___x_351_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_334_, v_inst_335_, v_foreign_344_, v___x_348_, v___y_350_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 3, v___x_351_);
v___x_353_ = v___x_346_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_consts_341_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v_ownedKeys_342_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_ownedVals_343_);
lean_ctor_set(v_reuseFailAlloc_355_, 3, v___x_351_);
v___x_353_ = v_reuseFailAlloc_355_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_354_; 
v___x_354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
return v___x_354_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2___boxed(lean_object* v_fst_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_snd_364_, lean_object* v_inst_365_, lean_object* v_j_366_, lean_object* v_h_367_, lean_object* v_____s_368_){
_start:
{
lean_object* v_res_369_; 
v_res_369_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2(v_fst_361_, v_inst_362_, v_inst_363_, v_snd_364_, v_inst_365_, v_j_366_, v_h_367_, v_____s_368_);
lean_dec(v_j_366_);
lean_dec_ref(v_snd_364_);
lean_dec_ref(v_fst_361_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__3(lean_object* v_inst_370_, lean_object* v_inst_371_, lean_object* v_inst_372_, lean_object* v___x_373_, lean_object* v_a_374_, lean_object* v_x_375_, lean_object* v___y_376_){
_start:
{
lean_object* v_fst_377_; lean_object* v_snd_378_; lean_object* v___f_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v_fst_377_ = lean_ctor_get(v_a_374_, 0);
lean_inc_n(v_fst_377_, 2);
v_snd_378_ = lean_ctor_get(v_a_374_, 1);
lean_inc(v_snd_378_);
lean_dec_ref(v_a_374_);
v___f_379_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_379_, 0, v_fst_377_);
lean_closure_set(v___f_379_, 1, v_inst_370_);
lean_closure_set(v___f_379_, 2, v_inst_371_);
lean_closure_set(v___f_379_, 3, v_snd_378_);
lean_closure_set(v___f_379_, 4, v_inst_372_);
v___x_380_ = lean_unsigned_to_nat(0u);
v___x_381_ = lean_array_get_size(v_fst_377_);
lean_dec(v_fst_377_);
v___x_382_ = lean_unsigned_to_nat(1u);
v___x_383_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_383_, 0, v___x_380_);
lean_ctor_set(v___x_383_, 1, v___x_381_);
lean_ctor_set(v___x_383_, 2, v___x_382_);
v___x_384_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v___x_373_, v___x_383_, v___f_379_, v___y_376_, v___x_380_, lean_box(0), lean_box(0));
v___x_385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg(lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_inst_390_, lean_object* v_consts_391_, lean_object* v_owned_392_, lean_object* v_foreign_393_){
_start:
{
lean_object* v___f_394_; lean_object* v___f_395_; lean_object* v___x_396_; lean_object* v___f_397_; size_t v_sz_398_; size_t v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v_m_403_; size_t v_sz_404_; lean_object* v___x_405_; 
v___f_394_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__0));
v___f_395_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__1));
v___x_396_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___f_397_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__3), 7, 4);
lean_closure_set(v___f_397_, 0, v_inst_388_);
lean_closure_set(v___f_397_, 1, v_inst_389_);
lean_closure_set(v___f_397_, 2, v_inst_390_);
lean_closure_set(v___f_397_, 3, v___x_396_);
v_sz_398_ = lean_array_size(v_owned_392_);
v___x_399_ = ((size_t)0ULL);
lean_inc_ref(v_owned_392_);
v___x_400_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_396_, v___f_394_, v_sz_398_, v___x_399_, v_owned_392_);
v___x_401_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_396_, v___f_395_, v_sz_398_, v___x_399_, v_owned_392_);
v___x_402_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3);
v_m_403_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_m_403_, 0, v_consts_391_);
lean_ctor_set(v_m_403_, 1, v___x_400_);
lean_ctor_set(v_m_403_, 2, v___x_401_);
lean_ctor_set(v_m_403_, 3, v___x_402_);
v_sz_404_ = lean_array_size(v_foreign_393_);
v___x_405_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_396_, v_foreign_393_, v___f_397_, v_sz_404_, v___x_399_, v_m_403_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules(lean_object* v_00_u03ba_406_, lean_object* v_00_u03b1_407_, lean_object* v_inst_408_, lean_object* v_inst_409_, lean_object* v_inst_410_, lean_object* v_consts_411_, lean_object* v_owned_412_, lean_object* v_foreign_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg(v_inst_408_, v_inst_409_, v_inst_410_, v_consts_411_, v_owned_412_, v_foreign_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__0(lean_object* v_inst_415_, lean_object* v_inst_416_, lean_object* v_a_417_, lean_object* v_x_418_, lean_object* v___y_419_){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_420_ = lean_box(0);
v___x_421_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_415_, v_inst_416_, v___y_419_, v_a_417_, v___x_420_);
v___x_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__1(lean_object* v_foreignKeys_423_, lean_object* v___x_424_, lean_object* v___f_425_, lean_object* v_a_426_, lean_object* v_x_427_, lean_object* v___y_428_){
_start:
{
lean_object* v___x_429_; size_t v_sz_430_; size_t v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_429_ = lean_apply_1(v_foreignKeys_423_, v_a_426_);
v_sz_430_ = lean_array_size(v___x_429_);
v___x_431_ = ((size_t)0ULL);
v___x_432_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_424_, v___x_429_, v___f_425_, v_sz_430_, v___x_431_, v___y_428_);
v___x_433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_433_, 0, v___x_432_);
return v___x_433_;
}
}
static lean_object* _init_l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0(void){
_start:
{
lean_object* v___x_434_; lean_object* v_foreign_435_; 
v___x_434_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2);
v_foreign_435_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_foreign_435_, 0, v___x_434_);
return v_foreign_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg(lean_object* v_inst_438_, lean_object* v_inst_439_, lean_object* v_consts_440_, lean_object* v_ownedKeys_441_, lean_object* v_summaries_442_, lean_object* v_foreignKeys_443_){
_start:
{
lean_object* v___f_444_; lean_object* v___x_445_; lean_object* v___f_446_; lean_object* v_foreign_447_; size_t v_sz_448_; size_t v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; 
v___f_444_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__0), 5, 2);
lean_closure_set(v___f_444_, 0, v_inst_438_);
lean_closure_set(v___f_444_, 1, v_inst_439_);
v___x_445_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___f_446_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_446_, 0, v_foreignKeys_443_);
lean_closure_set(v___f_446_, 1, v___x_445_);
lean_closure_set(v___f_446_, 2, v___f_444_);
v_foreign_447_ = lean_obj_once(&l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0, &l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0_once, _init_l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0);
v_sz_448_ = lean_array_size(v_summaries_442_);
v___x_449_ = ((size_t)0ULL);
v___x_450_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_445_, v_summaries_442_, v___f_446_, v_sz_448_, v___x_449_, v_foreign_447_);
v___x_451_ = lean_array_get_size(v_ownedKeys_441_);
v___x_452_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__1));
v___x_453_ = lean_mk_array(v___x_451_, v___x_452_);
v___x_454_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_454_, 0, v_consts_440_);
lean_ctor_set(v___x_454_, 1, v_ownedKeys_441_);
lean_ctor_set(v___x_454_, 2, v___x_453_);
lean_ctor_set(v___x_454_, 3, v___x_450_);
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27(lean_object* v_00_u03ba_455_, lean_object* v_inst_456_, lean_object* v_inst_457_, lean_object* v_00_u03c3_458_, lean_object* v_consts_459_, lean_object* v_ownedKeys_460_, lean_object* v_summaries_461_, lean_object* v_foreignKeys_462_){
_start:
{
lean_object* v___f_463_; lean_object* v___x_464_; lean_object* v___f_465_; lean_object* v_foreign_466_; size_t v_sz_467_; size_t v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___f_463_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__0), 5, 2);
lean_closure_set(v___f_463_, 0, v_inst_456_);
lean_closure_set(v___f_463_, 1, v_inst_457_);
v___x_464_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___f_465_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_465_, 0, v_foreignKeys_462_);
lean_closure_set(v___f_465_, 1, v___x_464_);
lean_closure_set(v___f_465_, 2, v___f_463_);
v_foreign_466_ = lean_obj_once(&l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0, &l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0_once, _init_l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0);
v_sz_467_ = lean_array_size(v_summaries_461_);
v___x_468_ = ((size_t)0ULL);
v___x_469_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_464_, v_summaries_461_, v___f_465_, v_sz_467_, v___x_468_, v_foreign_466_);
v___x_470_ = lean_array_get_size(v_ownedKeys_460_);
v___x_471_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__1));
v___x_472_ = lean_mk_array(v___x_470_, v___x_471_);
v___x_473_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_473_, 0, v_consts_459_);
lean_ctor_set(v___x_473_, 1, v_ownedKeys_460_);
lean_ctor_set(v___x_473_, 2, v___x_472_);
lean_ctor_set(v___x_473_, 3, v___x_469_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(lean_object* v_inst_474_, lean_object* v_inst_475_, lean_object* v_inst_476_, lean_object* v_inst_477_, lean_object* v_m_478_, lean_object* v_k_479_){
_start:
{
lean_object* v_foreign_480_; lean_object* v___x_481_; 
v_foreign_480_ = lean_ctor_get(v_m_478_, 3);
lean_inc(v_k_479_);
v___x_481_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_474_, v_inst_475_, v_foreign_480_, v_k_479_);
if (!lean_is_scalar(v___x_481_))
{
lean_dec(v_k_479_);
lean_dec(v_inst_477_);
lean_dec_ref(v_inst_476_);
return v___x_481_;
}
else
{
lean_object* v___x_482_; 
v___x_482_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(v_inst_476_, v_inst_477_, v_m_478_, v_k_479_);
return v___x_482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___redArg___boxed(lean_object* v_inst_483_, lean_object* v_inst_484_, lean_object* v_inst_485_, lean_object* v_inst_486_, lean_object* v_m_487_, lean_object* v_k_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_483_, v_inst_484_, v_inst_485_, v_inst_486_, v_m_487_, v_k_488_);
lean_dec_ref(v_m_487_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f(lean_object* v_00_u03ba_490_, lean_object* v_00_u03b1_491_, lean_object* v_inst_492_, lean_object* v_inst_493_, lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v_m_496_, lean_object* v_k_497_){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_492_, v_inst_493_, v_inst_494_, v_inst_495_, v_m_496_, v_k_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___boxed(lean_object* v_00_u03ba_499_, lean_object* v_00_u03b1_500_, lean_object* v_inst_501_, lean_object* v_inst_502_, lean_object* v_inst_503_, lean_object* v_inst_504_, lean_object* v_m_505_, lean_object* v_k_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Lean_ImportedDeclKeyedMap_find_x3f(v_00_u03ba_499_, v_00_u03b1_500_, v_inst_501_, v_inst_502_, v_inst_503_, v_inst_504_, v_m_505_, v_k_506_);
lean_dec_ref(v_m_505_);
return v_res_507_;
}
}
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_contains___redArg(lean_object* v_inst_508_, lean_object* v_inst_509_, lean_object* v_inst_510_, lean_object* v_inst_511_, lean_object* v_m_512_, lean_object* v_k_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_508_, v_inst_509_, v_inst_510_, v_inst_511_, v_m_512_, v_k_513_);
if (!lean_is_scalar(v___x_514_))
{
uint8_t v___x_516_; 
lean_dec_ref_known(v___x_514_, 1);
v___x_516_ = 1;
return v___x_516_;
}
else
{
uint8_t v___x_515_; 
v___x_515_ = 0;
return v___x_515_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_contains___redArg___boxed(lean_object* v_inst_517_, lean_object* v_inst_518_, lean_object* v_inst_519_, lean_object* v_inst_520_, lean_object* v_m_521_, lean_object* v_k_522_){
_start:
{
uint8_t v_res_523_; lean_object* v_r_524_; 
v_res_523_ = l_Lean_ImportedDeclKeyedMap_contains___redArg(v_inst_517_, v_inst_518_, v_inst_519_, v_inst_520_, v_m_521_, v_k_522_);
lean_dec_ref(v_m_521_);
v_r_524_ = lean_box(v_res_523_);
return v_r_524_;
}
}
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_contains(lean_object* v_00_u03ba_525_, lean_object* v_00_u03b1_526_, lean_object* v_inst_527_, lean_object* v_inst_528_, lean_object* v_inst_529_, lean_object* v_inst_530_, lean_object* v_m_531_, lean_object* v_k_532_){
_start:
{
uint8_t v___x_533_; 
v___x_533_ = l_Lean_ImportedDeclKeyedMap_contains___redArg(v_inst_527_, v_inst_528_, v_inst_529_, v_inst_530_, v_m_531_, v_k_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_contains___boxed(lean_object* v_00_u03ba_534_, lean_object* v_00_u03b1_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_inst_538_, lean_object* v_inst_539_, lean_object* v_m_540_, lean_object* v_k_541_){
_start:
{
uint8_t v_res_542_; lean_object* v_r_543_; 
v_res_542_ = l_Lean_ImportedDeclKeyedMap_contains(v_00_u03ba_534_, v_00_u03b1_535_, v_inst_536_, v_inst_537_, v_inst_538_, v_inst_539_, v_m_540_, v_k_541_);
lean_dec_ref(v_m_540_);
v_r_543_ = lean_box(v_res_542_);
return v_r_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__0(lean_object* v_inst_544_, lean_object* v_f_545_, lean_object* v_foreign_546_, lean_object* v_____s_547_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_544_, v_f_545_, v_foreign_546_, v_____s_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__1(lean_object* v_toPure_549_, lean_object* v_____s_550_){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_551_, 0, v_____s_550_);
v___x_552_ = lean_apply_2(v_toPure_549_, lean_box(0), v___x_551_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__2(lean_object* v_toPure_553_, lean_object* v_____x_554_){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_555_, 0, v_____x_554_);
v___x_556_ = lean_apply_2(v_toPure_553_, lean_box(0), v___x_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3(lean_object* v___x_557_, lean_object* v_inst_558_, lean_object* v_inst_559_, lean_object* v_foreign_560_, lean_object* v_f_561_, lean_object* v_toBind_562_, lean_object* v___f_563_, lean_object* v_vs_564_, lean_object* v___x_565_, lean_object* v_inst_566_, lean_object* v_toPure_567_, lean_object* v_j_568_, lean_object* v_h_569_, lean_object* v_____s_570_){
_start:
{
lean_object* v_k_571_; lean_object* v___y_573_; uint8_t v___x_576_; 
v_k_571_ = lean_array_fget_borrowed(v___x_557_, v_j_568_);
lean_inc(v_k_571_);
v___x_576_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_558_, v_inst_559_, v_foreign_560_, v_k_571_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; uint8_t v___x_578_; 
lean_dec(v_toPure_567_);
v___x_577_ = lean_array_get_size(v_vs_564_);
v___x_578_ = lean_nat_dec_eq(v___x_577_, v___x_565_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; 
v___x_579_ = lean_array_get(v_inst_566_, v_vs_564_, v_j_568_);
lean_dec(v_inst_566_);
v___y_573_ = v___x_579_;
goto v___jp_572_;
}
else
{
v___y_573_ = v_inst_566_;
goto v___jp_572_;
}
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; 
lean_dec(v_inst_566_);
lean_dec(v___f_563_);
lean_dec(v_toBind_562_);
lean_dec(v_f_561_);
v___x_580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_580_, 0, v_____s_570_);
v___x_581_ = lean_apply_2(v_toPure_567_, lean_box(0), v___x_580_);
return v___x_581_;
}
v___jp_572_:
{
lean_object* v___x_574_; lean_object* v___x_575_; 
lean_inc(v_k_571_);
v___x_574_ = lean_apply_3(v_f_561_, v_____s_570_, v_k_571_, v___y_573_);
v___x_575_ = lean_apply_4(v_toBind_562_, lean_box(0), lean_box(0), v___x_574_, v___f_563_);
return v___x_575_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3___boxed(lean_object* v___x_582_, lean_object* v_inst_583_, lean_object* v_inst_584_, lean_object* v_foreign_585_, lean_object* v_f_586_, lean_object* v_toBind_587_, lean_object* v___f_588_, lean_object* v_vs_589_, lean_object* v___x_590_, lean_object* v_inst_591_, lean_object* v_toPure_592_, lean_object* v_j_593_, lean_object* v_h_594_, lean_object* v_____s_595_){
_start:
{
lean_object* v_res_596_; 
v_res_596_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3(v___x_582_, v_inst_583_, v_inst_584_, v_foreign_585_, v_f_586_, v_toBind_587_, v___f_588_, v_vs_589_, v___x_590_, v_inst_591_, v_toPure_592_, v_j_593_, v_h_594_, v_____s_595_);
lean_dec(v_j_593_);
lean_dec(v___x_590_);
lean_dec_ref(v_vs_589_);
lean_dec_ref(v___x_582_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4(lean_object* v___x_597_, lean_object* v_ownedVals_598_, lean_object* v_ownedKeys_599_, lean_object* v_inst_600_, lean_object* v_inst_601_, lean_object* v_foreign_602_, lean_object* v_f_603_, lean_object* v_toBind_604_, lean_object* v___f_605_, lean_object* v___x_606_, lean_object* v_inst_607_, lean_object* v_toPure_608_, lean_object* v___x_609_, lean_object* v_inst_610_, lean_object* v___f_611_, lean_object* v_i_612_, lean_object* v_h_613_, lean_object* v_____s_614_){
_start:
{
lean_object* v_vs_615_; lean_object* v___x_616_; lean_object* v___f_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_vs_615_ = lean_array_get_borrowed(v___x_597_, v_ownedVals_598_, v_i_612_);
v___x_616_ = lean_array_fget_borrowed(v_ownedKeys_599_, v_i_612_);
lean_inc_n(v___x_606_, 2);
lean_inc(v_vs_615_);
lean_inc(v_toBind_604_);
lean_inc(v___x_616_);
v___f_617_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3___boxed), 14, 11);
lean_closure_set(v___f_617_, 0, v___x_616_);
lean_closure_set(v___f_617_, 1, v_inst_600_);
lean_closure_set(v___f_617_, 2, v_inst_601_);
lean_closure_set(v___f_617_, 3, v_foreign_602_);
lean_closure_set(v___f_617_, 4, v_f_603_);
lean_closure_set(v___f_617_, 5, v_toBind_604_);
lean_closure_set(v___f_617_, 6, v___f_605_);
lean_closure_set(v___f_617_, 7, v_vs_615_);
lean_closure_set(v___f_617_, 8, v___x_606_);
lean_closure_set(v___f_617_, 9, v_inst_607_);
lean_closure_set(v___f_617_, 10, v_toPure_608_);
v___x_618_ = lean_array_get_size(v___x_616_);
v___x_619_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_619_, 0, v___x_606_);
lean_ctor_set(v___x_619_, 1, v___x_618_);
lean_ctor_set(v___x_619_, 2, v___x_609_);
v___x_620_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v_inst_610_, v___x_619_, v___f_617_, v_____s_614_, v___x_606_, lean_box(0), lean_box(0));
v___x_621_ = lean_apply_4(v_toBind_604_, lean_box(0), lean_box(0), v___x_620_, v___f_611_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4___boxed(lean_object** _args){
lean_object* v___x_622_ = _args[0];
lean_object* v_ownedVals_623_ = _args[1];
lean_object* v_ownedKeys_624_ = _args[2];
lean_object* v_inst_625_ = _args[3];
lean_object* v_inst_626_ = _args[4];
lean_object* v_foreign_627_ = _args[5];
lean_object* v_f_628_ = _args[6];
lean_object* v_toBind_629_ = _args[7];
lean_object* v___f_630_ = _args[8];
lean_object* v___x_631_ = _args[9];
lean_object* v_inst_632_ = _args[10];
lean_object* v_toPure_633_ = _args[11];
lean_object* v___x_634_ = _args[12];
lean_object* v_inst_635_ = _args[13];
lean_object* v___f_636_ = _args[14];
lean_object* v_i_637_ = _args[15];
lean_object* v_h_638_ = _args[16];
lean_object* v_____s_639_ = _args[17];
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4(v___x_622_, v_ownedVals_623_, v_ownedKeys_624_, v_inst_625_, v_inst_626_, v_foreign_627_, v_f_628_, v_toBind_629_, v___f_630_, v___x_631_, v_inst_632_, v_toPure_633_, v___x_634_, v_inst_635_, v___f_636_, v_i_637_, v_h_638_, v_____s_639_);
lean_dec(v_i_637_);
lean_dec_ref(v_ownedKeys_624_);
lean_dec_ref(v_ownedVals_623_);
lean_dec_ref(v___x_622_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg(lean_object* v_inst_641_, lean_object* v_inst_642_, lean_object* v_inst_643_, lean_object* v_inst_644_, lean_object* v_f_645_, lean_object* v_init_646_, lean_object* v_d_647_){
_start:
{
lean_object* v_toApplicative_648_; lean_object* v_toBind_649_; lean_object* v_ownedKeys_650_; lean_object* v_ownedVals_651_; lean_object* v_foreign_652_; lean_object* v_toPure_653_; lean_object* v___f_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___f_660_; lean_object* v___f_661_; lean_object* v___f_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v_toApplicative_648_ = lean_ctor_get(v_inst_644_, 0);
v_toBind_649_ = lean_ctor_get(v_inst_644_, 1);
lean_inc_n(v_toBind_649_, 2);
v_ownedKeys_650_ = lean_ctor_get(v_d_647_, 1);
lean_inc_ref(v_ownedKeys_650_);
v_ownedVals_651_ = lean_ctor_get(v_d_647_, 2);
lean_inc_ref(v_ownedVals_651_);
v_foreign_652_ = lean_ctor_get(v_d_647_, 3);
lean_inc_ref_n(v_foreign_652_, 2);
lean_dec_ref(v_d_647_);
v_toPure_653_ = lean_ctor_get(v_toApplicative_648_, 1);
lean_inc(v_f_645_);
lean_inc_ref_n(v_inst_644_, 2);
v___f_654_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_654_, 0, v_inst_644_);
lean_closure_set(v___f_654_, 1, v_f_645_);
lean_closure_set(v___f_654_, 2, v_foreign_652_);
v___x_655_ = lean_unsigned_to_nat(0u);
v___x_656_ = lean_array_get_size(v_ownedKeys_650_);
v___x_657_ = lean_unsigned_to_nat(1u);
v___x_658_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_658_, 0, v___x_655_);
lean_ctor_set(v___x_658_, 1, v___x_656_);
lean_ctor_set(v___x_658_, 2, v___x_657_);
v___x_659_ = lean_obj_once(&l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0, &l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0_once, _init_l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0);
lean_inc_n(v_toPure_653_, 3);
v___f_660_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_660_, 0, v_toPure_653_);
v___f_661_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_661_, 0, v_toPure_653_);
v___f_662_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4___boxed), 18, 15);
lean_closure_set(v___f_662_, 0, v___x_659_);
lean_closure_set(v___f_662_, 1, v_ownedVals_651_);
lean_closure_set(v___f_662_, 2, v_ownedKeys_650_);
lean_closure_set(v___f_662_, 3, v_inst_641_);
lean_closure_set(v___f_662_, 4, v_inst_642_);
lean_closure_set(v___f_662_, 5, v_foreign_652_);
lean_closure_set(v___f_662_, 6, v_f_645_);
lean_closure_set(v___f_662_, 7, v_toBind_649_);
lean_closure_set(v___f_662_, 8, v___f_661_);
lean_closure_set(v___f_662_, 9, v___x_655_);
lean_closure_set(v___f_662_, 10, v_inst_643_);
lean_closure_set(v___f_662_, 11, v_toPure_653_);
lean_closure_set(v___f_662_, 12, v___x_657_);
lean_closure_set(v___f_662_, 13, v_inst_644_);
lean_closure_set(v___f_662_, 14, v___f_660_);
v___x_663_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v_inst_644_, v___x_658_, v___f_662_, v_init_646_, v___x_655_, lean_box(0), lean_box(0));
v___x_664_ = lean_apply_4(v_toBind_649_, lean_box(0), lean_box(0), v___x_663_, v___f_654_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM(lean_object* v_00_u03ba_665_, lean_object* v_00_u03b1_666_, lean_object* v_inst_667_, lean_object* v_inst_668_, lean_object* v_inst_669_, lean_object* v_m_670_, lean_object* v_00_u03b2_671_, lean_object* v_inst_672_, lean_object* v_f_673_, lean_object* v_init_674_, lean_object* v_d_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg(v_inst_667_, v_inst_668_, v_inst_669_, v_inst_672_, v_f_673_, v_init_674_, v_d_675_);
return v___x_676_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_677_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_678_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3);
v___x_679_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0);
v___x_680_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4);
v___x_681_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
lean_ctor_set(v___x_681_, 1, v___x_679_);
lean_ctor_set(v___x_681_, 2, v___x_678_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg(){
_start:
{
lean_object* v___x_683_; 
v___x_683_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1, &l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg___boxed(lean_object* v___dummy_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Lean_instInhabitedDeclKeyedMap_default___redArg();
return v_res_685_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0(void){
_start:
{
lean_object* v___x_686_; 
v___x_686_ = l_Lean_instInhabitedDeclKeyedMap_default___redArg();
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default(lean_object* v_00_u03ba_687_, lean_object* v_00_u03b1_688_, lean_object* v_inst_689_, lean_object* v_inst_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0);
return v___x_691_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___boxed(lean_object* v_00_u03ba_692_, lean_object* v_00_u03b1_693_, lean_object* v_inst_694_, lean_object* v_inst_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_Lean_instInhabitedDeclKeyedMap_default(v_00_u03ba_692_, v_00_u03b1_693_, v_inst_694_, v_inst_695_);
lean_dec_ref(v_inst_695_);
lean_dec_ref(v_inst_694_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___redArg(){
_start:
{
lean_object* v___x_698_; 
v___x_698_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___redArg___boxed(lean_object* v___dummy_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_instInhabitedDeclKeyedMap___redArg();
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap(lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___boxed(lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Lean_instInhabitedDeclKeyedMap(v_a_706_, v_a_707_, v_a_708_, v_a_709_);
lean_dec_ref(v_a_709_);
lean_dec_ref(v_a_708_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_find_x3f___redArg(lean_object* v_inst_711_, lean_object* v_inst_712_, lean_object* v_inst_713_, lean_object* v_inst_714_, lean_object* v_m_715_, lean_object* v_k_716_){
_start:
{
lean_object* v_imported_717_; lean_object* v_removed_718_; lean_object* v_added_719_; lean_object* v___x_720_; 
v_imported_717_ = lean_ctor_get(v_m_715_, 0);
lean_inc_ref(v_imported_717_);
v_removed_718_ = lean_ctor_get(v_m_715_, 1);
lean_inc_ref(v_removed_718_);
v_added_719_ = lean_ctor_get(v_m_715_, 2);
lean_inc_ref(v_added_719_);
lean_dec_ref(v_m_715_);
lean_inc(v_k_716_);
lean_inc_ref(v_inst_712_);
lean_inc_ref(v_inst_711_);
v___x_720_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_711_, v_inst_712_, v_added_719_, v_k_716_);
lean_dec_ref(v_added_719_);
if (!lean_is_scalar(v___x_720_))
{
lean_dec_ref(v_removed_718_);
lean_dec_ref(v_imported_717_);
lean_dec(v_k_716_);
lean_dec(v_inst_714_);
lean_dec_ref(v_inst_713_);
lean_dec_ref(v_inst_712_);
lean_dec_ref(v_inst_711_);
return v___x_720_;
}
else
{
uint8_t v___x_721_; 
lean_inc(v_k_716_);
lean_inc_ref(v_inst_712_);
lean_inc_ref(v_inst_711_);
v___x_721_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_711_, v_inst_712_, v_removed_718_, v_k_716_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; 
v___x_722_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_711_, v_inst_712_, v_inst_713_, v_inst_714_, v_imported_717_, v_k_716_);
lean_dec_ref(v_imported_717_);
return v___x_722_;
}
else
{
lean_dec_ref(v_imported_717_);
lean_dec(v_k_716_);
lean_dec(v_inst_714_);
lean_dec_ref(v_inst_713_);
lean_dec_ref(v_inst_712_);
lean_dec_ref(v_inst_711_);
return v___x_720_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_find_x3f(lean_object* v_00_u03ba_723_, lean_object* v_00_u03b1_724_, lean_object* v_inst_725_, lean_object* v_inst_726_, lean_object* v_inst_727_, lean_object* v_inst_728_, lean_object* v_m_729_, lean_object* v_k_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l_Lean_DeclKeyedMap_find_x3f___redArg(v_inst_725_, v_inst_726_, v_inst_727_, v_inst_728_, v_m_729_, v_k_730_);
return v___x_731_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_contains___redArg(lean_object* v_inst_732_, lean_object* v_inst_733_, lean_object* v_inst_734_, lean_object* v_inst_735_, lean_object* v_m_736_, lean_object* v_k_737_){
_start:
{
lean_object* v___x_738_; 
v___x_738_ = l_Lean_DeclKeyedMap_find_x3f___redArg(v_inst_732_, v_inst_733_, v_inst_734_, v_inst_735_, v_m_736_, v_k_737_);
if (!lean_is_scalar(v___x_738_))
{
uint8_t v___x_740_; 
lean_dec_ref_known(v___x_738_, 1);
v___x_740_ = 1;
return v___x_740_;
}
else
{
uint8_t v___x_739_; 
v___x_739_ = 0;
return v___x_739_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_contains___redArg___boxed(lean_object* v_inst_741_, lean_object* v_inst_742_, lean_object* v_inst_743_, lean_object* v_inst_744_, lean_object* v_m_745_, lean_object* v_k_746_){
_start:
{
uint8_t v_res_747_; lean_object* v_r_748_; 
v_res_747_ = l_Lean_DeclKeyedMap_contains___redArg(v_inst_741_, v_inst_742_, v_inst_743_, v_inst_744_, v_m_745_, v_k_746_);
v_r_748_ = lean_box(v_res_747_);
return v_r_748_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_contains(lean_object* v_00_u03ba_749_, lean_object* v_00_u03b1_750_, lean_object* v_inst_751_, lean_object* v_inst_752_, lean_object* v_inst_753_, lean_object* v_inst_754_, lean_object* v_m_755_, lean_object* v_k_756_){
_start:
{
uint8_t v___x_757_; 
v___x_757_ = l_Lean_DeclKeyedMap_contains___redArg(v_inst_751_, v_inst_752_, v_inst_753_, v_inst_754_, v_m_755_, v_k_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_contains___boxed(lean_object* v_00_u03ba_758_, lean_object* v_00_u03b1_759_, lean_object* v_inst_760_, lean_object* v_inst_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_m_764_, lean_object* v_k_765_){
_start:
{
uint8_t v_res_766_; lean_object* v_r_767_; 
v_res_766_ = l_Lean_DeclKeyedMap_contains(v_00_u03ba_758_, v_00_u03b1_759_, v_inst_760_, v_inst_761_, v_inst_762_, v_inst_763_, v_m_764_, v_k_765_);
v_r_767_ = lean_box(v_res_766_);
return v_r_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_insert___redArg(lean_object* v_inst_768_, lean_object* v_inst_769_, lean_object* v_m_770_, lean_object* v_k_771_, lean_object* v_v_772_){
_start:
{
lean_object* v_imported_773_; lean_object* v_removed_774_; lean_object* v_added_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_784_; 
v_imported_773_ = lean_ctor_get(v_m_770_, 0);
v_removed_774_ = lean_ctor_get(v_m_770_, 1);
v_added_775_ = lean_ctor_get(v_m_770_, 2);
v_isSharedCheck_784_ = !lean_is_exclusive(v_m_770_);
if (v_isSharedCheck_784_ == 0)
{
v___x_777_ = v_m_770_;
v_isShared_778_ = v_isSharedCheck_784_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_added_775_);
lean_inc(v_removed_774_);
lean_inc(v_imported_773_);
lean_dec(v_m_770_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_784_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_782_; 
lean_inc(v_k_771_);
lean_inc_ref(v_inst_769_);
lean_inc_ref(v_inst_768_);
v___x_779_ = l_Lean_PersistentHashMap_erase___redArg(v_inst_768_, v_inst_769_, v_removed_774_, v_k_771_);
v___x_780_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_768_, v_inst_769_, v_added_775_, v_k_771_, v_v_772_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 2, v___x_780_);
lean_ctor_set(v___x_777_, 1, v___x_779_);
v___x_782_ = v___x_777_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_imported_773_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v___x_779_);
lean_ctor_set(v_reuseFailAlloc_783_, 2, v___x_780_);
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
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_insert(lean_object* v_00_u03ba_785_, lean_object* v_00_u03b1_786_, lean_object* v_inst_787_, lean_object* v_inst_788_, lean_object* v_m_789_, lean_object* v_k_790_, lean_object* v_v_791_){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = l_Lean_DeclKeyedMap_insert___redArg(v_inst_787_, v_inst_788_, v_m_789_, v_k_790_, v_v_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_erase___redArg(lean_object* v_inst_793_, lean_object* v_inst_794_, lean_object* v_inst_795_, lean_object* v_inst_796_, lean_object* v_m_797_, lean_object* v_k_798_){
_start:
{
lean_object* v_imported_799_; lean_object* v_removed_800_; lean_object* v_added_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_814_; 
v_imported_799_ = lean_ctor_get(v_m_797_, 0);
v_removed_800_ = lean_ctor_get(v_m_797_, 1);
v_added_801_ = lean_ctor_get(v_m_797_, 2);
v_isSharedCheck_814_ = !lean_is_exclusive(v_m_797_);
if (v_isSharedCheck_814_ == 0)
{
v___x_803_ = v_m_797_;
v_isShared_804_ = v_isSharedCheck_814_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_added_801_);
lean_inc(v_removed_800_);
lean_inc(v_imported_799_);
lean_dec(v_m_797_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_814_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
lean_object* v___y_806_; uint8_t v___x_811_; 
lean_inc(v_k_798_);
lean_inc_ref(v_inst_794_);
lean_inc_ref(v_inst_793_);
v___x_811_ = l_Lean_ImportedDeclKeyedMap_contains___redArg(v_inst_793_, v_inst_794_, v_inst_795_, v_inst_796_, v_imported_799_, v_k_798_);
if (v___x_811_ == 0)
{
v___y_806_ = v_removed_800_;
goto v___jp_805_;
}
else
{
lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_812_ = lean_box(0);
lean_inc(v_k_798_);
lean_inc_ref(v_inst_794_);
lean_inc_ref(v_inst_793_);
v___x_813_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_793_, v_inst_794_, v_removed_800_, v_k_798_, v___x_812_);
v___y_806_ = v___x_813_;
goto v___jp_805_;
}
v___jp_805_:
{
lean_object* v___x_807_; lean_object* v___x_809_; 
v___x_807_ = l_Lean_PersistentHashMap_erase___redArg(v_inst_793_, v_inst_794_, v_added_801_, v_k_798_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 2, v___x_807_);
lean_ctor_set(v___x_803_, 1, v___y_806_);
v___x_809_ = v___x_803_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v_imported_799_);
lean_ctor_set(v_reuseFailAlloc_810_, 1, v___y_806_);
lean_ctor_set(v_reuseFailAlloc_810_, 2, v___x_807_);
v___x_809_ = v_reuseFailAlloc_810_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
return v___x_809_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_erase(lean_object* v_00_u03ba_815_, lean_object* v_00_u03b1_816_, lean_object* v_inst_817_, lean_object* v_inst_818_, lean_object* v_inst_819_, lean_object* v_inst_820_, lean_object* v_m_821_, lean_object* v_k_822_){
_start:
{
lean_object* v___x_823_; 
v___x_823_ = l_Lean_DeclKeyedMap_erase___redArg(v_inst_817_, v_inst_818_, v_inst_819_, v_inst_820_, v_m_821_, v_k_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg___lam__0(lean_object* v_inst_824_, lean_object* v_f_825_, lean_object* v_added_826_, lean_object* v_b_827_){
_start:
{
lean_object* v___x_828_; 
v___x_828_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_824_, v_f_825_, v_added_826_, v_b_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg___lam__1(lean_object* v_inst_829_, lean_object* v_inst_830_, lean_object* v_removed_831_, lean_object* v_added_832_, lean_object* v_f_833_, lean_object* v_toPure_834_, lean_object* v_b_835_, lean_object* v_k_836_, lean_object* v_v_837_){
_start:
{
uint8_t v___x_838_; 
lean_inc(v_k_836_);
lean_inc_ref(v_inst_830_);
lean_inc_ref(v_inst_829_);
v___x_838_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_829_, v_inst_830_, v_removed_831_, v_k_836_);
if (v___x_838_ == 0)
{
uint8_t v___x_839_; 
lean_inc(v_k_836_);
v___x_839_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_829_, v_inst_830_, v_added_832_, v_k_836_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; 
lean_dec(v_toPure_834_);
v___x_840_ = lean_apply_3(v_f_833_, v_b_835_, v_k_836_, v_v_837_);
return v___x_840_;
}
else
{
lean_object* v___x_841_; 
lean_dec(v_v_837_);
lean_dec(v_k_836_);
lean_dec(v_f_833_);
v___x_841_ = lean_apply_2(v_toPure_834_, lean_box(0), v_b_835_);
return v___x_841_;
}
}
else
{
lean_object* v___x_842_; 
lean_dec(v_v_837_);
lean_dec(v_k_836_);
lean_dec(v_f_833_);
lean_dec_ref(v_added_832_);
lean_dec_ref(v_inst_830_);
lean_dec_ref(v_inst_829_);
v___x_842_ = lean_apply_2(v_toPure_834_, lean_box(0), v_b_835_);
return v___x_842_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg(lean_object* v_inst_843_, lean_object* v_inst_844_, lean_object* v_inst_845_, lean_object* v_inst_846_, lean_object* v_f_847_, lean_object* v_init_848_, lean_object* v_d_849_){
_start:
{
lean_object* v_toApplicative_850_; lean_object* v_toBind_851_; lean_object* v_toPure_852_; lean_object* v_imported_853_; lean_object* v_removed_854_; lean_object* v_added_855_; lean_object* v___f_856_; lean_object* v___f_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v_toApplicative_850_ = lean_ctor_get(v_inst_846_, 0);
v_toBind_851_ = lean_ctor_get(v_inst_846_, 1);
lean_inc(v_toBind_851_);
v_toPure_852_ = lean_ctor_get(v_toApplicative_850_, 1);
v_imported_853_ = lean_ctor_get(v_d_849_, 0);
lean_inc_ref(v_imported_853_);
v_removed_854_ = lean_ctor_get(v_d_849_, 1);
lean_inc_ref(v_removed_854_);
v_added_855_ = lean_ctor_get(v_d_849_, 2);
lean_inc_ref_n(v_added_855_, 2);
lean_dec_ref(v_d_849_);
lean_inc(v_f_847_);
lean_inc_ref(v_inst_846_);
v___f_856_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_foldM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_856_, 0, v_inst_846_);
lean_closure_set(v___f_856_, 1, v_f_847_);
lean_closure_set(v___f_856_, 2, v_added_855_);
lean_inc(v_toPure_852_);
lean_inc_ref(v_inst_844_);
lean_inc_ref(v_inst_843_);
v___f_857_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_foldM___redArg___lam__1), 9, 6);
lean_closure_set(v___f_857_, 0, v_inst_843_);
lean_closure_set(v___f_857_, 1, v_inst_844_);
lean_closure_set(v___f_857_, 2, v_removed_854_);
lean_closure_set(v___f_857_, 3, v_added_855_);
lean_closure_set(v___f_857_, 4, v_f_847_);
lean_closure_set(v___f_857_, 5, v_toPure_852_);
v___x_858_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg(v_inst_843_, v_inst_844_, v_inst_845_, v_inst_846_, v___f_857_, v_init_848_, v_imported_853_);
v___x_859_ = lean_apply_4(v_toBind_851_, lean_box(0), lean_box(0), v___x_858_, v___f_856_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM(lean_object* v_00_u03ba_860_, lean_object* v_00_u03b1_861_, lean_object* v_inst_862_, lean_object* v_inst_863_, lean_object* v_inst_864_, lean_object* v_m_865_, lean_object* v_00_u03b2_866_, lean_object* v_inst_867_, lean_object* v_f_868_, lean_object* v_init_869_, lean_object* v_d_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_862_, v_inst_863_, v_inst_864_, v_inst_867_, v_f_868_, v_init_869_, v_d_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold___redArg___lam__0(lean_object* v_f_872_, lean_object* v_x1_873_, lean_object* v_x2_874_, lean_object* v_x3_875_){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = lean_apply_3(v_f_872_, v_x1_873_, v_x2_874_, v_x3_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold___redArg(lean_object* v_inst_877_, lean_object* v_inst_878_, lean_object* v_inst_879_, lean_object* v_f_880_, lean_object* v_init_881_, lean_object* v_d_882_){
_start:
{
lean_object* v___f_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
v___f_883_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_883_, 0, v_f_880_);
v___x_884_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___x_885_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_877_, v_inst_878_, v_inst_879_, v___x_884_, v___f_883_, v_init_881_, v_d_882_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold(lean_object* v_00_u03ba_886_, lean_object* v_00_u03b1_887_, lean_object* v_inst_888_, lean_object* v_inst_889_, lean_object* v_inst_890_, lean_object* v_00_u03b2_891_, lean_object* v_f_892_, lean_object* v_init_893_, lean_object* v_d_894_){
_start:
{
lean_object* v___f_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___f_895_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_895_, 0, v_f_892_);
v___x_896_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___x_897_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_888_, v_inst_889_, v_inst_890_, v___x_896_, v___f_895_, v_init_893_, v_d_894_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList___redArg___lam__0(lean_object* v_x1_898_, lean_object* v_x2_899_, lean_object* v_x3_900_){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_901_, 0, v_x2_899_);
lean_ctor_set(v___x_901_, 1, v_x3_900_);
v___x_902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
lean_ctor_set(v___x_902_, 1, v_x1_898_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList___redArg(lean_object* v_inst_904_, lean_object* v_inst_905_, lean_object* v_inst_906_, lean_object* v_d_907_){
_start:
{
lean_object* v___f_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v___f_908_ = ((lean_object*)(l_Lean_DeclKeyedMap_toList___redArg___closed__0));
v___x_909_ = lean_box(0);
v___x_910_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___x_911_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_904_, v_inst_905_, v_inst_906_, v___x_910_, v___f_908_, v___x_909_, v_d_907_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList(lean_object* v_00_u03ba_912_, lean_object* v_00_u03b1_913_, lean_object* v_inst_914_, lean_object* v_inst_915_, lean_object* v_inst_916_, lean_object* v_d_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l_Lean_DeclKeyedMap_toList___redArg(v_inst_914_, v_inst_915_, v_inst_916_, v_d_917_);
return v___x_918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0(lean_object* v_x_921_, lean_object* v_x_922_, lean_object* v_x_923_){
_start:
{
lean_object* v___x_924_; 
v___x_924_ = ((lean_object*)(l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_924_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_924_);
lean_dec_ref(v___x_924_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___boxed(lean_object* v_x_925_, lean_object* v_x_926_, lean_object* v_x_927_){
_start:
{
lean_object* v_res_928_; 
{
struct lean_results_1 _res = l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0(v_x_925_, v_x_926_, v_x_927_);
v_res_928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_928_, 0, _res.v0);
}
lean_dec(v_x_927_);
lean_dec(v_x_926_);
return v_res_928_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_isEmpty___redArg(lean_object* v_inst_949_, lean_object* v_inst_950_, lean_object* v_inst_951_, lean_object* v_d_952_){
_start:
{
lean_object* v___f_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v___f_953_ = ((lean_object*)(l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0));
v___x_954_ = ((lean_object*)(l_Lean_DeclKeyedMap_isEmpty___redArg___closed__10));
v___x_955_ = lean_box(0);
v___x_956_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_949_, v_inst_950_, v_inst_951_, v___x_954_, v___f_953_, v___x_955_, v_d_952_);
if (lean_obj_tag(v___x_956_) == 1)
{
uint8_t v___x_957_; 
lean_dec_ref_known(v___x_956_, 1);
v___x_957_ = 1;
return v___x_957_;
}
else
{
uint8_t v___x_958_; 
lean_dec(v___x_956_);
v___x_958_ = 0;
return v___x_958_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___boxed(lean_object* v_inst_959_, lean_object* v_inst_960_, lean_object* v_inst_961_, lean_object* v_d_962_){
_start:
{
uint8_t v_res_963_; lean_object* v_r_964_; 
v_res_963_ = l_Lean_DeclKeyedMap_isEmpty___redArg(v_inst_959_, v_inst_960_, v_inst_961_, v_d_962_);
v_r_964_ = lean_box(v_res_963_);
return v_r_964_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_isEmpty(lean_object* v_00_u03ba_965_, lean_object* v_00_u03b1_966_, lean_object* v_inst_967_, lean_object* v_inst_968_, lean_object* v_inst_969_, lean_object* v_d_970_){
_start:
{
uint8_t v___x_971_; 
v___x_971_ = l_Lean_DeclKeyedMap_isEmpty___redArg(v_inst_967_, v_inst_968_, v_inst_969_, v_d_970_);
return v___x_971_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___boxed(lean_object* v_00_u03ba_972_, lean_object* v_00_u03b1_973_, lean_object* v_inst_974_, lean_object* v_inst_975_, lean_object* v_inst_976_, lean_object* v_d_977_){
_start:
{
uint8_t v_res_978_; lean_object* v_r_979_; 
v_res_978_ = l_Lean_DeclKeyedMap_isEmpty(v_00_u03ba_972_, v_00_u03b1_973_, v_inst_974_, v_inst_975_, v_inst_976_, v_d_977_);
v_r_979_ = lean_box(v_res_978_);
return v_r_979_;
}
}
lean_object* runtime_initialize_Lean_ResolveName(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Nat_Range(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Range(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DeclKeyedMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Nat_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DeclKeyedMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_ResolveName(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* initialize_Init_Data_List_Nat_Range(uint8_t builtin);
lean_object* initialize_Init_Data_List_Range(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DeclKeyedMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_ResolveName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Nat_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Range(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DeclKeyedMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DeclKeyedMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DeclKeyedMap(builtin);
}
#ifdef __cplusplus
}
#endif
