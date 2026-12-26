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
lean_object* l_Except_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_pure(lean_object*, lean_object*, lean_object*);
lean_object* l_Except_instMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Except_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Except_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__1, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_instMonad___redArg___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_map, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5_value;
static const lean_ctor_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__5_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__1_value)}};
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_pure, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7_value;
static const lean_ctor_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__6_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__7_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__2_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__3_value),((lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__4_value)}};
static const lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___closed__8 = (const lean_object*)&l_Lean_DeclKeyedMap_isEmpty___redArg___closed__8_value;
static const lean_closure_object l_Lean_DeclKeyedMap_isEmpty___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Except_bind, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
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
if (lean_obj_tag(v___x_50_) == 0)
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
else
{
lean_dec_ref_known(v___x_50_, 1);
lean_dec_ref(v_env_46_);
return v___x_48_;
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
lean_object* v___f_153_; lean_object* v___y_155_; lean_object* v___y_156_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___y_161_; uint8_t v___x_163_; 
v___f_153_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___lam__2___boxed), 4, 2);
lean_closure_set(v___f_153_, 0, v_inst_135_);
lean_closure_set(v___f_153_, 1, v_inst_134_);
v___x_158_ = lean_unsigned_to_nat(1u);
v___x_159_ = lean_nat_sub(v___x_151_, v___x_158_);
v___x_163_ = lean_nat_dec_le(v___x_143_, v___x_159_);
if (v___x_163_ == 0)
{
lean_inc(v___x_159_);
v___y_161_ = v___x_159_;
goto v___jp_160_;
}
else
{
v___y_161_ = v___x_143_;
goto v___jp_160_;
}
v___jp_154_:
{
lean_object* v___x_157_; 
v___x_157_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_153_, v___x_151_, v_es_142_, v___y_155_, v___y_156_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_156_);
v___y_145_ = v___x_157_;
goto v___jp_144_;
}
v___jp_160_:
{
uint8_t v___x_162_; 
v___x_162_ = lean_nat_dec_le(v___y_161_, v___x_159_);
if (v___x_162_ == 0)
{
lean_dec(v___x_159_);
lean_inc(v___y_161_);
v___y_155_ = v___y_161_;
v___y_156_ = v___y_161_;
goto v___jp_154_;
}
else
{
v___y_155_ = v___y_161_;
v___y_156_ = v___x_159_;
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
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_sortOwned(lean_object* v_00_u03ba_164_, lean_object* v_00_u03b1_165_, lean_object* v_inst_166_, lean_object* v_inst_167_, lean_object* v_es_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l_Lean_ImportedDeclKeyedMap_sortOwned___redArg(v_inst_166_, v_inst_167_, v_es_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(lean_object* v_inst_170_, lean_object* v_ks_171_, lean_object* v_k_172_, lean_object* v_lo_173_, lean_object* v_hi_174_){
_start:
{
uint8_t v___x_175_; 
v___x_175_ = lean_nat_dec_lt(v_lo_173_, v_hi_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; 
lean_dec(v_hi_174_);
lean_dec(v_lo_173_);
lean_dec(v_k_172_);
lean_dec_ref(v_inst_170_);
v___x_176_ = lean_box(0);
return v___x_176_;
}
else
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v_mid_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_177_ = lean_nat_add(v_lo_173_, v_hi_174_);
v___x_178_ = lean_unsigned_to_nat(1u);
v_mid_179_ = lean_nat_shiftr(v___x_177_, v___x_178_);
lean_dec(v___x_177_);
v___x_180_ = lean_array_get_size(v_ks_171_);
v___x_181_ = lean_nat_dec_lt(v_mid_179_, v___x_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; 
lean_dec(v_mid_179_);
lean_dec(v_hi_174_);
lean_dec(v_lo_173_);
lean_dec(v_k_172_);
lean_dec_ref(v_inst_170_);
v___x_182_ = lean_box(0);
return v___x_182_;
}
else
{
lean_object* v_lt_183_; lean_object* v_k_x27_184_; lean_object* v___x_185_; uint8_t v___x_186_; 
v_lt_183_ = lean_ctor_get(v_inst_170_, 1);
v_k_x27_184_ = lean_array_fget_borrowed(v_ks_171_, v_mid_179_);
lean_inc_ref(v_lt_183_);
lean_inc(v_k_172_);
lean_inc(v_k_x27_184_);
v___x_185_ = lean_apply_2(v_lt_183_, v_k_x27_184_, v_k_172_);
v___x_186_ = lean_unbox(v___x_185_);
if (v___x_186_ == 0)
{
lean_object* v___x_187_; uint8_t v___x_188_; 
lean_dec(v_hi_174_);
lean_inc_ref(v_lt_183_);
lean_inc(v_k_x27_184_);
lean_inc(v_k_172_);
v___x_187_ = lean_apply_2(v_lt_183_, v_k_172_, v_k_x27_184_);
v___x_188_ = lean_unbox(v___x_187_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; 
lean_dec(v_lo_173_);
lean_dec(v_k_172_);
lean_dec_ref(v_inst_170_);
v___x_189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_189_, 0, v_mid_179_);
return v___x_189_;
}
else
{
v_hi_174_ = v_mid_179_;
goto _start;
}
}
else
{
lean_object* v___x_191_; 
lean_dec(v_lo_173_);
v___x_191_ = lean_nat_add(v_mid_179_, v___x_178_);
lean_dec(v_mid_179_);
v_lo_173_ = v___x_191_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg___boxed(lean_object* v_inst_193_, lean_object* v_ks_194_, lean_object* v_k_195_, lean_object* v_lo_196_, lean_object* v_hi_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(v_inst_193_, v_ks_194_, v_k_195_, v_lo_196_, v_hi_197_);
lean_dec_ref(v_ks_194_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go(lean_object* v_00_u03ba_199_, lean_object* v_inst_200_, lean_object* v_ks_201_, lean_object* v_k_202_, lean_object* v_lo_203_, lean_object* v_hi_204_){
_start:
{
lean_object* v___x_205_; 
v___x_205_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(v_inst_200_, v_ks_201_, v_k_202_, v_lo_203_, v_hi_204_);
return v___x_205_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___boxed(lean_object* v_00_u03ba_206_, lean_object* v_inst_207_, lean_object* v_ks_208_, lean_object* v_k_209_, lean_object* v_lo_210_, lean_object* v_hi_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go(v_00_u03ba_206_, v_inst_207_, v_ks_208_, v_k_209_, v_lo_210_, v_hi_211_);
lean_dec_ref(v_ks_208_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(lean_object* v_inst_213_, lean_object* v_ks_214_, lean_object* v_k_215_){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_216_ = lean_unsigned_to_nat(0u);
v___x_217_ = lean_array_get_size(v_ks_214_);
v___x_218_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f_go___redArg(v_inst_213_, v_ks_214_, v_k_215_, v___x_216_, v___x_217_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg___boxed(lean_object* v_inst_219_, lean_object* v_ks_220_, lean_object* v_k_221_){
_start:
{
lean_object* v_res_222_; 
v_res_222_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(v_inst_219_, v_ks_220_, v_k_221_);
lean_dec_ref(v_ks_220_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f(lean_object* v_00_u03ba_223_, lean_object* v_inst_224_, lean_object* v_ks_225_, lean_object* v_k_226_){
_start:
{
lean_object* v___x_227_; 
v___x_227_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(v_inst_224_, v_ks_225_, v_k_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___boxed(lean_object* v_00_u03ba_228_, lean_object* v_inst_229_, lean_object* v_ks_230_, lean_object* v_k_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f(v_00_u03ba_228_, v_inst_229_, v_ks_230_, v_k_231_);
lean_dec_ref(v_ks_230_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg(lean_object* v_inst_233_, lean_object* v_vs_234_, lean_object* v_j_235_){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_236_ = lean_array_get_size(v_vs_234_);
v___x_237_ = lean_unsigned_to_nat(0u);
v___x_238_ = lean_nat_dec_eq(v___x_236_, v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; 
v___x_239_ = lean_array_get_borrowed(v_inst_233_, v_vs_234_, v_j_235_);
lean_inc(v___x_239_);
return v___x_239_;
}
else
{
lean_inc(v_inst_233_);
return v_inst_233_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg___boxed(lean_object* v_inst_240_, lean_object* v_vs_241_, lean_object* v_j_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___redArg(v_inst_240_, v_vs_241_, v_j_242_);
lean_dec(v_j_242_);
lean_dec_ref(v_vs_241_);
lean_dec(v_inst_240_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt(lean_object* v_00_u03b1_244_, lean_object* v_inst_245_, lean_object* v_vs_246_, lean_object* v_j_247_){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_248_ = lean_array_get_size(v_vs_246_);
v___x_249_ = lean_unsigned_to_nat(0u);
v___x_250_ = lean_nat_dec_eq(v___x_248_, v___x_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; 
v___x_251_ = lean_array_get_borrowed(v_inst_245_, v_vs_246_, v_j_247_);
lean_inc(v___x_251_);
return v___x_251_;
}
else
{
lean_inc(v_inst_245_);
return v_inst_245_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt___boxed(lean_object* v_00_u03b1_252_, lean_object* v_inst_253_, lean_object* v_vs_254_, lean_object* v_j_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_valAt(v_00_u03b1_252_, v_inst_253_, v_vs_254_, v_j_255_);
lean_dec(v_j_255_);
lean_dec_ref(v_vs_254_);
lean_dec(v_inst_253_);
return v_res_256_;
}
}
static lean_object* _init_l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_257_; 
v___x_257_ = l_Array_instInhabited___redArg();
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(lean_object* v_inst_258_, lean_object* v_inst_259_, lean_object* v_m_260_, lean_object* v_k_261_){
_start:
{
lean_object* v_consts_262_; lean_object* v_ownedKeys_263_; lean_object* v_ownedVals_264_; lean_object* v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; 
v_consts_262_ = lean_ctor_get(v_m_260_, 0);
v_ownedKeys_263_ = lean_ctor_get(v_m_260_, 1);
v_ownedVals_264_ = lean_ctor_get(v_m_260_, 2);
v___x_265_ = lean_array_get_size(v_ownedKeys_263_);
v___x_266_ = lean_unsigned_to_nat(0u);
v___x_267_ = lean_nat_dec_eq(v___x_265_, v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v_declName_268_; lean_object* v_cache_x3f_269_; lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v_isZero_272_; 
v_declName_268_ = lean_ctor_get(v_inst_258_, 0);
v_cache_x3f_269_ = lean_ctor_get(v_consts_262_, 0);
lean_inc_ref(v_declName_268_);
lean_inc(v_k_261_);
v___x_270_ = lean_apply_1(v_declName_268_, v_k_261_);
v___x_271_ = lean_imported_consts_find_mod_idx_cached(v_cache_x3f_269_, v_consts_262_, v___x_270_);
lean_dec(v___x_270_);
v_isZero_272_ = lean_nat_dec_eq(v___x_271_, v___x_266_);
if (v_isZero_272_ == 1)
{
lean_object* v___x_273_; 
lean_dec(v___x_271_);
lean_dec(v_k_261_);
lean_dec(v_inst_259_);
lean_dec_ref(v_inst_258_);
v___x_273_ = lean_box(0);
return v___x_273_;
}
else
{
lean_object* v___x_274_; lean_object* v_one_275_; lean_object* v_n_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_274_ = lean_obj_once(&l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0, &l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0_once, _init_l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0);
v_one_275_ = lean_unsigned_to_nat(1u);
v_n_276_ = lean_nat_sub(v___x_271_, v_one_275_);
lean_dec(v___x_271_);
v___x_277_ = lean_array_get_borrowed(v___x_274_, v_ownedKeys_263_, v_n_276_);
v___x_278_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findIdx_x3f___redArg(v_inst_258_, v___x_277_, v_k_261_);
if (lean_obj_tag(v___x_278_) == 0)
{
lean_object* v___x_279_; 
lean_dec(v_n_276_);
lean_dec(v_inst_259_);
v___x_279_ = lean_box(0);
return v___x_279_;
}
else
{
lean_object* v_val_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_294_; 
v_val_280_ = lean_ctor_get(v___x_278_, 0);
v_isSharedCheck_294_ = !lean_is_exclusive(v___x_278_);
if (v_isSharedCheck_294_ == 0)
{
v___x_282_ = v___x_278_;
v_isShared_283_ = v_isSharedCheck_294_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_val_280_);
lean_dec(v___x_278_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_294_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_284_ = lean_array_get_borrowed(v___x_274_, v_ownedVals_264_, v_n_276_);
lean_dec(v_n_276_);
v___x_285_ = lean_array_get_size(v___x_284_);
v___x_286_ = lean_nat_dec_eq(v___x_285_, v___x_266_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = lean_array_get(v_inst_259_, v___x_284_, v_val_280_);
lean_dec(v_val_280_);
lean_dec(v_inst_259_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v___x_287_);
v___x_289_ = v___x_282_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_287_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
else
{
lean_object* v___x_292_; 
lean_dec(v_val_280_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 0, v_inst_259_);
v___x_292_ = v___x_282_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_inst_259_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
}
}
}
else
{
lean_object* v___x_295_; 
lean_dec(v_k_261_);
lean_dec(v_inst_259_);
lean_dec_ref(v_inst_258_);
v___x_295_ = lean_box(0);
return v___x_295_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___boxed(lean_object* v_inst_296_, lean_object* v_inst_297_, lean_object* v_m_298_, lean_object* v_k_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(v_inst_296_, v_inst_297_, v_m_298_, v_k_299_);
lean_dec_ref(v_m_298_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f(lean_object* v_00_u03ba_301_, lean_object* v_00_u03b1_302_, lean_object* v_inst_303_, lean_object* v_inst_304_, lean_object* v_inst_305_, lean_object* v_inst_306_, lean_object* v_m_307_, lean_object* v_k_308_){
_start:
{
lean_object* v___x_309_; 
v___x_309_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(v_inst_305_, v_inst_306_, v_m_307_, v_k_308_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___boxed(lean_object* v_00_u03ba_310_, lean_object* v_00_u03b1_311_, lean_object* v_inst_312_, lean_object* v_inst_313_, lean_object* v_inst_314_, lean_object* v_inst_315_, lean_object* v_m_316_, lean_object* v_k_317_){
_start:
{
lean_object* v_res_318_; 
v_res_318_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f(v_00_u03ba_310_, v_00_u03b1_311_, v_inst_312_, v_inst_313_, v_inst_314_, v_inst_315_, v_m_316_, v_k_317_);
lean_dec_ref(v_m_316_);
lean_dec_ref(v_inst_313_);
lean_dec_ref(v_inst_312_);
return v_res_318_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0(lean_object* v_x_319_){
_start:
{
lean_object* v_fst_320_; 
v_fst_320_ = lean_ctor_get(v_x_319_, 0);
lean_inc(v_fst_320_);
return v_fst_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0___boxed(lean_object* v_x_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__0(v_x_321_);
lean_dec_ref(v_x_321_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1(lean_object* v_x_323_){
_start:
{
lean_object* v_snd_324_; 
v_snd_324_ = lean_ctor_get(v_x_323_, 1);
lean_inc(v_snd_324_);
return v_snd_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1___boxed(lean_object* v_x_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__1(v_x_325_);
lean_dec_ref(v_x_325_);
return v_res_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2(lean_object* v_fst_327_, lean_object* v_inst_328_, lean_object* v_inst_329_, lean_object* v_snd_330_, lean_object* v_inst_331_, lean_object* v_j_332_, lean_object* v_h_333_, lean_object* v_____s_334_){
_start:
{
lean_object* v_consts_335_; lean_object* v_ownedKeys_336_; lean_object* v_ownedVals_337_; lean_object* v_foreign_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_354_; 
v_consts_335_ = lean_ctor_get(v_____s_334_, 0);
v_ownedKeys_336_ = lean_ctor_get(v_____s_334_, 1);
v_ownedVals_337_ = lean_ctor_get(v_____s_334_, 2);
v_foreign_338_ = lean_ctor_get(v_____s_334_, 3);
v_isSharedCheck_354_ = !lean_is_exclusive(v_____s_334_);
if (v_isSharedCheck_354_ == 0)
{
v___x_340_ = v_____s_334_;
v_isShared_341_ = v_isSharedCheck_354_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_foreign_338_);
lean_inc(v_ownedVals_337_);
lean_inc(v_ownedKeys_336_);
lean_inc(v_consts_335_);
lean_dec(v_____s_334_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_354_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_342_; lean_object* v___y_344_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_342_ = lean_array_fget_borrowed(v_fst_327_, v_j_332_);
v___x_350_ = lean_array_get_size(v_snd_330_);
v___x_351_ = lean_unsigned_to_nat(0u);
v___x_352_ = lean_nat_dec_eq(v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; 
v___x_353_ = lean_array_get(v_inst_331_, v_snd_330_, v_j_332_);
lean_dec(v_inst_331_);
v___y_344_ = v___x_353_;
goto v___jp_343_;
}
else
{
v___y_344_ = v_inst_331_;
goto v___jp_343_;
}
v___jp_343_:
{
lean_object* v___x_345_; lean_object* v___x_347_; 
lean_inc(v___x_342_);
v___x_345_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_328_, v_inst_329_, v_foreign_338_, v___x_342_, v___y_344_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 3, v___x_345_);
v___x_347_ = v___x_340_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_consts_335_);
lean_ctor_set(v_reuseFailAlloc_349_, 1, v_ownedKeys_336_);
lean_ctor_set(v_reuseFailAlloc_349_, 2, v_ownedVals_337_);
lean_ctor_set(v_reuseFailAlloc_349_, 3, v___x_345_);
v___x_347_ = v_reuseFailAlloc_349_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_348_; 
v___x_348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_348_, 0, v___x_347_);
return v___x_348_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2___boxed(lean_object* v_fst_355_, lean_object* v_inst_356_, lean_object* v_inst_357_, lean_object* v_snd_358_, lean_object* v_inst_359_, lean_object* v_j_360_, lean_object* v_h_361_, lean_object* v_____s_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2(v_fst_355_, v_inst_356_, v_inst_357_, v_snd_358_, v_inst_359_, v_j_360_, v_h_361_, v_____s_362_);
lean_dec(v_j_360_);
lean_dec_ref(v_snd_358_);
lean_dec_ref(v_fst_355_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__3(lean_object* v_inst_364_, lean_object* v_inst_365_, lean_object* v_inst_366_, lean_object* v___x_367_, lean_object* v_a_368_, lean_object* v_x_369_, lean_object* v___y_370_){
_start:
{
lean_object* v_fst_371_; lean_object* v_snd_372_; lean_object* v___f_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v_fst_371_ = lean_ctor_get(v_a_368_, 0);
lean_inc_n(v_fst_371_, 2);
v_snd_372_ = lean_ctor_get(v_a_368_, 1);
lean_inc(v_snd_372_);
lean_dec_ref(v_a_368_);
v___f_373_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__2___boxed), 8, 5);
lean_closure_set(v___f_373_, 0, v_fst_371_);
lean_closure_set(v___f_373_, 1, v_inst_364_);
lean_closure_set(v___f_373_, 2, v_inst_365_);
lean_closure_set(v___f_373_, 3, v_snd_372_);
lean_closure_set(v___f_373_, 4, v_inst_366_);
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = lean_array_get_size(v_fst_371_);
lean_dec(v_fst_371_);
v___x_376_ = lean_unsigned_to_nat(1u);
v___x_377_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_377_, 0, v___x_374_);
lean_ctor_set(v___x_377_, 1, v___x_375_);
lean_ctor_set(v___x_377_, 2, v___x_376_);
v___x_378_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v___x_367_, v___x_377_, v___f_373_, v___y_370_, v___x_374_, lean_box(0), lean_box(0));
v___x_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules___redArg(lean_object* v_inst_382_, lean_object* v_inst_383_, lean_object* v_inst_384_, lean_object* v_consts_385_, lean_object* v_owned_386_, lean_object* v_foreign_387_){
_start:
{
lean_object* v___f_388_; lean_object* v___f_389_; lean_object* v___x_390_; lean_object* v___f_391_; size_t v_sz_392_; size_t v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v_m_397_; size_t v_sz_398_; lean_object* v___x_399_; 
v___f_388_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__0));
v___f_389_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___closed__1));
v___x_390_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___f_391_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules___redArg___lam__3), 7, 4);
lean_closure_set(v___f_391_, 0, v_inst_382_);
lean_closure_set(v___f_391_, 1, v_inst_383_);
lean_closure_set(v___f_391_, 2, v_inst_384_);
lean_closure_set(v___f_391_, 3, v___x_390_);
v_sz_392_ = lean_array_size(v_owned_386_);
v___x_393_ = ((size_t)0ULL);
lean_inc_ref(v_owned_386_);
v___x_394_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_390_, v___f_388_, v_sz_392_, v___x_393_, v_owned_386_);
v___x_395_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_390_, v___f_389_, v_sz_392_, v___x_393_, v_owned_386_);
v___x_396_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3);
v_m_397_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_m_397_, 0, v_consts_385_);
lean_ctor_set(v_m_397_, 1, v___x_394_);
lean_ctor_set(v_m_397_, 2, v___x_395_);
lean_ctor_set(v_m_397_, 3, v___x_396_);
v_sz_398_ = lean_array_size(v_foreign_387_);
v___x_399_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_390_, v_foreign_387_, v___f_391_, v_sz_398_, v___x_393_, v_m_397_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules(lean_object* v_00_u03ba_400_, lean_object* v_00_u03b1_401_, lean_object* v_inst_402_, lean_object* v_inst_403_, lean_object* v_inst_404_, lean_object* v_consts_405_, lean_object* v_owned_406_, lean_object* v_foreign_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Lean_ImportedDeclKeyedMap_ofModules___redArg(v_inst_402_, v_inst_403_, v_inst_404_, v_consts_405_, v_owned_406_, v_foreign_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__0(lean_object* v_inst_409_, lean_object* v_inst_410_, lean_object* v_a_411_, lean_object* v_x_412_, lean_object* v___y_413_){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_414_ = lean_box(0);
v___x_415_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_409_, v_inst_410_, v___y_413_, v_a_411_, v___x_414_);
v___x_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_416_, 0, v___x_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__1(lean_object* v_foreignKeys_417_, lean_object* v___x_418_, lean_object* v___f_419_, lean_object* v_a_420_, lean_object* v_x_421_, lean_object* v___y_422_){
_start:
{
lean_object* v___x_423_; size_t v_sz_424_; size_t v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_423_ = lean_apply_1(v_foreignKeys_417_, v_a_420_);
v_sz_424_ = lean_array_size(v___x_423_);
v___x_425_ = ((size_t)0ULL);
v___x_426_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_418_, v___x_423_, v___f_419_, v_sz_424_, v___x_425_, v___y_422_);
v___x_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
return v___x_427_;
}
}
static lean_object* _init_l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0(void){
_start:
{
lean_object* v___x_428_; lean_object* v_foreign_429_; 
v___x_428_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__2);
v_foreign_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_foreign_429_, 0, v___x_428_);
return v_foreign_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg(lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_consts_434_, lean_object* v_ownedKeys_435_, lean_object* v_summaries_436_, lean_object* v_foreignKeys_437_){
_start:
{
lean_object* v___f_438_; lean_object* v___x_439_; lean_object* v___f_440_; lean_object* v_foreign_441_; size_t v_sz_442_; size_t v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___f_438_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__0), 5, 2);
lean_closure_set(v___f_438_, 0, v_inst_432_);
lean_closure_set(v___f_438_, 1, v_inst_433_);
v___x_439_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___f_440_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_440_, 0, v_foreignKeys_437_);
lean_closure_set(v___f_440_, 1, v___x_439_);
lean_closure_set(v___f_440_, 2, v___f_438_);
v_foreign_441_ = lean_obj_once(&l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0, &l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0_once, _init_l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0);
v_sz_442_ = lean_array_size(v_summaries_436_);
v___x_443_ = ((size_t)0ULL);
v___x_444_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_439_, v_summaries_436_, v___f_440_, v_sz_442_, v___x_443_, v_foreign_441_);
v___x_445_ = lean_array_get_size(v_ownedKeys_435_);
v___x_446_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__1));
v___x_447_ = lean_mk_array(v___x_445_, v___x_446_);
v___x_448_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_448_, 0, v_consts_434_);
lean_ctor_set(v___x_448_, 1, v_ownedKeys_435_);
lean_ctor_set(v___x_448_, 2, v___x_447_);
lean_ctor_set(v___x_448_, 3, v___x_444_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_ofModules_x27(lean_object* v_00_u03ba_449_, lean_object* v_inst_450_, lean_object* v_inst_451_, lean_object* v_00_u03c3_452_, lean_object* v_consts_453_, lean_object* v_ownedKeys_454_, lean_object* v_summaries_455_, lean_object* v_foreignKeys_456_){
_start:
{
lean_object* v___f_457_; lean_object* v___x_458_; lean_object* v___f_459_; lean_object* v_foreign_460_; size_t v_sz_461_; size_t v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___f_457_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__0), 5, 2);
lean_closure_set(v___f_457_, 0, v_inst_450_);
lean_closure_set(v___f_457_, 1, v_inst_451_);
v___x_458_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___f_459_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___lam__1), 6, 3);
lean_closure_set(v___f_459_, 0, v_foreignKeys_456_);
lean_closure_set(v___f_459_, 1, v___x_458_);
lean_closure_set(v___f_459_, 2, v___f_457_);
v_foreign_460_ = lean_obj_once(&l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0, &l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0_once, _init_l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__0);
v_sz_461_ = lean_array_size(v_summaries_455_);
v___x_462_ = ((size_t)0ULL);
v___x_463_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_458_, v_summaries_455_, v___f_459_, v_sz_461_, v___x_462_, v_foreign_460_);
v___x_464_ = lean_array_get_size(v_ownedKeys_454_);
v___x_465_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_ofModules_x27___redArg___closed__1));
v___x_466_ = lean_mk_array(v___x_464_, v___x_465_);
v___x_467_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_467_, 0, v_consts_453_);
lean_ctor_set(v___x_467_, 1, v_ownedKeys_454_);
lean_ctor_set(v___x_467_, 2, v___x_466_);
lean_ctor_set(v___x_467_, 3, v___x_463_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(lean_object* v_inst_468_, lean_object* v_inst_469_, lean_object* v_inst_470_, lean_object* v_inst_471_, lean_object* v_m_472_, lean_object* v_k_473_){
_start:
{
lean_object* v_foreign_474_; lean_object* v___x_475_; 
v_foreign_474_ = lean_ctor_get(v_m_472_, 3);
lean_inc(v_k_473_);
v___x_475_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_468_, v_inst_469_, v_foreign_474_, v_k_473_);
if (lean_obj_tag(v___x_475_) == 0)
{
lean_object* v___x_476_; 
v___x_476_ = l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg(v_inst_470_, v_inst_471_, v_m_472_, v_k_473_);
return v___x_476_;
}
else
{
lean_dec(v_k_473_);
lean_dec(v_inst_471_);
lean_dec_ref(v_inst_470_);
return v___x_475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___redArg___boxed(lean_object* v_inst_477_, lean_object* v_inst_478_, lean_object* v_inst_479_, lean_object* v_inst_480_, lean_object* v_m_481_, lean_object* v_k_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_477_, v_inst_478_, v_inst_479_, v_inst_480_, v_m_481_, v_k_482_);
lean_dec_ref(v_m_481_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f(lean_object* v_00_u03ba_484_, lean_object* v_00_u03b1_485_, lean_object* v_inst_486_, lean_object* v_inst_487_, lean_object* v_inst_488_, lean_object* v_inst_489_, lean_object* v_m_490_, lean_object* v_k_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_486_, v_inst_487_, v_inst_488_, v_inst_489_, v_m_490_, v_k_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_find_x3f___boxed(lean_object* v_00_u03ba_493_, lean_object* v_00_u03b1_494_, lean_object* v_inst_495_, lean_object* v_inst_496_, lean_object* v_inst_497_, lean_object* v_inst_498_, lean_object* v_m_499_, lean_object* v_k_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l_Lean_ImportedDeclKeyedMap_find_x3f(v_00_u03ba_493_, v_00_u03b1_494_, v_inst_495_, v_inst_496_, v_inst_497_, v_inst_498_, v_m_499_, v_k_500_);
lean_dec_ref(v_m_499_);
return v_res_501_;
}
}
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_contains___redArg(lean_object* v_inst_502_, lean_object* v_inst_503_, lean_object* v_inst_504_, lean_object* v_inst_505_, lean_object* v_m_506_, lean_object* v_k_507_){
_start:
{
lean_object* v___x_508_; 
v___x_508_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_502_, v_inst_503_, v_inst_504_, v_inst_505_, v_m_506_, v_k_507_);
if (lean_obj_tag(v___x_508_) == 0)
{
uint8_t v___x_509_; 
v___x_509_ = 0;
return v___x_509_;
}
else
{
uint8_t v___x_510_; 
lean_dec_ref_known(v___x_508_, 1);
v___x_510_ = 1;
return v___x_510_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_contains___redArg___boxed(lean_object* v_inst_511_, lean_object* v_inst_512_, lean_object* v_inst_513_, lean_object* v_inst_514_, lean_object* v_m_515_, lean_object* v_k_516_){
_start:
{
uint8_t v_res_517_; lean_object* v_r_518_; 
v_res_517_ = l_Lean_ImportedDeclKeyedMap_contains___redArg(v_inst_511_, v_inst_512_, v_inst_513_, v_inst_514_, v_m_515_, v_k_516_);
lean_dec_ref(v_m_515_);
v_r_518_ = lean_box(v_res_517_);
return v_r_518_;
}
}
LEAN_EXPORT uint8_t l_Lean_ImportedDeclKeyedMap_contains(lean_object* v_00_u03ba_519_, lean_object* v_00_u03b1_520_, lean_object* v_inst_521_, lean_object* v_inst_522_, lean_object* v_inst_523_, lean_object* v_inst_524_, lean_object* v_m_525_, lean_object* v_k_526_){
_start:
{
uint8_t v___x_527_; 
v___x_527_ = l_Lean_ImportedDeclKeyedMap_contains___redArg(v_inst_521_, v_inst_522_, v_inst_523_, v_inst_524_, v_m_525_, v_k_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_contains___boxed(lean_object* v_00_u03ba_528_, lean_object* v_00_u03b1_529_, lean_object* v_inst_530_, lean_object* v_inst_531_, lean_object* v_inst_532_, lean_object* v_inst_533_, lean_object* v_m_534_, lean_object* v_k_535_){
_start:
{
uint8_t v_res_536_; lean_object* v_r_537_; 
v_res_536_ = l_Lean_ImportedDeclKeyedMap_contains(v_00_u03ba_528_, v_00_u03b1_529_, v_inst_530_, v_inst_531_, v_inst_532_, v_inst_533_, v_m_534_, v_k_535_);
lean_dec_ref(v_m_534_);
v_r_537_ = lean_box(v_res_536_);
return v_r_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__0(lean_object* v_inst_538_, lean_object* v_f_539_, lean_object* v_foreign_540_, lean_object* v_____s_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_538_, v_f_539_, v_foreign_540_, v_____s_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__1(lean_object* v_toPure_543_, lean_object* v_____s_544_){
_start:
{
lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_545_, 0, v_____s_544_);
v___x_546_ = lean_apply_2(v_toPure_543_, lean_box(0), v___x_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__2(lean_object* v_toPure_547_, lean_object* v_____x_548_){
_start:
{
lean_object* v___x_549_; lean_object* v___x_550_; 
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v_____x_548_);
v___x_550_ = lean_apply_2(v_toPure_547_, lean_box(0), v___x_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3(lean_object* v___x_551_, lean_object* v_inst_552_, lean_object* v_inst_553_, lean_object* v_foreign_554_, lean_object* v_f_555_, lean_object* v_toBind_556_, lean_object* v___f_557_, lean_object* v_vs_558_, lean_object* v___x_559_, lean_object* v_inst_560_, lean_object* v_toPure_561_, lean_object* v_j_562_, lean_object* v_h_563_, lean_object* v_____s_564_){
_start:
{
lean_object* v_k_565_; lean_object* v___y_567_; uint8_t v___x_570_; 
v_k_565_ = lean_array_fget_borrowed(v___x_551_, v_j_562_);
lean_inc(v_k_565_);
v___x_570_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_552_, v_inst_553_, v_foreign_554_, v_k_565_);
if (v___x_570_ == 0)
{
lean_object* v___x_571_; uint8_t v___x_572_; 
lean_dec(v_toPure_561_);
v___x_571_ = lean_array_get_size(v_vs_558_);
v___x_572_ = lean_nat_dec_eq(v___x_571_, v___x_559_);
if (v___x_572_ == 0)
{
lean_object* v___x_573_; 
v___x_573_ = lean_array_get(v_inst_560_, v_vs_558_, v_j_562_);
lean_dec(v_inst_560_);
v___y_567_ = v___x_573_;
goto v___jp_566_;
}
else
{
v___y_567_ = v_inst_560_;
goto v___jp_566_;
}
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; 
lean_dec(v_inst_560_);
lean_dec(v___f_557_);
lean_dec(v_toBind_556_);
lean_dec(v_f_555_);
v___x_574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_574_, 0, v_____s_564_);
v___x_575_ = lean_apply_2(v_toPure_561_, lean_box(0), v___x_574_);
return v___x_575_;
}
v___jp_566_:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
lean_inc(v_k_565_);
v___x_568_ = lean_apply_3(v_f_555_, v_____s_564_, v_k_565_, v___y_567_);
v___x_569_ = lean_apply_4(v_toBind_556_, lean_box(0), lean_box(0), v___x_568_, v___f_557_);
return v___x_569_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3___boxed(lean_object* v___x_576_, lean_object* v_inst_577_, lean_object* v_inst_578_, lean_object* v_foreign_579_, lean_object* v_f_580_, lean_object* v_toBind_581_, lean_object* v___f_582_, lean_object* v_vs_583_, lean_object* v___x_584_, lean_object* v_inst_585_, lean_object* v_toPure_586_, lean_object* v_j_587_, lean_object* v_h_588_, lean_object* v_____s_589_){
_start:
{
lean_object* v_res_590_; 
v_res_590_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3(v___x_576_, v_inst_577_, v_inst_578_, v_foreign_579_, v_f_580_, v_toBind_581_, v___f_582_, v_vs_583_, v___x_584_, v_inst_585_, v_toPure_586_, v_j_587_, v_h_588_, v_____s_589_);
lean_dec(v_j_587_);
lean_dec(v___x_584_);
lean_dec_ref(v_vs_583_);
lean_dec_ref(v___x_576_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4(lean_object* v___x_591_, lean_object* v_ownedVals_592_, lean_object* v_ownedKeys_593_, lean_object* v_inst_594_, lean_object* v_inst_595_, lean_object* v_foreign_596_, lean_object* v_f_597_, lean_object* v_toBind_598_, lean_object* v___f_599_, lean_object* v___x_600_, lean_object* v_inst_601_, lean_object* v_toPure_602_, lean_object* v___x_603_, lean_object* v_inst_604_, lean_object* v___f_605_, lean_object* v_i_606_, lean_object* v_h_607_, lean_object* v_____s_608_){
_start:
{
lean_object* v_vs_609_; lean_object* v___x_610_; lean_object* v___f_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v_vs_609_ = lean_array_get_borrowed(v___x_591_, v_ownedVals_592_, v_i_606_);
v___x_610_ = lean_array_fget_borrowed(v_ownedKeys_593_, v_i_606_);
lean_inc_n(v___x_600_, 2);
lean_inc(v_vs_609_);
lean_inc(v_toBind_598_);
lean_inc(v___x_610_);
v___f_611_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__3___boxed), 14, 11);
lean_closure_set(v___f_611_, 0, v___x_610_);
lean_closure_set(v___f_611_, 1, v_inst_594_);
lean_closure_set(v___f_611_, 2, v_inst_595_);
lean_closure_set(v___f_611_, 3, v_foreign_596_);
lean_closure_set(v___f_611_, 4, v_f_597_);
lean_closure_set(v___f_611_, 5, v_toBind_598_);
lean_closure_set(v___f_611_, 6, v___f_599_);
lean_closure_set(v___f_611_, 7, v_vs_609_);
lean_closure_set(v___f_611_, 8, v___x_600_);
lean_closure_set(v___f_611_, 9, v_inst_601_);
lean_closure_set(v___f_611_, 10, v_toPure_602_);
v___x_612_ = lean_array_get_size(v___x_610_);
v___x_613_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_613_, 0, v___x_600_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
lean_ctor_set(v___x_613_, 2, v___x_603_);
v___x_614_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v_inst_604_, v___x_613_, v___f_611_, v_____s_608_, v___x_600_, lean_box(0), lean_box(0));
v___x_615_ = lean_apply_4(v_toBind_598_, lean_box(0), lean_box(0), v___x_614_, v___f_605_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4___boxed(lean_object** _args){
lean_object* v___x_616_ = _args[0];
lean_object* v_ownedVals_617_ = _args[1];
lean_object* v_ownedKeys_618_ = _args[2];
lean_object* v_inst_619_ = _args[3];
lean_object* v_inst_620_ = _args[4];
lean_object* v_foreign_621_ = _args[5];
lean_object* v_f_622_ = _args[6];
lean_object* v_toBind_623_ = _args[7];
lean_object* v___f_624_ = _args[8];
lean_object* v___x_625_ = _args[9];
lean_object* v_inst_626_ = _args[10];
lean_object* v_toPure_627_ = _args[11];
lean_object* v___x_628_ = _args[12];
lean_object* v_inst_629_ = _args[13];
lean_object* v___f_630_ = _args[14];
lean_object* v_i_631_ = _args[15];
lean_object* v_h_632_ = _args[16];
lean_object* v_____s_633_ = _args[17];
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4(v___x_616_, v_ownedVals_617_, v_ownedKeys_618_, v_inst_619_, v_inst_620_, v_foreign_621_, v_f_622_, v_toBind_623_, v___f_624_, v___x_625_, v_inst_626_, v_toPure_627_, v___x_628_, v_inst_629_, v___f_630_, v_i_631_, v_h_632_, v_____s_633_);
lean_dec(v_i_631_);
lean_dec_ref(v_ownedKeys_618_);
lean_dec_ref(v_ownedVals_617_);
lean_dec_ref(v___x_616_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM___redArg(lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_inst_637_, lean_object* v_inst_638_, lean_object* v_f_639_, lean_object* v_init_640_, lean_object* v_d_641_){
_start:
{
lean_object* v_toApplicative_642_; lean_object* v_toBind_643_; lean_object* v_ownedKeys_644_; lean_object* v_ownedVals_645_; lean_object* v_foreign_646_; lean_object* v_toPure_647_; lean_object* v___f_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___f_654_; lean_object* v___f_655_; lean_object* v___f_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v_toApplicative_642_ = lean_ctor_get(v_inst_638_, 0);
v_toBind_643_ = lean_ctor_get(v_inst_638_, 1);
lean_inc_n(v_toBind_643_, 2);
v_ownedKeys_644_ = lean_ctor_get(v_d_641_, 1);
lean_inc_ref(v_ownedKeys_644_);
v_ownedVals_645_ = lean_ctor_get(v_d_641_, 2);
lean_inc_ref(v_ownedVals_645_);
v_foreign_646_ = lean_ctor_get(v_d_641_, 3);
lean_inc_ref_n(v_foreign_646_, 2);
lean_dec_ref(v_d_641_);
v_toPure_647_ = lean_ctor_get(v_toApplicative_642_, 1);
lean_inc(v_f_639_);
lean_inc_ref_n(v_inst_638_, 2);
v___f_648_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_648_, 0, v_inst_638_);
lean_closure_set(v___f_648_, 1, v_f_639_);
lean_closure_set(v___f_648_, 2, v_foreign_646_);
v___x_649_ = lean_unsigned_to_nat(0u);
v___x_650_ = lean_array_get_size(v_ownedKeys_644_);
v___x_651_ = lean_unsigned_to_nat(1u);
v___x_652_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_652_, 0, v___x_649_);
lean_ctor_set(v___x_652_, 1, v___x_650_);
lean_ctor_set(v___x_652_, 2, v___x_651_);
v___x_653_ = lean_obj_once(&l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0, &l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0_once, _init_l___private_Lean_DeclKeyedMap_0__Lean_ImportedDeclKeyedMap_findOwned_x3f___redArg___closed__0);
lean_inc_n(v_toPure_647_, 3);
v___f_654_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__1), 2, 1);
lean_closure_set(v___f_654_, 0, v_toPure_647_);
v___f_655_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_655_, 0, v_toPure_647_);
v___f_656_ = lean_alloc_closure((void*)(l_Lean_ImportedDeclKeyedMap_foldM___redArg___lam__4___boxed), 18, 15);
lean_closure_set(v___f_656_, 0, v___x_653_);
lean_closure_set(v___f_656_, 1, v_ownedVals_645_);
lean_closure_set(v___f_656_, 2, v_ownedKeys_644_);
lean_closure_set(v___f_656_, 3, v_inst_635_);
lean_closure_set(v___f_656_, 4, v_inst_636_);
lean_closure_set(v___f_656_, 5, v_foreign_646_);
lean_closure_set(v___f_656_, 6, v_f_639_);
lean_closure_set(v___f_656_, 7, v_toBind_643_);
lean_closure_set(v___f_656_, 8, v___f_655_);
lean_closure_set(v___f_656_, 9, v___x_649_);
lean_closure_set(v___f_656_, 10, v_inst_637_);
lean_closure_set(v___f_656_, 11, v_toPure_647_);
lean_closure_set(v___f_656_, 12, v___x_651_);
lean_closure_set(v___f_656_, 13, v_inst_638_);
lean_closure_set(v___f_656_, 14, v___f_654_);
v___x_657_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v_inst_638_, v___x_652_, v___f_656_, v_init_640_, v___x_649_, lean_box(0), lean_box(0));
v___x_658_ = lean_apply_4(v_toBind_643_, lean_box(0), lean_box(0), v___x_657_, v___f_648_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedDeclKeyedMap_foldM(lean_object* v_00_u03ba_659_, lean_object* v_00_u03b1_660_, lean_object* v_inst_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_m_664_, lean_object* v_00_u03b2_665_, lean_object* v_inst_666_, lean_object* v_f_667_, lean_object* v_init_668_, lean_object* v_d_669_){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg(v_inst_661_, v_inst_662_, v_inst_663_, v_inst_666_, v_f_667_, v_init_668_, v_d_669_);
return v___x_670_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_671_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1(void){
_start:
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_672_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__3);
v___x_673_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__0);
v___x_674_ = lean_obj_once(&l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4, &l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4_once, _init_l_Lean_instInhabitedImportedDeclKeyedMap_default___redArg___closed__4);
v___x_675_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_675_, 0, v___x_674_);
lean_ctor_set(v___x_675_, 1, v___x_673_);
lean_ctor_set(v___x_675_, 2, v___x_672_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg(){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1, &l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___redArg___closed__1);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___redArg___boxed(lean_object* v___dummy_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_Lean_instInhabitedDeclKeyedMap_default___redArg();
return v_res_679_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0(void){
_start:
{
lean_object* v___x_680_; 
v___x_680_ = l_Lean_instInhabitedDeclKeyedMap_default___redArg();
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default(lean_object* v_00_u03ba_681_, lean_object* v_00_u03b1_682_, lean_object* v_inst_683_, lean_object* v_inst_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap_default___boxed(lean_object* v_00_u03ba_686_, lean_object* v_00_u03b1_687_, lean_object* v_inst_688_, lean_object* v_inst_689_){
_start:
{
lean_object* v_res_690_; 
v_res_690_ = l_Lean_instInhabitedDeclKeyedMap_default(v_00_u03ba_686_, v_00_u03b1_687_, v_inst_688_, v_inst_689_);
lean_dec_ref(v_inst_689_);
lean_dec_ref(v_inst_688_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___redArg(){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___redArg___boxed(lean_object* v___dummy_693_){
_start:
{
lean_object* v_res_694_; 
v_res_694_ = l_Lean_instInhabitedDeclKeyedMap___redArg();
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap(lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = lean_obj_once(&l_Lean_instInhabitedDeclKeyedMap_default___closed__0, &l_Lean_instInhabitedDeclKeyedMap_default___closed__0_once, _init_l_Lean_instInhabitedDeclKeyedMap_default___closed__0);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclKeyedMap___boxed(lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
lean_object* v_res_704_; 
v_res_704_ = l_Lean_instInhabitedDeclKeyedMap(v_a_700_, v_a_701_, v_a_702_, v_a_703_);
lean_dec_ref(v_a_703_);
lean_dec_ref(v_a_702_);
return v_res_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_find_x3f___redArg(lean_object* v_inst_705_, lean_object* v_inst_706_, lean_object* v_inst_707_, lean_object* v_inst_708_, lean_object* v_m_709_, lean_object* v_k_710_){
_start:
{
lean_object* v_imported_711_; lean_object* v_removed_712_; lean_object* v_added_713_; lean_object* v___x_714_; 
v_imported_711_ = lean_ctor_get(v_m_709_, 0);
lean_inc_ref(v_imported_711_);
v_removed_712_ = lean_ctor_get(v_m_709_, 1);
lean_inc_ref(v_removed_712_);
v_added_713_ = lean_ctor_get(v_m_709_, 2);
lean_inc_ref(v_added_713_);
lean_dec_ref(v_m_709_);
lean_inc(v_k_710_);
lean_inc_ref(v_inst_706_);
lean_inc_ref(v_inst_705_);
v___x_714_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_705_, v_inst_706_, v_added_713_, v_k_710_);
lean_dec_ref(v_added_713_);
if (lean_obj_tag(v___x_714_) == 0)
{
uint8_t v___x_715_; 
lean_inc(v_k_710_);
lean_inc_ref(v_inst_706_);
lean_inc_ref(v_inst_705_);
v___x_715_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_705_, v_inst_706_, v_removed_712_, v_k_710_);
if (v___x_715_ == 0)
{
lean_object* v___x_716_; 
v___x_716_ = l_Lean_ImportedDeclKeyedMap_find_x3f___redArg(v_inst_705_, v_inst_706_, v_inst_707_, v_inst_708_, v_imported_711_, v_k_710_);
lean_dec_ref(v_imported_711_);
return v___x_716_;
}
else
{
lean_dec_ref(v_imported_711_);
lean_dec(v_k_710_);
lean_dec(v_inst_708_);
lean_dec_ref(v_inst_707_);
lean_dec_ref(v_inst_706_);
lean_dec_ref(v_inst_705_);
return v___x_714_;
}
}
else
{
lean_dec_ref(v_removed_712_);
lean_dec_ref(v_imported_711_);
lean_dec(v_k_710_);
lean_dec(v_inst_708_);
lean_dec_ref(v_inst_707_);
lean_dec_ref(v_inst_706_);
lean_dec_ref(v_inst_705_);
return v___x_714_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_find_x3f(lean_object* v_00_u03ba_717_, lean_object* v_00_u03b1_718_, lean_object* v_inst_719_, lean_object* v_inst_720_, lean_object* v_inst_721_, lean_object* v_inst_722_, lean_object* v_m_723_, lean_object* v_k_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_Lean_DeclKeyedMap_find_x3f___redArg(v_inst_719_, v_inst_720_, v_inst_721_, v_inst_722_, v_m_723_, v_k_724_);
return v___x_725_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_contains___redArg(lean_object* v_inst_726_, lean_object* v_inst_727_, lean_object* v_inst_728_, lean_object* v_inst_729_, lean_object* v_m_730_, lean_object* v_k_731_){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_DeclKeyedMap_find_x3f___redArg(v_inst_726_, v_inst_727_, v_inst_728_, v_inst_729_, v_m_730_, v_k_731_);
if (lean_obj_tag(v___x_732_) == 0)
{
uint8_t v___x_733_; 
v___x_733_ = 0;
return v___x_733_;
}
else
{
uint8_t v___x_734_; 
lean_dec_ref_known(v___x_732_, 1);
v___x_734_ = 1;
return v___x_734_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_contains___redArg___boxed(lean_object* v_inst_735_, lean_object* v_inst_736_, lean_object* v_inst_737_, lean_object* v_inst_738_, lean_object* v_m_739_, lean_object* v_k_740_){
_start:
{
uint8_t v_res_741_; lean_object* v_r_742_; 
v_res_741_ = l_Lean_DeclKeyedMap_contains___redArg(v_inst_735_, v_inst_736_, v_inst_737_, v_inst_738_, v_m_739_, v_k_740_);
v_r_742_ = lean_box(v_res_741_);
return v_r_742_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_contains(lean_object* v_00_u03ba_743_, lean_object* v_00_u03b1_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_inst_747_, lean_object* v_inst_748_, lean_object* v_m_749_, lean_object* v_k_750_){
_start:
{
uint8_t v___x_751_; 
v___x_751_ = l_Lean_DeclKeyedMap_contains___redArg(v_inst_745_, v_inst_746_, v_inst_747_, v_inst_748_, v_m_749_, v_k_750_);
return v___x_751_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_contains___boxed(lean_object* v_00_u03ba_752_, lean_object* v_00_u03b1_753_, lean_object* v_inst_754_, lean_object* v_inst_755_, lean_object* v_inst_756_, lean_object* v_inst_757_, lean_object* v_m_758_, lean_object* v_k_759_){
_start:
{
uint8_t v_res_760_; lean_object* v_r_761_; 
v_res_760_ = l_Lean_DeclKeyedMap_contains(v_00_u03ba_752_, v_00_u03b1_753_, v_inst_754_, v_inst_755_, v_inst_756_, v_inst_757_, v_m_758_, v_k_759_);
v_r_761_ = lean_box(v_res_760_);
return v_r_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_insert___redArg(lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_m_764_, lean_object* v_k_765_, lean_object* v_v_766_){
_start:
{
lean_object* v_imported_767_; lean_object* v_removed_768_; lean_object* v_added_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_778_; 
v_imported_767_ = lean_ctor_get(v_m_764_, 0);
v_removed_768_ = lean_ctor_get(v_m_764_, 1);
v_added_769_ = lean_ctor_get(v_m_764_, 2);
v_isSharedCheck_778_ = !lean_is_exclusive(v_m_764_);
if (v_isSharedCheck_778_ == 0)
{
v___x_771_ = v_m_764_;
v_isShared_772_ = v_isSharedCheck_778_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_added_769_);
lean_inc(v_removed_768_);
lean_inc(v_imported_767_);
lean_dec(v_m_764_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_778_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_776_; 
lean_inc(v_k_765_);
lean_inc_ref(v_inst_763_);
lean_inc_ref(v_inst_762_);
v___x_773_ = l_Lean_PersistentHashMap_erase___redArg(v_inst_762_, v_inst_763_, v_removed_768_, v_k_765_);
v___x_774_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_762_, v_inst_763_, v_added_769_, v_k_765_, v_v_766_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 2, v___x_774_);
lean_ctor_set(v___x_771_, 1, v___x_773_);
v___x_776_ = v___x_771_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_imported_767_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_777_, 2, v___x_774_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_insert(lean_object* v_00_u03ba_779_, lean_object* v_00_u03b1_780_, lean_object* v_inst_781_, lean_object* v_inst_782_, lean_object* v_m_783_, lean_object* v_k_784_, lean_object* v_v_785_){
_start:
{
lean_object* v___x_786_; 
v___x_786_ = l_Lean_DeclKeyedMap_insert___redArg(v_inst_781_, v_inst_782_, v_m_783_, v_k_784_, v_v_785_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_erase___redArg(lean_object* v_inst_787_, lean_object* v_inst_788_, lean_object* v_inst_789_, lean_object* v_inst_790_, lean_object* v_m_791_, lean_object* v_k_792_){
_start:
{
lean_object* v_imported_793_; lean_object* v_removed_794_; lean_object* v_added_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_808_; 
v_imported_793_ = lean_ctor_get(v_m_791_, 0);
v_removed_794_ = lean_ctor_get(v_m_791_, 1);
v_added_795_ = lean_ctor_get(v_m_791_, 2);
v_isSharedCheck_808_ = !lean_is_exclusive(v_m_791_);
if (v_isSharedCheck_808_ == 0)
{
v___x_797_ = v_m_791_;
v_isShared_798_ = v_isSharedCheck_808_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_added_795_);
lean_inc(v_removed_794_);
lean_inc(v_imported_793_);
lean_dec(v_m_791_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_808_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___y_800_; uint8_t v___x_805_; 
lean_inc(v_k_792_);
lean_inc_ref(v_inst_788_);
lean_inc_ref(v_inst_787_);
v___x_805_ = l_Lean_ImportedDeclKeyedMap_contains___redArg(v_inst_787_, v_inst_788_, v_inst_789_, v_inst_790_, v_imported_793_, v_k_792_);
if (v___x_805_ == 0)
{
v___y_800_ = v_removed_794_;
goto v___jp_799_;
}
else
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = lean_box(0);
lean_inc(v_k_792_);
lean_inc_ref(v_inst_788_);
lean_inc_ref(v_inst_787_);
v___x_807_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_787_, v_inst_788_, v_removed_794_, v_k_792_, v___x_806_);
v___y_800_ = v___x_807_;
goto v___jp_799_;
}
v___jp_799_:
{
lean_object* v___x_801_; lean_object* v___x_803_; 
v___x_801_ = l_Lean_PersistentHashMap_erase___redArg(v_inst_787_, v_inst_788_, v_added_795_, v_k_792_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 2, v___x_801_);
lean_ctor_set(v___x_797_, 1, v___y_800_);
v___x_803_ = v___x_797_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_imported_793_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v___y_800_);
lean_ctor_set(v_reuseFailAlloc_804_, 2, v___x_801_);
v___x_803_ = v_reuseFailAlloc_804_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
return v___x_803_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_erase(lean_object* v_00_u03ba_809_, lean_object* v_00_u03b1_810_, lean_object* v_inst_811_, lean_object* v_inst_812_, lean_object* v_inst_813_, lean_object* v_inst_814_, lean_object* v_m_815_, lean_object* v_k_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = l_Lean_DeclKeyedMap_erase___redArg(v_inst_811_, v_inst_812_, v_inst_813_, v_inst_814_, v_m_815_, v_k_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg___lam__0(lean_object* v_inst_818_, lean_object* v_f_819_, lean_object* v_added_820_, lean_object* v_b_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_818_, v_f_819_, v_added_820_, v_b_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg___lam__1(lean_object* v_inst_823_, lean_object* v_inst_824_, lean_object* v_removed_825_, lean_object* v_added_826_, lean_object* v_f_827_, lean_object* v_toPure_828_, lean_object* v_b_829_, lean_object* v_k_830_, lean_object* v_v_831_){
_start:
{
uint8_t v___x_832_; 
lean_inc(v_k_830_);
lean_inc_ref(v_inst_824_);
lean_inc_ref(v_inst_823_);
v___x_832_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_823_, v_inst_824_, v_removed_825_, v_k_830_);
if (v___x_832_ == 0)
{
uint8_t v___x_833_; 
lean_inc(v_k_830_);
v___x_833_ = l_Lean_PersistentHashMap_contains___redArg(v_inst_823_, v_inst_824_, v_added_826_, v_k_830_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; 
lean_dec(v_toPure_828_);
v___x_834_ = lean_apply_3(v_f_827_, v_b_829_, v_k_830_, v_v_831_);
return v___x_834_;
}
else
{
lean_object* v___x_835_; 
lean_dec(v_v_831_);
lean_dec(v_k_830_);
lean_dec(v_f_827_);
v___x_835_ = lean_apply_2(v_toPure_828_, lean_box(0), v_b_829_);
return v___x_835_;
}
}
else
{
lean_object* v___x_836_; 
lean_dec(v_v_831_);
lean_dec(v_k_830_);
lean_dec(v_f_827_);
lean_dec_ref(v_added_826_);
lean_dec_ref(v_inst_824_);
lean_dec_ref(v_inst_823_);
v___x_836_ = lean_apply_2(v_toPure_828_, lean_box(0), v_b_829_);
return v___x_836_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM___redArg(lean_object* v_inst_837_, lean_object* v_inst_838_, lean_object* v_inst_839_, lean_object* v_inst_840_, lean_object* v_f_841_, lean_object* v_init_842_, lean_object* v_d_843_){
_start:
{
lean_object* v_toApplicative_844_; lean_object* v_toBind_845_; lean_object* v_toPure_846_; lean_object* v_imported_847_; lean_object* v_removed_848_; lean_object* v_added_849_; lean_object* v___f_850_; lean_object* v___f_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v_toApplicative_844_ = lean_ctor_get(v_inst_840_, 0);
v_toBind_845_ = lean_ctor_get(v_inst_840_, 1);
lean_inc(v_toBind_845_);
v_toPure_846_ = lean_ctor_get(v_toApplicative_844_, 1);
v_imported_847_ = lean_ctor_get(v_d_843_, 0);
lean_inc_ref(v_imported_847_);
v_removed_848_ = lean_ctor_get(v_d_843_, 1);
lean_inc_ref(v_removed_848_);
v_added_849_ = lean_ctor_get(v_d_843_, 2);
lean_inc_ref_n(v_added_849_, 2);
lean_dec_ref(v_d_843_);
lean_inc(v_f_841_);
lean_inc_ref(v_inst_840_);
v___f_850_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_foldM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_850_, 0, v_inst_840_);
lean_closure_set(v___f_850_, 1, v_f_841_);
lean_closure_set(v___f_850_, 2, v_added_849_);
lean_inc(v_toPure_846_);
lean_inc_ref(v_inst_838_);
lean_inc_ref(v_inst_837_);
v___f_851_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_foldM___redArg___lam__1), 9, 6);
lean_closure_set(v___f_851_, 0, v_inst_837_);
lean_closure_set(v___f_851_, 1, v_inst_838_);
lean_closure_set(v___f_851_, 2, v_removed_848_);
lean_closure_set(v___f_851_, 3, v_added_849_);
lean_closure_set(v___f_851_, 4, v_f_841_);
lean_closure_set(v___f_851_, 5, v_toPure_846_);
v___x_852_ = l_Lean_ImportedDeclKeyedMap_foldM___redArg(v_inst_837_, v_inst_838_, v_inst_839_, v_inst_840_, v___f_851_, v_init_842_, v_imported_847_);
v___x_853_ = lean_apply_4(v_toBind_845_, lean_box(0), lean_box(0), v___x_852_, v___f_850_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_foldM(lean_object* v_00_u03ba_854_, lean_object* v_00_u03b1_855_, lean_object* v_inst_856_, lean_object* v_inst_857_, lean_object* v_inst_858_, lean_object* v_m_859_, lean_object* v_00_u03b2_860_, lean_object* v_inst_861_, lean_object* v_f_862_, lean_object* v_init_863_, lean_object* v_d_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_856_, v_inst_857_, v_inst_858_, v_inst_861_, v_f_862_, v_init_863_, v_d_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold___redArg___lam__0(lean_object* v_f_866_, lean_object* v_x1_867_, lean_object* v_x2_868_, lean_object* v_x3_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = lean_apply_3(v_f_866_, v_x1_867_, v_x2_868_, v_x3_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold___redArg(lean_object* v_inst_871_, lean_object* v_inst_872_, lean_object* v_inst_873_, lean_object* v_f_874_, lean_object* v_init_875_, lean_object* v_d_876_){
_start:
{
lean_object* v___f_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v___f_877_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_877_, 0, v_f_874_);
v___x_878_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___x_879_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_871_, v_inst_872_, v_inst_873_, v___x_878_, v___f_877_, v_init_875_, v_d_876_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_fold(lean_object* v_00_u03ba_880_, lean_object* v_00_u03b1_881_, lean_object* v_inst_882_, lean_object* v_inst_883_, lean_object* v_inst_884_, lean_object* v_00_u03b2_885_, lean_object* v_f_886_, lean_object* v_init_887_, lean_object* v_d_888_){
_start:
{
lean_object* v___f_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___f_889_ = lean_alloc_closure((void*)(l_Lean_DeclKeyedMap_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_889_, 0, v_f_886_);
v___x_890_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___x_891_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_882_, v_inst_883_, v_inst_884_, v___x_890_, v___f_889_, v_init_887_, v_d_888_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList___redArg___lam__0(lean_object* v_x1_892_, lean_object* v_x2_893_, lean_object* v_x3_894_){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; 
v___x_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_895_, 0, v_x2_893_);
lean_ctor_set(v___x_895_, 1, v_x3_894_);
v___x_896_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_895_);
lean_ctor_set(v___x_896_, 1, v_x1_892_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList___redArg(lean_object* v_inst_898_, lean_object* v_inst_899_, lean_object* v_inst_900_, lean_object* v_d_901_){
_start:
{
lean_object* v___f_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___f_902_ = ((lean_object*)(l_Lean_DeclKeyedMap_toList___redArg___closed__0));
v___x_903_ = lean_box(0);
v___x_904_ = ((lean_object*)(l_Lean_ImportedDeclKeyedMap_sortOwned___redArg___closed__10));
v___x_905_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_898_, v_inst_899_, v_inst_900_, v___x_904_, v___f_902_, v___x_903_, v_d_901_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_toList(lean_object* v_00_u03ba_906_, lean_object* v_00_u03b1_907_, lean_object* v_inst_908_, lean_object* v_inst_909_, lean_object* v_inst_910_, lean_object* v_d_911_){
_start:
{
lean_object* v___x_912_; 
v___x_912_ = l_Lean_DeclKeyedMap_toList___redArg(v_inst_908_, v_inst_909_, v_inst_910_, v_d_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0(lean_object* v_x_915_, lean_object* v_x_916_, lean_object* v_x_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = ((lean_object*)(l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___closed__0));
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0___boxed(lean_object* v_x_919_, lean_object* v_x_920_, lean_object* v_x_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l_Lean_DeclKeyedMap_isEmpty___redArg___lam__0(v_x_919_, v_x_920_, v_x_921_);
lean_dec(v_x_921_);
lean_dec(v_x_920_);
return v_res_922_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_isEmpty___redArg(lean_object* v_inst_943_, lean_object* v_inst_944_, lean_object* v_inst_945_, lean_object* v_d_946_){
_start:
{
lean_object* v___f_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; 
v___f_947_ = ((lean_object*)(l_Lean_DeclKeyedMap_isEmpty___redArg___closed__0));
v___x_948_ = ((lean_object*)(l_Lean_DeclKeyedMap_isEmpty___redArg___closed__10));
v___x_949_ = lean_box(0);
v___x_950_ = l_Lean_DeclKeyedMap_foldM___redArg(v_inst_943_, v_inst_944_, v_inst_945_, v___x_948_, v___f_947_, v___x_949_, v_d_946_);
if (lean_obj_tag(v___x_950_) == 1)
{
uint8_t v___x_951_; 
lean_dec_ref_known(v___x_950_, 1);
v___x_951_ = 1;
return v___x_951_;
}
else
{
uint8_t v___x_952_; 
lean_dec(v___x_950_);
v___x_952_ = 0;
return v___x_952_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___redArg___boxed(lean_object* v_inst_953_, lean_object* v_inst_954_, lean_object* v_inst_955_, lean_object* v_d_956_){
_start:
{
uint8_t v_res_957_; lean_object* v_r_958_; 
v_res_957_ = l_Lean_DeclKeyedMap_isEmpty___redArg(v_inst_953_, v_inst_954_, v_inst_955_, v_d_956_);
v_r_958_ = lean_box(v_res_957_);
return v_r_958_;
}
}
LEAN_EXPORT uint8_t l_Lean_DeclKeyedMap_isEmpty(lean_object* v_00_u03ba_959_, lean_object* v_00_u03b1_960_, lean_object* v_inst_961_, lean_object* v_inst_962_, lean_object* v_inst_963_, lean_object* v_d_964_){
_start:
{
uint8_t v___x_965_; 
v___x_965_ = l_Lean_DeclKeyedMap_isEmpty___redArg(v_inst_961_, v_inst_962_, v_inst_963_, v_d_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_Lean_DeclKeyedMap_isEmpty___boxed(lean_object* v_00_u03ba_966_, lean_object* v_00_u03b1_967_, lean_object* v_inst_968_, lean_object* v_inst_969_, lean_object* v_inst_970_, lean_object* v_d_971_){
_start:
{
uint8_t v_res_972_; lean_object* v_r_973_; 
v_res_972_ = l_Lean_DeclKeyedMap_isEmpty(v_00_u03ba_966_, v_00_u03b1_967_, v_inst_968_, v_inst_969_, v_inst_970_, v_d_971_);
v_r_973_ = lean_box(v_res_972_);
return v_r_973_;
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
