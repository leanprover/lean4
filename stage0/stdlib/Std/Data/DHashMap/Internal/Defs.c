// Lean compiler output
// Module: Std.Data.DHashMap.Internal.Defs
// Imports: public import Init.Data.Array.Lemmas public import Std.Data.DHashMap.RawDef public import Std.Data.Internal.List.Defs public import Std.Data.DHashMap.Internal.Index public import Init.Data.Nat.Power2.Basic import Init.Data.Nat.Power2.Lemmas import Init.Data.List.Impl import Init.Omega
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
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_length___redArg(lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getEntry_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_Std_DHashMap_Internal_AssocList_contains___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_replace___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getCastD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filterMap_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getEntry_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getCast_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getKey___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_erase___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getCast___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_toList___redArg(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getEntry___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getEntryD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_Const_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_map_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_numBucketsForCapacity(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_numBucketsForCapacity___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_toListModel___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_toListModel___redArg___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_toListModel___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_toListModel___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_toListModel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__0_value;
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__1_value;
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__2_value;
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__3 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__3_value;
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__4 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__4_value;
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__5 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__5_value;
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__6 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__6_value;
static const lean_ctor_object l_Std_DHashMap_Internal_computeSize___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__0_value),((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__1_value)}};
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__7 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__7_value;
static const lean_ctor_object l_Std_DHashMap_Internal_computeSize___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__7_value),((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__2_value),((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__3_value),((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__4_value),((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__5_value)}};
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__8 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__8_value;
static const lean_ctor_object l_Std_DHashMap_Internal_computeSize___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__8_value),((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__6_value)}};
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__9 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__9_value;
static const lean_closure_object l_Std_DHashMap_Internal_computeSize___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DHashMap_Internal_computeSize___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_DHashMap_Internal_computeSize___redArg___closed__10 = (const lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__10_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_reinsertAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_reinsertAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expandIfNecessary___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expandIfNecessary(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expandIfNecessary___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_modify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_alter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsertIfNew(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getThenInsertIfNew_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getThenInsertIfNew_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filterMap___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filterMap___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filterMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_map___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__0;
static lean_once_cell_t l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_DHashMap_Internal_Raw_u2080_union___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_DHashMap_Raw_instForInSigmaOfMonad___redArg___lam__2, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Std_DHashMap_Internal_computeSize___redArg___closed__9_value)} };
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_union___redArg___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_union___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_inter___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___closed__0_value;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_diff___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_diff___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_diff___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_diff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_Const_beq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getThenInsertIfNew_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getThenInsertIfNew_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_numBucketsForCapacity(lean_object* v_capacity_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_2_ = lean_unsigned_to_nat(4u);
v___x_3_ = lean_nat_mul(v_capacity_1_, v___x_2_);
v___x_4_ = lean_unsigned_to_nat(3u);
v___x_5_ = lean_nat_div(v___x_3_, v___x_4_);
lean_dec(v___x_3_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_numBucketsForCapacity___boxed(lean_object* v_capacity_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_numBucketsForCapacity(v_capacity_6_);
lean_dec(v_capacity_6_);
return v_res_7_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___redArg(lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
if (!lean_is_scalar(v_a_8_))
{
lean_object* v_head_11_; lean_object* v_tail_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v_head_11_ = lean_ctor_get(v_a_8_, 0);
v_tail_12_ = lean_ctor_get(v_a_8_, 1);
v___x_13_ = l_Std_DHashMap_Internal_AssocList_toList___redArg(v_head_11_);
v___x_14_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_9_, v___x_13_);
v_a_8_ = v_tail_12_;
v_a_9_ = v___x_14_;
goto _start;
}
else
{
lean_object* v___x_10_; 
v___x_10_ = lean_array_to_list(v_a_9_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___redArg___boxed(lean_object* v_a_16_, lean_object* v_a_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___redArg(v_a_16_, v_a_17_);
lean_dec(v_a_16_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_toListModel___redArg(lean_object* v_buckets_21_){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_22_ = lean_array_to_list(v_buckets_21_);
v___x_23_ = ((lean_object*)(l_Std_DHashMap_Internal_toListModel___redArg___closed__0));
v___x_24_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___redArg(v___x_22_, v___x_23_);
lean_dec(v___x_22_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_toListModel(lean_object* v_00_u03b1_25_, lean_object* v_00_u03b2_26_, lean_object* v_buckets_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Std_DHashMap_Internal_toListModel___redArg(v_buckets_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0(lean_object* v_00_u03b1_29_, lean_object* v_00_u03b2_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___redArg(v_a_31_, v_a_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0___boxed(lean_object* v_00_u03b1_34_, lean_object* v_00_u03b2_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
v_res_38_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Std_DHashMap_Internal_toListModel_spec__0(v_00_u03b1_34_, v_00_u03b2_35_, v_a_36_, v_a_37_);
lean_dec(v_a_36_);
return v_res_38_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize___redArg___lam__0(lean_object* v_x1_39_, lean_object* v_x2_40_){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = l_Std_DHashMap_Internal_AssocList_length___redArg(v_x2_40_);
v___x_42_ = lean_nat_add(v_x1_39_, v___x_41_);
lean_dec(v___x_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize___redArg___lam__0___boxed(lean_object* v_x1_43_, lean_object* v_x2_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l_Std_DHashMap_Internal_computeSize___redArg___lam__0(v_x1_43_, v_x2_44_);
lean_dec(v_x2_44_);
lean_dec(v_x1_43_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize___redArg(lean_object* v_buckets_66_){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; uint8_t v___x_70_; 
v___x_67_ = lean_unsigned_to_nat(0u);
v___x_68_ = lean_array_get_size(v_buckets_66_);
v___x_69_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v___x_70_ = lean_nat_dec_lt(v___x_67_, v___x_68_);
if (v___x_70_ == 0)
{
lean_dec_ref(v_buckets_66_);
return v___x_67_;
}
else
{
lean_object* v___f_71_; size_t v___x_72_; size_t v___x_73_; lean_object* v___x_74_; 
v___f_71_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__10));
v___x_72_ = ((size_t)0ULL);
v___x_73_ = lean_usize_of_nat(v___x_68_);
v___x_74_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_69_, v___f_71_, v_buckets_66_, v___x_72_, v___x_73_, v___x_67_);
return v___x_74_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_computeSize(lean_object* v_00_u03b1_75_, lean_object* v_00_u03b2_76_, lean_object* v_buckets_77_){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_78_ = lean_unsigned_to_nat(0u);
v___x_79_ = lean_array_get_size(v_buckets_77_);
v___x_80_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v___x_81_ = lean_nat_dec_lt(v___x_78_, v___x_79_);
if (v___x_81_ == 0)
{
lean_dec_ref(v_buckets_77_);
return v___x_78_;
}
else
{
lean_object* v___f_82_; size_t v___x_83_; size_t v___x_84_; lean_object* v___x_85_; 
v___f_82_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__10));
v___x_83_ = ((size_t)0ULL);
v___x_84_ = lean_usize_of_nat(v___x_79_);
v___x_85_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_80_, v___f_82_, v_buckets_77_, v___x_83_, v___x_84_, v___x_78_);
return v___x_85_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity___redArg(lean_object* v_capacity_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = lean_unsigned_to_nat(4u);
v___x_89_ = lean_nat_mul(v_capacity_86_, v___x_88_);
v___x_90_ = lean_unsigned_to_nat(3u);
v___x_91_ = lean_nat_div(v___x_89_, v___x_90_);
lean_dec(v___x_89_);
v___x_92_ = l_Nat_nextPowerOfTwo(v___x_91_);
lean_dec(v___x_91_);
v___x_93_ = lean_box(0);
v___x_94_ = lean_mk_array(v___x_92_, v___x_93_);
v___x_95_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_95_, 0, v___x_87_);
lean_ctor_set(v___x_95_, 1, v___x_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity___redArg___boxed(lean_object* v_capacity_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity___redArg(v_capacity_96_);
lean_dec(v_capacity_96_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity(lean_object* v_00_u03b1_98_, lean_object* v_00_u03b2_99_, lean_object* v_capacity_100_){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_101_ = lean_unsigned_to_nat(0u);
v___x_102_ = lean_unsigned_to_nat(4u);
v___x_103_ = lean_nat_mul(v_capacity_100_, v___x_102_);
v___x_104_ = lean_unsigned_to_nat(3u);
v___x_105_ = lean_nat_div(v___x_103_, v___x_104_);
lean_dec(v___x_103_);
v___x_106_ = l_Nat_nextPowerOfTwo(v___x_105_);
lean_dec(v___x_105_);
v___x_107_ = lean_box(0);
v___x_108_ = lean_mk_array(v___x_106_, v___x_107_);
v___x_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_101_);
lean_ctor_set(v___x_109_, 1, v___x_108_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity___boxed(lean_object* v_00_u03b1_110_, lean_object* v_00_u03b2_111_, lean_object* v_capacity_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_Std_DHashMap_Internal_Raw_u2080_emptyWithCapacity(v_00_u03b1_110_, v_00_u03b2_111_, v_capacity_112_);
lean_dec(v_capacity_112_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_reinsertAux___redArg(lean_object* v_hash_114_, lean_object* v_data_115_, lean_object* v_a_116_, lean_object* v_b_117_){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; uint64_t v___x_120_; uint64_t v___x_121_; uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v_fold_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_118_ = lean_array_get_size(v_data_115_);
lean_inc(v_a_116_);
v___x_119_ = lean_apply_1(v_hash_114_, v_a_116_);
v___x_120_ = 32ULL;
v___x_121_ = lean_unbox_uint64(v___x_119_);
v___x_122_ = lean_uint64_shift_right(v___x_121_, v___x_120_);
v___x_123_ = lean_unbox_uint64(v___x_119_);
lean_dec_ref(v___x_119_);
v_fold_124_ = lean_uint64_xor(v___x_123_, v___x_122_);
v___x_125_ = 16ULL;
v___x_126_ = lean_uint64_shift_right(v_fold_124_, v___x_125_);
v___x_127_ = lean_uint64_xor(v_fold_124_, v___x_126_);
v___x_128_ = lean_uint64_to_usize(v___x_127_);
v___x_129_ = lean_usize_of_nat(v___x_118_);
v___x_130_ = ((size_t)1ULL);
v___x_131_ = lean_usize_sub(v___x_129_, v___x_130_);
v___x_132_ = lean_usize_land(v___x_128_, v___x_131_);
v___x_133_ = lean_array_uget_borrowed(v_data_115_, v___x_132_);
lean_inc(v___x_133_);
v___x_134_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_134_, 0, v_a_116_);
lean_ctor_set(v___x_134_, 1, v_b_117_);
lean_ctor_set(v___x_134_, 2, v___x_133_);
v___x_135_ = lean_array_uset(v_data_115_, v___x_132_, v___x_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_reinsertAux(lean_object* v_00_u03b1_136_, lean_object* v_00_u03b2_137_, lean_object* v_hash_138_, lean_object* v_data_139_, lean_object* v_a_140_, lean_object* v_b_141_){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; uint64_t v___x_144_; uint64_t v___x_145_; uint64_t v___x_146_; uint64_t v___x_147_; uint64_t v_fold_148_; uint64_t v___x_149_; uint64_t v___x_150_; uint64_t v___x_151_; size_t v___x_152_; size_t v___x_153_; size_t v___x_154_; size_t v___x_155_; size_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_142_ = lean_array_get_size(v_data_139_);
lean_inc(v_a_140_);
v___x_143_ = lean_apply_1(v_hash_138_, v_a_140_);
v___x_144_ = 32ULL;
v___x_145_ = lean_unbox_uint64(v___x_143_);
v___x_146_ = lean_uint64_shift_right(v___x_145_, v___x_144_);
v___x_147_ = lean_unbox_uint64(v___x_143_);
lean_dec_ref(v___x_143_);
v_fold_148_ = lean_uint64_xor(v___x_147_, v___x_146_);
v___x_149_ = 16ULL;
v___x_150_ = lean_uint64_shift_right(v_fold_148_, v___x_149_);
v___x_151_ = lean_uint64_xor(v_fold_148_, v___x_150_);
v___x_152_ = lean_uint64_to_usize(v___x_151_);
v___x_153_ = lean_usize_of_nat(v___x_142_);
v___x_154_ = ((size_t)1ULL);
v___x_155_ = lean_usize_sub(v___x_153_, v___x_154_);
v___x_156_ = lean_usize_land(v___x_152_, v___x_155_);
v___x_157_ = lean_array_uget_borrowed(v_data_139_, v___x_156_);
lean_inc(v___x_157_);
v___x_158_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_158_, 0, v_a_140_);
lean_ctor_set(v___x_158_, 1, v_b_141_);
lean_ctor_set(v___x_158_, 2, v___x_157_);
v___x_159_ = lean_array_uset(v_data_139_, v___x_156_, v___x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___redArg___lam__0(lean_object* v_inst_160_, lean_object* v_x1_161_, lean_object* v_x2_162_, lean_object* v_x3_163_){
_start:
{
lean_object* v___x_164_; lean_object* v___x_165_; uint64_t v___x_166_; uint64_t v___x_167_; uint64_t v___x_168_; uint64_t v___x_169_; uint64_t v_fold_170_; uint64_t v___x_171_; uint64_t v___x_172_; uint64_t v___x_173_; size_t v___x_174_; size_t v___x_175_; size_t v___x_176_; size_t v___x_177_; size_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_164_ = lean_array_get_size(v_x1_161_);
lean_inc(v_x2_162_);
v___x_165_ = lean_apply_1(v_inst_160_, v_x2_162_);
v___x_166_ = 32ULL;
v___x_167_ = lean_unbox_uint64(v___x_165_);
v___x_168_ = lean_uint64_shift_right(v___x_167_, v___x_166_);
v___x_169_ = lean_unbox_uint64(v___x_165_);
lean_dec_ref(v___x_165_);
v_fold_170_ = lean_uint64_xor(v___x_169_, v___x_168_);
v___x_171_ = 16ULL;
v___x_172_ = lean_uint64_shift_right(v_fold_170_, v___x_171_);
v___x_173_ = lean_uint64_xor(v_fold_170_, v___x_172_);
v___x_174_ = lean_uint64_to_usize(v___x_173_);
v___x_175_ = lean_usize_of_nat(v___x_164_);
v___x_176_ = ((size_t)1ULL);
v___x_177_ = lean_usize_sub(v___x_175_, v___x_176_);
v___x_178_ = lean_usize_land(v___x_174_, v___x_177_);
v___x_179_ = lean_array_uget_borrowed(v_x1_161_, v___x_178_);
lean_inc(v___x_179_);
v___x_180_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_180_, 0, v_x2_162_);
lean_ctor_set(v___x_180_, 1, v_x3_163_);
lean_ctor_set(v___x_180_, 2, v___x_179_);
v___x_181_ = lean_array_uset(v_x1_161_, v___x_178_, v___x_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___redArg(lean_object* v_inst_182_, lean_object* v_i_183_, lean_object* v_source_184_, lean_object* v_target_185_){
_start:
{
lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_186_ = lean_array_get_size(v_source_184_);
v___x_187_ = lean_nat_dec_lt(v_i_183_, v___x_186_);
if (v___x_187_ == 0)
{
lean_dec_ref(v_source_184_);
lean_dec(v_i_183_);
lean_dec_ref(v_inst_182_);
return v_target_185_;
}
else
{
lean_object* v___f_188_; lean_object* v_xs_189_; lean_object* v_es_190_; lean_object* v___x_191_; lean_object* v_source_192_; lean_object* v___x_193_; lean_object* v_target_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
lean_inc_ref(v_inst_182_);
v___f_188_ = lean_alloc_closure((void*)(l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___redArg___lam__0), 4, 1);
lean_closure_set(v___f_188_, 0, v_inst_182_);
v_xs_189_ = lean_ensure_exclusive_array(v_source_184_);
v_es_190_ = lean_array_fget_borrowed(v_xs_189_, v_i_183_);
v___x_191_ = lean_box(0);
v_source_192_ = lean_array_fset_exclusive_no_dec(v_xs_189_, v_i_183_, v___x_191_);
v___x_193_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v_target_194_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_193_, v___f_188_, v_target_185_, v_es_190_);
v___x_195_ = lean_unsigned_to_nat(1u);
v___x_196_ = lean_nat_add(v_i_183_, v___x_195_);
lean_dec(v_i_183_);
v_i_183_ = v___x_196_;
v_source_184_ = v_source_192_;
v_target_185_ = v_target_194_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go(lean_object* v_00_u03b1_198_, lean_object* v_00_u03b2_199_, lean_object* v_inst_200_, lean_object* v_i_201_, lean_object* v_source_202_, lean_object* v_target_203_){
_start:
{
lean_object* v___x_204_; 
v___x_204_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___redArg(v_inst_200_, v_i_201_, v_source_202_, v_target_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(lean_object* v_inst_205_, lean_object* v_data_206_){
_start:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v_nbuckets_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_207_ = lean_array_get_size(v_data_206_);
v___x_208_ = lean_unsigned_to_nat(2u);
v_nbuckets_209_ = lean_nat_mul(v___x_207_, v___x_208_);
v___x_210_ = lean_unsigned_to_nat(0u);
v___x_211_ = lean_box(0);
v___x_212_ = lean_mk_array(v_nbuckets_209_, v___x_211_);
v___x_213_ = lean_array_propagate_mark(v_data_206_, v___x_212_);
v___x_214_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___redArg(v_inst_205_, v___x_210_, v_data_206_, v___x_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand(lean_object* v_00_u03b1_215_, lean_object* v_00_u03b2_216_, lean_object* v_inst_217_, lean_object* v_data_218_){
_start:
{
lean_object* v___x_219_; 
v___x_219_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_217_, v_data_218_);
return v___x_219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expandIfNecessary___redArg(lean_object* v_inst_220_, lean_object* v_m_221_){
_start:
{
lean_object* v_size_222_; lean_object* v_buckets_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; 
v_size_222_ = lean_ctor_get(v_m_221_, 0);
v_buckets_223_ = lean_ctor_get(v_m_221_, 1);
v___x_224_ = lean_unsigned_to_nat(4u);
v___x_225_ = lean_nat_mul(v_size_222_, v___x_224_);
v___x_226_ = lean_unsigned_to_nat(3u);
v___x_227_ = lean_nat_div(v___x_225_, v___x_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_array_get_size(v_buckets_223_);
v___x_229_ = lean_nat_dec_le(v___x_227_, v___x_228_);
lean_dec(v___x_227_);
if (v___x_229_ == 0)
{
lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_237_; 
lean_inc_ref(v_buckets_223_);
lean_inc(v_size_222_);
v_isSharedCheck_237_ = !lean_is_exclusive(v_m_221_);
if (v_isSharedCheck_237_ == 0)
{
lean_object* v_unused_238_; lean_object* v_unused_239_; 
v_unused_238_ = lean_ctor_get(v_m_221_, 1);
lean_dec(v_unused_238_);
v_unused_239_ = lean_ctor_get(v_m_221_, 0);
lean_dec(v_unused_239_);
v___x_231_ = v_m_221_;
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
else
{
lean_dec(v_m_221_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v_val_233_; lean_object* v___x_235_; 
v_val_233_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_220_, v_buckets_223_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 1, v_val_233_);
v___x_235_ = v___x_231_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_size_222_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_val_233_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
}
else
{
lean_dec_ref(v_inst_220_);
return v_m_221_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expandIfNecessary(lean_object* v_00_u03b1_240_, lean_object* v_00_u03b2_241_, lean_object* v_inst_242_, lean_object* v_inst_243_, lean_object* v_m_244_){
_start:
{
lean_object* v_size_245_; lean_object* v_buckets_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v_size_245_ = lean_ctor_get(v_m_244_, 0);
v_buckets_246_ = lean_ctor_get(v_m_244_, 1);
v___x_247_ = lean_unsigned_to_nat(4u);
v___x_248_ = lean_nat_mul(v_size_245_, v___x_247_);
v___x_249_ = lean_unsigned_to_nat(3u);
v___x_250_ = lean_nat_div(v___x_248_, v___x_249_);
lean_dec(v___x_248_);
v___x_251_ = lean_array_get_size(v_buckets_246_);
v___x_252_ = lean_nat_dec_le(v___x_250_, v___x_251_);
lean_dec(v___x_250_);
if (v___x_252_ == 0)
{
lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_260_; 
lean_inc_ref(v_buckets_246_);
lean_inc(v_size_245_);
v_isSharedCheck_260_ = !lean_is_exclusive(v_m_244_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; lean_object* v_unused_262_; 
v_unused_261_ = lean_ctor_get(v_m_244_, 1);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_m_244_, 0);
lean_dec(v_unused_262_);
v___x_254_ = v_m_244_;
v_isShared_255_ = v_isSharedCheck_260_;
goto v_resetjp_253_;
}
else
{
lean_dec(v_m_244_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_260_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v_val_256_; lean_object* v___x_258_; 
v_val_256_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_243_, v_buckets_246_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 1, v_val_256_);
v___x_258_ = v___x_254_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_size_245_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_val_256_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
else
{
lean_dec_ref(v_inst_243_);
return v_m_244_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expandIfNecessary___boxed(lean_object* v_00_u03b1_263_, lean_object* v_00_u03b2_264_, lean_object* v_inst_265_, lean_object* v_inst_266_, lean_object* v_m_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Std_DHashMap_Internal_Raw_u2080_expandIfNecessary(v_00_u03b1_263_, v_00_u03b2_264_, v_inst_265_, v_inst_266_, v_m_267_);
lean_dec_ref(v_inst_265_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object* v_inst_269_, lean_object* v_inst_270_, lean_object* v_m_271_, lean_object* v_a_272_, lean_object* v_b_273_){
_start:
{
lean_object* v_size_274_; lean_object* v_buckets_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_320_; 
v_size_274_ = lean_ctor_get(v_m_271_, 0);
v_buckets_275_ = lean_ctor_get(v_m_271_, 1);
v_isSharedCheck_320_ = !lean_is_exclusive(v_m_271_);
if (v_isSharedCheck_320_ == 0)
{
v___x_277_ = v_m_271_;
v_isShared_278_ = v_isSharedCheck_320_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_buckets_275_);
lean_inc(v_size_274_);
lean_dec(v_m_271_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_320_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_279_; lean_object* v___x_280_; uint64_t v___x_281_; uint64_t v___x_282_; uint64_t v___x_283_; uint64_t v___x_284_; uint64_t v_fold_285_; uint64_t v___x_286_; uint64_t v___x_287_; uint64_t v___x_288_; size_t v___x_289_; size_t v___x_290_; size_t v___x_291_; size_t v___x_292_; size_t v___x_293_; lean_object* v_bkt_294_; uint8_t v___x_295_; 
v___x_279_ = lean_array_get_size(v_buckets_275_);
lean_inc_ref(v_inst_270_);
lean_inc_n(v_a_272_, 2);
v___x_280_ = lean_apply_1(v_inst_270_, v_a_272_);
v___x_281_ = 32ULL;
v___x_282_ = lean_unbox_uint64(v___x_280_);
v___x_283_ = lean_uint64_shift_right(v___x_282_, v___x_281_);
v___x_284_ = lean_unbox_uint64(v___x_280_);
lean_dec_ref(v___x_280_);
v_fold_285_ = lean_uint64_xor(v___x_284_, v___x_283_);
v___x_286_ = 16ULL;
v___x_287_ = lean_uint64_shift_right(v_fold_285_, v___x_286_);
v___x_288_ = lean_uint64_xor(v_fold_285_, v___x_287_);
v___x_289_ = lean_uint64_to_usize(v___x_288_);
v___x_290_ = lean_usize_of_nat(v___x_279_);
v___x_291_ = ((size_t)1ULL);
v___x_292_ = lean_usize_sub(v___x_290_, v___x_291_);
v___x_293_ = lean_usize_land(v___x_289_, v___x_292_);
v_bkt_294_ = lean_array_uget_borrowed(v_buckets_275_, v___x_293_);
lean_inc(v_bkt_294_);
lean_inc_ref(v_inst_269_);
v___x_295_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_269_, v_a_272_, v_bkt_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v_size_x27_297_; lean_object* v___x_298_; lean_object* v_buckets_x27_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
lean_dec_ref(v_inst_269_);
v___x_296_ = lean_unsigned_to_nat(1u);
v_size_x27_297_ = lean_nat_add(v_size_274_, v___x_296_);
lean_dec(v_size_274_);
lean_inc(v_bkt_294_);
v___x_298_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_298_, 0, v_a_272_);
lean_ctor_set(v___x_298_, 1, v_b_273_);
lean_ctor_set(v___x_298_, 2, v_bkt_294_);
v_buckets_x27_299_ = lean_array_uset(v_buckets_275_, v___x_293_, v___x_298_);
v___x_300_ = lean_unsigned_to_nat(4u);
v___x_301_ = lean_nat_mul(v_size_x27_297_, v___x_300_);
v___x_302_ = lean_unsigned_to_nat(3u);
v___x_303_ = lean_nat_div(v___x_301_, v___x_302_);
lean_dec(v___x_301_);
v___x_304_ = lean_array_get_size(v_buckets_x27_299_);
v___x_305_ = lean_nat_dec_le(v___x_303_, v___x_304_);
lean_dec(v___x_303_);
if (v___x_305_ == 0)
{
lean_object* v_val_306_; lean_object* v___x_308_; 
v_val_306_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_270_, v_buckets_x27_299_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v_val_306_);
lean_ctor_set(v___x_277_, 0, v_size_x27_297_);
v___x_308_ = v___x_277_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_size_x27_297_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_val_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
else
{
lean_object* v___x_311_; 
lean_dec_ref(v_inst_270_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v_buckets_x27_299_);
lean_ctor_set(v___x_277_, 0, v_size_x27_297_);
v___x_311_ = v___x_277_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v_size_x27_297_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_buckets_x27_299_);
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
lean_object* v___x_313_; lean_object* v_buckets_x27_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
lean_inc(v_bkt_294_);
lean_dec_ref(v_inst_270_);
v___x_313_ = lean_box(0);
v_buckets_x27_314_ = lean_array_uset(v_buckets_275_, v___x_293_, v___x_313_);
v___x_315_ = l_Std_DHashMap_Internal_AssocList_replace___redArg(v_inst_269_, v_a_272_, v_b_273_, v_bkt_294_);
v___x_316_ = lean_array_uset(v_buckets_x27_314_, v___x_293_, v___x_315_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v___x_316_);
v___x_318_ = v___x_277_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_size_274_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v___x_316_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert(lean_object* v_00_u03b1_321_, lean_object* v_00_u03b2_322_, lean_object* v_inst_323_, lean_object* v_inst_324_, lean_object* v_m_325_, lean_object* v_a_326_, lean_object* v_b_327_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_323_, v_inst_324_, v_m_325_, v_a_326_, v_b_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_modify___redArg(lean_object* v_inst_329_, lean_object* v_inst_330_, lean_object* v_m_331_, lean_object* v_a_332_, lean_object* v_f_333_){
_start:
{
lean_object* v_size_334_; lean_object* v_buckets_335_; lean_object* v___x_336_; lean_object* v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; uint64_t v___x_340_; uint64_t v___x_341_; uint64_t v_fold_342_; uint64_t v___x_343_; uint64_t v___x_344_; uint64_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; size_t v___x_349_; size_t v___x_350_; lean_object* v_bucket_351_; uint8_t v___x_352_; 
v_size_334_ = lean_ctor_get(v_m_331_, 0);
v_buckets_335_ = lean_ctor_get(v_m_331_, 1);
v___x_336_ = lean_array_get_size(v_buckets_335_);
lean_inc_n(v_a_332_, 2);
v___x_337_ = lean_apply_1(v_inst_330_, v_a_332_);
v___x_338_ = 32ULL;
v___x_339_ = lean_unbox_uint64(v___x_337_);
v___x_340_ = lean_uint64_shift_right(v___x_339_, v___x_338_);
v___x_341_ = lean_unbox_uint64(v___x_337_);
lean_dec_ref(v___x_337_);
v_fold_342_ = lean_uint64_xor(v___x_341_, v___x_340_);
v___x_343_ = 16ULL;
v___x_344_ = lean_uint64_shift_right(v_fold_342_, v___x_343_);
v___x_345_ = lean_uint64_xor(v_fold_342_, v___x_344_);
v___x_346_ = lean_uint64_to_usize(v___x_345_);
v___x_347_ = lean_usize_of_nat(v___x_336_);
v___x_348_ = ((size_t)1ULL);
v___x_349_ = lean_usize_sub(v___x_347_, v___x_348_);
v___x_350_ = lean_usize_land(v___x_346_, v___x_349_);
v_bucket_351_ = lean_array_uget_borrowed(v_buckets_335_, v___x_350_);
lean_inc(v_bucket_351_);
lean_inc_ref(v_inst_329_);
v___x_352_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_329_, v_a_332_, v_bucket_351_);
if (v___x_352_ == 0)
{
lean_dec(v_f_333_);
lean_dec(v_a_332_);
lean_dec_ref(v_inst_329_);
return v_m_331_;
}
else
{
lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_363_; 
lean_inc(v_bucket_351_);
lean_inc_ref(v_buckets_335_);
lean_inc(v_size_334_);
v_isSharedCheck_363_ = !lean_is_exclusive(v_m_331_);
if (v_isSharedCheck_363_ == 0)
{
lean_object* v_unused_364_; lean_object* v_unused_365_; 
v_unused_364_ = lean_ctor_get(v_m_331_, 1);
lean_dec(v_unused_364_);
v_unused_365_ = lean_ctor_get(v_m_331_, 0);
lean_dec(v_unused_365_);
v___x_354_ = v_m_331_;
v_isShared_355_ = v_isSharedCheck_363_;
goto v_resetjp_353_;
}
else
{
lean_dec(v_m_331_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_363_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v_buckets_357_; lean_object* v_bucket_358_; lean_object* v___x_359_; lean_object* v___x_361_; 
v___x_356_ = lean_box(0);
v_buckets_357_ = lean_array_uset(v_buckets_335_, v___x_350_, v___x_356_);
v_bucket_358_ = l_Std_DHashMap_Internal_AssocList_modify___redArg(v_inst_329_, v_a_332_, v_f_333_, v_bucket_351_);
v___x_359_ = lean_array_uset(v_buckets_357_, v___x_350_, v_bucket_358_);
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v___x_359_);
v___x_361_ = v___x_354_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_size_334_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v___x_359_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_modify(lean_object* v_00_u03b1_366_, lean_object* v_00_u03b2_367_, lean_object* v_inst_368_, lean_object* v_inst_369_, lean_object* v_inst_370_, lean_object* v_m_371_, lean_object* v_a_372_, lean_object* v_f_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l_Std_DHashMap_Internal_Raw_u2080_modify___redArg(v_inst_368_, v_inst_369_, v_m_371_, v_a_372_, v_f_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify___redArg(lean_object* v_inst_375_, lean_object* v_inst_376_, lean_object* v_m_377_, lean_object* v_a_378_, lean_object* v_f_379_){
_start:
{
lean_object* v_size_380_; lean_object* v_buckets_381_; lean_object* v___x_382_; lean_object* v___x_383_; uint64_t v___x_384_; uint64_t v___x_385_; uint64_t v___x_386_; uint64_t v___x_387_; uint64_t v_fold_388_; uint64_t v___x_389_; uint64_t v___x_390_; uint64_t v___x_391_; size_t v___x_392_; size_t v___x_393_; size_t v___x_394_; size_t v___x_395_; size_t v___x_396_; lean_object* v_bucket_397_; uint8_t v___x_398_; 
v_size_380_ = lean_ctor_get(v_m_377_, 0);
v_buckets_381_ = lean_ctor_get(v_m_377_, 1);
v___x_382_ = lean_array_get_size(v_buckets_381_);
lean_inc_n(v_a_378_, 2);
v___x_383_ = lean_apply_1(v_inst_376_, v_a_378_);
v___x_384_ = 32ULL;
v___x_385_ = lean_unbox_uint64(v___x_383_);
v___x_386_ = lean_uint64_shift_right(v___x_385_, v___x_384_);
v___x_387_ = lean_unbox_uint64(v___x_383_);
lean_dec_ref(v___x_383_);
v_fold_388_ = lean_uint64_xor(v___x_387_, v___x_386_);
v___x_389_ = 16ULL;
v___x_390_ = lean_uint64_shift_right(v_fold_388_, v___x_389_);
v___x_391_ = lean_uint64_xor(v_fold_388_, v___x_390_);
v___x_392_ = lean_uint64_to_usize(v___x_391_);
v___x_393_ = lean_usize_of_nat(v___x_382_);
v___x_394_ = ((size_t)1ULL);
v___x_395_ = lean_usize_sub(v___x_393_, v___x_394_);
v___x_396_ = lean_usize_land(v___x_392_, v___x_395_);
v_bucket_397_ = lean_array_uget_borrowed(v_buckets_381_, v___x_396_);
lean_inc(v_bucket_397_);
lean_inc_ref(v_inst_375_);
v___x_398_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_375_, v_a_378_, v_bucket_397_);
if (v___x_398_ == 0)
{
lean_dec(v_f_379_);
lean_dec(v_a_378_);
lean_dec_ref(v_inst_375_);
return v_m_377_;
}
else
{
lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_409_; 
lean_inc(v_bucket_397_);
lean_inc_ref(v_buckets_381_);
lean_inc(v_size_380_);
v_isSharedCheck_409_ = !lean_is_exclusive(v_m_377_);
if (v_isSharedCheck_409_ == 0)
{
lean_object* v_unused_410_; lean_object* v_unused_411_; 
v_unused_410_ = lean_ctor_get(v_m_377_, 1);
lean_dec(v_unused_410_);
v_unused_411_ = lean_ctor_get(v_m_377_, 0);
lean_dec(v_unused_411_);
v___x_400_ = v_m_377_;
v_isShared_401_ = v_isSharedCheck_409_;
goto v_resetjp_399_;
}
else
{
lean_dec(v_m_377_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_409_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_402_; lean_object* v_buckets_403_; lean_object* v_bucket_404_; lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_402_ = lean_box(0);
v_buckets_403_ = lean_array_uset(v_buckets_381_, v___x_396_, v___x_402_);
v_bucket_404_ = l_Std_DHashMap_Internal_AssocList_Const_modify___redArg(v_inst_375_, v_a_378_, v_f_379_, v_bucket_397_);
v___x_405_ = lean_array_uset(v_buckets_403_, v___x_396_, v_bucket_404_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 1, v___x_405_);
v___x_407_ = v___x_400_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v_size_380_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v___x_405_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_modify(lean_object* v_00_u03b1_412_, lean_object* v_inst_413_, lean_object* v_00_u03b2_414_, lean_object* v_inst_415_, lean_object* v_m_416_, lean_object* v_a_417_, lean_object* v_f_418_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Std_DHashMap_Internal_Raw_u2080_Const_modify___redArg(v_inst_413_, v_inst_415_, v_m_416_, v_a_417_, v_f_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_alter___redArg(lean_object* v_inst_420_, lean_object* v_inst_421_, lean_object* v_m_422_, lean_object* v_a_423_, lean_object* v_f_424_){
_start:
{
lean_object* v_size_425_; lean_object* v_buckets_426_; lean_object* v___x_427_; lean_object* v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v___x_431_; uint64_t v___x_432_; uint64_t v_fold_433_; uint64_t v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; size_t v___x_437_; size_t v___x_438_; size_t v___x_439_; size_t v___x_440_; size_t v___x_441_; lean_object* v_bkt_442_; uint8_t v___x_443_; 
v_size_425_ = lean_ctor_get(v_m_422_, 0);
v_buckets_426_ = lean_ctor_get(v_m_422_, 1);
v___x_427_ = lean_array_get_size(v_buckets_426_);
lean_inc_ref(v_inst_421_);
lean_inc_n(v_a_423_, 2);
v___x_428_ = lean_apply_1(v_inst_421_, v_a_423_);
v___x_429_ = 32ULL;
v___x_430_ = lean_unbox_uint64(v___x_428_);
v___x_431_ = lean_uint64_shift_right(v___x_430_, v___x_429_);
v___x_432_ = lean_unbox_uint64(v___x_428_);
lean_dec_ref(v___x_428_);
v_fold_433_ = lean_uint64_xor(v___x_432_, v___x_431_);
v___x_434_ = 16ULL;
v___x_435_ = lean_uint64_shift_right(v_fold_433_, v___x_434_);
v___x_436_ = lean_uint64_xor(v_fold_433_, v___x_435_);
v___x_437_ = lean_uint64_to_usize(v___x_436_);
v___x_438_ = lean_usize_of_nat(v___x_427_);
v___x_439_ = ((size_t)1ULL);
v___x_440_ = lean_usize_sub(v___x_438_, v___x_439_);
v___x_441_ = lean_usize_land(v___x_437_, v___x_440_);
v_bkt_442_ = lean_array_uget_borrowed(v_buckets_426_, v___x_441_);
lean_inc(v_bkt_442_);
lean_inc_ref(v_inst_420_);
v___x_443_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_420_, v_a_423_, v_bkt_442_);
if (v___x_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; 
lean_dec_ref(v_inst_420_);
v___x_444_ = lean_box(0);
v___x_445_ = lean_apply_1(v_f_424_, v___x_444_);
if (!lean_is_scalar(v___x_445_))
{
lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_467_; 
lean_inc_ref(v_buckets_426_);
lean_inc(v_size_425_);
v_isSharedCheck_467_ = !lean_is_exclusive(v_m_422_);
if (v_isSharedCheck_467_ == 0)
{
lean_object* v_unused_468_; lean_object* v_unused_469_; 
v_unused_468_ = lean_ctor_get(v_m_422_, 1);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_m_422_, 0);
lean_dec(v_unused_469_);
v___x_447_ = v_m_422_;
v_isShared_448_ = v_isSharedCheck_467_;
goto v_resetjp_446_;
}
else
{
lean_dec(v_m_422_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_467_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v_val_449_; lean_object* v___x_450_; lean_object* v_size_x27_451_; lean_object* v___x_452_; lean_object* v_buckets_x27_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v___x_459_; 
v_val_449_ = lean_ctor_get(v___x_445_, 0);
lean_inc(v_val_449_);
lean_dec_ref_known(v___x_445_, 1);
v___x_450_ = lean_unsigned_to_nat(1u);
v_size_x27_451_ = lean_nat_add(v_size_425_, v___x_450_);
lean_dec(v_size_425_);
lean_inc(v_bkt_442_);
v___x_452_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_452_, 0, v_a_423_);
lean_ctor_set(v___x_452_, 1, v_val_449_);
lean_ctor_set(v___x_452_, 2, v_bkt_442_);
v_buckets_x27_453_ = lean_array_uset(v_buckets_426_, v___x_441_, v___x_452_);
v___x_454_ = lean_unsigned_to_nat(4u);
v___x_455_ = lean_nat_mul(v_size_x27_451_, v___x_454_);
v___x_456_ = lean_unsigned_to_nat(3u);
v___x_457_ = lean_nat_div(v___x_455_, v___x_456_);
lean_dec(v___x_455_);
v___x_458_ = lean_array_get_size(v_buckets_x27_453_);
v___x_459_ = lean_nat_dec_le(v___x_457_, v___x_458_);
lean_dec(v___x_457_);
if (v___x_459_ == 0)
{
lean_object* v_val_460_; lean_object* v___x_462_; 
v_val_460_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_421_, v_buckets_x27_453_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 1, v_val_460_);
lean_ctor_set(v___x_447_, 0, v_size_x27_451_);
v___x_462_ = v___x_447_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_size_x27_451_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_val_460_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
else
{
lean_object* v___x_465_; 
lean_dec_ref(v_inst_421_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 1, v_buckets_x27_453_);
lean_ctor_set(v___x_447_, 0, v_size_x27_451_);
v___x_465_ = v___x_447_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_size_x27_451_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_buckets_x27_453_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
return v___x_465_;
}
}
}
}
else
{
lean_dec(v_a_423_);
lean_dec_ref(v_inst_421_);
return v_m_422_;
}
}
else
{
lean_object* v___x_471_; uint8_t v_isShared_472_; uint8_t v_isSharedCheck_485_; 
lean_inc(v_bkt_442_);
lean_inc_ref(v_buckets_426_);
lean_inc(v_size_425_);
lean_dec_ref(v_inst_421_);
v_isSharedCheck_485_ = !lean_is_exclusive(v_m_422_);
if (v_isSharedCheck_485_ == 0)
{
lean_object* v_unused_486_; lean_object* v_unused_487_; 
v_unused_486_ = lean_ctor_get(v_m_422_, 1);
lean_dec(v_unused_486_);
v_unused_487_ = lean_ctor_get(v_m_422_, 0);
lean_dec(v_unused_487_);
v___x_471_ = v_m_422_;
v_isShared_472_ = v_isSharedCheck_485_;
goto v_resetjp_470_;
}
else
{
lean_dec(v_m_422_);
v___x_471_ = lean_box(0);
v_isShared_472_ = v_isSharedCheck_485_;
goto v_resetjp_470_;
}
v_resetjp_470_:
{
lean_object* v___x_473_; lean_object* v_buckets_x27_474_; lean_object* v_bkt_x27_475_; lean_object* v___y_477_; uint8_t v___x_482_; 
v___x_473_ = lean_box(0);
v_buckets_x27_474_ = lean_array_uset(v_buckets_426_, v___x_441_, v___x_473_);
lean_inc(v_a_423_);
lean_inc_ref(v_inst_420_);
v_bkt_x27_475_ = l_Std_DHashMap_Internal_AssocList_alter___redArg(v_inst_420_, v_a_423_, v_f_424_, v_bkt_442_);
lean_inc(v_bkt_x27_475_);
v___x_482_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_420_, v_a_423_, v_bkt_x27_475_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = lean_unsigned_to_nat(1u);
v___x_484_ = lean_nat_sub(v_size_425_, v___x_483_);
lean_dec(v_size_425_);
v___y_477_ = v___x_484_;
goto v___jp_476_;
}
else
{
v___y_477_ = v_size_425_;
goto v___jp_476_;
}
v___jp_476_:
{
lean_object* v___x_478_; lean_object* v___x_480_; 
v___x_478_ = lean_array_uset(v_buckets_x27_474_, v___x_441_, v_bkt_x27_475_);
if (v_isShared_472_ == 0)
{
lean_ctor_set(v___x_471_, 1, v___x_478_);
lean_ctor_set(v___x_471_, 0, v___y_477_);
v___x_480_ = v___x_471_;
goto v_reusejp_479_;
}
else
{
lean_object* v_reuseFailAlloc_481_; 
v_reuseFailAlloc_481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_481_, 0, v___y_477_);
lean_ctor_set(v_reuseFailAlloc_481_, 1, v___x_478_);
v___x_480_ = v_reuseFailAlloc_481_;
goto v_reusejp_479_;
}
v_reusejp_479_:
{
return v___x_480_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_alter(lean_object* v_00_u03b1_488_, lean_object* v_00_u03b2_489_, lean_object* v_inst_490_, lean_object* v_inst_491_, lean_object* v_inst_492_, lean_object* v_m_493_, lean_object* v_a_494_, lean_object* v_f_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l_Std_DHashMap_Internal_Raw_u2080_alter___redArg(v_inst_490_, v_inst_491_, v_m_493_, v_a_494_, v_f_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___redArg(lean_object* v_inst_497_, lean_object* v_inst_498_, lean_object* v_m_499_, lean_object* v_a_500_, lean_object* v_f_501_){
_start:
{
lean_object* v_size_502_; lean_object* v_buckets_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint64_t v___x_506_; uint64_t v___x_507_; uint64_t v___x_508_; uint64_t v___x_509_; uint64_t v_fold_510_; uint64_t v___x_511_; uint64_t v___x_512_; uint64_t v___x_513_; size_t v___x_514_; size_t v___x_515_; size_t v___x_516_; size_t v___x_517_; size_t v___x_518_; lean_object* v_bkt_519_; uint8_t v___x_520_; 
v_size_502_ = lean_ctor_get(v_m_499_, 0);
v_buckets_503_ = lean_ctor_get(v_m_499_, 1);
v___x_504_ = lean_array_get_size(v_buckets_503_);
lean_inc_ref(v_inst_498_);
lean_inc_n(v_a_500_, 2);
v___x_505_ = lean_apply_1(v_inst_498_, v_a_500_);
v___x_506_ = 32ULL;
v___x_507_ = lean_unbox_uint64(v___x_505_);
v___x_508_ = lean_uint64_shift_right(v___x_507_, v___x_506_);
v___x_509_ = lean_unbox_uint64(v___x_505_);
lean_dec_ref(v___x_505_);
v_fold_510_ = lean_uint64_xor(v___x_509_, v___x_508_);
v___x_511_ = 16ULL;
v___x_512_ = lean_uint64_shift_right(v_fold_510_, v___x_511_);
v___x_513_ = lean_uint64_xor(v_fold_510_, v___x_512_);
v___x_514_ = lean_uint64_to_usize(v___x_513_);
v___x_515_ = lean_usize_of_nat(v___x_504_);
v___x_516_ = ((size_t)1ULL);
v___x_517_ = lean_usize_sub(v___x_515_, v___x_516_);
v___x_518_ = lean_usize_land(v___x_514_, v___x_517_);
v_bkt_519_ = lean_array_uget_borrowed(v_buckets_503_, v___x_518_);
lean_inc(v_bkt_519_);
lean_inc_ref(v_inst_497_);
v___x_520_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_497_, v_a_500_, v_bkt_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; lean_object* v___x_522_; 
lean_dec_ref(v_inst_497_);
v___x_521_ = lean_box(0);
v___x_522_ = lean_apply_1(v_f_501_, v___x_521_);
if (!lean_is_scalar(v___x_522_))
{
lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_544_; 
lean_inc_ref(v_buckets_503_);
lean_inc(v_size_502_);
v_isSharedCheck_544_ = !lean_is_exclusive(v_m_499_);
if (v_isSharedCheck_544_ == 0)
{
lean_object* v_unused_545_; lean_object* v_unused_546_; 
v_unused_545_ = lean_ctor_get(v_m_499_, 1);
lean_dec(v_unused_545_);
v_unused_546_ = lean_ctor_get(v_m_499_, 0);
lean_dec(v_unused_546_);
v___x_524_ = v_m_499_;
v_isShared_525_ = v_isSharedCheck_544_;
goto v_resetjp_523_;
}
else
{
lean_dec(v_m_499_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_544_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v_val_526_; lean_object* v___x_527_; lean_object* v_size_x27_528_; lean_object* v___x_529_; lean_object* v_buckets_x27_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; 
v_val_526_ = lean_ctor_get(v___x_522_, 0);
lean_inc(v_val_526_);
lean_dec_ref_known(v___x_522_, 1);
v___x_527_ = lean_unsigned_to_nat(1u);
v_size_x27_528_ = lean_nat_add(v_size_502_, v___x_527_);
lean_dec(v_size_502_);
lean_inc(v_bkt_519_);
v___x_529_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_529_, 0, v_a_500_);
lean_ctor_set(v___x_529_, 1, v_val_526_);
lean_ctor_set(v___x_529_, 2, v_bkt_519_);
v_buckets_x27_530_ = lean_array_uset(v_buckets_503_, v___x_518_, v___x_529_);
v___x_531_ = lean_unsigned_to_nat(4u);
v___x_532_ = lean_nat_mul(v_size_x27_528_, v___x_531_);
v___x_533_ = lean_unsigned_to_nat(3u);
v___x_534_ = lean_nat_div(v___x_532_, v___x_533_);
lean_dec(v___x_532_);
v___x_535_ = lean_array_get_size(v_buckets_x27_530_);
v___x_536_ = lean_nat_dec_le(v___x_534_, v___x_535_);
lean_dec(v___x_534_);
if (v___x_536_ == 0)
{
lean_object* v_val_537_; lean_object* v___x_539_; 
v_val_537_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_498_, v_buckets_x27_530_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 1, v_val_537_);
lean_ctor_set(v___x_524_, 0, v_size_x27_528_);
v___x_539_ = v___x_524_;
goto v_reusejp_538_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_size_x27_528_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_val_537_);
v___x_539_ = v_reuseFailAlloc_540_;
goto v_reusejp_538_;
}
v_reusejp_538_:
{
return v___x_539_;
}
}
else
{
lean_object* v___x_542_; 
lean_dec_ref(v_inst_498_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 1, v_buckets_x27_530_);
lean_ctor_set(v___x_524_, 0, v_size_x27_528_);
v___x_542_ = v___x_524_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_size_x27_528_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_buckets_x27_530_);
v___x_542_ = v_reuseFailAlloc_543_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
return v___x_542_;
}
}
}
}
else
{
lean_dec(v_a_500_);
lean_dec_ref(v_inst_498_);
return v_m_499_;
}
}
else
{
lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_562_; 
lean_inc(v_bkt_519_);
lean_inc_ref(v_buckets_503_);
lean_inc(v_size_502_);
lean_dec_ref(v_inst_498_);
v_isSharedCheck_562_ = !lean_is_exclusive(v_m_499_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; lean_object* v_unused_564_; 
v_unused_563_ = lean_ctor_get(v_m_499_, 1);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_m_499_, 0);
lean_dec(v_unused_564_);
v___x_548_ = v_m_499_;
v_isShared_549_ = v_isSharedCheck_562_;
goto v_resetjp_547_;
}
else
{
lean_dec(v_m_499_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_562_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_550_; lean_object* v_buckets_x27_551_; lean_object* v_bkt_x27_552_; lean_object* v___y_554_; uint8_t v___x_559_; 
v___x_550_ = lean_box(0);
v_buckets_x27_551_ = lean_array_uset(v_buckets_503_, v___x_518_, v___x_550_);
lean_inc(v_a_500_);
lean_inc_ref(v_inst_497_);
v_bkt_x27_552_ = l_Std_DHashMap_Internal_AssocList_Const_alter___redArg(v_inst_497_, v_a_500_, v_f_501_, v_bkt_519_);
lean_inc(v_bkt_x27_552_);
v___x_559_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_497_, v_a_500_, v_bkt_x27_552_);
if (v___x_559_ == 0)
{
lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_560_ = lean_unsigned_to_nat(1u);
v___x_561_ = lean_nat_sub(v_size_502_, v___x_560_);
lean_dec(v_size_502_);
v___y_554_ = v___x_561_;
goto v___jp_553_;
}
else
{
v___y_554_ = v_size_502_;
goto v___jp_553_;
}
v___jp_553_:
{
lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_555_ = lean_array_uset(v_buckets_x27_551_, v___x_518_, v_bkt_x27_552_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 1, v___x_555_);
lean_ctor_set(v___x_548_, 0, v___y_554_);
v___x_557_ = v___x_548_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___y_554_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v___x_555_);
v___x_557_ = v_reuseFailAlloc_558_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
return v___x_557_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter(lean_object* v_00_u03b1_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_00_u03b2_568_, lean_object* v_m_569_, lean_object* v_a_570_, lean_object* v_f_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___redArg(v_inst_566_, v_inst_567_, v_m_569_, v_a_570_, v_f_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsert___redArg(lean_object* v_inst_573_, lean_object* v_inst_574_, lean_object* v_m_575_, lean_object* v_a_576_, lean_object* v_b_577_){
_start:
{
lean_object* v_size_578_; lean_object* v_buckets_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_630_; 
v_size_578_ = lean_ctor_get(v_m_575_, 0);
v_buckets_579_ = lean_ctor_get(v_m_575_, 1);
v_isSharedCheck_630_ = !lean_is_exclusive(v_m_575_);
if (v_isSharedCheck_630_ == 0)
{
v___x_581_ = v_m_575_;
v_isShared_582_ = v_isSharedCheck_630_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_buckets_579_);
lean_inc(v_size_578_);
lean_dec(v_m_575_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_630_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___x_583_; lean_object* v___x_584_; uint64_t v___x_585_; uint64_t v___x_586_; uint64_t v___x_587_; uint64_t v___x_588_; uint64_t v_fold_589_; uint64_t v___x_590_; uint64_t v___x_591_; uint64_t v___x_592_; size_t v___x_593_; size_t v___x_594_; size_t v___x_595_; size_t v___x_596_; size_t v___x_597_; lean_object* v_bkt_598_; uint8_t v___x_599_; 
v___x_583_ = lean_array_get_size(v_buckets_579_);
lean_inc_ref(v_inst_574_);
lean_inc_n(v_a_576_, 2);
v___x_584_ = lean_apply_1(v_inst_574_, v_a_576_);
v___x_585_ = 32ULL;
v___x_586_ = lean_unbox_uint64(v___x_584_);
v___x_587_ = lean_uint64_shift_right(v___x_586_, v___x_585_);
v___x_588_ = lean_unbox_uint64(v___x_584_);
lean_dec_ref(v___x_584_);
v_fold_589_ = lean_uint64_xor(v___x_588_, v___x_587_);
v___x_590_ = 16ULL;
v___x_591_ = lean_uint64_shift_right(v_fold_589_, v___x_590_);
v___x_592_ = lean_uint64_xor(v_fold_589_, v___x_591_);
v___x_593_ = lean_uint64_to_usize(v___x_592_);
v___x_594_ = lean_usize_of_nat(v___x_583_);
v___x_595_ = ((size_t)1ULL);
v___x_596_ = lean_usize_sub(v___x_594_, v___x_595_);
v___x_597_ = lean_usize_land(v___x_593_, v___x_596_);
v_bkt_598_ = lean_array_uget_borrowed(v_buckets_579_, v___x_597_);
lean_inc(v_bkt_598_);
lean_inc_ref(v_inst_573_);
v___x_599_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_573_, v_a_576_, v_bkt_598_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; lean_object* v_size_x27_601_; lean_object* v___x_602_; lean_object* v_buckets_x27_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; 
lean_dec_ref(v_inst_573_);
v___x_600_ = lean_unsigned_to_nat(1u);
v_size_x27_601_ = lean_nat_add(v_size_578_, v___x_600_);
lean_dec(v_size_578_);
lean_inc(v_bkt_598_);
v___x_602_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_602_, 0, v_a_576_);
lean_ctor_set(v___x_602_, 1, v_b_577_);
lean_ctor_set(v___x_602_, 2, v_bkt_598_);
v_buckets_x27_603_ = lean_array_uset(v_buckets_579_, v___x_597_, v___x_602_);
v___x_604_ = lean_unsigned_to_nat(4u);
v___x_605_ = lean_nat_mul(v_size_x27_601_, v___x_604_);
v___x_606_ = lean_unsigned_to_nat(3u);
v___x_607_ = lean_nat_div(v___x_605_, v___x_606_);
lean_dec(v___x_605_);
v___x_608_ = lean_array_get_size(v_buckets_x27_603_);
v___x_609_ = lean_nat_dec_le(v___x_607_, v___x_608_);
lean_dec(v___x_607_);
if (v___x_609_ == 0)
{
lean_object* v_val_610_; lean_object* v___x_612_; 
v_val_610_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_574_, v_buckets_x27_603_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 1, v_val_610_);
lean_ctor_set(v___x_581_, 0, v_size_x27_601_);
v___x_612_ = v___x_581_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v_size_x27_601_);
lean_ctor_set(v_reuseFailAlloc_615_, 1, v_val_610_);
v___x_612_ = v_reuseFailAlloc_615_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = lean_box(v___x_599_);
v___x_614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
lean_ctor_set(v___x_614_, 1, v___x_612_);
return v___x_614_;
}
}
else
{
lean_object* v___x_617_; 
lean_dec_ref(v_inst_574_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 1, v_buckets_x27_603_);
lean_ctor_set(v___x_581_, 0, v_size_x27_601_);
v___x_617_ = v___x_581_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v_size_x27_601_);
lean_ctor_set(v_reuseFailAlloc_620_, 1, v_buckets_x27_603_);
v___x_617_ = v_reuseFailAlloc_620_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = lean_box(v___x_599_);
v___x_619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
lean_ctor_set(v___x_619_, 1, v___x_617_);
return v___x_619_;
}
}
}
else
{
lean_object* v___x_621_; lean_object* v_buckets_x27_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_626_; 
lean_inc(v_bkt_598_);
lean_dec_ref(v_inst_574_);
v___x_621_ = lean_box(0);
v_buckets_x27_622_ = lean_array_uset(v_buckets_579_, v___x_597_, v___x_621_);
v___x_623_ = l_Std_DHashMap_Internal_AssocList_replace___redArg(v_inst_573_, v_a_576_, v_b_577_, v_bkt_598_);
v___x_624_ = lean_array_uset(v_buckets_x27_622_, v___x_597_, v___x_623_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 1, v___x_624_);
v___x_626_ = v___x_581_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_size_578_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v___x_624_);
v___x_626_ = v_reuseFailAlloc_629_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_627_ = lean_box(v___x_599_);
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v___x_627_);
lean_ctor_set(v___x_628_, 1, v___x_626_);
return v___x_628_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsert(lean_object* v_00_u03b1_631_, lean_object* v_00_u03b2_632_, lean_object* v_inst_633_, lean_object* v_inst_634_, lean_object* v_m_635_, lean_object* v_a_636_, lean_object* v_b_637_){
_start:
{
lean_object* v_size_638_; lean_object* v_buckets_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_690_; 
v_size_638_ = lean_ctor_get(v_m_635_, 0);
v_buckets_639_ = lean_ctor_get(v_m_635_, 1);
v_isSharedCheck_690_ = !lean_is_exclusive(v_m_635_);
if (v_isSharedCheck_690_ == 0)
{
v___x_641_ = v_m_635_;
v_isShared_642_ = v_isSharedCheck_690_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_buckets_639_);
lean_inc(v_size_638_);
lean_dec(v_m_635_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_690_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v___x_643_; lean_object* v___x_644_; uint64_t v___x_645_; uint64_t v___x_646_; uint64_t v___x_647_; uint64_t v___x_648_; uint64_t v_fold_649_; uint64_t v___x_650_; uint64_t v___x_651_; uint64_t v___x_652_; size_t v___x_653_; size_t v___x_654_; size_t v___x_655_; size_t v___x_656_; size_t v___x_657_; lean_object* v_bkt_658_; uint8_t v___x_659_; 
v___x_643_ = lean_array_get_size(v_buckets_639_);
lean_inc_ref(v_inst_634_);
lean_inc_n(v_a_636_, 2);
v___x_644_ = lean_apply_1(v_inst_634_, v_a_636_);
v___x_645_ = 32ULL;
v___x_646_ = lean_unbox_uint64(v___x_644_);
v___x_647_ = lean_uint64_shift_right(v___x_646_, v___x_645_);
v___x_648_ = lean_unbox_uint64(v___x_644_);
lean_dec_ref(v___x_644_);
v_fold_649_ = lean_uint64_xor(v___x_648_, v___x_647_);
v___x_650_ = 16ULL;
v___x_651_ = lean_uint64_shift_right(v_fold_649_, v___x_650_);
v___x_652_ = lean_uint64_xor(v_fold_649_, v___x_651_);
v___x_653_ = lean_uint64_to_usize(v___x_652_);
v___x_654_ = lean_usize_of_nat(v___x_643_);
v___x_655_ = ((size_t)1ULL);
v___x_656_ = lean_usize_sub(v___x_654_, v___x_655_);
v___x_657_ = lean_usize_land(v___x_653_, v___x_656_);
v_bkt_658_ = lean_array_uget_borrowed(v_buckets_639_, v___x_657_);
lean_inc(v_bkt_658_);
lean_inc_ref(v_inst_633_);
v___x_659_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_633_, v_a_636_, v_bkt_658_);
if (v___x_659_ == 0)
{
lean_object* v___x_660_; lean_object* v_size_x27_661_; lean_object* v___x_662_; lean_object* v_buckets_x27_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v___x_669_; 
lean_dec_ref(v_inst_633_);
v___x_660_ = lean_unsigned_to_nat(1u);
v_size_x27_661_ = lean_nat_add(v_size_638_, v___x_660_);
lean_dec(v_size_638_);
lean_inc(v_bkt_658_);
v___x_662_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_662_, 0, v_a_636_);
lean_ctor_set(v___x_662_, 1, v_b_637_);
lean_ctor_set(v___x_662_, 2, v_bkt_658_);
v_buckets_x27_663_ = lean_array_uset(v_buckets_639_, v___x_657_, v___x_662_);
v___x_664_ = lean_unsigned_to_nat(4u);
v___x_665_ = lean_nat_mul(v_size_x27_661_, v___x_664_);
v___x_666_ = lean_unsigned_to_nat(3u);
v___x_667_ = lean_nat_div(v___x_665_, v___x_666_);
lean_dec(v___x_665_);
v___x_668_ = lean_array_get_size(v_buckets_x27_663_);
v___x_669_ = lean_nat_dec_le(v___x_667_, v___x_668_);
lean_dec(v___x_667_);
if (v___x_669_ == 0)
{
lean_object* v_val_670_; lean_object* v___x_672_; 
v_val_670_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_634_, v_buckets_x27_663_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 1, v_val_670_);
lean_ctor_set(v___x_641_, 0, v_size_x27_661_);
v___x_672_ = v___x_641_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_size_x27_661_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_val_670_);
v___x_672_ = v_reuseFailAlloc_675_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_box(v___x_659_);
v___x_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_674_, 0, v___x_673_);
lean_ctor_set(v___x_674_, 1, v___x_672_);
return v___x_674_;
}
}
else
{
lean_object* v___x_677_; 
lean_dec_ref(v_inst_634_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 1, v_buckets_x27_663_);
lean_ctor_set(v___x_641_, 0, v_size_x27_661_);
v___x_677_ = v___x_641_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_size_x27_661_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_buckets_x27_663_);
v___x_677_ = v_reuseFailAlloc_680_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_678_ = lean_box(v___x_659_);
v___x_679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_679_, 0, v___x_678_);
lean_ctor_set(v___x_679_, 1, v___x_677_);
return v___x_679_;
}
}
}
else
{
lean_object* v___x_681_; lean_object* v_buckets_x27_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_686_; 
lean_inc(v_bkt_658_);
lean_dec_ref(v_inst_634_);
v___x_681_ = lean_box(0);
v_buckets_x27_682_ = lean_array_uset(v_buckets_639_, v___x_657_, v___x_681_);
v___x_683_ = l_Std_DHashMap_Internal_AssocList_replace___redArg(v_inst_633_, v_a_636_, v_b_637_, v_bkt_658_);
v___x_684_ = lean_array_uset(v_buckets_x27_682_, v___x_657_, v___x_683_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 1, v___x_684_);
v___x_686_ = v___x_641_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_size_638_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v___x_684_);
v___x_686_ = v_reuseFailAlloc_689_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_687_ = lean_box(v___x_659_);
v___x_688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_688_, 0, v___x_687_);
lean_ctor_set(v___x_688_, 1, v___x_686_);
return v___x_688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsertIfNew___redArg(lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_m_693_, lean_object* v_a_694_, lean_object* v_b_695_){
_start:
{
lean_object* v_size_696_; lean_object* v_buckets_697_; lean_object* v___x_698_; lean_object* v___x_699_; uint64_t v___x_700_; uint64_t v___x_701_; uint64_t v___x_702_; uint64_t v___x_703_; uint64_t v_fold_704_; uint64_t v___x_705_; uint64_t v___x_706_; uint64_t v___x_707_; size_t v___x_708_; size_t v___x_709_; size_t v___x_710_; size_t v___x_711_; size_t v___x_712_; lean_object* v_bkt_713_; uint8_t v___x_714_; 
v_size_696_ = lean_ctor_get(v_m_693_, 0);
v_buckets_697_ = lean_ctor_get(v_m_693_, 1);
v___x_698_ = lean_array_get_size(v_buckets_697_);
lean_inc_ref(v_inst_692_);
lean_inc_n(v_a_694_, 2);
v___x_699_ = lean_apply_1(v_inst_692_, v_a_694_);
v___x_700_ = 32ULL;
v___x_701_ = lean_unbox_uint64(v___x_699_);
v___x_702_ = lean_uint64_shift_right(v___x_701_, v___x_700_);
v___x_703_ = lean_unbox_uint64(v___x_699_);
lean_dec_ref(v___x_699_);
v_fold_704_ = lean_uint64_xor(v___x_703_, v___x_702_);
v___x_705_ = 16ULL;
v___x_706_ = lean_uint64_shift_right(v_fold_704_, v___x_705_);
v___x_707_ = lean_uint64_xor(v_fold_704_, v___x_706_);
v___x_708_ = lean_uint64_to_usize(v___x_707_);
v___x_709_ = lean_usize_of_nat(v___x_698_);
v___x_710_ = ((size_t)1ULL);
v___x_711_ = lean_usize_sub(v___x_709_, v___x_710_);
v___x_712_ = lean_usize_land(v___x_708_, v___x_711_);
v_bkt_713_ = lean_array_uget_borrowed(v_buckets_697_, v___x_712_);
lean_inc(v_bkt_713_);
v___x_714_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_691_, v_a_694_, v_bkt_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_739_; 
lean_inc_ref(v_buckets_697_);
lean_inc(v_size_696_);
v_isSharedCheck_739_ = !lean_is_exclusive(v_m_693_);
if (v_isSharedCheck_739_ == 0)
{
lean_object* v_unused_740_; lean_object* v_unused_741_; 
v_unused_740_ = lean_ctor_get(v_m_693_, 1);
lean_dec(v_unused_740_);
v_unused_741_ = lean_ctor_get(v_m_693_, 0);
lean_dec(v_unused_741_);
v___x_716_ = v_m_693_;
v_isShared_717_ = v_isSharedCheck_739_;
goto v_resetjp_715_;
}
else
{
lean_dec(v_m_693_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_739_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; lean_object* v_size_x27_719_; lean_object* v___x_720_; lean_object* v_buckets_x27_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v___x_718_ = lean_unsigned_to_nat(1u);
v_size_x27_719_ = lean_nat_add(v_size_696_, v___x_718_);
lean_dec(v_size_696_);
lean_inc(v_bkt_713_);
v___x_720_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_720_, 0, v_a_694_);
lean_ctor_set(v___x_720_, 1, v_b_695_);
lean_ctor_set(v___x_720_, 2, v_bkt_713_);
v_buckets_x27_721_ = lean_array_uset(v_buckets_697_, v___x_712_, v___x_720_);
v___x_722_ = lean_unsigned_to_nat(4u);
v___x_723_ = lean_nat_mul(v_size_x27_719_, v___x_722_);
v___x_724_ = lean_unsigned_to_nat(3u);
v___x_725_ = lean_nat_div(v___x_723_, v___x_724_);
lean_dec(v___x_723_);
v___x_726_ = lean_array_get_size(v_buckets_x27_721_);
v___x_727_ = lean_nat_dec_le(v___x_725_, v___x_726_);
lean_dec(v___x_725_);
if (v___x_727_ == 0)
{
lean_object* v_val_728_; lean_object* v___x_730_; 
v_val_728_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_692_, v_buckets_x27_721_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 1, v_val_728_);
lean_ctor_set(v___x_716_, 0, v_size_x27_719_);
v___x_730_ = v___x_716_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_size_x27_719_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_val_728_);
v___x_730_ = v_reuseFailAlloc_733_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_731_ = lean_box(v___x_714_);
v___x_732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
lean_ctor_set(v___x_732_, 1, v___x_730_);
return v___x_732_;
}
}
else
{
lean_object* v___x_735_; 
lean_dec_ref(v_inst_692_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 1, v_buckets_x27_721_);
lean_ctor_set(v___x_716_, 0, v_size_x27_719_);
v___x_735_ = v___x_716_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_size_x27_719_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_buckets_x27_721_);
v___x_735_ = v_reuseFailAlloc_738_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = lean_box(v___x_714_);
v___x_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
lean_ctor_set(v___x_737_, 1, v___x_735_);
return v___x_737_;
}
}
}
}
else
{
lean_object* v___x_742_; lean_object* v___x_743_; 
lean_dec(v_b_695_);
lean_dec(v_a_694_);
lean_dec_ref(v_inst_692_);
v___x_742_ = lean_box(v___x_714_);
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v___x_742_);
lean_ctor_set(v___x_743_, 1, v_m_693_);
return v___x_743_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_containsThenInsertIfNew(lean_object* v_00_u03b1_744_, lean_object* v_00_u03b2_745_, lean_object* v_inst_746_, lean_object* v_inst_747_, lean_object* v_m_748_, lean_object* v_a_749_, lean_object* v_b_750_){
_start:
{
lean_object* v_size_751_; lean_object* v_buckets_752_; lean_object* v___x_753_; lean_object* v___x_754_; uint64_t v___x_755_; uint64_t v___x_756_; uint64_t v___x_757_; uint64_t v___x_758_; uint64_t v_fold_759_; uint64_t v___x_760_; uint64_t v___x_761_; uint64_t v___x_762_; size_t v___x_763_; size_t v___x_764_; size_t v___x_765_; size_t v___x_766_; size_t v___x_767_; lean_object* v_bkt_768_; uint8_t v___x_769_; 
v_size_751_ = lean_ctor_get(v_m_748_, 0);
v_buckets_752_ = lean_ctor_get(v_m_748_, 1);
v___x_753_ = lean_array_get_size(v_buckets_752_);
lean_inc_ref(v_inst_747_);
lean_inc_n(v_a_749_, 2);
v___x_754_ = lean_apply_1(v_inst_747_, v_a_749_);
v___x_755_ = 32ULL;
v___x_756_ = lean_unbox_uint64(v___x_754_);
v___x_757_ = lean_uint64_shift_right(v___x_756_, v___x_755_);
v___x_758_ = lean_unbox_uint64(v___x_754_);
lean_dec_ref(v___x_754_);
v_fold_759_ = lean_uint64_xor(v___x_758_, v___x_757_);
v___x_760_ = 16ULL;
v___x_761_ = lean_uint64_shift_right(v_fold_759_, v___x_760_);
v___x_762_ = lean_uint64_xor(v_fold_759_, v___x_761_);
v___x_763_ = lean_uint64_to_usize(v___x_762_);
v___x_764_ = lean_usize_of_nat(v___x_753_);
v___x_765_ = ((size_t)1ULL);
v___x_766_ = lean_usize_sub(v___x_764_, v___x_765_);
v___x_767_ = lean_usize_land(v___x_763_, v___x_766_);
v_bkt_768_ = lean_array_uget_borrowed(v_buckets_752_, v___x_767_);
lean_inc(v_bkt_768_);
v___x_769_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_746_, v_a_749_, v_bkt_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_794_; 
lean_inc_ref(v_buckets_752_);
lean_inc(v_size_751_);
v_isSharedCheck_794_ = !lean_is_exclusive(v_m_748_);
if (v_isSharedCheck_794_ == 0)
{
lean_object* v_unused_795_; lean_object* v_unused_796_; 
v_unused_795_ = lean_ctor_get(v_m_748_, 1);
lean_dec(v_unused_795_);
v_unused_796_ = lean_ctor_get(v_m_748_, 0);
lean_dec(v_unused_796_);
v___x_771_ = v_m_748_;
v_isShared_772_ = v_isSharedCheck_794_;
goto v_resetjp_770_;
}
else
{
lean_dec(v_m_748_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_794_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_773_; lean_object* v_size_x27_774_; lean_object* v___x_775_; lean_object* v_buckets_x27_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_773_ = lean_unsigned_to_nat(1u);
v_size_x27_774_ = lean_nat_add(v_size_751_, v___x_773_);
lean_dec(v_size_751_);
lean_inc(v_bkt_768_);
v___x_775_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_775_, 0, v_a_749_);
lean_ctor_set(v___x_775_, 1, v_b_750_);
lean_ctor_set(v___x_775_, 2, v_bkt_768_);
v_buckets_x27_776_ = lean_array_uset(v_buckets_752_, v___x_767_, v___x_775_);
v___x_777_ = lean_unsigned_to_nat(4u);
v___x_778_ = lean_nat_mul(v_size_x27_774_, v___x_777_);
v___x_779_ = lean_unsigned_to_nat(3u);
v___x_780_ = lean_nat_div(v___x_778_, v___x_779_);
lean_dec(v___x_778_);
v___x_781_ = lean_array_get_size(v_buckets_x27_776_);
v___x_782_ = lean_nat_dec_le(v___x_780_, v___x_781_);
lean_dec(v___x_780_);
if (v___x_782_ == 0)
{
lean_object* v_val_783_; lean_object* v___x_785_; 
v_val_783_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_747_, v_buckets_x27_776_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 1, v_val_783_);
lean_ctor_set(v___x_771_, 0, v_size_x27_774_);
v___x_785_ = v___x_771_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_size_x27_774_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_val_783_);
v___x_785_ = v_reuseFailAlloc_788_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_786_ = lean_box(v___x_769_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v___x_786_);
lean_ctor_set(v___x_787_, 1, v___x_785_);
return v___x_787_;
}
}
else
{
lean_object* v___x_790_; 
lean_dec_ref(v_inst_747_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 1, v_buckets_x27_776_);
lean_ctor_set(v___x_771_, 0, v_size_x27_774_);
v___x_790_ = v___x_771_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_size_x27_774_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_buckets_x27_776_);
v___x_790_ = v_reuseFailAlloc_793_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_791_ = lean_box(v___x_769_);
v___x_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_792_, 0, v___x_791_);
lean_ctor_set(v___x_792_, 1, v___x_790_);
return v___x_792_;
}
}
}
}
else
{
lean_object* v___x_797_; lean_object* v___x_798_; 
lean_dec(v_b_750_);
lean_dec(v_a_749_);
lean_dec_ref(v_inst_747_);
v___x_797_ = lean_box(v___x_769_);
v___x_798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_798_, 0, v___x_797_);
lean_ctor_set(v___x_798_, 1, v_m_748_);
return v___x_798_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object* v_inst_799_, lean_object* v_inst_800_, lean_object* v_m_801_, lean_object* v_a_802_, lean_object* v_b_803_){
_start:
{
lean_object* v_size_804_; lean_object* v_buckets_805_; lean_object* v___x_806_; lean_object* v___x_807_; uint64_t v___x_808_; uint64_t v___x_809_; uint64_t v___x_810_; uint64_t v___x_811_; uint64_t v_fold_812_; uint64_t v___x_813_; uint64_t v___x_814_; uint64_t v___x_815_; size_t v___x_816_; size_t v___x_817_; size_t v___x_818_; size_t v___x_819_; size_t v___x_820_; lean_object* v_bkt_821_; uint8_t v___x_822_; 
v_size_804_ = lean_ctor_get(v_m_801_, 0);
v_buckets_805_ = lean_ctor_get(v_m_801_, 1);
v___x_806_ = lean_array_get_size(v_buckets_805_);
lean_inc_ref(v_inst_800_);
lean_inc_n(v_a_802_, 2);
v___x_807_ = lean_apply_1(v_inst_800_, v_a_802_);
v___x_808_ = 32ULL;
v___x_809_ = lean_unbox_uint64(v___x_807_);
v___x_810_ = lean_uint64_shift_right(v___x_809_, v___x_808_);
v___x_811_ = lean_unbox_uint64(v___x_807_);
lean_dec_ref(v___x_807_);
v_fold_812_ = lean_uint64_xor(v___x_811_, v___x_810_);
v___x_813_ = 16ULL;
v___x_814_ = lean_uint64_shift_right(v_fold_812_, v___x_813_);
v___x_815_ = lean_uint64_xor(v_fold_812_, v___x_814_);
v___x_816_ = lean_uint64_to_usize(v___x_815_);
v___x_817_ = lean_usize_of_nat(v___x_806_);
v___x_818_ = ((size_t)1ULL);
v___x_819_ = lean_usize_sub(v___x_817_, v___x_818_);
v___x_820_ = lean_usize_land(v___x_816_, v___x_819_);
v_bkt_821_ = lean_array_uget_borrowed(v_buckets_805_, v___x_820_);
lean_inc(v_bkt_821_);
v___x_822_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_799_, v_a_802_, v_bkt_821_);
if (v___x_822_ == 0)
{
lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_843_; 
lean_inc_ref(v_buckets_805_);
lean_inc(v_size_804_);
v_isSharedCheck_843_ = !lean_is_exclusive(v_m_801_);
if (v_isSharedCheck_843_ == 0)
{
lean_object* v_unused_844_; lean_object* v_unused_845_; 
v_unused_844_ = lean_ctor_get(v_m_801_, 1);
lean_dec(v_unused_844_);
v_unused_845_ = lean_ctor_get(v_m_801_, 0);
lean_dec(v_unused_845_);
v___x_824_ = v_m_801_;
v_isShared_825_ = v_isSharedCheck_843_;
goto v_resetjp_823_;
}
else
{
lean_dec(v_m_801_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_843_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v___x_826_; lean_object* v_size_x27_827_; lean_object* v___x_828_; lean_object* v_buckets_x27_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_826_ = lean_unsigned_to_nat(1u);
v_size_x27_827_ = lean_nat_add(v_size_804_, v___x_826_);
lean_dec(v_size_804_);
lean_inc(v_bkt_821_);
v___x_828_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_828_, 0, v_a_802_);
lean_ctor_set(v___x_828_, 1, v_b_803_);
lean_ctor_set(v___x_828_, 2, v_bkt_821_);
v_buckets_x27_829_ = lean_array_uset(v_buckets_805_, v___x_820_, v___x_828_);
v___x_830_ = lean_unsigned_to_nat(4u);
v___x_831_ = lean_nat_mul(v_size_x27_827_, v___x_830_);
v___x_832_ = lean_unsigned_to_nat(3u);
v___x_833_ = lean_nat_div(v___x_831_, v___x_832_);
lean_dec(v___x_831_);
v___x_834_ = lean_array_get_size(v_buckets_x27_829_);
v___x_835_ = lean_nat_dec_le(v___x_833_, v___x_834_);
lean_dec(v___x_833_);
if (v___x_835_ == 0)
{
lean_object* v_val_836_; lean_object* v___x_838_; 
v_val_836_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_800_, v_buckets_x27_829_);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 1, v_val_836_);
lean_ctor_set(v___x_824_, 0, v_size_x27_827_);
v___x_838_ = v___x_824_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_size_x27_827_);
lean_ctor_set(v_reuseFailAlloc_839_, 1, v_val_836_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
return v___x_838_;
}
}
else
{
lean_object* v___x_841_; 
lean_dec_ref(v_inst_800_);
if (v_isShared_825_ == 0)
{
lean_ctor_set(v___x_824_, 1, v_buckets_x27_829_);
lean_ctor_set(v___x_824_, 0, v_size_x27_827_);
v___x_841_ = v___x_824_;
goto v_reusejp_840_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_size_x27_827_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_buckets_x27_829_);
v___x_841_ = v_reuseFailAlloc_842_;
goto v_reusejp_840_;
}
v_reusejp_840_:
{
return v___x_841_;
}
}
}
}
else
{
lean_dec(v_b_803_);
lean_dec(v_a_802_);
lean_dec_ref(v_inst_800_);
return v_m_801_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew(lean_object* v_00_u03b1_846_, lean_object* v_00_u03b2_847_, lean_object* v_inst_848_, lean_object* v_inst_849_, lean_object* v_m_850_, lean_object* v_a_851_, lean_object* v_b_852_){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_848_, v_inst_849_, v_m_850_, v_a_851_, v_b_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getThenInsertIfNew_x3f___redArg(lean_object* v_inst_854_, lean_object* v_inst_855_, lean_object* v_m_856_, lean_object* v_a_857_, lean_object* v_b_858_){
_start:
{
lean_object* v_size_859_; lean_object* v_buckets_860_; lean_object* v___x_861_; lean_object* v___x_862_; uint64_t v___x_863_; uint64_t v___x_864_; uint64_t v___x_865_; uint64_t v___x_866_; uint64_t v_fold_867_; uint64_t v___x_868_; uint64_t v___x_869_; uint64_t v___x_870_; size_t v___x_871_; size_t v___x_872_; size_t v___x_873_; size_t v___x_874_; size_t v___x_875_; lean_object* v_bkt_876_; lean_object* v___x_877_; 
v_size_859_ = lean_ctor_get(v_m_856_, 0);
v_buckets_860_ = lean_ctor_get(v_m_856_, 1);
v___x_861_ = lean_array_get_size(v_buckets_860_);
lean_inc_ref(v_inst_855_);
lean_inc_n(v_a_857_, 2);
v___x_862_ = lean_apply_1(v_inst_855_, v_a_857_);
v___x_863_ = 32ULL;
v___x_864_ = lean_unbox_uint64(v___x_862_);
v___x_865_ = lean_uint64_shift_right(v___x_864_, v___x_863_);
v___x_866_ = lean_unbox_uint64(v___x_862_);
lean_dec_ref(v___x_862_);
v_fold_867_ = lean_uint64_xor(v___x_866_, v___x_865_);
v___x_868_ = 16ULL;
v___x_869_ = lean_uint64_shift_right(v_fold_867_, v___x_868_);
v___x_870_ = lean_uint64_xor(v_fold_867_, v___x_869_);
v___x_871_ = lean_uint64_to_usize(v___x_870_);
v___x_872_ = lean_usize_of_nat(v___x_861_);
v___x_873_ = ((size_t)1ULL);
v___x_874_ = lean_usize_sub(v___x_872_, v___x_873_);
v___x_875_ = lean_usize_land(v___x_871_, v___x_874_);
v_bkt_876_ = lean_array_uget_borrowed(v_buckets_860_, v___x_875_);
lean_inc(v_bkt_876_);
v___x_877_ = l_Std_DHashMap_Internal_AssocList_getCast_x3f___redArg(v_inst_854_, v_a_857_, v_bkt_876_);
if (!lean_is_scalar(v___x_877_))
{
lean_object* v___x_903_; 
lean_dec(v_b_858_);
lean_dec(v_a_857_);
lean_dec_ref(v_inst_855_);
v___x_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_877_);
lean_ctor_set(v___x_903_, 1, v_m_856_);
return v___x_903_;
}
else
{
lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_900_; 
lean_inc_ref(v_buckets_860_);
lean_inc(v_size_859_);
v_isSharedCheck_900_ = !lean_is_exclusive(v_m_856_);
if (v_isSharedCheck_900_ == 0)
{
lean_object* v_unused_901_; lean_object* v_unused_902_; 
v_unused_901_ = lean_ctor_get(v_m_856_, 1);
lean_dec(v_unused_901_);
v_unused_902_ = lean_ctor_get(v_m_856_, 0);
lean_dec(v_unused_902_);
v___x_879_ = v_m_856_;
v_isShared_880_ = v_isSharedCheck_900_;
goto v_resetjp_878_;
}
else
{
lean_dec(v_m_856_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_900_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_881_; lean_object* v_size_x27_882_; lean_object* v___x_883_; lean_object* v_buckets_x27_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v___x_881_ = lean_unsigned_to_nat(1u);
v_size_x27_882_ = lean_nat_add(v_size_859_, v___x_881_);
lean_dec(v_size_859_);
lean_inc(v_bkt_876_);
v___x_883_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_883_, 0, v_a_857_);
lean_ctor_set(v___x_883_, 1, v_b_858_);
lean_ctor_set(v___x_883_, 2, v_bkt_876_);
v_buckets_x27_884_ = lean_array_uset(v_buckets_860_, v___x_875_, v___x_883_);
v___x_885_ = lean_unsigned_to_nat(4u);
v___x_886_ = lean_nat_mul(v_size_x27_882_, v___x_885_);
v___x_887_ = lean_unsigned_to_nat(3u);
v___x_888_ = lean_nat_div(v___x_886_, v___x_887_);
lean_dec(v___x_886_);
v___x_889_ = lean_array_get_size(v_buckets_x27_884_);
v___x_890_ = lean_nat_dec_le(v___x_888_, v___x_889_);
lean_dec(v___x_888_);
if (v___x_890_ == 0)
{
lean_object* v_val_891_; lean_object* v___x_893_; 
v_val_891_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_855_, v_buckets_x27_884_);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 1, v_val_891_);
lean_ctor_set(v___x_879_, 0, v_size_x27_882_);
v___x_893_ = v___x_879_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_size_x27_882_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v_val_891_);
v___x_893_ = v_reuseFailAlloc_895_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_894_; 
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_877_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
return v___x_894_;
}
}
else
{
lean_object* v___x_897_; 
lean_dec_ref(v_inst_855_);
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 1, v_buckets_x27_884_);
lean_ctor_set(v___x_879_, 0, v_size_x27_882_);
v___x_897_ = v___x_879_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_size_x27_882_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v_buckets_x27_884_);
v___x_897_ = v_reuseFailAlloc_899_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
lean_object* v___x_898_; 
v___x_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_877_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
return v___x_898_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getThenInsertIfNew_x3f(lean_object* v_00_u03b1_904_, lean_object* v_00_u03b2_905_, lean_object* v_inst_906_, lean_object* v_inst_907_, lean_object* v_inst_908_, lean_object* v_m_909_, lean_object* v_a_910_, lean_object* v_b_911_){
_start:
{
lean_object* v_size_912_; lean_object* v_buckets_913_; lean_object* v___x_914_; lean_object* v___x_915_; uint64_t v___x_916_; uint64_t v___x_917_; uint64_t v___x_918_; uint64_t v___x_919_; uint64_t v_fold_920_; uint64_t v___x_921_; uint64_t v___x_922_; uint64_t v___x_923_; size_t v___x_924_; size_t v___x_925_; size_t v___x_926_; size_t v___x_927_; size_t v___x_928_; lean_object* v_bkt_929_; lean_object* v___x_930_; 
v_size_912_ = lean_ctor_get(v_m_909_, 0);
v_buckets_913_ = lean_ctor_get(v_m_909_, 1);
v___x_914_ = lean_array_get_size(v_buckets_913_);
lean_inc_ref(v_inst_907_);
lean_inc_n(v_a_910_, 2);
v___x_915_ = lean_apply_1(v_inst_907_, v_a_910_);
v___x_916_ = 32ULL;
v___x_917_ = lean_unbox_uint64(v___x_915_);
v___x_918_ = lean_uint64_shift_right(v___x_917_, v___x_916_);
v___x_919_ = lean_unbox_uint64(v___x_915_);
lean_dec_ref(v___x_915_);
v_fold_920_ = lean_uint64_xor(v___x_919_, v___x_918_);
v___x_921_ = 16ULL;
v___x_922_ = lean_uint64_shift_right(v_fold_920_, v___x_921_);
v___x_923_ = lean_uint64_xor(v_fold_920_, v___x_922_);
v___x_924_ = lean_uint64_to_usize(v___x_923_);
v___x_925_ = lean_usize_of_nat(v___x_914_);
v___x_926_ = ((size_t)1ULL);
v___x_927_ = lean_usize_sub(v___x_925_, v___x_926_);
v___x_928_ = lean_usize_land(v___x_924_, v___x_927_);
v_bkt_929_ = lean_array_uget_borrowed(v_buckets_913_, v___x_928_);
lean_inc(v_bkt_929_);
v___x_930_ = l_Std_DHashMap_Internal_AssocList_getCast_x3f___redArg(v_inst_906_, v_a_910_, v_bkt_929_);
if (!lean_is_scalar(v___x_930_))
{
lean_object* v___x_956_; 
lean_dec(v_b_911_);
lean_dec(v_a_910_);
lean_dec_ref(v_inst_907_);
v___x_956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_930_);
lean_ctor_set(v___x_956_, 1, v_m_909_);
return v___x_956_;
}
else
{
lean_object* v___x_932_; uint8_t v_isShared_933_; uint8_t v_isSharedCheck_953_; 
lean_inc_ref(v_buckets_913_);
lean_inc(v_size_912_);
v_isSharedCheck_953_ = !lean_is_exclusive(v_m_909_);
if (v_isSharedCheck_953_ == 0)
{
lean_object* v_unused_954_; lean_object* v_unused_955_; 
v_unused_954_ = lean_ctor_get(v_m_909_, 1);
lean_dec(v_unused_954_);
v_unused_955_ = lean_ctor_get(v_m_909_, 0);
lean_dec(v_unused_955_);
v___x_932_ = v_m_909_;
v_isShared_933_ = v_isSharedCheck_953_;
goto v_resetjp_931_;
}
else
{
lean_dec(v_m_909_);
v___x_932_ = lean_box(0);
v_isShared_933_ = v_isSharedCheck_953_;
goto v_resetjp_931_;
}
v_resetjp_931_:
{
lean_object* v___x_934_; lean_object* v_size_x27_935_; lean_object* v___x_936_; lean_object* v_buckets_x27_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_934_ = lean_unsigned_to_nat(1u);
v_size_x27_935_ = lean_nat_add(v_size_912_, v___x_934_);
lean_dec(v_size_912_);
lean_inc(v_bkt_929_);
v___x_936_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_936_, 0, v_a_910_);
lean_ctor_set(v___x_936_, 1, v_b_911_);
lean_ctor_set(v___x_936_, 2, v_bkt_929_);
v_buckets_x27_937_ = lean_array_uset(v_buckets_913_, v___x_928_, v___x_936_);
v___x_938_ = lean_unsigned_to_nat(4u);
v___x_939_ = lean_nat_mul(v_size_x27_935_, v___x_938_);
v___x_940_ = lean_unsigned_to_nat(3u);
v___x_941_ = lean_nat_div(v___x_939_, v___x_940_);
lean_dec(v___x_939_);
v___x_942_ = lean_array_get_size(v_buckets_x27_937_);
v___x_943_ = lean_nat_dec_le(v___x_941_, v___x_942_);
lean_dec(v___x_941_);
if (v___x_943_ == 0)
{
lean_object* v_val_944_; lean_object* v___x_946_; 
v_val_944_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_907_, v_buckets_x27_937_);
if (v_isShared_933_ == 0)
{
lean_ctor_set(v___x_932_, 1, v_val_944_);
lean_ctor_set(v___x_932_, 0, v_size_x27_935_);
v___x_946_ = v___x_932_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_948_; 
v_reuseFailAlloc_948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_948_, 0, v_size_x27_935_);
lean_ctor_set(v_reuseFailAlloc_948_, 1, v_val_944_);
v___x_946_ = v_reuseFailAlloc_948_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
lean_object* v___x_947_; 
v___x_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_947_, 0, v___x_930_);
lean_ctor_set(v___x_947_, 1, v___x_946_);
return v___x_947_;
}
}
else
{
lean_object* v___x_950_; 
lean_dec_ref(v_inst_907_);
if (v_isShared_933_ == 0)
{
lean_ctor_set(v___x_932_, 1, v_buckets_x27_937_);
lean_ctor_set(v___x_932_, 0, v_size_x27_935_);
v___x_950_ = v___x_932_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_size_x27_935_);
lean_ctor_set(v_reuseFailAlloc_952_, 1, v_buckets_x27_937_);
v___x_950_ = v_reuseFailAlloc_952_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
lean_object* v___x_951_; 
v___x_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_951_, 0, v___x_930_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
return v___x_951_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg(lean_object* v_inst_957_, lean_object* v_inst_958_, lean_object* v_m_959_, lean_object* v_a_960_){
_start:
{
lean_object* v_buckets_961_; lean_object* v___x_962_; lean_object* v___x_963_; uint64_t v___x_964_; uint64_t v___x_965_; uint64_t v___x_966_; uint64_t v___x_967_; uint64_t v_fold_968_; uint64_t v___x_969_; uint64_t v___x_970_; uint64_t v___x_971_; size_t v___x_972_; size_t v___x_973_; size_t v___x_974_; size_t v___x_975_; size_t v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
v_buckets_961_ = lean_ctor_get(v_m_959_, 1);
v___x_962_ = lean_array_get_size(v_buckets_961_);
lean_inc(v_a_960_);
v___x_963_ = lean_apply_1(v_inst_958_, v_a_960_);
v___x_964_ = 32ULL;
v___x_965_ = lean_unbox_uint64(v___x_963_);
v___x_966_ = lean_uint64_shift_right(v___x_965_, v___x_964_);
v___x_967_ = lean_unbox_uint64(v___x_963_);
lean_dec_ref(v___x_963_);
v_fold_968_ = lean_uint64_xor(v___x_967_, v___x_966_);
v___x_969_ = 16ULL;
v___x_970_ = lean_uint64_shift_right(v_fold_968_, v___x_969_);
v___x_971_ = lean_uint64_xor(v_fold_968_, v___x_970_);
v___x_972_ = lean_uint64_to_usize(v___x_971_);
v___x_973_ = lean_usize_of_nat(v___x_962_);
v___x_974_ = ((size_t)1ULL);
v___x_975_ = lean_usize_sub(v___x_973_, v___x_974_);
v___x_976_ = lean_usize_land(v___x_972_, v___x_975_);
v___x_977_ = lean_array_uget_borrowed(v_buckets_961_, v___x_976_);
lean_inc(v___x_977_);
v___x_978_ = l_Std_DHashMap_Internal_AssocList_getCast_x3f___redArg(v_inst_957_, v_a_960_, v___x_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg___boxed(lean_object* v_inst_979_, lean_object* v_inst_980_, lean_object* v_m_981_, lean_object* v_a_982_){
_start:
{
lean_object* v_res_983_; 
v_res_983_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg(v_inst_979_, v_inst_980_, v_m_981_, v_a_982_);
lean_dec_ref(v_m_981_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f(lean_object* v_00_u03b1_984_, lean_object* v_00_u03b2_985_, lean_object* v_inst_986_, lean_object* v_inst_987_, lean_object* v_inst_988_, lean_object* v_m_989_, lean_object* v_a_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg(v_inst_986_, v_inst_988_, v_m_989_, v_a_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x3f___boxed(lean_object* v_00_u03b1_992_, lean_object* v_00_u03b2_993_, lean_object* v_inst_994_, lean_object* v_inst_995_, lean_object* v_inst_996_, lean_object* v_m_997_, lean_object* v_a_998_){
_start:
{
lean_object* v_res_999_; 
v_res_999_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f(v_00_u03b1_992_, v_00_u03b2_993_, v_inst_994_, v_inst_995_, v_inst_996_, v_m_997_, v_a_998_);
lean_dec_ref(v_m_997_);
return v_res_999_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object* v_inst_1000_, lean_object* v_inst_1001_, lean_object* v_m_1002_, lean_object* v_a_1003_){
_start:
{
lean_object* v_buckets_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; uint64_t v___x_1007_; uint64_t v___x_1008_; uint64_t v___x_1009_; uint64_t v___x_1010_; uint64_t v_fold_1011_; uint64_t v___x_1012_; uint64_t v___x_1013_; uint64_t v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; size_t v___x_1017_; size_t v___x_1018_; size_t v___x_1019_; lean_object* v___x_1020_; uint8_t v___x_1021_; 
v_buckets_1004_ = lean_ctor_get(v_m_1002_, 1);
v___x_1005_ = lean_array_get_size(v_buckets_1004_);
lean_inc(v_a_1003_);
v___x_1006_ = lean_apply_1(v_inst_1001_, v_a_1003_);
v___x_1007_ = 32ULL;
v___x_1008_ = lean_unbox_uint64(v___x_1006_);
v___x_1009_ = lean_uint64_shift_right(v___x_1008_, v___x_1007_);
v___x_1010_ = lean_unbox_uint64(v___x_1006_);
lean_dec_ref(v___x_1006_);
v_fold_1011_ = lean_uint64_xor(v___x_1010_, v___x_1009_);
v___x_1012_ = 16ULL;
v___x_1013_ = lean_uint64_shift_right(v_fold_1011_, v___x_1012_);
v___x_1014_ = lean_uint64_xor(v_fold_1011_, v___x_1013_);
v___x_1015_ = lean_uint64_to_usize(v___x_1014_);
v___x_1016_ = lean_usize_of_nat(v___x_1005_);
v___x_1017_ = ((size_t)1ULL);
v___x_1018_ = lean_usize_sub(v___x_1016_, v___x_1017_);
v___x_1019_ = lean_usize_land(v___x_1015_, v___x_1018_);
v___x_1020_ = lean_array_uget_borrowed(v_buckets_1004_, v___x_1019_);
lean_inc(v___x_1020_);
v___x_1021_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_1000_, v_a_1003_, v___x_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___redArg___boxed(lean_object* v_inst_1022_, lean_object* v_inst_1023_, lean_object* v_m_1024_, lean_object* v_a_1025_){
_start:
{
uint8_t v_res_1026_; lean_object* v_r_1027_; 
v_res_1026_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_1022_, v_inst_1023_, v_m_1024_, v_a_1025_);
lean_dec_ref(v_m_1024_);
v_r_1027_ = lean_box(v_res_1026_);
return v_r_1027_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains(lean_object* v_00_u03b1_1028_, lean_object* v_00_u03b2_1029_, lean_object* v_inst_1030_, lean_object* v_inst_1031_, lean_object* v_m_1032_, lean_object* v_a_1033_){
_start:
{
uint8_t v___x_1034_; 
v___x_1034_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_1030_, v_inst_1031_, v_m_1032_, v_a_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___boxed(lean_object* v_00_u03b1_1035_, lean_object* v_00_u03b2_1036_, lean_object* v_inst_1037_, lean_object* v_inst_1038_, lean_object* v_m_1039_, lean_object* v_a_1040_){
_start:
{
uint8_t v_res_1041_; lean_object* v_r_1042_; 
v_res_1041_ = l_Std_DHashMap_Internal_Raw_u2080_contains(v_00_u03b1_1035_, v_00_u03b2_1036_, v_inst_1037_, v_inst_1038_, v_m_1039_, v_a_1040_);
lean_dec_ref(v_m_1039_);
v_r_1042_ = lean_box(v_res_1041_);
return v_r_1042_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get___redArg(lean_object* v_inst_1043_, lean_object* v_inst_1044_, lean_object* v_m_1045_, lean_object* v_a_1046_){
_start:
{
lean_object* v_buckets_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; uint64_t v___x_1050_; uint64_t v___x_1051_; uint64_t v___x_1052_; uint64_t v___x_1053_; uint64_t v_fold_1054_; uint64_t v___x_1055_; uint64_t v___x_1056_; uint64_t v___x_1057_; size_t v___x_1058_; size_t v___x_1059_; size_t v___x_1060_; size_t v___x_1061_; size_t v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v_buckets_1047_ = lean_ctor_get(v_m_1045_, 1);
v___x_1048_ = lean_array_get_size(v_buckets_1047_);
lean_inc(v_a_1046_);
v___x_1049_ = lean_apply_1(v_inst_1044_, v_a_1046_);
v___x_1050_ = 32ULL;
v___x_1051_ = lean_unbox_uint64(v___x_1049_);
v___x_1052_ = lean_uint64_shift_right(v___x_1051_, v___x_1050_);
v___x_1053_ = lean_unbox_uint64(v___x_1049_);
lean_dec_ref(v___x_1049_);
v_fold_1054_ = lean_uint64_xor(v___x_1053_, v___x_1052_);
v___x_1055_ = 16ULL;
v___x_1056_ = lean_uint64_shift_right(v_fold_1054_, v___x_1055_);
v___x_1057_ = lean_uint64_xor(v_fold_1054_, v___x_1056_);
v___x_1058_ = lean_uint64_to_usize(v___x_1057_);
v___x_1059_ = lean_usize_of_nat(v___x_1048_);
v___x_1060_ = ((size_t)1ULL);
v___x_1061_ = lean_usize_sub(v___x_1059_, v___x_1060_);
v___x_1062_ = lean_usize_land(v___x_1058_, v___x_1061_);
v___x_1063_ = lean_array_uget_borrowed(v_buckets_1047_, v___x_1062_);
lean_inc(v___x_1063_);
v___x_1064_ = l_Std_DHashMap_Internal_AssocList_getCast___redArg(v_inst_1043_, v_a_1046_, v___x_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get___redArg___boxed(lean_object* v_inst_1065_, lean_object* v_inst_1066_, lean_object* v_m_1067_, lean_object* v_a_1068_){
_start:
{
lean_object* v_res_1069_; 
v_res_1069_ = l_Std_DHashMap_Internal_Raw_u2080_get___redArg(v_inst_1065_, v_inst_1066_, v_m_1067_, v_a_1068_);
lean_dec_ref(v_m_1067_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get(lean_object* v_00_u03b1_1070_, lean_object* v_00_u03b2_1071_, lean_object* v_inst_1072_, lean_object* v_inst_1073_, lean_object* v_inst_1074_, lean_object* v_m_1075_, lean_object* v_a_1076_, lean_object* v_hma_1077_){
_start:
{
lean_object* v___x_1078_; 
v___x_1078_ = l_Std_DHashMap_Internal_Raw_u2080_get___redArg(v_inst_1072_, v_inst_1074_, v_m_1075_, v_a_1076_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get___boxed(lean_object* v_00_u03b1_1079_, lean_object* v_00_u03b2_1080_, lean_object* v_inst_1081_, lean_object* v_inst_1082_, lean_object* v_inst_1083_, lean_object* v_m_1084_, lean_object* v_a_1085_, lean_object* v_hma_1086_){
_start:
{
lean_object* v_res_1087_; 
v_res_1087_ = l_Std_DHashMap_Internal_Raw_u2080_get(v_00_u03b1_1079_, v_00_u03b2_1080_, v_inst_1081_, v_inst_1082_, v_inst_1083_, v_m_1084_, v_a_1085_, v_hma_1086_);
lean_dec_ref(v_m_1084_);
return v_res_1087_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry___redArg(lean_object* v_inst_1088_, lean_object* v_inst_1089_, lean_object* v_m_1090_, lean_object* v_a_1091_){
_start:
{
lean_object* v_buckets_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; uint64_t v___x_1095_; uint64_t v___x_1096_; uint64_t v___x_1097_; uint64_t v___x_1098_; uint64_t v_fold_1099_; uint64_t v___x_1100_; uint64_t v___x_1101_; uint64_t v___x_1102_; size_t v___x_1103_; size_t v___x_1104_; size_t v___x_1105_; size_t v___x_1106_; size_t v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v_buckets_1092_ = lean_ctor_get(v_m_1090_, 1);
v___x_1093_ = lean_array_get_size(v_buckets_1092_);
lean_inc(v_a_1091_);
v___x_1094_ = lean_apply_1(v_inst_1089_, v_a_1091_);
v___x_1095_ = 32ULL;
v___x_1096_ = lean_unbox_uint64(v___x_1094_);
v___x_1097_ = lean_uint64_shift_right(v___x_1096_, v___x_1095_);
v___x_1098_ = lean_unbox_uint64(v___x_1094_);
lean_dec_ref(v___x_1094_);
v_fold_1099_ = lean_uint64_xor(v___x_1098_, v___x_1097_);
v___x_1100_ = 16ULL;
v___x_1101_ = lean_uint64_shift_right(v_fold_1099_, v___x_1100_);
v___x_1102_ = lean_uint64_xor(v_fold_1099_, v___x_1101_);
v___x_1103_ = lean_uint64_to_usize(v___x_1102_);
v___x_1104_ = lean_usize_of_nat(v___x_1093_);
v___x_1105_ = ((size_t)1ULL);
v___x_1106_ = lean_usize_sub(v___x_1104_, v___x_1105_);
v___x_1107_ = lean_usize_land(v___x_1103_, v___x_1106_);
v___x_1108_ = lean_array_uget_borrowed(v_buckets_1092_, v___x_1107_);
lean_inc(v___x_1108_);
v___x_1109_ = l_Std_DHashMap_Internal_AssocList_getEntry___redArg(v_inst_1088_, v_a_1091_, v___x_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry___redArg___boxed(lean_object* v_inst_1110_, lean_object* v_inst_1111_, lean_object* v_m_1112_, lean_object* v_a_1113_){
_start:
{
lean_object* v_res_1114_; 
v_res_1114_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry___redArg(v_inst_1110_, v_inst_1111_, v_m_1112_, v_a_1113_);
lean_dec_ref(v_m_1112_);
return v_res_1114_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry(lean_object* v_00_u03b1_1115_, lean_object* v_00_u03b2_1116_, lean_object* v_inst_1117_, lean_object* v_inst_1118_, lean_object* v_m_1119_, lean_object* v_a_1120_, lean_object* v_hma_1121_){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry___redArg(v_inst_1117_, v_inst_1118_, v_m_1119_, v_a_1120_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry___boxed(lean_object* v_00_u03b1_1123_, lean_object* v_00_u03b2_1124_, lean_object* v_inst_1125_, lean_object* v_inst_1126_, lean_object* v_m_1127_, lean_object* v_a_1128_, lean_object* v_hma_1129_){
_start:
{
lean_object* v_res_1130_; 
v_res_1130_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry(v_00_u03b1_1123_, v_00_u03b2_1124_, v_inst_1125_, v_inst_1126_, v_m_1127_, v_a_1128_, v_hma_1129_);
lean_dec_ref(v_m_1127_);
return v_res_1130_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg(lean_object* v_inst_1131_, lean_object* v_inst_1132_, lean_object* v_m_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_buckets_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; uint64_t v___x_1138_; uint64_t v___x_1139_; uint64_t v___x_1140_; uint64_t v___x_1141_; uint64_t v_fold_1142_; uint64_t v___x_1143_; uint64_t v___x_1144_; uint64_t v___x_1145_; size_t v___x_1146_; size_t v___x_1147_; size_t v___x_1148_; size_t v___x_1149_; size_t v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; 
v_buckets_1135_ = lean_ctor_get(v_m_1133_, 1);
v___x_1136_ = lean_array_get_size(v_buckets_1135_);
lean_inc(v_a_1134_);
v___x_1137_ = lean_apply_1(v_inst_1132_, v_a_1134_);
v___x_1138_ = 32ULL;
v___x_1139_ = lean_unbox_uint64(v___x_1137_);
v___x_1140_ = lean_uint64_shift_right(v___x_1139_, v___x_1138_);
v___x_1141_ = lean_unbox_uint64(v___x_1137_);
lean_dec_ref(v___x_1137_);
v_fold_1142_ = lean_uint64_xor(v___x_1141_, v___x_1140_);
v___x_1143_ = 16ULL;
v___x_1144_ = lean_uint64_shift_right(v_fold_1142_, v___x_1143_);
v___x_1145_ = lean_uint64_xor(v_fold_1142_, v___x_1144_);
v___x_1146_ = lean_uint64_to_usize(v___x_1145_);
v___x_1147_ = lean_usize_of_nat(v___x_1136_);
v___x_1148_ = ((size_t)1ULL);
v___x_1149_ = lean_usize_sub(v___x_1147_, v___x_1148_);
v___x_1150_ = lean_usize_land(v___x_1146_, v___x_1149_);
v___x_1151_ = lean_array_uget_borrowed(v_buckets_1135_, v___x_1150_);
lean_inc(v___x_1151_);
v___x_1152_ = l_Std_DHashMap_Internal_AssocList_getEntry_x3f___redArg(v_inst_1131_, v_a_1134_, v___x_1151_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg___boxed(lean_object* v_inst_1153_, lean_object* v_inst_1154_, lean_object* v_m_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v_res_1157_; 
v_res_1157_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg(v_inst_1153_, v_inst_1154_, v_m_1155_, v_a_1156_);
lean_dec_ref(v_m_1155_);
return v_res_1157_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f(lean_object* v_00_u03b1_1158_, lean_object* v_00_u03b2_1159_, lean_object* v_inst_1160_, lean_object* v_inst_1161_, lean_object* v_m_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v___x_1164_; 
v___x_1164_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg(v_inst_1160_, v_inst_1161_, v_m_1162_, v_a_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___boxed(lean_object* v_00_u03b1_1165_, lean_object* v_00_u03b2_1166_, lean_object* v_inst_1167_, lean_object* v_inst_1168_, lean_object* v_m_1169_, lean_object* v_a_1170_){
_start:
{
lean_object* v_res_1171_; 
v_res_1171_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f(v_00_u03b1_1165_, v_00_u03b2_1166_, v_inst_1167_, v_inst_1168_, v_m_1169_, v_a_1170_);
lean_dec_ref(v_m_1169_);
return v_res_1171_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD___redArg(lean_object* v_inst_1172_, lean_object* v_inst_1173_, lean_object* v_m_1174_, lean_object* v_a_1175_, lean_object* v_fallback_1176_){
_start:
{
lean_object* v_buckets_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; uint64_t v___x_1180_; uint64_t v___x_1181_; uint64_t v___x_1182_; uint64_t v___x_1183_; uint64_t v_fold_1184_; uint64_t v___x_1185_; uint64_t v___x_1186_; uint64_t v___x_1187_; size_t v___x_1188_; size_t v___x_1189_; size_t v___x_1190_; size_t v___x_1191_; size_t v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; 
v_buckets_1177_ = lean_ctor_get(v_m_1174_, 1);
v___x_1178_ = lean_array_get_size(v_buckets_1177_);
lean_inc(v_a_1175_);
v___x_1179_ = lean_apply_1(v_inst_1173_, v_a_1175_);
v___x_1180_ = 32ULL;
v___x_1181_ = lean_unbox_uint64(v___x_1179_);
v___x_1182_ = lean_uint64_shift_right(v___x_1181_, v___x_1180_);
v___x_1183_ = lean_unbox_uint64(v___x_1179_);
lean_dec_ref(v___x_1179_);
v_fold_1184_ = lean_uint64_xor(v___x_1183_, v___x_1182_);
v___x_1185_ = 16ULL;
v___x_1186_ = lean_uint64_shift_right(v_fold_1184_, v___x_1185_);
v___x_1187_ = lean_uint64_xor(v_fold_1184_, v___x_1186_);
v___x_1188_ = lean_uint64_to_usize(v___x_1187_);
v___x_1189_ = lean_usize_of_nat(v___x_1178_);
v___x_1190_ = ((size_t)1ULL);
v___x_1191_ = lean_usize_sub(v___x_1189_, v___x_1190_);
v___x_1192_ = lean_usize_land(v___x_1188_, v___x_1191_);
v___x_1193_ = lean_array_uget_borrowed(v_buckets_1177_, v___x_1192_);
lean_inc(v___x_1193_);
v___x_1194_ = l_Std_DHashMap_Internal_AssocList_getEntryD___redArg(v_inst_1172_, v_a_1175_, v_fallback_1176_, v___x_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD___redArg___boxed(lean_object* v_inst_1195_, lean_object* v_inst_1196_, lean_object* v_m_1197_, lean_object* v_a_1198_, lean_object* v_fallback_1199_){
_start:
{
lean_object* v_res_1200_; 
v_res_1200_ = l_Std_DHashMap_Internal_Raw_u2080_getEntryD___redArg(v_inst_1195_, v_inst_1196_, v_m_1197_, v_a_1198_, v_fallback_1199_);
lean_dec_ref(v_fallback_1199_);
lean_dec_ref(v_m_1197_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD(lean_object* v_00_u03b1_1201_, lean_object* v_00_u03b2_1202_, lean_object* v_inst_1203_, lean_object* v_inst_1204_, lean_object* v_m_1205_, lean_object* v_a_1206_, lean_object* v_fallback_1207_){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l_Std_DHashMap_Internal_Raw_u2080_getEntryD___redArg(v_inst_1203_, v_inst_1204_, v_m_1205_, v_a_1206_, v_fallback_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntryD___boxed(lean_object* v_00_u03b1_1209_, lean_object* v_00_u03b2_1210_, lean_object* v_inst_1211_, lean_object* v_inst_1212_, lean_object* v_m_1213_, lean_object* v_a_1214_, lean_object* v_fallback_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l_Std_DHashMap_Internal_Raw_u2080_getEntryD(v_00_u03b1_1209_, v_00_u03b2_1210_, v_inst_1211_, v_inst_1212_, v_m_1213_, v_a_1214_, v_fallback_1215_);
lean_dec_ref(v_fallback_1215_);
lean_dec_ref(v_m_1213_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___redArg(lean_object* v_inst_1217_, lean_object* v_inst_1218_, lean_object* v_m_1219_, lean_object* v_a_1220_, lean_object* v_inst_1221_){
_start:
{
lean_object* v_buckets_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; uint64_t v___x_1225_; uint64_t v___x_1226_; uint64_t v___x_1227_; uint64_t v___x_1228_; uint64_t v_fold_1229_; uint64_t v___x_1230_; uint64_t v___x_1231_; uint64_t v___x_1232_; size_t v___x_1233_; size_t v___x_1234_; size_t v___x_1235_; size_t v___x_1236_; size_t v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v_buckets_1222_ = lean_ctor_get(v_m_1219_, 1);
v___x_1223_ = lean_array_get_size(v_buckets_1222_);
lean_inc(v_a_1220_);
v___x_1224_ = lean_apply_1(v_inst_1218_, v_a_1220_);
v___x_1225_ = 32ULL;
v___x_1226_ = lean_unbox_uint64(v___x_1224_);
v___x_1227_ = lean_uint64_shift_right(v___x_1226_, v___x_1225_);
v___x_1228_ = lean_unbox_uint64(v___x_1224_);
lean_dec_ref(v___x_1224_);
v_fold_1229_ = lean_uint64_xor(v___x_1228_, v___x_1227_);
v___x_1230_ = 16ULL;
v___x_1231_ = lean_uint64_shift_right(v_fold_1229_, v___x_1230_);
v___x_1232_ = lean_uint64_xor(v_fold_1229_, v___x_1231_);
v___x_1233_ = lean_uint64_to_usize(v___x_1232_);
v___x_1234_ = lean_usize_of_nat(v___x_1223_);
v___x_1235_ = ((size_t)1ULL);
v___x_1236_ = lean_usize_sub(v___x_1234_, v___x_1235_);
v___x_1237_ = lean_usize_land(v___x_1233_, v___x_1236_);
v___x_1238_ = lean_array_uget_borrowed(v_buckets_1222_, v___x_1237_);
lean_inc(v___x_1238_);
v___x_1239_ = l_Std_DHashMap_Internal_AssocList_getEntry_x21___redArg(v_inst_1217_, v_a_1220_, v_inst_1221_, v___x_1238_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___redArg___boxed(lean_object* v_inst_1240_, lean_object* v_inst_1241_, lean_object* v_m_1242_, lean_object* v_a_1243_, lean_object* v_inst_1244_){
_start:
{
lean_object* v_res_1245_; 
v_res_1245_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___redArg(v_inst_1240_, v_inst_1241_, v_m_1242_, v_a_1243_, v_inst_1244_);
lean_dec_ref(v_inst_1244_);
lean_dec_ref(v_m_1242_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21(lean_object* v_00_u03b1_1246_, lean_object* v_00_u03b2_1247_, lean_object* v_inst_1248_, lean_object* v_inst_1249_, lean_object* v_m_1250_, lean_object* v_a_1251_, lean_object* v_inst_1252_){
_start:
{
lean_object* v___x_1253_; 
v___x_1253_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___redArg(v_inst_1248_, v_inst_1249_, v_m_1250_, v_a_1251_, v_inst_1252_);
return v___x_1253_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21___boxed(lean_object* v_00_u03b1_1254_, lean_object* v_00_u03b2_1255_, lean_object* v_inst_1256_, lean_object* v_inst_1257_, lean_object* v_m_1258_, lean_object* v_a_1259_, lean_object* v_inst_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x21(v_00_u03b1_1254_, v_00_u03b2_1255_, v_inst_1256_, v_inst_1257_, v_m_1258_, v_a_1259_, v_inst_1260_);
lean_dec_ref(v_inst_1260_);
lean_dec_ref(v_m_1258_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD___redArg(lean_object* v_inst_1262_, lean_object* v_inst_1263_, lean_object* v_m_1264_, lean_object* v_a_1265_, lean_object* v_fallback_1266_){
_start:
{
lean_object* v_buckets_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; uint64_t v___x_1270_; uint64_t v___x_1271_; uint64_t v___x_1272_; uint64_t v___x_1273_; uint64_t v_fold_1274_; uint64_t v___x_1275_; uint64_t v___x_1276_; uint64_t v___x_1277_; size_t v___x_1278_; size_t v___x_1279_; size_t v___x_1280_; size_t v___x_1281_; size_t v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v_buckets_1267_ = lean_ctor_get(v_m_1264_, 1);
v___x_1268_ = lean_array_get_size(v_buckets_1267_);
lean_inc(v_a_1265_);
v___x_1269_ = lean_apply_1(v_inst_1263_, v_a_1265_);
v___x_1270_ = 32ULL;
v___x_1271_ = lean_unbox_uint64(v___x_1269_);
v___x_1272_ = lean_uint64_shift_right(v___x_1271_, v___x_1270_);
v___x_1273_ = lean_unbox_uint64(v___x_1269_);
lean_dec_ref(v___x_1269_);
v_fold_1274_ = lean_uint64_xor(v___x_1273_, v___x_1272_);
v___x_1275_ = 16ULL;
v___x_1276_ = lean_uint64_shift_right(v_fold_1274_, v___x_1275_);
v___x_1277_ = lean_uint64_xor(v_fold_1274_, v___x_1276_);
v___x_1278_ = lean_uint64_to_usize(v___x_1277_);
v___x_1279_ = lean_usize_of_nat(v___x_1268_);
v___x_1280_ = ((size_t)1ULL);
v___x_1281_ = lean_usize_sub(v___x_1279_, v___x_1280_);
v___x_1282_ = lean_usize_land(v___x_1278_, v___x_1281_);
v___x_1283_ = lean_array_uget_borrowed(v_buckets_1267_, v___x_1282_);
lean_inc(v___x_1283_);
v___x_1284_ = l_Std_DHashMap_Internal_AssocList_getCastD___redArg(v_inst_1262_, v_a_1265_, v_fallback_1266_, v___x_1283_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD___redArg___boxed(lean_object* v_inst_1285_, lean_object* v_inst_1286_, lean_object* v_m_1287_, lean_object* v_a_1288_, lean_object* v_fallback_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Std_DHashMap_Internal_Raw_u2080_getD___redArg(v_inst_1285_, v_inst_1286_, v_m_1287_, v_a_1288_, v_fallback_1289_);
lean_dec(v_fallback_1289_);
lean_dec_ref(v_m_1287_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD(lean_object* v_00_u03b1_1291_, lean_object* v_00_u03b2_1292_, lean_object* v_inst_1293_, lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v_m_1296_, lean_object* v_a_1297_, lean_object* v_fallback_1298_){
_start:
{
lean_object* v___x_1299_; 
v___x_1299_ = l_Std_DHashMap_Internal_Raw_u2080_getD___redArg(v_inst_1293_, v_inst_1295_, v_m_1296_, v_a_1297_, v_fallback_1298_);
return v___x_1299_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getD___boxed(lean_object* v_00_u03b1_1300_, lean_object* v_00_u03b2_1301_, lean_object* v_inst_1302_, lean_object* v_inst_1303_, lean_object* v_inst_1304_, lean_object* v_m_1305_, lean_object* v_a_1306_, lean_object* v_fallback_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Std_DHashMap_Internal_Raw_u2080_getD(v_00_u03b1_1300_, v_00_u03b2_1301_, v_inst_1302_, v_inst_1303_, v_inst_1304_, v_m_1305_, v_a_1306_, v_fallback_1307_);
lean_dec(v_fallback_1307_);
lean_dec_ref(v_m_1305_);
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21___redArg(lean_object* v_inst_1309_, lean_object* v_inst_1310_, lean_object* v_m_1311_, lean_object* v_a_1312_, lean_object* v_inst_1313_){
_start:
{
lean_object* v_buckets_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; uint64_t v___x_1317_; uint64_t v___x_1318_; uint64_t v___x_1319_; uint64_t v___x_1320_; uint64_t v_fold_1321_; uint64_t v___x_1322_; uint64_t v___x_1323_; uint64_t v___x_1324_; size_t v___x_1325_; size_t v___x_1326_; size_t v___x_1327_; size_t v___x_1328_; size_t v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v_buckets_1314_ = lean_ctor_get(v_m_1311_, 1);
v___x_1315_ = lean_array_get_size(v_buckets_1314_);
lean_inc(v_a_1312_);
v___x_1316_ = lean_apply_1(v_inst_1310_, v_a_1312_);
v___x_1317_ = 32ULL;
v___x_1318_ = lean_unbox_uint64(v___x_1316_);
v___x_1319_ = lean_uint64_shift_right(v___x_1318_, v___x_1317_);
v___x_1320_ = lean_unbox_uint64(v___x_1316_);
lean_dec_ref(v___x_1316_);
v_fold_1321_ = lean_uint64_xor(v___x_1320_, v___x_1319_);
v___x_1322_ = 16ULL;
v___x_1323_ = lean_uint64_shift_right(v_fold_1321_, v___x_1322_);
v___x_1324_ = lean_uint64_xor(v_fold_1321_, v___x_1323_);
v___x_1325_ = lean_uint64_to_usize(v___x_1324_);
v___x_1326_ = lean_usize_of_nat(v___x_1315_);
v___x_1327_ = ((size_t)1ULL);
v___x_1328_ = lean_usize_sub(v___x_1326_, v___x_1327_);
v___x_1329_ = lean_usize_land(v___x_1325_, v___x_1328_);
v___x_1330_ = lean_array_uget_borrowed(v_buckets_1314_, v___x_1329_);
lean_inc(v___x_1330_);
v___x_1331_ = l_Std_DHashMap_Internal_AssocList_getCast_x21___redArg(v_inst_1309_, v_a_1312_, v_inst_1313_, v___x_1330_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21___redArg___boxed(lean_object* v_inst_1332_, lean_object* v_inst_1333_, lean_object* v_m_1334_, lean_object* v_a_1335_, lean_object* v_inst_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l_Std_DHashMap_Internal_Raw_u2080_get_x21___redArg(v_inst_1332_, v_inst_1333_, v_m_1334_, v_a_1335_, v_inst_1336_);
lean_dec(v_inst_1336_);
lean_dec_ref(v_m_1334_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21(lean_object* v_00_u03b1_1338_, lean_object* v_00_u03b2_1339_, lean_object* v_inst_1340_, lean_object* v_inst_1341_, lean_object* v_inst_1342_, lean_object* v_m_1343_, lean_object* v_a_1344_, lean_object* v_inst_1345_){
_start:
{
lean_object* v___x_1346_; 
v___x_1346_ = l_Std_DHashMap_Internal_Raw_u2080_get_x21___redArg(v_inst_1340_, v_inst_1342_, v_m_1343_, v_a_1344_, v_inst_1345_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_get_x21___boxed(lean_object* v_00_u03b1_1347_, lean_object* v_00_u03b2_1348_, lean_object* v_inst_1349_, lean_object* v_inst_1350_, lean_object* v_inst_1351_, lean_object* v_m_1352_, lean_object* v_a_1353_, lean_object* v_inst_1354_){
_start:
{
lean_object* v_res_1355_; 
v_res_1355_ = l_Std_DHashMap_Internal_Raw_u2080_get_x21(v_00_u03b1_1347_, v_00_u03b2_1348_, v_inst_1349_, v_inst_1350_, v_inst_1351_, v_m_1352_, v_a_1353_, v_inst_1354_);
lean_dec(v_inst_1354_);
lean_dec_ref(v_m_1352_);
return v_res_1355_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(lean_object* v_inst_1356_, lean_object* v_inst_1357_, lean_object* v_m_1358_, lean_object* v_a_1359_){
_start:
{
lean_object* v_size_1360_; lean_object* v_buckets_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; uint64_t v___x_1364_; uint64_t v___x_1365_; uint64_t v___x_1366_; uint64_t v___x_1367_; uint64_t v_fold_1368_; uint64_t v___x_1369_; uint64_t v___x_1370_; uint64_t v___x_1371_; size_t v___x_1372_; size_t v___x_1373_; size_t v___x_1374_; size_t v___x_1375_; size_t v___x_1376_; lean_object* v_bkt_1377_; uint8_t v___x_1378_; 
v_size_1360_ = lean_ctor_get(v_m_1358_, 0);
v_buckets_1361_ = lean_ctor_get(v_m_1358_, 1);
v___x_1362_ = lean_array_get_size(v_buckets_1361_);
lean_inc_n(v_a_1359_, 2);
v___x_1363_ = lean_apply_1(v_inst_1357_, v_a_1359_);
v___x_1364_ = 32ULL;
v___x_1365_ = lean_unbox_uint64(v___x_1363_);
v___x_1366_ = lean_uint64_shift_right(v___x_1365_, v___x_1364_);
v___x_1367_ = lean_unbox_uint64(v___x_1363_);
lean_dec_ref(v___x_1363_);
v_fold_1368_ = lean_uint64_xor(v___x_1367_, v___x_1366_);
v___x_1369_ = 16ULL;
v___x_1370_ = lean_uint64_shift_right(v_fold_1368_, v___x_1369_);
v___x_1371_ = lean_uint64_xor(v_fold_1368_, v___x_1370_);
v___x_1372_ = lean_uint64_to_usize(v___x_1371_);
v___x_1373_ = lean_usize_of_nat(v___x_1362_);
v___x_1374_ = ((size_t)1ULL);
v___x_1375_ = lean_usize_sub(v___x_1373_, v___x_1374_);
v___x_1376_ = lean_usize_land(v___x_1372_, v___x_1375_);
v_bkt_1377_ = lean_array_uget_borrowed(v_buckets_1361_, v___x_1376_);
lean_inc(v_bkt_1377_);
lean_inc_ref(v_inst_1356_);
v___x_1378_ = l_Std_DHashMap_Internal_AssocList_contains___redArg(v_inst_1356_, v_a_1359_, v_bkt_1377_);
if (v___x_1378_ == 0)
{
lean_dec(v_a_1359_);
lean_dec_ref(v_inst_1356_);
return v_m_1358_;
}
else
{
lean_object* v___x_1380_; uint8_t v_isShared_1381_; uint8_t v_isSharedCheck_1391_; 
lean_inc(v_bkt_1377_);
lean_inc_ref(v_buckets_1361_);
lean_inc(v_size_1360_);
v_isSharedCheck_1391_ = !lean_is_exclusive(v_m_1358_);
if (v_isSharedCheck_1391_ == 0)
{
lean_object* v_unused_1392_; lean_object* v_unused_1393_; 
v_unused_1392_ = lean_ctor_get(v_m_1358_, 1);
lean_dec(v_unused_1392_);
v_unused_1393_ = lean_ctor_get(v_m_1358_, 0);
lean_dec(v_unused_1393_);
v___x_1380_ = v_m_1358_;
v_isShared_1381_ = v_isSharedCheck_1391_;
goto v_resetjp_1379_;
}
else
{
lean_dec(v_m_1358_);
v___x_1380_ = lean_box(0);
v_isShared_1381_ = v_isSharedCheck_1391_;
goto v_resetjp_1379_;
}
v_resetjp_1379_:
{
lean_object* v___x_1382_; lean_object* v_buckets_x27_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1389_; 
v___x_1382_ = lean_box(0);
v_buckets_x27_1383_ = lean_array_uset(v_buckets_1361_, v___x_1376_, v___x_1382_);
v___x_1384_ = lean_unsigned_to_nat(1u);
v___x_1385_ = lean_nat_sub(v_size_1360_, v___x_1384_);
lean_dec(v_size_1360_);
v___x_1386_ = l_Std_DHashMap_Internal_AssocList_erase___redArg(v_inst_1356_, v_a_1359_, v_bkt_1377_);
v___x_1387_ = lean_array_uset(v_buckets_x27_1383_, v___x_1376_, v___x_1386_);
if (v_isShared_1381_ == 0)
{
lean_ctor_set(v___x_1380_, 1, v___x_1387_);
lean_ctor_set(v___x_1380_, 0, v___x_1385_);
v___x_1389_ = v___x_1380_;
goto v_reusejp_1388_;
}
else
{
lean_object* v_reuseFailAlloc_1390_; 
v_reuseFailAlloc_1390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1390_, 0, v___x_1385_);
lean_ctor_set(v_reuseFailAlloc_1390_, 1, v___x_1387_);
v___x_1389_ = v_reuseFailAlloc_1390_;
goto v_reusejp_1388_;
}
v_reusejp_1388_:
{
return v___x_1389_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase(lean_object* v_00_u03b1_1394_, lean_object* v_00_u03b2_1395_, lean_object* v_inst_1396_, lean_object* v_inst_1397_, lean_object* v_m_1398_, lean_object* v_a_1399_){
_start:
{
lean_object* v___x_1400_; 
v___x_1400_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v_inst_1396_, v_inst_1397_, v_m_1398_, v_a_1399_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filterMap___redArg___lam__0(lean_object* v_f_1401_, lean_object* v_x_1402_){
_start:
{
lean_object* v___x_1403_; lean_object* v___x_1404_; 
v___x_1403_ = lean_box(0);
v___x_1404_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filterMap_go(lean_box(0), lean_box(0), lean_box(0), v_f_1401_, v___x_1403_, v_x_1402_);
return v___x_1404_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filterMap___redArg(lean_object* v_f_1405_, lean_object* v_m_1406_){
_start:
{
lean_object* v_buckets_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1428_; 
v_buckets_1407_ = lean_ctor_get(v_m_1406_, 1);
v_isSharedCheck_1428_ = !lean_is_exclusive(v_m_1406_);
if (v_isSharedCheck_1428_ == 0)
{
lean_object* v_unused_1429_; 
v_unused_1429_ = lean_ctor_get(v_m_1406_, 0);
lean_dec(v_unused_1429_);
v___x_1409_ = v_m_1406_;
v_isShared_1410_ = v_isSharedCheck_1428_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_buckets_1407_);
lean_dec(v_m_1406_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1428_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___f_1411_; lean_object* v___x_1412_; size_t v_sz_1413_; size_t v___x_1414_; lean_object* v_newBuckets_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; uint8_t v___x_1418_; 
v___f_1411_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_filterMap___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1411_, 0, v_f_1405_);
v___x_1412_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v_sz_1413_ = lean_array_size(v_buckets_1407_);
v___x_1414_ = ((size_t)0ULL);
v_newBuckets_1415_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1412_, v___f_1411_, v_sz_1413_, v___x_1414_, v_buckets_1407_);
v___x_1416_ = lean_unsigned_to_nat(0u);
v___x_1417_ = lean_array_get_size(v_newBuckets_1415_);
v___x_1418_ = lean_nat_dec_lt(v___x_1416_, v___x_1417_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1420_; 
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v_newBuckets_1415_);
lean_ctor_set(v___x_1409_, 0, v___x_1416_);
v___x_1420_ = v___x_1409_;
goto v_reusejp_1419_;
}
else
{
lean_object* v_reuseFailAlloc_1421_; 
v_reuseFailAlloc_1421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1421_, 0, v___x_1416_);
lean_ctor_set(v_reuseFailAlloc_1421_, 1, v_newBuckets_1415_);
v___x_1420_ = v_reuseFailAlloc_1421_;
goto v_reusejp_1419_;
}
v_reusejp_1419_:
{
return v___x_1420_;
}
}
else
{
lean_object* v___f_1422_; size_t v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1426_; 
v___f_1422_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__10));
v___x_1423_ = lean_usize_of_nat(v___x_1417_);
lean_inc(v_newBuckets_1415_);
v___x_1424_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1412_, v___f_1422_, v_newBuckets_1415_, v___x_1414_, v___x_1423_, v___x_1416_);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v_newBuckets_1415_);
lean_ctor_set(v___x_1409_, 0, v___x_1424_);
v___x_1426_ = v___x_1409_;
goto v_reusejp_1425_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1424_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v_newBuckets_1415_);
v___x_1426_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1425_;
}
v_reusejp_1425_:
{
return v___x_1426_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filterMap(lean_object* v_00_u03b1_1430_, lean_object* v_00_u03b2_1431_, lean_object* v_00_u03b3_1432_, lean_object* v_f_1433_, lean_object* v_m_1434_){
_start:
{
lean_object* v___x_1435_; 
v___x_1435_ = l_Std_DHashMap_Internal_Raw_u2080_filterMap___redArg(v_f_1433_, v_m_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_map___redArg___lam__0(lean_object* v_f_1436_, lean_object* v_x_1437_){
_start:
{
lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1438_ = lean_box(0);
v___x_1439_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_map_go(lean_box(0), lean_box(0), lean_box(0), v_f_1436_, v___x_1438_, v_x_1437_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_map___redArg(lean_object* v_f_1440_, lean_object* v_m_1441_){
_start:
{
lean_object* v_size_1442_; lean_object* v_buckets_1443_; lean_object* v___x_1445_; uint8_t v_isShared_1446_; uint8_t v_isSharedCheck_1455_; 
v_size_1442_ = lean_ctor_get(v_m_1441_, 0);
v_buckets_1443_ = lean_ctor_get(v_m_1441_, 1);
v_isSharedCheck_1455_ = !lean_is_exclusive(v_m_1441_);
if (v_isSharedCheck_1455_ == 0)
{
v___x_1445_ = v_m_1441_;
v_isShared_1446_ = v_isSharedCheck_1455_;
goto v_resetjp_1444_;
}
else
{
lean_inc(v_buckets_1443_);
lean_inc(v_size_1442_);
lean_dec(v_m_1441_);
v___x_1445_ = lean_box(0);
v_isShared_1446_ = v_isSharedCheck_1455_;
goto v_resetjp_1444_;
}
v_resetjp_1444_:
{
lean_object* v___f_1447_; lean_object* v___x_1448_; size_t v_sz_1449_; size_t v___x_1450_; lean_object* v_newBuckets_1451_; lean_object* v___x_1453_; 
v___f_1447_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_map___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1447_, 0, v_f_1440_);
v___x_1448_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v_sz_1449_ = lean_array_size(v_buckets_1443_);
v___x_1450_ = ((size_t)0ULL);
v_newBuckets_1451_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1448_, v___f_1447_, v_sz_1449_, v___x_1450_, v_buckets_1443_);
if (v_isShared_1446_ == 0)
{
lean_ctor_set(v___x_1445_, 1, v_newBuckets_1451_);
v___x_1453_ = v___x_1445_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1454_; 
v_reuseFailAlloc_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1454_, 0, v_size_1442_);
lean_ctor_set(v_reuseFailAlloc_1454_, 1, v_newBuckets_1451_);
v___x_1453_ = v_reuseFailAlloc_1454_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
return v___x_1453_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_map(lean_object* v_00_u03b1_1456_, lean_object* v_00_u03b2_1457_, lean_object* v_00_u03b3_1458_, lean_object* v_f_1459_, lean_object* v_m_1460_){
_start:
{
lean_object* v___x_1461_; 
v___x_1461_ = l_Std_DHashMap_Internal_Raw_u2080_map___redArg(v_f_1459_, v_m_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___redArg___lam__0(lean_object* v_f_1462_, lean_object* v_x_1463_){
_start:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; 
v___x_1464_ = lean_box(0);
v___x_1465_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go(lean_box(0), lean_box(0), v_f_1462_, v___x_1464_, v_x_1463_);
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(lean_object* v_f_1466_, lean_object* v_m_1467_){
_start:
{
lean_object* v_buckets_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1489_; 
v_buckets_1468_ = lean_ctor_get(v_m_1467_, 1);
v_isSharedCheck_1489_ = !lean_is_exclusive(v_m_1467_);
if (v_isSharedCheck_1489_ == 0)
{
lean_object* v_unused_1490_; 
v_unused_1490_ = lean_ctor_get(v_m_1467_, 0);
lean_dec(v_unused_1490_);
v___x_1470_ = v_m_1467_;
v_isShared_1471_ = v_isSharedCheck_1489_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_buckets_1468_);
lean_dec(v_m_1467_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1489_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___f_1472_; lean_object* v___x_1473_; size_t v_sz_1474_; size_t v___x_1475_; lean_object* v_newBuckets_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; 
v___f_1472_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_filter___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1472_, 0, v_f_1466_);
v___x_1473_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v_sz_1474_ = lean_array_size(v_buckets_1468_);
v___x_1475_ = ((size_t)0ULL);
v_newBuckets_1476_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1473_, v___f_1472_, v_sz_1474_, v___x_1475_, v_buckets_1468_);
v___x_1477_ = lean_unsigned_to_nat(0u);
v___x_1478_ = lean_array_get_size(v_newBuckets_1476_);
v___x_1479_ = lean_nat_dec_lt(v___x_1477_, v___x_1478_);
if (v___x_1479_ == 0)
{
lean_object* v___x_1481_; 
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 1, v_newBuckets_1476_);
lean_ctor_set(v___x_1470_, 0, v___x_1477_);
v___x_1481_ = v___x_1470_;
goto v_reusejp_1480_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1477_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_newBuckets_1476_);
v___x_1481_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1480_;
}
v_reusejp_1480_:
{
return v___x_1481_;
}
}
else
{
lean_object* v___f_1483_; size_t v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
v___f_1483_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__10));
v___x_1484_ = lean_usize_of_nat(v___x_1478_);
lean_inc(v_newBuckets_1476_);
v___x_1485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1473_, v___f_1483_, v_newBuckets_1476_, v___x_1475_, v___x_1484_, v___x_1477_);
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 1, v_newBuckets_1476_);
lean_ctor_set(v___x_1470_, 0, v___x_1485_);
v___x_1487_ = v___x_1470_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1485_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_newBuckets_1476_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter(lean_object* v_00_u03b1_1491_, lean_object* v_00_u03b2_1492_, lean_object* v_f_1493_, lean_object* v_m_1494_){
_start:
{
lean_object* v___x_1495_; 
v___x_1495_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v_f_1493_, v_m_1494_);
return v___x_1495_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg___lam__0(lean_object* v_inst_1496_, lean_object* v_inst_1497_, lean_object* v_x_1498_, lean_object* v_____s_1499_){
_start:
{
lean_object* v_fst_1500_; lean_object* v_snd_1501_; lean_object* v_r_1502_; lean_object* v___x_1503_; 
v_fst_1500_ = lean_ctor_get(v_x_1498_, 0);
lean_inc(v_fst_1500_);
v_snd_1501_ = lean_ctor_get(v_x_1498_, 1);
lean_inc(v_snd_1501_);
lean_dec_ref(v_x_1498_);
v_r_1502_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1496_, v_inst_1497_, v_____s_1499_, v_fst_1500_, v_snd_1501_);
v___x_1503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1503_, 0, v_r_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(lean_object* v_inst_1504_, lean_object* v_inst_1505_, lean_object* v_inst_1506_, lean_object* v_m_1507_, lean_object* v_l_1508_){
_start:
{
lean_object* v___f_1509_; lean_object* v___x_1510_; 
v___f_1509_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1509_, 0, v_inst_1505_);
lean_closure_set(v___f_1509_, 1, v_inst_1506_);
v___x_1510_ = lean_apply_4(v_inst_1504_, lean_box(0), v_l_1508_, v_m_1507_, v___f_1509_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertMany(lean_object* v_00_u03b1_1511_, lean_object* v_00_u03b2_1512_, lean_object* v_00_u03c1_1513_, lean_object* v_inst_1514_, lean_object* v_inst_1515_, lean_object* v_inst_1516_, lean_object* v_m_1517_, lean_object* v_l_1518_){
_start:
{
lean_object* v___x_1519_; 
v___x_1519_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v_inst_1514_, v_inst_1515_, v_inst_1516_, v_m_1517_, v_l_1518_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg___lam__0(lean_object* v_inst_1520_, lean_object* v_inst_1521_, lean_object* v_x_1522_, lean_object* v_____s_1523_){
_start:
{
lean_object* v_fst_1524_; lean_object* v_r_1525_; lean_object* v___x_1526_; 
v_fst_1524_ = lean_ctor_get(v_x_1522_, 0);
lean_inc(v_fst_1524_);
lean_dec_ref(v_x_1522_);
v_r_1525_ = l_Std_DHashMap_Internal_Raw_u2080_erase___redArg(v_inst_1520_, v_inst_1521_, v_____s_1523_, v_fst_1524_);
v___x_1526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1526_, 0, v_r_1525_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(lean_object* v_inst_1527_, lean_object* v_inst_1528_, lean_object* v_inst_1529_, lean_object* v_m_1530_, lean_object* v_l_1531_){
_start:
{
lean_object* v___f_1532_; lean_object* v___x_1533_; 
v___f_1532_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1532_, 0, v_inst_1528_);
lean_closure_set(v___f_1532_, 1, v_inst_1529_);
v___x_1533_ = lean_apply_4(v_inst_1527_, lean_box(0), v_l_1531_, v_m_1530_, v___f_1532_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries(lean_object* v_00_u03b1_1534_, lean_object* v_00_u03b2_1535_, lean_object* v_00_u03c1_1536_, lean_object* v_inst_1537_, lean_object* v_inst_1538_, lean_object* v_inst_1539_, lean_object* v_m_1540_, lean_object* v_l_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(v_inst_1537_, v_inst_1538_, v_inst_1539_, v_m_1540_, v_l_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew___redArg___lam__0(lean_object* v_inst_1543_, lean_object* v_inst_1544_, lean_object* v_x_1545_, lean_object* v_____s_1546_){
_start:
{
lean_object* v_fst_1547_; lean_object* v_snd_1548_; lean_object* v_r_1549_; lean_object* v___x_1550_; 
v_fst_1547_ = lean_ctor_get(v_x_1545_, 0);
lean_inc(v_fst_1547_);
v_snd_1548_ = lean_ctor_get(v_x_1545_, 1);
lean_inc(v_snd_1548_);
lean_dec_ref(v_x_1545_);
v_r_1549_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_1543_, v_inst_1544_, v_____s_1546_, v_fst_1547_, v_snd_1548_);
v___x_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1550_, 0, v_r_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew___redArg(lean_object* v_inst_1551_, lean_object* v_inst_1552_, lean_object* v_inst_1553_, lean_object* v_m_1554_, lean_object* v_l_1555_){
_start:
{
lean_object* v___f_1556_; lean_object* v___x_1557_; 
v___f_1556_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1556_, 0, v_inst_1552_);
lean_closure_set(v___f_1556_, 1, v_inst_1553_);
v___x_1557_ = lean_apply_4(v_inst_1551_, lean_box(0), v_l_1555_, v_m_1554_, v___f_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew(lean_object* v_00_u03b1_1558_, lean_object* v_00_u03b2_1559_, lean_object* v_00_u03c1_1560_, lean_object* v_inst_1561_, lean_object* v_inst_1562_, lean_object* v_inst_1563_, lean_object* v_m_1564_, lean_object* v_l_1565_){
_start:
{
lean_object* v___f_1566_; lean_object* v___x_1567_; 
v___f_1566_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_insertManyIfNew___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1566_, 0, v_inst_1562_);
lean_closure_set(v___f_1566_, 1, v_inst_1563_);
v___x_1567_ = lean_apply_4(v_inst_1561_, lean_box(0), v_l_1565_, v_m_1564_, v___f_1566_);
return v___x_1567_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn___redArg(lean_object* v_inst_1568_, lean_object* v_inst_1569_, lean_object* v_m_1570_, lean_object* v_sofar_1571_, lean_object* v_k_1572_){
_start:
{
lean_object* v___x_1573_; 
lean_inc_ref(v_inst_1569_);
lean_inc_ref(v_inst_1568_);
v___x_1573_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg(v_inst_1568_, v_inst_1569_, v_m_1570_, v_k_1572_);
if (!lean_is_scalar(v___x_1573_))
{
lean_object* v_val_1574_; lean_object* v_fst_1575_; lean_object* v_snd_1576_; lean_object* v___x_1577_; 
v_val_1574_ = lean_ctor_get(v___x_1573_, 0);
lean_inc(v_val_1574_);
lean_dec_ref_known(v___x_1573_, 1);
v_fst_1575_ = lean_ctor_get(v_val_1574_, 0);
lean_inc(v_fst_1575_);
v_snd_1576_ = lean_ctor_get(v_val_1574_, 1);
lean_inc(v_snd_1576_);
lean_dec(v_val_1574_);
v___x_1577_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1568_, v_inst_1569_, v_sofar_1571_, v_fst_1575_, v_snd_1576_);
return v___x_1577_;
}
else
{
lean_dec_ref(v_inst_1569_);
lean_dec_ref(v_inst_1568_);
return v_sofar_1571_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn___redArg___boxed(lean_object* v_inst_1578_, lean_object* v_inst_1579_, lean_object* v_m_1580_, lean_object* v_sofar_1581_, lean_object* v_k_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn___redArg(v_inst_1578_, v_inst_1579_, v_m_1580_, v_sofar_1581_, v_k_1582_);
lean_dec_ref(v_m_1580_);
return v_res_1583_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn(lean_object* v_00_u03b1_1584_, lean_object* v_00_u03b2_1585_, lean_object* v_inst_1586_, lean_object* v_inst_1587_, lean_object* v_m_1588_, lean_object* v_sofar_1589_, lean_object* v_k_1590_){
_start:
{
lean_object* v___x_1591_; 
lean_inc_ref(v_inst_1587_);
lean_inc_ref(v_inst_1586_);
v___x_1591_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg(v_inst_1586_, v_inst_1587_, v_m_1588_, v_k_1590_);
if (!lean_is_scalar(v___x_1591_))
{
lean_object* v_val_1592_; lean_object* v_fst_1593_; lean_object* v_snd_1594_; lean_object* v___x_1595_; 
v_val_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_val_1592_);
lean_dec_ref_known(v___x_1591_, 1);
v_fst_1593_ = lean_ctor_get(v_val_1592_, 0);
lean_inc(v_fst_1593_);
v_snd_1594_ = lean_ctor_get(v_val_1592_, 1);
lean_inc(v_snd_1594_);
lean_dec(v_val_1592_);
v___x_1595_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1586_, v_inst_1587_, v_sofar_1589_, v_fst_1593_, v_snd_1594_);
return v___x_1595_;
}
else
{
lean_dec_ref(v_inst_1587_);
lean_dec_ref(v_inst_1586_);
return v_sofar_1589_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn___boxed(lean_object* v_00_u03b1_1596_, lean_object* v_00_u03b2_1597_, lean_object* v_inst_1598_, lean_object* v_inst_1599_, lean_object* v_m_1600_, lean_object* v_sofar_1601_, lean_object* v_k_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l_Std_DHashMap_Internal_Raw_u2080_interSmallerFn(v_00_u03b1_1596_, v_00_u03b2_1597_, v_inst_1598_, v_inst_1599_, v_m_1600_, v_sofar_1601_, v_k_1602_);
lean_dec_ref(v_m_1600_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__0(lean_object* v_inst_1604_, lean_object* v_inst_1605_, lean_object* v_m_u2081_1606_, lean_object* v_x1_1607_, lean_object* v_x2_1608_, lean_object* v_x3_1609_){
_start:
{
lean_object* v___x_1610_; 
lean_inc_ref(v_inst_1605_);
lean_inc_ref(v_inst_1604_);
v___x_1610_ = l_Std_DHashMap_Internal_Raw_u2080_getEntry_x3f___redArg(v_inst_1604_, v_inst_1605_, v_m_u2081_1606_, v_x2_1608_);
if (!lean_is_scalar(v___x_1610_))
{
lean_object* v_val_1611_; lean_object* v_fst_1612_; lean_object* v_snd_1613_; lean_object* v___x_1614_; 
v_val_1611_ = lean_ctor_get(v___x_1610_, 0);
lean_inc(v_val_1611_);
lean_dec_ref_known(v___x_1610_, 1);
v_fst_1612_ = lean_ctor_get(v_val_1611_, 0);
lean_inc(v_fst_1612_);
v_snd_1613_ = lean_ctor_get(v_val_1611_, 1);
lean_inc(v_snd_1613_);
lean_dec(v_val_1611_);
v___x_1614_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_1604_, v_inst_1605_, v_x1_1607_, v_fst_1612_, v_snd_1613_);
return v___x_1614_;
}
else
{
lean_dec_ref(v_inst_1605_);
lean_dec_ref(v_inst_1604_);
return v_x1_1607_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__0___boxed(lean_object* v_inst_1615_, lean_object* v_inst_1616_, lean_object* v_m_u2081_1617_, lean_object* v_x1_1618_, lean_object* v_x2_1619_, lean_object* v_x3_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__0(v_inst_1615_, v_inst_1616_, v_m_u2081_1617_, v_x1_1618_, v_x2_1619_, v_x3_1620_);
lean_dec(v_x3_1620_);
lean_dec_ref(v_m_u2081_1617_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__1(lean_object* v___x_1622_, lean_object* v___f_1623_, lean_object* v_acc_1624_, lean_object* v_l_1625_){
_start:
{
lean_object* v___x_1626_; 
v___x_1626_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_1622_, v___f_1623_, v_acc_1624_, v_l_1625_);
return v___x_1626_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__0(void){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1627_ = lean_box(0);
v___x_1628_ = lean_unsigned_to_nat(16u);
v___x_1629_ = lean_mk_array(v___x_1628_, v___x_1627_);
return v___x_1629_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__1(void){
_start:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1630_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__0, &l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__0_once, _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__0);
v___x_1631_ = lean_unsigned_to_nat(0u);
v___x_1632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1632_, 0, v___x_1631_);
lean_ctor_set(v___x_1632_, 1, v___x_1630_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg(lean_object* v_inst_1633_, lean_object* v_inst_1634_, lean_object* v_m_u2081_1635_, lean_object* v_m_u2082_1636_){
_start:
{
lean_object* v___x_1637_; lean_object* v_buckets_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; uint8_t v___x_1642_; 
v___x_1637_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v_buckets_1638_ = lean_ctor_get(v_m_u2082_1636_, 1);
lean_inc_ref(v_buckets_1638_);
lean_dec_ref(v_m_u2082_1636_);
v___x_1639_ = lean_unsigned_to_nat(0u);
v___x_1640_ = lean_obj_once(&l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__1, &l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__1_once, _init_l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___closed__1);
v___x_1641_ = lean_array_get_size(v_buckets_1638_);
v___x_1642_ = lean_nat_dec_lt(v___x_1639_, v___x_1641_);
if (v___x_1642_ == 0)
{
lean_dec_ref(v_buckets_1638_);
lean_dec_ref(v_m_u2081_1635_);
lean_dec_ref(v_inst_1634_);
lean_dec_ref(v_inst_1633_);
return v___x_1640_;
}
else
{
lean_object* v___f_1643_; lean_object* v___f_1644_; size_t v___x_1645_; size_t v___x_1646_; lean_object* v___x_1647_; 
v___f_1643_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_1643_, 0, v_inst_1633_);
lean_closure_set(v___f_1643_, 1, v_inst_1634_);
lean_closure_set(v___f_1643_, 2, v_m_u2081_1635_);
v___f_1644_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg___lam__1), 4, 2);
lean_closure_set(v___f_1644_, 0, v___x_1637_);
lean_closure_set(v___f_1644_, 1, v___f_1643_);
v___x_1645_ = ((size_t)0ULL);
v___x_1646_ = lean_usize_of_nat(v___x_1641_);
v___x_1647_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1637_, v___f_1644_, v_buckets_1638_, v___x_1645_, v___x_1646_, v___x_1640_);
return v___x_1647_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_interSmaller(lean_object* v_00_u03b1_1648_, lean_object* v_00_u03b2_1649_, lean_object* v_inst_1650_, lean_object* v_inst_1651_, lean_object* v_m_u2081_1652_, lean_object* v_m_u2082_1653_){
_start:
{
lean_object* v___x_1654_; 
v___x_1654_ = l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg(v_inst_1650_, v_inst_1651_, v_m_u2081_1652_, v_m_u2082_1653_);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__0(lean_object* v_inst_1655_, lean_object* v_inst_1656_, lean_object* v_a_1657_, lean_object* v_b_1658_, lean_object* v_acc_1659_){
_start:
{
lean_object* v_r_1660_; lean_object* v___x_1661_; 
v_r_1660_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_1655_, v_inst_1656_, v_acc_1659_, v_a_1657_, v_b_1658_);
v___x_1661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1661_, 0, v_r_1660_);
return v___x_1661_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__1(lean_object* v___x_1662_, lean_object* v___f_1663_, lean_object* v_a_1664_, lean_object* v_x_1665_, lean_object* v___y_1666_){
_start:
{
lean_object* v___x_1667_; 
v___x_1667_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_1662_, v___f_1663_, v_a_1664_, v___y_1666_);
return v___x_1667_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union___redArg(lean_object* v_inst_1670_, lean_object* v_inst_1671_, lean_object* v_m_u2081_1672_, lean_object* v_m_u2082_1673_){
_start:
{
lean_object* v___x_1674_; lean_object* v_size_1675_; lean_object* v_buckets_1676_; lean_object* v_size_1677_; uint8_t v___x_1678_; 
v___x_1674_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v_size_1675_ = lean_ctor_get(v_m_u2081_1672_, 0);
v_buckets_1676_ = lean_ctor_get(v_m_u2081_1672_, 1);
v_size_1677_ = lean_ctor_get(v_m_u2082_1673_, 0);
v___x_1678_ = lean_nat_dec_le(v_size_1675_, v_size_1677_);
if (v___x_1678_ == 0)
{
lean_object* v___x_1679_; uint8_t v___x_1680_; 
v___x_1679_ = lean_unsigned_to_nat(0u);
v___x_1680_ = lean_nat_dec_eq(v_size_1677_, v___x_1679_);
if (v___x_1680_ == 0)
{
lean_object* v___f_1681_; lean_object* v___x_1682_; 
v___f_1681_ = ((lean_object*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___closed__0));
v___x_1682_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_1681_, v_inst_1670_, v_inst_1671_, v_m_u2081_1672_, v_m_u2082_1673_);
return v___x_1682_;
}
else
{
lean_dec_ref(v_m_u2082_1673_);
lean_dec_ref(v_inst_1671_);
lean_dec_ref(v_inst_1670_);
return v_m_u2081_1672_;
}
}
else
{
lean_object* v___x_1683_; uint8_t v___x_1684_; 
lean_inc_ref(v_buckets_1676_);
lean_inc(v_size_1675_);
lean_dec_ref(v_m_u2081_1672_);
v___x_1683_ = lean_unsigned_to_nat(0u);
v___x_1684_ = lean_nat_dec_eq(v_size_1675_, v___x_1683_);
lean_dec(v_size_1675_);
if (v___x_1684_ == 0)
{
lean_object* v___f_1685_; lean_object* v___f_1686_; size_t v_sz_1687_; size_t v___x_1688_; lean_object* v___x_1689_; 
v___f_1685_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__0), 5, 2);
lean_closure_set(v___f_1685_, 0, v_inst_1670_);
lean_closure_set(v___f_1685_, 1, v_inst_1671_);
v___f_1686_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1686_, 0, v___x_1674_);
lean_closure_set(v___f_1686_, 1, v___f_1685_);
v_sz_1687_ = lean_array_size(v_buckets_1676_);
v___x_1688_ = ((size_t)0ULL);
v___x_1689_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1674_, v_buckets_1676_, v___f_1686_, v_sz_1687_, v___x_1688_, v_m_u2082_1673_);
return v___x_1689_;
}
else
{
lean_dec_ref(v_buckets_1676_);
lean_dec_ref(v_inst_1671_);
lean_dec_ref(v_inst_1670_);
return v_m_u2082_1673_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_union(lean_object* v_00_u03b1_1690_, lean_object* v_00_u03b2_1691_, lean_object* v_inst_1692_, lean_object* v_inst_1693_, lean_object* v_m_u2081_1694_, lean_object* v_m_u2082_1695_){
_start:
{
lean_object* v___x_1696_; lean_object* v_size_1697_; lean_object* v_buckets_1698_; lean_object* v_size_1699_; uint8_t v___x_1700_; 
v___x_1696_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v_size_1697_ = lean_ctor_get(v_m_u2081_1694_, 0);
v_buckets_1698_ = lean_ctor_get(v_m_u2081_1694_, 1);
v_size_1699_ = lean_ctor_get(v_m_u2082_1695_, 0);
v___x_1700_ = lean_nat_dec_le(v_size_1697_, v_size_1699_);
if (v___x_1700_ == 0)
{
lean_object* v___x_1701_; uint8_t v___x_1702_; 
v___x_1701_ = lean_unsigned_to_nat(0u);
v___x_1702_ = lean_nat_dec_eq(v_size_1699_, v___x_1701_);
if (v___x_1702_ == 0)
{
lean_object* v___f_1703_; lean_object* v___x_1704_; 
v___f_1703_ = ((lean_object*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___closed__0));
v___x_1704_ = l_Std_DHashMap_Internal_Raw_u2080_insertMany___redArg(v___f_1703_, v_inst_1692_, v_inst_1693_, v_m_u2081_1694_, v_m_u2082_1695_);
return v___x_1704_;
}
else
{
lean_dec_ref(v_m_u2082_1695_);
lean_dec_ref(v_inst_1693_);
lean_dec_ref(v_inst_1692_);
return v_m_u2081_1694_;
}
}
else
{
lean_object* v___x_1705_; uint8_t v___x_1706_; 
lean_inc_ref(v_buckets_1698_);
lean_inc(v_size_1697_);
lean_dec_ref(v_m_u2081_1694_);
v___x_1705_ = lean_unsigned_to_nat(0u);
v___x_1706_ = lean_nat_dec_eq(v_size_1697_, v___x_1705_);
lean_dec(v_size_1697_);
if (v___x_1706_ == 0)
{
lean_object* v___f_1707_; lean_object* v___f_1708_; size_t v_sz_1709_; size_t v___x_1710_; lean_object* v___x_1711_; 
v___f_1707_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__0), 5, 2);
lean_closure_set(v___f_1707_, 0, v_inst_1692_);
lean_closure_set(v___f_1707_, 1, v_inst_1693_);
v___f_1708_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1708_, 0, v___x_1696_);
lean_closure_set(v___f_1708_, 1, v___f_1707_);
v_sz_1709_ = lean_array_size(v_buckets_1698_);
v___x_1710_ = ((size_t)0ULL);
v___x_1711_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1696_, v_buckets_1698_, v___f_1708_, v_sz_1709_, v___x_1710_, v_m_u2082_1695_);
return v___x_1711_;
}
else
{
lean_dec_ref(v_buckets_1698_);
lean_dec_ref(v_inst_1693_);
lean_dec_ref(v_inst_1692_);
return v_m_u2082_1695_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_inter___redArg___lam__0(lean_object* v_inst_1712_, lean_object* v_inst_1713_, lean_object* v_m_u2082_1714_, lean_object* v_k_1715_, lean_object* v_x_1716_){
_start:
{
uint8_t v___x_1717_; 
v___x_1717_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_1712_, v_inst_1713_, v_m_u2082_1714_, v_k_1715_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter___redArg___lam__0___boxed(lean_object* v_inst_1718_, lean_object* v_inst_1719_, lean_object* v_m_u2082_1720_, lean_object* v_k_1721_, lean_object* v_x_1722_){
_start:
{
uint8_t v_res_1723_; lean_object* v_r_1724_; 
v_res_1723_ = l_Std_DHashMap_Internal_Raw_u2080_inter___redArg___lam__0(v_inst_1718_, v_inst_1719_, v_m_u2082_1720_, v_k_1721_, v_x_1722_);
lean_dec(v_x_1722_);
lean_dec_ref(v_m_u2082_1720_);
v_r_1724_ = lean_box(v_res_1723_);
return v_r_1724_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(lean_object* v_inst_1725_, lean_object* v_inst_1726_, lean_object* v_m_u2081_1727_, lean_object* v_m_u2082_1728_){
_start:
{
lean_object* v_size_1729_; lean_object* v_size_1730_; uint8_t v___x_1731_; 
v_size_1729_ = lean_ctor_get(v_m_u2081_1727_, 0);
v_size_1730_ = lean_ctor_get(v_m_u2082_1728_, 0);
v___x_1731_ = lean_nat_dec_le(v_size_1729_, v_size_1730_);
if (v___x_1731_ == 0)
{
lean_object* v___x_1732_; 
v___x_1732_ = l_Std_DHashMap_Internal_Raw_u2080_interSmaller___redArg(v_inst_1725_, v_inst_1726_, v_m_u2081_1727_, v_m_u2082_1728_);
return v___x_1732_;
}
else
{
lean_object* v___f_1733_; lean_object* v___x_1734_; 
v___f_1733_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_inter___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_1733_, 0, v_inst_1725_);
lean_closure_set(v___f_1733_, 1, v_inst_1726_);
lean_closure_set(v___f_1733_, 2, v_m_u2082_1728_);
v___x_1734_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_1733_, v_m_u2081_1727_);
return v___x_1734_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_inter(lean_object* v_00_u03b1_1735_, lean_object* v_00_u03b2_1736_, lean_object* v_inst_1737_, lean_object* v_inst_1738_, lean_object* v_m_u2081_1739_, lean_object* v_m_u2082_1740_){
_start:
{
lean_object* v___x_1741_; 
v___x_1741_ = l_Std_DHashMap_Internal_Raw_u2080_inter___redArg(v_inst_1737_, v_inst_1738_, v_m_u2081_1739_, v_m_u2082_1740_);
return v___x_1741_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__0(lean_object* v_inst_1742_, lean_object* v_inst_1743_, lean_object* v_inst_1744_, lean_object* v_m_u2082_1745_, uint8_t v___x_1746_, lean_object* v___x_1747_, lean_object* v___x_1748_, lean_object* v_a_1749_, lean_object* v_b_1750_, lean_object* v_acc_1751_){
_start:
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; uint8_t v___x_1755_; 
lean_inc(v_a_1749_);
v___x_1752_ = lean_apply_1(v_inst_1742_, v_a_1749_);
v___x_1753_ = l_Std_DHashMap_Internal_Raw_u2080_get_x3f___redArg(v_inst_1743_, v_inst_1744_, v_m_u2082_1745_, v_a_1749_);
v___x_1754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1754_, 0, v_b_1750_);
v___x_1755_ = l_instBEqOption_beq___redArg(v___x_1752_, v___x_1753_, v___x_1754_);
if (v___x_1755_ == 0)
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; 
lean_dec_ref(v___x_1748_);
v___x_1756_ = lean_box(v___x_1746_);
v___x_1757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1756_);
v___x_1758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1758_, 0, v___x_1757_);
lean_ctor_set(v___x_1758_, 1, v___x_1747_);
v___x_1759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1758_);
return v___x_1759_;
}
else
{
lean_object* v___x_1760_; 
v___x_1760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1760_, 0, v___x_1748_);
return v___x_1760_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__0___boxed(lean_object* v_inst_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_m_u2082_1764_, lean_object* v___x_1765_, lean_object* v___x_1766_, lean_object* v___x_1767_, lean_object* v_a_1768_, lean_object* v_b_1769_, lean_object* v_acc_1770_){
_start:
{
uint8_t v___x_238__boxed_1771_; lean_object* v_res_1772_; 
v___x_238__boxed_1771_ = lean_unbox(v___x_1765_);
v_res_1772_ = l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__0(v_inst_1761_, v_inst_1762_, v_inst_1763_, v_m_u2082_1764_, v___x_238__boxed_1771_, v___x_1766_, v___x_1767_, v_a_1768_, v_b_1769_, v_acc_1770_);
lean_dec_ref(v_acc_1770_);
lean_dec_ref(v_m_u2082_1764_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__1(lean_object* v___x_1773_, lean_object* v___f_1774_, lean_object* v_a_1775_, lean_object* v_x_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v___x_1778_; 
v___x_1778_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v___x_1773_, v___f_1774_, v_a_1775_, v___y_1777_);
return v___x_1778_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_beq___redArg(lean_object* v_inst_1782_, lean_object* v_inst_1783_, lean_object* v_inst_1784_, lean_object* v_m_u2081_1785_, lean_object* v_m_u2082_1786_){
_start:
{
lean_object* v_size_1787_; lean_object* v_buckets_1788_; lean_object* v_size_1789_; uint8_t v___x_1790_; 
v_size_1787_ = lean_ctor_get(v_m_u2081_1785_, 0);
lean_inc(v_size_1787_);
v_buckets_1788_ = lean_ctor_get(v_m_u2081_1785_, 1);
lean_inc_ref(v_buckets_1788_);
lean_dec_ref(v_m_u2081_1785_);
v_size_1789_ = lean_ctor_get(v_m_u2082_1786_, 0);
v___x_1790_ = lean_nat_dec_eq(v_size_1787_, v_size_1789_);
lean_dec(v_size_1787_);
if (v___x_1790_ == 0)
{
lean_dec_ref(v_buckets_1788_);
lean_dec_ref(v_m_u2082_1786_);
lean_dec_ref(v_inst_1784_);
lean_dec_ref(v_inst_1783_);
lean_dec_ref(v_inst_1782_);
return v___x_1790_;
}
else
{
uint8_t v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___f_1796_; lean_object* v___f_1797_; size_t v_sz_1798_; size_t v___x_1799_; lean_object* v___x_1800_; lean_object* v_fst_1801_; 
v___x_1791_ = 0;
v___x_1792_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v___x_1793_ = lean_box(0);
v___x_1794_ = ((lean_object*)(l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___closed__0));
v___x_1795_ = lean_box(v___x_1791_);
v___f_1796_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__0___boxed), 10, 7);
lean_closure_set(v___f_1796_, 0, v_inst_1784_);
lean_closure_set(v___f_1796_, 1, v_inst_1782_);
lean_closure_set(v___f_1796_, 2, v_inst_1783_);
lean_closure_set(v___f_1796_, 3, v_m_u2082_1786_);
lean_closure_set(v___f_1796_, 4, v___x_1795_);
lean_closure_set(v___f_1796_, 5, v___x_1793_);
lean_closure_set(v___f_1796_, 6, v___x_1794_);
v___f_1797_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1797_, 0, v___x_1792_);
lean_closure_set(v___f_1797_, 1, v___f_1796_);
v_sz_1798_ = lean_array_size(v_buckets_1788_);
v___x_1799_ = ((size_t)0ULL);
v___x_1800_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1792_, v_buckets_1788_, v___f_1797_, v_sz_1798_, v___x_1799_, v___x_1794_);
v_fst_1801_ = lean_ctor_get(v___x_1800_, 0);
lean_inc(v_fst_1801_);
lean_dec(v___x_1800_);
if (!lean_is_scalar(v_fst_1801_))
{
lean_object* v_val_1802_; uint8_t v___x_1803_; 
v_val_1802_ = lean_ctor_get(v_fst_1801_, 0);
lean_inc(v_val_1802_);
lean_dec_ref_known(v_fst_1801_, 1);
v___x_1803_ = lean_unbox(v_val_1802_);
lean_dec(v_val_1802_);
return v___x_1803_;
}
else
{
return v___x_1790_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___boxed(lean_object* v_inst_1804_, lean_object* v_inst_1805_, lean_object* v_inst_1806_, lean_object* v_m_u2081_1807_, lean_object* v_m_u2082_1808_){
_start:
{
uint8_t v_res_1809_; lean_object* v_r_1810_; 
v_res_1809_ = l_Std_DHashMap_Internal_Raw_u2080_beq___redArg(v_inst_1804_, v_inst_1805_, v_inst_1806_, v_m_u2081_1807_, v_m_u2082_1808_);
v_r_1810_ = lean_box(v_res_1809_);
return v_r_1810_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_beq(lean_object* v_00_u03b1_1811_, lean_object* v_00_u03b2_1812_, lean_object* v_inst_1813_, lean_object* v_inst_1814_, lean_object* v_inst_1815_, lean_object* v_inst_1816_, lean_object* v_m_u2081_1817_, lean_object* v_m_u2082_1818_){
_start:
{
uint8_t v___x_1819_; 
v___x_1819_ = l_Std_DHashMap_Internal_Raw_u2080_beq___redArg(v_inst_1813_, v_inst_1815_, v_inst_1816_, v_m_u2081_1817_, v_m_u2082_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_beq___boxed(lean_object* v_00_u03b1_1820_, lean_object* v_00_u03b2_1821_, lean_object* v_inst_1822_, lean_object* v_inst_1823_, lean_object* v_inst_1824_, lean_object* v_inst_1825_, lean_object* v_m_u2081_1826_, lean_object* v_m_u2082_1827_){
_start:
{
uint8_t v_res_1828_; lean_object* v_r_1829_; 
v_res_1828_ = l_Std_DHashMap_Internal_Raw_u2080_beq(v_00_u03b1_1820_, v_00_u03b2_1821_, v_inst_1822_, v_inst_1823_, v_inst_1824_, v_inst_1825_, v_m_u2081_1826_, v_m_u2082_1827_);
v_r_1829_ = lean_box(v_res_1828_);
return v_r_1829_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_diff___redArg___lam__0(lean_object* v_inst_1830_, lean_object* v_inst_1831_, lean_object* v_m_u2082_1832_, uint8_t v___x_1833_, lean_object* v_k_1834_, lean_object* v_x_1835_){
_start:
{
uint8_t v___x_1836_; 
v___x_1836_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v_inst_1830_, v_inst_1831_, v_m_u2082_1832_, v_k_1834_);
if (v___x_1836_ == 0)
{
return v___x_1833_;
}
else
{
uint8_t v___x_1837_; 
v___x_1837_ = 0;
return v___x_1837_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_diff___redArg___lam__0___boxed(lean_object* v_inst_1838_, lean_object* v_inst_1839_, lean_object* v_m_u2082_1840_, lean_object* v___x_1841_, lean_object* v_k_1842_, lean_object* v_x_1843_){
_start:
{
uint8_t v___x_71__boxed_1844_; uint8_t v_res_1845_; lean_object* v_r_1846_; 
v___x_71__boxed_1844_ = lean_unbox(v___x_1841_);
v_res_1845_ = l_Std_DHashMap_Internal_Raw_u2080_diff___redArg___lam__0(v_inst_1838_, v_inst_1839_, v_m_u2082_1840_, v___x_71__boxed_1844_, v_k_1842_, v_x_1843_);
lean_dec(v_x_1843_);
lean_dec_ref(v_m_u2082_1840_);
v_r_1846_ = lean_box(v_res_1845_);
return v_r_1846_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_diff___redArg(lean_object* v_inst_1847_, lean_object* v_inst_1848_, lean_object* v_m_u2081_1849_, lean_object* v_m_u2082_1850_){
_start:
{
lean_object* v_size_1851_; lean_object* v_size_1852_; uint8_t v___x_1853_; 
v_size_1851_ = lean_ctor_get(v_m_u2081_1849_, 0);
v_size_1852_ = lean_ctor_get(v_m_u2082_1850_, 0);
v___x_1853_ = lean_nat_dec_le(v_size_1851_, v_size_1852_);
if (v___x_1853_ == 0)
{
lean_object* v___f_1854_; lean_object* v___x_1855_; 
v___f_1854_ = ((lean_object*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___closed__0));
v___x_1855_ = l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(v___f_1854_, v_inst_1847_, v_inst_1848_, v_m_u2081_1849_, v_m_u2082_1850_);
return v___x_1855_;
}
else
{
lean_object* v___x_1856_; lean_object* v___f_1857_; lean_object* v___x_1858_; 
v___x_1856_ = lean_box(v___x_1853_);
v___f_1857_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_diff___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1857_, 0, v_inst_1847_);
lean_closure_set(v___f_1857_, 1, v_inst_1848_);
lean_closure_set(v___f_1857_, 2, v_m_u2082_1850_);
lean_closure_set(v___f_1857_, 3, v___x_1856_);
v___x_1858_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_1857_, v_m_u2081_1849_);
return v___x_1858_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_diff(lean_object* v_00_u03b1_1859_, lean_object* v_00_u03b2_1860_, lean_object* v_inst_1861_, lean_object* v_inst_1862_, lean_object* v_m_u2081_1863_, lean_object* v_m_u2082_1864_){
_start:
{
lean_object* v_size_1865_; lean_object* v_size_1866_; uint8_t v___x_1867_; 
v_size_1865_ = lean_ctor_get(v_m_u2081_1863_, 0);
v_size_1866_ = lean_ctor_get(v_m_u2082_1864_, 0);
v___x_1867_ = lean_nat_dec_le(v_size_1865_, v_size_1866_);
if (v___x_1867_ == 0)
{
lean_object* v___f_1868_; lean_object* v___x_1869_; 
v___f_1868_ = ((lean_object*)(l_Std_DHashMap_Internal_Raw_u2080_union___redArg___closed__0));
v___x_1869_ = l_Std_DHashMap_Internal_Raw_u2080_eraseManyEntries___redArg(v___f_1868_, v_inst_1861_, v_inst_1862_, v_m_u2081_1863_, v_m_u2082_1864_);
return v___x_1869_;
}
else
{
lean_object* v___x_1870_; lean_object* v___f_1871_; lean_object* v___x_1872_; 
v___x_1870_ = lean_box(v___x_1867_);
v___f_1871_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_diff___redArg___lam__0___boxed), 6, 4);
lean_closure_set(v___f_1871_, 0, v_inst_1861_);
lean_closure_set(v___f_1871_, 1, v_inst_1862_);
lean_closure_set(v___f_1871_, 2, v_m_u2082_1864_);
lean_closure_set(v___f_1871_, 3, v___x_1870_);
v___x_1872_ = l_Std_DHashMap_Internal_Raw_u2080_filter___redArg(v___f_1871_, v_m_u2081_1863_);
return v___x_1872_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object* v_inst_1873_, lean_object* v_inst_1874_, lean_object* v_m_1875_, lean_object* v_a_1876_){
_start:
{
lean_object* v_buckets_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; uint64_t v___x_1880_; uint64_t v___x_1881_; uint64_t v___x_1882_; uint64_t v___x_1883_; uint64_t v_fold_1884_; uint64_t v___x_1885_; uint64_t v___x_1886_; uint64_t v___x_1887_; size_t v___x_1888_; size_t v___x_1889_; size_t v___x_1890_; size_t v___x_1891_; size_t v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; 
v_buckets_1877_ = lean_ctor_get(v_m_1875_, 1);
v___x_1878_ = lean_array_get_size(v_buckets_1877_);
lean_inc(v_a_1876_);
v___x_1879_ = lean_apply_1(v_inst_1874_, v_a_1876_);
v___x_1880_ = 32ULL;
v___x_1881_ = lean_unbox_uint64(v___x_1879_);
v___x_1882_ = lean_uint64_shift_right(v___x_1881_, v___x_1880_);
v___x_1883_ = lean_unbox_uint64(v___x_1879_);
lean_dec_ref(v___x_1879_);
v_fold_1884_ = lean_uint64_xor(v___x_1883_, v___x_1882_);
v___x_1885_ = 16ULL;
v___x_1886_ = lean_uint64_shift_right(v_fold_1884_, v___x_1885_);
v___x_1887_ = lean_uint64_xor(v_fold_1884_, v___x_1886_);
v___x_1888_ = lean_uint64_to_usize(v___x_1887_);
v___x_1889_ = lean_usize_of_nat(v___x_1878_);
v___x_1890_ = ((size_t)1ULL);
v___x_1891_ = lean_usize_sub(v___x_1889_, v___x_1890_);
v___x_1892_ = lean_usize_land(v___x_1888_, v___x_1891_);
v___x_1893_ = lean_array_uget_borrowed(v_buckets_1877_, v___x_1892_);
lean_inc(v___x_1893_);
v___x_1894_ = l_Std_DHashMap_Internal_AssocList_get_x3f___redArg(v_inst_1873_, v_a_1876_, v___x_1893_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg___boxed(lean_object* v_inst_1895_, lean_object* v_inst_1896_, lean_object* v_m_1897_, lean_object* v_a_1898_){
_start:
{
lean_object* v_res_1899_; 
v_res_1899_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1895_, v_inst_1896_, v_m_1897_, v_a_1898_);
lean_dec_ref(v_m_1897_);
return v_res_1899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f(lean_object* v_00_u03b1_1900_, lean_object* v_00_u03b2_1901_, lean_object* v_inst_1902_, lean_object* v_inst_1903_, lean_object* v_m_1904_, lean_object* v_a_1905_){
_start:
{
lean_object* v___x_1906_; 
v___x_1906_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1902_, v_inst_1903_, v_m_1904_, v_a_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___boxed(lean_object* v_00_u03b1_1907_, lean_object* v_00_u03b2_1908_, lean_object* v_inst_1909_, lean_object* v_inst_1910_, lean_object* v_m_1911_, lean_object* v_a_1912_){
_start:
{
lean_object* v_res_1913_; 
v_res_1913_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f(v_00_u03b1_1907_, v_00_u03b2_1908_, v_inst_1909_, v_inst_1910_, v_m_1911_, v_a_1912_);
lean_dec_ref(v_m_1911_);
return v_res_1913_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___lam__0(lean_object* v_inst_1914_, lean_object* v_inst_1915_, lean_object* v_m_u2082_1916_, lean_object* v_inst_1917_, uint8_t v___x_1918_, lean_object* v___x_1919_, lean_object* v___x_1920_, lean_object* v_a_1921_, lean_object* v_b_1922_, lean_object* v_acc_1923_){
_start:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; uint8_t v___x_1926_; 
v___x_1924_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_1914_, v_inst_1915_, v_m_u2082_1916_, v_a_1921_);
v___x_1925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1925_, 0, v_b_1922_);
v___x_1926_ = l_instBEqOption_beq___redArg(v_inst_1917_, v___x_1924_, v___x_1925_);
if (v___x_1926_ == 0)
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; 
lean_dec_ref(v___x_1920_);
v___x_1927_ = lean_box(v___x_1918_);
v___x_1928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1927_);
v___x_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1928_);
lean_ctor_set(v___x_1929_, 1, v___x_1919_);
v___x_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1930_, 0, v___x_1929_);
return v___x_1930_;
}
else
{
lean_object* v___x_1931_; 
v___x_1931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1920_);
return v___x_1931_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___lam__0___boxed(lean_object* v_inst_1932_, lean_object* v_inst_1933_, lean_object* v_m_u2082_1934_, lean_object* v_inst_1935_, lean_object* v___x_1936_, lean_object* v___x_1937_, lean_object* v___x_1938_, lean_object* v_a_1939_, lean_object* v_b_1940_, lean_object* v_acc_1941_){
_start:
{
uint8_t v___x_231__boxed_1942_; lean_object* v_res_1943_; 
v___x_231__boxed_1942_ = lean_unbox(v___x_1936_);
v_res_1943_ = l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___lam__0(v_inst_1932_, v_inst_1933_, v_m_u2082_1934_, v_inst_1935_, v___x_231__boxed_1942_, v___x_1937_, v___x_1938_, v_a_1939_, v_b_1940_, v_acc_1941_);
lean_dec_ref(v_acc_1941_);
lean_dec_ref(v_m_u2082_1934_);
return v_res_1943_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg(lean_object* v_inst_1944_, lean_object* v_inst_1945_, lean_object* v_inst_1946_, lean_object* v_m_u2081_1947_, lean_object* v_m_u2082_1948_){
_start:
{
lean_object* v_size_1949_; lean_object* v_buckets_1950_; lean_object* v_size_1951_; uint8_t v___x_1952_; 
v_size_1949_ = lean_ctor_get(v_m_u2081_1947_, 0);
lean_inc(v_size_1949_);
v_buckets_1950_ = lean_ctor_get(v_m_u2081_1947_, 1);
lean_inc_ref(v_buckets_1950_);
lean_dec_ref(v_m_u2081_1947_);
v_size_1951_ = lean_ctor_get(v_m_u2082_1948_, 0);
v___x_1952_ = lean_nat_dec_eq(v_size_1949_, v_size_1951_);
lean_dec(v_size_1949_);
if (v___x_1952_ == 0)
{
lean_dec_ref(v_buckets_1950_);
lean_dec_ref(v_m_u2082_1948_);
lean_dec_ref(v_inst_1946_);
lean_dec_ref(v_inst_1945_);
lean_dec_ref(v_inst_1944_);
return v___x_1952_;
}
else
{
uint8_t v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___f_1958_; lean_object* v___f_1959_; size_t v_sz_1960_; size_t v___x_1961_; lean_object* v___x_1962_; lean_object* v_fst_1963_; 
v___x_1953_ = 0;
v___x_1954_ = ((lean_object*)(l_Std_DHashMap_Internal_computeSize___redArg___closed__9));
v___x_1955_ = lean_box(0);
v___x_1956_ = ((lean_object*)(l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___closed__0));
v___x_1957_ = lean_box(v___x_1953_);
v___f_1958_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___lam__0___boxed), 10, 7);
lean_closure_set(v___f_1958_, 0, v_inst_1944_);
lean_closure_set(v___f_1958_, 1, v_inst_1945_);
lean_closure_set(v___f_1958_, 2, v_m_u2082_1948_);
lean_closure_set(v___f_1958_, 3, v_inst_1946_);
lean_closure_set(v___f_1958_, 4, v___x_1957_);
lean_closure_set(v___f_1958_, 5, v___x_1955_);
lean_closure_set(v___f_1958_, 6, v___x_1956_);
v___f_1959_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_beq___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1959_, 0, v___x_1954_);
lean_closure_set(v___f_1959_, 1, v___f_1958_);
v_sz_1960_ = lean_array_size(v_buckets_1950_);
v___x_1961_ = ((size_t)0ULL);
v___x_1962_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_1954_, v_buckets_1950_, v___f_1959_, v_sz_1960_, v___x_1961_, v___x_1956_);
v_fst_1963_ = lean_ctor_get(v___x_1962_, 0);
lean_inc(v_fst_1963_);
lean_dec(v___x_1962_);
if (!lean_is_scalar(v_fst_1963_))
{
lean_object* v_val_1964_; uint8_t v___x_1965_; 
v_val_1964_ = lean_ctor_get(v_fst_1963_, 0);
lean_inc(v_val_1964_);
lean_dec_ref_known(v_fst_1963_, 1);
v___x_1965_ = lean_unbox(v_val_1964_);
lean_dec(v_val_1964_);
return v___x_1965_;
}
else
{
return v___x_1952_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg___boxed(lean_object* v_inst_1966_, lean_object* v_inst_1967_, lean_object* v_inst_1968_, lean_object* v_m_u2081_1969_, lean_object* v_m_u2082_1970_){
_start:
{
uint8_t v_res_1971_; lean_object* v_r_1972_; 
v_res_1971_ = l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg(v_inst_1966_, v_inst_1967_, v_inst_1968_, v_m_u2081_1969_, v_m_u2082_1970_);
v_r_1972_ = lean_box(v_res_1971_);
return v_r_1972_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_Const_beq(lean_object* v_00_u03b1_1973_, lean_object* v_00_u03b2_1974_, lean_object* v_inst_1975_, lean_object* v_inst_1976_, lean_object* v_inst_1977_, lean_object* v_m_u2081_1978_, lean_object* v_m_u2082_1979_){
_start:
{
uint8_t v___x_1980_; 
v___x_1980_ = l_Std_DHashMap_Internal_Raw_u2080_Const_beq___redArg(v_inst_1975_, v_inst_1976_, v_inst_1977_, v_m_u2081_1978_, v_m_u2082_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_beq___boxed(lean_object* v_00_u03b1_1981_, lean_object* v_00_u03b2_1982_, lean_object* v_inst_1983_, lean_object* v_inst_1984_, lean_object* v_inst_1985_, lean_object* v_m_u2081_1986_, lean_object* v_m_u2082_1987_){
_start:
{
uint8_t v_res_1988_; lean_object* v_r_1989_; 
v_res_1988_ = l_Std_DHashMap_Internal_Raw_u2080_Const_beq(v_00_u03b1_1981_, v_00_u03b2_1982_, v_inst_1983_, v_inst_1984_, v_inst_1985_, v_m_u2081_1986_, v_m_u2082_1987_);
v_r_1989_ = lean_box(v_res_1988_);
return v_r_1989_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___redArg(lean_object* v_inst_1990_, lean_object* v_inst_1991_, lean_object* v_m_1992_, lean_object* v_a_1993_){
_start:
{
lean_object* v_buckets_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; uint64_t v___x_1997_; uint64_t v___x_1998_; uint64_t v___x_1999_; uint64_t v___x_2000_; uint64_t v_fold_2001_; uint64_t v___x_2002_; uint64_t v___x_2003_; uint64_t v___x_2004_; size_t v___x_2005_; size_t v___x_2006_; size_t v___x_2007_; size_t v___x_2008_; size_t v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; 
v_buckets_1994_ = lean_ctor_get(v_m_1992_, 1);
v___x_1995_ = lean_array_get_size(v_buckets_1994_);
lean_inc(v_a_1993_);
v___x_1996_ = lean_apply_1(v_inst_1991_, v_a_1993_);
v___x_1997_ = 32ULL;
v___x_1998_ = lean_unbox_uint64(v___x_1996_);
v___x_1999_ = lean_uint64_shift_right(v___x_1998_, v___x_1997_);
v___x_2000_ = lean_unbox_uint64(v___x_1996_);
lean_dec_ref(v___x_1996_);
v_fold_2001_ = lean_uint64_xor(v___x_2000_, v___x_1999_);
v___x_2002_ = 16ULL;
v___x_2003_ = lean_uint64_shift_right(v_fold_2001_, v___x_2002_);
v___x_2004_ = lean_uint64_xor(v_fold_2001_, v___x_2003_);
v___x_2005_ = lean_uint64_to_usize(v___x_2004_);
v___x_2006_ = lean_usize_of_nat(v___x_1995_);
v___x_2007_ = ((size_t)1ULL);
v___x_2008_ = lean_usize_sub(v___x_2006_, v___x_2007_);
v___x_2009_ = lean_usize_land(v___x_2005_, v___x_2008_);
v___x_2010_ = lean_array_uget_borrowed(v_buckets_1994_, v___x_2009_);
lean_inc(v___x_2010_);
v___x_2011_ = l_Std_DHashMap_Internal_AssocList_get___redArg(v_inst_1990_, v_a_1993_, v___x_2010_);
return v___x_2011_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___redArg___boxed(lean_object* v_inst_2012_, lean_object* v_inst_2013_, lean_object* v_m_2014_, lean_object* v_a_2015_){
_start:
{
lean_object* v_res_2016_; 
v_res_2016_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___redArg(v_inst_2012_, v_inst_2013_, v_m_2014_, v_a_2015_);
lean_dec_ref(v_m_2014_);
return v_res_2016_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get(lean_object* v_00_u03b1_2017_, lean_object* v_00_u03b2_2018_, lean_object* v_inst_2019_, lean_object* v_inst_2020_, lean_object* v_m_2021_, lean_object* v_a_2022_, lean_object* v_hma_2023_){
_start:
{
lean_object* v___x_2024_; 
v___x_2024_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get___redArg(v_inst_2019_, v_inst_2020_, v_m_2021_, v_a_2022_);
return v___x_2024_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get___boxed(lean_object* v_00_u03b1_2025_, lean_object* v_00_u03b2_2026_, lean_object* v_inst_2027_, lean_object* v_inst_2028_, lean_object* v_m_2029_, lean_object* v_a_2030_, lean_object* v_hma_2031_){
_start:
{
lean_object* v_res_2032_; 
v_res_2032_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get(v_00_u03b1_2025_, v_00_u03b2_2026_, v_inst_2027_, v_inst_2028_, v_m_2029_, v_a_2030_, v_hma_2031_);
lean_dec_ref(v_m_2029_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(lean_object* v_inst_2033_, lean_object* v_inst_2034_, lean_object* v_m_2035_, lean_object* v_a_2036_, lean_object* v_fallback_2037_){
_start:
{
lean_object* v_buckets_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; uint64_t v___x_2041_; uint64_t v___x_2042_; uint64_t v___x_2043_; uint64_t v___x_2044_; uint64_t v_fold_2045_; uint64_t v___x_2046_; uint64_t v___x_2047_; uint64_t v___x_2048_; size_t v___x_2049_; size_t v___x_2050_; size_t v___x_2051_; size_t v___x_2052_; size_t v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; 
v_buckets_2038_ = lean_ctor_get(v_m_2035_, 1);
v___x_2039_ = lean_array_get_size(v_buckets_2038_);
lean_inc(v_a_2036_);
v___x_2040_ = lean_apply_1(v_inst_2034_, v_a_2036_);
v___x_2041_ = 32ULL;
v___x_2042_ = lean_unbox_uint64(v___x_2040_);
v___x_2043_ = lean_uint64_shift_right(v___x_2042_, v___x_2041_);
v___x_2044_ = lean_unbox_uint64(v___x_2040_);
lean_dec_ref(v___x_2040_);
v_fold_2045_ = lean_uint64_xor(v___x_2044_, v___x_2043_);
v___x_2046_ = 16ULL;
v___x_2047_ = lean_uint64_shift_right(v_fold_2045_, v___x_2046_);
v___x_2048_ = lean_uint64_xor(v_fold_2045_, v___x_2047_);
v___x_2049_ = lean_uint64_to_usize(v___x_2048_);
v___x_2050_ = lean_usize_of_nat(v___x_2039_);
v___x_2051_ = ((size_t)1ULL);
v___x_2052_ = lean_usize_sub(v___x_2050_, v___x_2051_);
v___x_2053_ = lean_usize_land(v___x_2049_, v___x_2052_);
v___x_2054_ = lean_array_uget_borrowed(v_buckets_2038_, v___x_2053_);
lean_inc(v___x_2054_);
v___x_2055_ = l_Std_DHashMap_Internal_AssocList_getD___redArg(v_inst_2033_, v_a_2036_, v_fallback_2037_, v___x_2054_);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg___boxed(lean_object* v_inst_2056_, lean_object* v_inst_2057_, lean_object* v_m_2058_, lean_object* v_a_2059_, lean_object* v_fallback_2060_){
_start:
{
lean_object* v_res_2061_; 
v_res_2061_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(v_inst_2056_, v_inst_2057_, v_m_2058_, v_a_2059_, v_fallback_2060_);
lean_dec(v_fallback_2060_);
lean_dec_ref(v_m_2058_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD(lean_object* v_00_u03b1_2062_, lean_object* v_00_u03b2_2063_, lean_object* v_inst_2064_, lean_object* v_inst_2065_, lean_object* v_m_2066_, lean_object* v_a_2067_, lean_object* v_fallback_2068_){
_start:
{
lean_object* v___x_2069_; 
v___x_2069_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___redArg(v_inst_2064_, v_inst_2065_, v_m_2066_, v_a_2067_, v_fallback_2068_);
return v___x_2069_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___boxed(lean_object* v_00_u03b1_2070_, lean_object* v_00_u03b2_2071_, lean_object* v_inst_2072_, lean_object* v_inst_2073_, lean_object* v_m_2074_, lean_object* v_a_2075_, lean_object* v_fallback_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD(v_00_u03b1_2070_, v_00_u03b2_2071_, v_inst_2072_, v_inst_2073_, v_m_2074_, v_a_2075_, v_fallback_2076_);
lean_dec(v_fallback_2076_);
lean_dec_ref(v_m_2074_);
return v_res_2077_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg(lean_object* v_inst_2078_, lean_object* v_inst_2079_, lean_object* v_inst_2080_, lean_object* v_m_2081_, lean_object* v_a_2082_){
_start:
{
lean_object* v_buckets_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; uint64_t v___x_2086_; uint64_t v___x_2087_; uint64_t v___x_2088_; uint64_t v___x_2089_; uint64_t v_fold_2090_; uint64_t v___x_2091_; uint64_t v___x_2092_; uint64_t v___x_2093_; size_t v___x_2094_; size_t v___x_2095_; size_t v___x_2096_; size_t v___x_2097_; size_t v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
v_buckets_2083_ = lean_ctor_get(v_m_2081_, 1);
v___x_2084_ = lean_array_get_size(v_buckets_2083_);
lean_inc(v_a_2082_);
v___x_2085_ = lean_apply_1(v_inst_2079_, v_a_2082_);
v___x_2086_ = 32ULL;
v___x_2087_ = lean_unbox_uint64(v___x_2085_);
v___x_2088_ = lean_uint64_shift_right(v___x_2087_, v___x_2086_);
v___x_2089_ = lean_unbox_uint64(v___x_2085_);
lean_dec_ref(v___x_2085_);
v_fold_2090_ = lean_uint64_xor(v___x_2089_, v___x_2088_);
v___x_2091_ = 16ULL;
v___x_2092_ = lean_uint64_shift_right(v_fold_2090_, v___x_2091_);
v___x_2093_ = lean_uint64_xor(v_fold_2090_, v___x_2092_);
v___x_2094_ = lean_uint64_to_usize(v___x_2093_);
v___x_2095_ = lean_usize_of_nat(v___x_2084_);
v___x_2096_ = ((size_t)1ULL);
v___x_2097_ = lean_usize_sub(v___x_2095_, v___x_2096_);
v___x_2098_ = lean_usize_land(v___x_2094_, v___x_2097_);
v___x_2099_ = lean_array_uget_borrowed(v_buckets_2083_, v___x_2098_);
lean_inc(v___x_2099_);
v___x_2100_ = l_Std_DHashMap_Internal_AssocList_get_x21___redArg(v_inst_2078_, v_inst_2080_, v_a_2082_, v___x_2099_);
return v___x_2100_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg___boxed(lean_object* v_inst_2101_, lean_object* v_inst_2102_, lean_object* v_inst_2103_, lean_object* v_m_2104_, lean_object* v_a_2105_){
_start:
{
lean_object* v_res_2106_; 
v_res_2106_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg(v_inst_2101_, v_inst_2102_, v_inst_2103_, v_m_2104_, v_a_2105_);
lean_dec_ref(v_m_2104_);
lean_dec(v_inst_2103_);
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21(lean_object* v_00_u03b1_2107_, lean_object* v_00_u03b2_2108_, lean_object* v_inst_2109_, lean_object* v_inst_2110_, lean_object* v_inst_2111_, lean_object* v_m_2112_, lean_object* v_a_2113_){
_start:
{
lean_object* v___x_2114_; 
v___x_2114_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___redArg(v_inst_2109_, v_inst_2110_, v_inst_2111_, v_m_2112_, v_a_2113_);
return v___x_2114_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___boxed(lean_object* v_00_u03b1_2115_, lean_object* v_00_u03b2_2116_, lean_object* v_inst_2117_, lean_object* v_inst_2118_, lean_object* v_inst_2119_, lean_object* v_m_2120_, lean_object* v_a_2121_){
_start:
{
lean_object* v_res_2122_; 
v_res_2122_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21(v_00_u03b1_2115_, v_00_u03b2_2116_, v_inst_2117_, v_inst_2118_, v_inst_2119_, v_m_2120_, v_a_2121_);
lean_dec_ref(v_m_2120_);
lean_dec(v_inst_2119_);
return v_res_2122_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getThenInsertIfNew_x3f___redArg(lean_object* v_inst_2123_, lean_object* v_inst_2124_, lean_object* v_m_2125_, lean_object* v_a_2126_, lean_object* v_b_2127_){
_start:
{
lean_object* v_size_2128_; lean_object* v_buckets_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; uint64_t v___x_2132_; uint64_t v___x_2133_; uint64_t v___x_2134_; uint64_t v___x_2135_; uint64_t v_fold_2136_; uint64_t v___x_2137_; uint64_t v___x_2138_; uint64_t v___x_2139_; size_t v___x_2140_; size_t v___x_2141_; size_t v___x_2142_; size_t v___x_2143_; size_t v___x_2144_; lean_object* v_bkt_2145_; lean_object* v___x_2146_; 
v_size_2128_ = lean_ctor_get(v_m_2125_, 0);
v_buckets_2129_ = lean_ctor_get(v_m_2125_, 1);
v___x_2130_ = lean_array_get_size(v_buckets_2129_);
lean_inc_ref(v_inst_2124_);
lean_inc_n(v_a_2126_, 2);
v___x_2131_ = lean_apply_1(v_inst_2124_, v_a_2126_);
v___x_2132_ = 32ULL;
v___x_2133_ = lean_unbox_uint64(v___x_2131_);
v___x_2134_ = lean_uint64_shift_right(v___x_2133_, v___x_2132_);
v___x_2135_ = lean_unbox_uint64(v___x_2131_);
lean_dec_ref(v___x_2131_);
v_fold_2136_ = lean_uint64_xor(v___x_2135_, v___x_2134_);
v___x_2137_ = 16ULL;
v___x_2138_ = lean_uint64_shift_right(v_fold_2136_, v___x_2137_);
v___x_2139_ = lean_uint64_xor(v_fold_2136_, v___x_2138_);
v___x_2140_ = lean_uint64_to_usize(v___x_2139_);
v___x_2141_ = lean_usize_of_nat(v___x_2130_);
v___x_2142_ = ((size_t)1ULL);
v___x_2143_ = lean_usize_sub(v___x_2141_, v___x_2142_);
v___x_2144_ = lean_usize_land(v___x_2140_, v___x_2143_);
v_bkt_2145_ = lean_array_uget_borrowed(v_buckets_2129_, v___x_2144_);
lean_inc(v_bkt_2145_);
v___x_2146_ = l_Std_DHashMap_Internal_AssocList_get_x3f___redArg(v_inst_2123_, v_a_2126_, v_bkt_2145_);
if (!lean_is_scalar(v___x_2146_))
{
lean_object* v___x_2172_; 
lean_dec(v_b_2127_);
lean_dec(v_a_2126_);
lean_dec_ref(v_inst_2124_);
v___x_2172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2172_, 0, v___x_2146_);
lean_ctor_set(v___x_2172_, 1, v_m_2125_);
return v___x_2172_;
}
else
{
lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2169_; 
lean_inc_ref(v_buckets_2129_);
lean_inc(v_size_2128_);
v_isSharedCheck_2169_ = !lean_is_exclusive(v_m_2125_);
if (v_isSharedCheck_2169_ == 0)
{
lean_object* v_unused_2170_; lean_object* v_unused_2171_; 
v_unused_2170_ = lean_ctor_get(v_m_2125_, 1);
lean_dec(v_unused_2170_);
v_unused_2171_ = lean_ctor_get(v_m_2125_, 0);
lean_dec(v_unused_2171_);
v___x_2148_ = v_m_2125_;
v_isShared_2149_ = v_isSharedCheck_2169_;
goto v_resetjp_2147_;
}
else
{
lean_dec(v_m_2125_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2169_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2150_; lean_object* v_size_x27_2151_; lean_object* v___x_2152_; lean_object* v_buckets_x27_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; 
v___x_2150_ = lean_unsigned_to_nat(1u);
v_size_x27_2151_ = lean_nat_add(v_size_2128_, v___x_2150_);
lean_dec(v_size_2128_);
lean_inc(v_bkt_2145_);
v___x_2152_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2152_, 0, v_a_2126_);
lean_ctor_set(v___x_2152_, 1, v_b_2127_);
lean_ctor_set(v___x_2152_, 2, v_bkt_2145_);
v_buckets_x27_2153_ = lean_array_uset(v_buckets_2129_, v___x_2144_, v___x_2152_);
v___x_2154_ = lean_unsigned_to_nat(4u);
v___x_2155_ = lean_nat_mul(v_size_x27_2151_, v___x_2154_);
v___x_2156_ = lean_unsigned_to_nat(3u);
v___x_2157_ = lean_nat_div(v___x_2155_, v___x_2156_);
lean_dec(v___x_2155_);
v___x_2158_ = lean_array_get_size(v_buckets_x27_2153_);
v___x_2159_ = lean_nat_dec_le(v___x_2157_, v___x_2158_);
lean_dec(v___x_2157_);
if (v___x_2159_ == 0)
{
lean_object* v_val_2160_; lean_object* v___x_2162_; 
v_val_2160_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_2124_, v_buckets_x27_2153_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 1, v_val_2160_);
lean_ctor_set(v___x_2148_, 0, v_size_x27_2151_);
v___x_2162_ = v___x_2148_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v_size_x27_2151_);
lean_ctor_set(v_reuseFailAlloc_2164_, 1, v_val_2160_);
v___x_2162_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
lean_object* v___x_2163_; 
v___x_2163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2163_, 0, v___x_2146_);
lean_ctor_set(v___x_2163_, 1, v___x_2162_);
return v___x_2163_;
}
}
else
{
lean_object* v___x_2166_; 
lean_dec_ref(v_inst_2124_);
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 1, v_buckets_x27_2153_);
lean_ctor_set(v___x_2148_, 0, v_size_x27_2151_);
v___x_2166_ = v___x_2148_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2168_; 
v_reuseFailAlloc_2168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2168_, 0, v_size_x27_2151_);
lean_ctor_set(v_reuseFailAlloc_2168_, 1, v_buckets_x27_2153_);
v___x_2166_ = v_reuseFailAlloc_2168_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
lean_object* v___x_2167_; 
v___x_2167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2146_);
lean_ctor_set(v___x_2167_, 1, v___x_2166_);
return v___x_2167_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getThenInsertIfNew_x3f(lean_object* v_00_u03b1_2173_, lean_object* v_00_u03b2_2174_, lean_object* v_inst_2175_, lean_object* v_inst_2176_, lean_object* v_m_2177_, lean_object* v_a_2178_, lean_object* v_b_2179_){
_start:
{
lean_object* v_size_2180_; lean_object* v_buckets_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; uint64_t v___x_2184_; uint64_t v___x_2185_; uint64_t v___x_2186_; uint64_t v___x_2187_; uint64_t v_fold_2188_; uint64_t v___x_2189_; uint64_t v___x_2190_; uint64_t v___x_2191_; size_t v___x_2192_; size_t v___x_2193_; size_t v___x_2194_; size_t v___x_2195_; size_t v___x_2196_; lean_object* v_bkt_2197_; lean_object* v___x_2198_; 
v_size_2180_ = lean_ctor_get(v_m_2177_, 0);
v_buckets_2181_ = lean_ctor_get(v_m_2177_, 1);
v___x_2182_ = lean_array_get_size(v_buckets_2181_);
lean_inc_ref(v_inst_2176_);
lean_inc_n(v_a_2178_, 2);
v___x_2183_ = lean_apply_1(v_inst_2176_, v_a_2178_);
v___x_2184_ = 32ULL;
v___x_2185_ = lean_unbox_uint64(v___x_2183_);
v___x_2186_ = lean_uint64_shift_right(v___x_2185_, v___x_2184_);
v___x_2187_ = lean_unbox_uint64(v___x_2183_);
lean_dec_ref(v___x_2183_);
v_fold_2188_ = lean_uint64_xor(v___x_2187_, v___x_2186_);
v___x_2189_ = 16ULL;
v___x_2190_ = lean_uint64_shift_right(v_fold_2188_, v___x_2189_);
v___x_2191_ = lean_uint64_xor(v_fold_2188_, v___x_2190_);
v___x_2192_ = lean_uint64_to_usize(v___x_2191_);
v___x_2193_ = lean_usize_of_nat(v___x_2182_);
v___x_2194_ = ((size_t)1ULL);
v___x_2195_ = lean_usize_sub(v___x_2193_, v___x_2194_);
v___x_2196_ = lean_usize_land(v___x_2192_, v___x_2195_);
v_bkt_2197_ = lean_array_uget_borrowed(v_buckets_2181_, v___x_2196_);
lean_inc(v_bkt_2197_);
v___x_2198_ = l_Std_DHashMap_Internal_AssocList_get_x3f___redArg(v_inst_2175_, v_a_2178_, v_bkt_2197_);
if (!lean_is_scalar(v___x_2198_))
{
lean_object* v___x_2224_; 
lean_dec(v_b_2179_);
lean_dec(v_a_2178_);
lean_dec_ref(v_inst_2176_);
v___x_2224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2224_, 0, v___x_2198_);
lean_ctor_set(v___x_2224_, 1, v_m_2177_);
return v___x_2224_;
}
else
{
lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2221_; 
lean_inc_ref(v_buckets_2181_);
lean_inc(v_size_2180_);
v_isSharedCheck_2221_ = !lean_is_exclusive(v_m_2177_);
if (v_isSharedCheck_2221_ == 0)
{
lean_object* v_unused_2222_; lean_object* v_unused_2223_; 
v_unused_2222_ = lean_ctor_get(v_m_2177_, 1);
lean_dec(v_unused_2222_);
v_unused_2223_ = lean_ctor_get(v_m_2177_, 0);
lean_dec(v_unused_2223_);
v___x_2200_ = v_m_2177_;
v_isShared_2201_ = v_isSharedCheck_2221_;
goto v_resetjp_2199_;
}
else
{
lean_dec(v_m_2177_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2221_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
lean_object* v___x_2202_; lean_object* v_size_x27_2203_; lean_object* v___x_2204_; lean_object* v_buckets_x27_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v___x_2202_ = lean_unsigned_to_nat(1u);
v_size_x27_2203_ = lean_nat_add(v_size_2180_, v___x_2202_);
lean_dec(v_size_2180_);
lean_inc(v_bkt_2197_);
v___x_2204_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2204_, 0, v_a_2178_);
lean_ctor_set(v___x_2204_, 1, v_b_2179_);
lean_ctor_set(v___x_2204_, 2, v_bkt_2197_);
v_buckets_x27_2205_ = lean_array_uset(v_buckets_2181_, v___x_2196_, v___x_2204_);
v___x_2206_ = lean_unsigned_to_nat(4u);
v___x_2207_ = lean_nat_mul(v_size_x27_2203_, v___x_2206_);
v___x_2208_ = lean_unsigned_to_nat(3u);
v___x_2209_ = lean_nat_div(v___x_2207_, v___x_2208_);
lean_dec(v___x_2207_);
v___x_2210_ = lean_array_get_size(v_buckets_x27_2205_);
v___x_2211_ = lean_nat_dec_le(v___x_2209_, v___x_2210_);
lean_dec(v___x_2209_);
if (v___x_2211_ == 0)
{
lean_object* v_val_2212_; lean_object* v___x_2214_; 
v_val_2212_ = l_Std_DHashMap_Internal_Raw_u2080_expand___redArg(v_inst_2176_, v_buckets_x27_2205_);
if (v_isShared_2201_ == 0)
{
lean_ctor_set(v___x_2200_, 1, v_val_2212_);
lean_ctor_set(v___x_2200_, 0, v_size_x27_2203_);
v___x_2214_ = v___x_2200_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v_size_x27_2203_);
lean_ctor_set(v_reuseFailAlloc_2216_, 1, v_val_2212_);
v___x_2214_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
lean_object* v___x_2215_; 
v___x_2215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2198_);
lean_ctor_set(v___x_2215_, 1, v___x_2214_);
return v___x_2215_;
}
}
else
{
lean_object* v___x_2218_; 
lean_dec_ref(v_inst_2176_);
if (v_isShared_2201_ == 0)
{
lean_ctor_set(v___x_2200_, 1, v_buckets_x27_2205_);
lean_ctor_set(v___x_2200_, 0, v_size_x27_2203_);
v___x_2218_ = v___x_2200_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v_size_x27_2203_);
lean_ctor_set(v_reuseFailAlloc_2220_, 1, v_buckets_x27_2205_);
v___x_2218_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2198_);
lean_ctor_set(v___x_2219_, 1, v___x_2218_);
return v___x_2219_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___redArg___lam__0(lean_object* v_inst_2225_, lean_object* v_inst_2226_, lean_object* v_x_2227_, lean_object* v_____s_2228_){
_start:
{
lean_object* v_fst_2229_; lean_object* v_snd_2230_; lean_object* v_r_2231_; lean_object* v___x_2232_; 
v_fst_2229_ = lean_ctor_get(v_x_2227_, 0);
lean_inc(v_fst_2229_);
v_snd_2230_ = lean_ctor_get(v_x_2227_, 1);
lean_inc(v_snd_2230_);
lean_dec_ref(v_x_2227_);
v_r_2231_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_2225_, v_inst_2226_, v_____s_2228_, v_fst_2229_, v_snd_2230_);
v___x_2232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2232_, 0, v_r_2231_);
return v___x_2232_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___redArg(lean_object* v_inst_2233_, lean_object* v_inst_2234_, lean_object* v_inst_2235_, lean_object* v_m_2236_, lean_object* v_l_2237_){
_start:
{
lean_object* v___f_2238_; lean_object* v___x_2239_; 
v___f_2238_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2238_, 0, v_inst_2234_);
lean_closure_set(v___f_2238_, 1, v_inst_2235_);
v___x_2239_ = lean_apply_4(v_inst_2233_, lean_box(0), v_l_2237_, v_m_2236_, v___f_2238_);
return v___x_2239_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany(lean_object* v_00_u03b1_2240_, lean_object* v_00_u03b2_2241_, lean_object* v_00_u03c1_2242_, lean_object* v_inst_2243_, lean_object* v_inst_2244_, lean_object* v_inst_2245_, lean_object* v_m_2246_, lean_object* v_l_2247_){
_start:
{
lean_object* v___x_2248_; 
v___x_2248_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___redArg(v_inst_2243_, v_inst_2244_, v_inst_2245_, v_m_2246_, v_l_2247_);
return v___x_2248_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg___lam__0(lean_object* v_inst_2249_, lean_object* v_inst_2250_, lean_object* v_a_2251_, lean_object* v_____s_2252_){
_start:
{
lean_object* v___x_2253_; lean_object* v_r_2254_; lean_object* v___x_2255_; 
v___x_2253_ = lean_box(0);
v_r_2254_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_2249_, v_inst_2250_, v_____s_2252_, v_a_2251_, v___x_2253_);
v___x_2255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2255_, 0, v_r_2254_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(lean_object* v_inst_2256_, lean_object* v_inst_2257_, lean_object* v_inst_2258_, lean_object* v_m_2259_, lean_object* v_l_2260_){
_start:
{
lean_object* v___f_2261_; lean_object* v___x_2262_; 
v___f_2261_ = lean_alloc_closure((void*)(l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg___lam__0), 4, 2);
lean_closure_set(v___f_2261_, 0, v_inst_2257_);
lean_closure_set(v___f_2261_, 1, v_inst_2258_);
v___x_2262_ = lean_apply_4(v_inst_2256_, lean_box(0), v_l_2260_, v_m_2259_, v___f_2261_);
return v___x_2262_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit(lean_object* v_00_u03b1_2263_, lean_object* v_00_u03c1_2264_, lean_object* v_inst_2265_, lean_object* v_inst_2266_, lean_object* v_inst_2267_, lean_object* v_m_2268_, lean_object* v_l_2269_){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertManyIfNewUnit___redArg(v_inst_2265_, v_inst_2266_, v_inst_2267_, v_m_2268_, v_l_2269_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(lean_object* v_inst_2271_, lean_object* v_inst_2272_, lean_object* v_m_2273_, lean_object* v_a_2274_){
_start:
{
lean_object* v_buckets_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; uint64_t v___x_2278_; uint64_t v___x_2279_; uint64_t v___x_2280_; uint64_t v___x_2281_; uint64_t v_fold_2282_; uint64_t v___x_2283_; uint64_t v___x_2284_; uint64_t v___x_2285_; size_t v___x_2286_; size_t v___x_2287_; size_t v___x_2288_; size_t v___x_2289_; size_t v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
v_buckets_2275_ = lean_ctor_get(v_m_2273_, 1);
v___x_2276_ = lean_array_get_size(v_buckets_2275_);
lean_inc(v_a_2274_);
v___x_2277_ = lean_apply_1(v_inst_2272_, v_a_2274_);
v___x_2278_ = 32ULL;
v___x_2279_ = lean_unbox_uint64(v___x_2277_);
v___x_2280_ = lean_uint64_shift_right(v___x_2279_, v___x_2278_);
v___x_2281_ = lean_unbox_uint64(v___x_2277_);
lean_dec_ref(v___x_2277_);
v_fold_2282_ = lean_uint64_xor(v___x_2281_, v___x_2280_);
v___x_2283_ = 16ULL;
v___x_2284_ = lean_uint64_shift_right(v_fold_2282_, v___x_2283_);
v___x_2285_ = lean_uint64_xor(v_fold_2282_, v___x_2284_);
v___x_2286_ = lean_uint64_to_usize(v___x_2285_);
v___x_2287_ = lean_usize_of_nat(v___x_2276_);
v___x_2288_ = ((size_t)1ULL);
v___x_2289_ = lean_usize_sub(v___x_2287_, v___x_2288_);
v___x_2290_ = lean_usize_land(v___x_2286_, v___x_2289_);
v___x_2291_ = lean_array_uget_borrowed(v_buckets_2275_, v___x_2290_);
lean_inc(v___x_2291_);
v___x_2292_ = l_Std_DHashMap_Internal_AssocList_getKey_x3f___redArg(v_inst_2271_, v_a_2274_, v___x_2291_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg___boxed(lean_object* v_inst_2293_, lean_object* v_inst_2294_, lean_object* v_m_2295_, lean_object* v_a_2296_){
_start:
{
lean_object* v_res_2297_; 
v_res_2297_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(v_inst_2293_, v_inst_2294_, v_m_2295_, v_a_2296_);
lean_dec_ref(v_m_2295_);
return v_res_2297_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f(lean_object* v_00_u03b1_2298_, lean_object* v_00_u03b2_2299_, lean_object* v_inst_2300_, lean_object* v_inst_2301_, lean_object* v_m_2302_, lean_object* v_a_2303_){
_start:
{
lean_object* v___x_2304_; 
v___x_2304_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(v_inst_2300_, v_inst_2301_, v_m_2302_, v_a_2303_);
return v___x_2304_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___boxed(lean_object* v_00_u03b1_2305_, lean_object* v_00_u03b2_2306_, lean_object* v_inst_2307_, lean_object* v_inst_2308_, lean_object* v_m_2309_, lean_object* v_a_2310_){
_start:
{
lean_object* v_res_2311_; 
v_res_2311_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f(v_00_u03b1_2305_, v_00_u03b2_2306_, v_inst_2307_, v_inst_2308_, v_m_2309_, v_a_2310_);
lean_dec_ref(v_m_2309_);
return v_res_2311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(lean_object* v_inst_2312_, lean_object* v_inst_2313_, lean_object* v_m_2314_, lean_object* v_a_2315_){
_start:
{
lean_object* v_buckets_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; uint64_t v___x_2319_; uint64_t v___x_2320_; uint64_t v___x_2321_; uint64_t v___x_2322_; uint64_t v_fold_2323_; uint64_t v___x_2324_; uint64_t v___x_2325_; uint64_t v___x_2326_; size_t v___x_2327_; size_t v___x_2328_; size_t v___x_2329_; size_t v___x_2330_; size_t v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; 
v_buckets_2316_ = lean_ctor_get(v_m_2314_, 1);
v___x_2317_ = lean_array_get_size(v_buckets_2316_);
lean_inc(v_a_2315_);
v___x_2318_ = lean_apply_1(v_inst_2313_, v_a_2315_);
v___x_2319_ = 32ULL;
v___x_2320_ = lean_unbox_uint64(v___x_2318_);
v___x_2321_ = lean_uint64_shift_right(v___x_2320_, v___x_2319_);
v___x_2322_ = lean_unbox_uint64(v___x_2318_);
lean_dec_ref(v___x_2318_);
v_fold_2323_ = lean_uint64_xor(v___x_2322_, v___x_2321_);
v___x_2324_ = 16ULL;
v___x_2325_ = lean_uint64_shift_right(v_fold_2323_, v___x_2324_);
v___x_2326_ = lean_uint64_xor(v_fold_2323_, v___x_2325_);
v___x_2327_ = lean_uint64_to_usize(v___x_2326_);
v___x_2328_ = lean_usize_of_nat(v___x_2317_);
v___x_2329_ = ((size_t)1ULL);
v___x_2330_ = lean_usize_sub(v___x_2328_, v___x_2329_);
v___x_2331_ = lean_usize_land(v___x_2327_, v___x_2330_);
v___x_2332_ = lean_array_uget_borrowed(v_buckets_2316_, v___x_2331_);
lean_inc(v___x_2332_);
v___x_2333_ = l_Std_DHashMap_Internal_AssocList_getKey___redArg(v_inst_2312_, v_a_2315_, v___x_2332_);
return v___x_2333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg___boxed(lean_object* v_inst_2334_, lean_object* v_inst_2335_, lean_object* v_m_2336_, lean_object* v_a_2337_){
_start:
{
lean_object* v_res_2338_; 
v_res_2338_ = l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(v_inst_2334_, v_inst_2335_, v_m_2336_, v_a_2337_);
lean_dec_ref(v_m_2336_);
return v_res_2338_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey(lean_object* v_00_u03b1_2339_, lean_object* v_00_u03b2_2340_, lean_object* v_inst_2341_, lean_object* v_inst_2342_, lean_object* v_m_2343_, lean_object* v_a_2344_, lean_object* v_hma_2345_){
_start:
{
lean_object* v___x_2346_; 
v___x_2346_ = l_Std_DHashMap_Internal_Raw_u2080_getKey___redArg(v_inst_2341_, v_inst_2342_, v_m_2343_, v_a_2344_);
return v___x_2346_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey___boxed(lean_object* v_00_u03b1_2347_, lean_object* v_00_u03b2_2348_, lean_object* v_inst_2349_, lean_object* v_inst_2350_, lean_object* v_m_2351_, lean_object* v_a_2352_, lean_object* v_hma_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l_Std_DHashMap_Internal_Raw_u2080_getKey(v_00_u03b1_2347_, v_00_u03b2_2348_, v_inst_2349_, v_inst_2350_, v_m_2351_, v_a_2352_, v_hma_2353_);
lean_dec_ref(v_m_2351_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(lean_object* v_inst_2355_, lean_object* v_inst_2356_, lean_object* v_m_2357_, lean_object* v_a_2358_, lean_object* v_fallback_2359_){
_start:
{
lean_object* v_buckets_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; uint64_t v___x_2363_; uint64_t v___x_2364_; uint64_t v___x_2365_; uint64_t v___x_2366_; uint64_t v_fold_2367_; uint64_t v___x_2368_; uint64_t v___x_2369_; uint64_t v___x_2370_; size_t v___x_2371_; size_t v___x_2372_; size_t v___x_2373_; size_t v___x_2374_; size_t v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; 
v_buckets_2360_ = lean_ctor_get(v_m_2357_, 1);
v___x_2361_ = lean_array_get_size(v_buckets_2360_);
lean_inc(v_a_2358_);
v___x_2362_ = lean_apply_1(v_inst_2356_, v_a_2358_);
v___x_2363_ = 32ULL;
v___x_2364_ = lean_unbox_uint64(v___x_2362_);
v___x_2365_ = lean_uint64_shift_right(v___x_2364_, v___x_2363_);
v___x_2366_ = lean_unbox_uint64(v___x_2362_);
lean_dec_ref(v___x_2362_);
v_fold_2367_ = lean_uint64_xor(v___x_2366_, v___x_2365_);
v___x_2368_ = 16ULL;
v___x_2369_ = lean_uint64_shift_right(v_fold_2367_, v___x_2368_);
v___x_2370_ = lean_uint64_xor(v_fold_2367_, v___x_2369_);
v___x_2371_ = lean_uint64_to_usize(v___x_2370_);
v___x_2372_ = lean_usize_of_nat(v___x_2361_);
v___x_2373_ = ((size_t)1ULL);
v___x_2374_ = lean_usize_sub(v___x_2372_, v___x_2373_);
v___x_2375_ = lean_usize_land(v___x_2371_, v___x_2374_);
v___x_2376_ = lean_array_uget_borrowed(v_buckets_2360_, v___x_2375_);
lean_inc(v___x_2376_);
v___x_2377_ = l_Std_DHashMap_Internal_AssocList_getKeyD___redArg(v_inst_2355_, v_a_2358_, v_fallback_2359_, v___x_2376_);
return v___x_2377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg___boxed(lean_object* v_inst_2378_, lean_object* v_inst_2379_, lean_object* v_m_2380_, lean_object* v_a_2381_, lean_object* v_fallback_2382_){
_start:
{
lean_object* v_res_2383_; 
v_res_2383_ = l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(v_inst_2378_, v_inst_2379_, v_m_2380_, v_a_2381_, v_fallback_2382_);
lean_dec(v_fallback_2382_);
lean_dec_ref(v_m_2380_);
return v_res_2383_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD(lean_object* v_00_u03b1_2384_, lean_object* v_00_u03b2_2385_, lean_object* v_inst_2386_, lean_object* v_inst_2387_, lean_object* v_m_2388_, lean_object* v_a_2389_, lean_object* v_fallback_2390_){
_start:
{
lean_object* v___x_2391_; 
v___x_2391_ = l_Std_DHashMap_Internal_Raw_u2080_getKeyD___redArg(v_inst_2386_, v_inst_2387_, v_m_2388_, v_a_2389_, v_fallback_2390_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKeyD___boxed(lean_object* v_00_u03b1_2392_, lean_object* v_00_u03b2_2393_, lean_object* v_inst_2394_, lean_object* v_inst_2395_, lean_object* v_m_2396_, lean_object* v_a_2397_, lean_object* v_fallback_2398_){
_start:
{
lean_object* v_res_2399_; 
v_res_2399_ = l_Std_DHashMap_Internal_Raw_u2080_getKeyD(v_00_u03b1_2392_, v_00_u03b2_2393_, v_inst_2394_, v_inst_2395_, v_m_2396_, v_a_2397_, v_fallback_2398_);
lean_dec(v_fallback_2398_);
lean_dec_ref(v_m_2396_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(lean_object* v_inst_2400_, lean_object* v_inst_2401_, lean_object* v_inst_2402_, lean_object* v_m_2403_, lean_object* v_a_2404_){
_start:
{
lean_object* v_buckets_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; uint64_t v___x_2408_; uint64_t v___x_2409_; uint64_t v___x_2410_; uint64_t v___x_2411_; uint64_t v_fold_2412_; uint64_t v___x_2413_; uint64_t v___x_2414_; uint64_t v___x_2415_; size_t v___x_2416_; size_t v___x_2417_; size_t v___x_2418_; size_t v___x_2419_; size_t v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; 
v_buckets_2405_ = lean_ctor_get(v_m_2403_, 1);
v___x_2406_ = lean_array_get_size(v_buckets_2405_);
lean_inc(v_a_2404_);
v___x_2407_ = lean_apply_1(v_inst_2401_, v_a_2404_);
v___x_2408_ = 32ULL;
v___x_2409_ = lean_unbox_uint64(v___x_2407_);
v___x_2410_ = lean_uint64_shift_right(v___x_2409_, v___x_2408_);
v___x_2411_ = lean_unbox_uint64(v___x_2407_);
lean_dec_ref(v___x_2407_);
v_fold_2412_ = lean_uint64_xor(v___x_2411_, v___x_2410_);
v___x_2413_ = 16ULL;
v___x_2414_ = lean_uint64_shift_right(v_fold_2412_, v___x_2413_);
v___x_2415_ = lean_uint64_xor(v_fold_2412_, v___x_2414_);
v___x_2416_ = lean_uint64_to_usize(v___x_2415_);
v___x_2417_ = lean_usize_of_nat(v___x_2406_);
v___x_2418_ = ((size_t)1ULL);
v___x_2419_ = lean_usize_sub(v___x_2417_, v___x_2418_);
v___x_2420_ = lean_usize_land(v___x_2416_, v___x_2419_);
v___x_2421_ = lean_array_uget_borrowed(v_buckets_2405_, v___x_2420_);
lean_inc(v___x_2421_);
v___x_2422_ = l_Std_DHashMap_Internal_AssocList_getKey_x21___redArg(v_inst_2400_, v_inst_2402_, v_a_2404_, v___x_2421_);
return v___x_2422_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg___boxed(lean_object* v_inst_2423_, lean_object* v_inst_2424_, lean_object* v_inst_2425_, lean_object* v_m_2426_, lean_object* v_a_2427_){
_start:
{
lean_object* v_res_2428_; 
v_res_2428_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(v_inst_2423_, v_inst_2424_, v_inst_2425_, v_m_2426_, v_a_2427_);
lean_dec_ref(v_m_2426_);
lean_dec(v_inst_2425_);
return v_res_2428_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21(lean_object* v_00_u03b1_2429_, lean_object* v_00_u03b2_2430_, lean_object* v_inst_2431_, lean_object* v_inst_2432_, lean_object* v_inst_2433_, lean_object* v_m_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___redArg(v_inst_2431_, v_inst_2432_, v_inst_2433_, v_m_2434_, v_a_2435_);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x21___boxed(lean_object* v_00_u03b1_2437_, lean_object* v_00_u03b2_2438_, lean_object* v_inst_2439_, lean_object* v_inst_2440_, lean_object* v_inst_2441_, lean_object* v_m_2442_, lean_object* v_a_2443_){
_start:
{
lean_object* v_res_2444_; 
v_res_2444_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x21(v_00_u03b1_2437_, v_00_u03b2_2438_, v_inst_2439_, v_inst_2440_, v_inst_2441_, v_m_2442_, v_a_2443_);
lean_dec_ref(v_m_2442_);
lean_dec(v_inst_2441_);
return v_res_2444_;
}
}
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_RawDef(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Internal_List_Defs(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_DHashMap_Internal_Index(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Power2_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Power2_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_DHashMap_Internal_Defs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_RawDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Internal_List_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_Index(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Power2_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Power2_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_DHashMap_Internal_Defs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_RawDef(uint8_t builtin);
lean_object* initialize_Std_Data_Internal_List_Defs(uint8_t builtin);
lean_object* initialize_Std_Data_DHashMap_Internal_Index(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Power2_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Power2_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_Impl(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_DHashMap_Internal_Defs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_RawDef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Internal_List_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_DHashMap_Internal_Index(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Power2_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Power2_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_DHashMap_Internal_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_DHashMap_Internal_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_DHashMap_Internal_Defs(builtin);
}
#ifdef __cplusplus
}
#endif
