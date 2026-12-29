// Lean compiler output
// Module: Lean.Data.Trie
// Imports: public import Lean.Data.Format public import Init.Data.Option.Coe import Init.Omega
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
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_byte_array_mk(lean_object*);
size_t lean_sarray_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ByteArray_forInUnsafe_loop___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_instToFormatFormat___lam__0___boxed(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_ByteArray_toList(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Format_joinSep___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_leaf_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_leaf_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node1_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node1_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Data_Trie_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Data_Trie_empty___redArg___closed__0 = (const lean_object*)&l_Lean_Data_Trie_empty___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Data_Trie_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_Data_Trie_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Data_Trie_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_Data_Trie_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instEmptyCollection(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___lam__0(uint8_t, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__0 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__0_value;
static const lean_closure_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__1 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__1_value;
static const lean_closure_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__2 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__2_value;
static const lean_closure_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__3 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__3_value;
static const lean_closure_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__4 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__4_value;
static const lean_closure_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__5 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__5_value;
static const lean_closure_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__6 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__0_value),((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__1_value)}};
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__7 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__7_value;
static const lean_ctor_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__7_value),((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__2_value),((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__3_value),((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__4_value),((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__5_value)}};
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__8 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__8_value;
static const lean_ctor_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__8_value),((lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__6_value)}};
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__9 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___boxed__const__1 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0(uint8_t, lean_object*, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Data_Trie_values___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Data_Trie_values___redArg___closed__0 = (const lean_object*)&l_Lean_Data_Trie_values___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__0 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__0_value;
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__1 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__1_value;
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__2 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__2_value;
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__3 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__3_value;
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value_aux_0),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value_aux_1),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value_aux_2),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__4 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__4_value;
static const lean_array_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__5 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__5_value;
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__6 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__6_value;
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value_aux_0),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value_aux_1),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value_aux_2),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__7 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__7_value;
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__8 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__8_value;
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__9 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__9_value;
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__10 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__10_value;
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value_aux_0),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value_aux_1),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value_aux_2),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(50, 13, 241, 145, 67, 153, 105, 177)}};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__11 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__11_value;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__12;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__13;
static const lean_string_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__14 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__14_value;
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value_aux_0),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value_aux_1),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value_aux_2),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__15 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__15_value;
static const lean_ctor_object l_Lean_Data_Trie_matchPrefix___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__9_value),((lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__5_value)}};
static const lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__16 = (const lean_object*)&l_Lean_Data_Trie_matchPrefix___auto__1___closed__16_value;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__17;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__18;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__19;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__20;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__21;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__22;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__23;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__24;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__25;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__26;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__27;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__28;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__29;
static lean_once_cell_t l_Lean_Data_Trie_matchPrefix___auto__1___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Data_Trie_matchPrefix___auto__1___closed__30;
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix___auto__1;
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__1(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___closed__0 = (const lean_object*)&l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Data_Trie_instToString___private__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_instToFormatFormat___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Data_Trie_instToString___private__1___redArg___closed__0 = (const lean_object*)&l_Lean_Data_Trie_instToString___private__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___private__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___private__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___redArg___lam__0(lean_object*);
static const lean_closure_object l_Lean_Data_Trie_instToString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Data_Trie_instToString___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Data_Trie_instToString___redArg___closed__0 = (const lean_object*)&l_Lean_Data_Trie_instToString___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___redArg();
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Data_Trie_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_tag_nat(v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorIdx___impl___boxed(lean_object* v_00_u03b1_8_, lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Data_Trie_ctorIdx___impl(v_00_u03b1_8_, v_x_9_);
lean_dec_ref(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
switch(lean_ptr_tag(v_t_11_))
{
case 0:
{
lean_object* v_a_13_; lean_object* v___x_14_; 
v_a_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_13_);
lean_dec_ref_known(v_t_11_, 1);
v___x_14_ = lean_apply_1(v_k_12_, v_a_13_);
return v___x_14_;
}
case 1:
{
lean_object* v_a_15_; uint8_t v_a_16_; lean_object* v_a_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v_a_15_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_15_);
v_a_16_ = lean_ctor_get_uint8(v_t_11_, sizeof(void*)*2);
v_a_17_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_a_17_);
lean_dec_ref_known(v_t_11_, 2);
v___x_18_ = lean_box(v_a_16_);
v___x_19_ = lean_apply_3(v_k_12_, v_a_15_, v___x_18_, v_a_17_);
return v___x_19_;
}
case 2:
{
lean_object* v_a_20_; lean_object* v_a_21_; lean_object* v_a_22_; lean_object* v___x_23_; 
v_a_20_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_a_20_);
v_a_21_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_a_21_);
v_a_22_ = lean_ctor_get(v_t_11_, 2);
lean_inc_ref(v_a_22_);
lean_dec_ref_known(v_t_11_, 3);
v___x_23_ = lean_apply_3(v_k_12_, v_a_20_, v_a_21_, v_a_22_);
return v___x_23_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorElim(lean_object* v_00_u03b1_24_, lean_object* v_motive__1_25_, lean_object* v_ctorIdx_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_k_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l_Lean_Data_Trie_ctorElim___redArg(v_t_27_, v_k_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_ctorElim___boxed(lean_object* v_00_u03b1_31_, lean_object* v_motive__1_32_, lean_object* v_ctorIdx_33_, lean_object* v_t_34_, lean_object* v_h_35_, lean_object* v_k_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Data_Trie_ctorElim(v_00_u03b1_31_, v_motive__1_32_, v_ctorIdx_33_, v_t_34_, v_h_35_, v_k_36_);
lean_dec(v_ctorIdx_33_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_leaf_elim___redArg(lean_object* v_t_38_, lean_object* v_leaf_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_Data_Trie_ctorElim___redArg(v_t_38_, v_leaf_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_leaf_elim(lean_object* v_00_u03b1_41_, lean_object* v_motive__1_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_leaf_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_Data_Trie_ctorElim___redArg(v_t_43_, v_leaf_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node1_elim___redArg(lean_object* v_t_47_, lean_object* v_node1_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = l_Lean_Data_Trie_ctorElim___redArg(v_t_47_, v_node1_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node1_elim(lean_object* v_00_u03b1_50_, lean_object* v_motive__1_51_, lean_object* v_t_52_, lean_object* v_h_53_, lean_object* v_node1_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_Data_Trie_ctorElim___redArg(v_t_52_, v_node1_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node_elim___redArg(lean_object* v_t_56_, lean_object* v_node_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Data_Trie_ctorElim___redArg(v_t_56_, v_node_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_node_elim(lean_object* v_00_u03b1_59_, lean_object* v_motive__1_60_, lean_object* v_t_61_, lean_object* v_h_62_, lean_object* v_node_63_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l_Lean_Data_Trie_ctorElim___redArg(v_t_61_, v_node_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_empty___redArg(){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = ((lean_object*)(l_Lean_Data_Trie_empty___redArg___closed__0));
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_empty___redArg___boxed(lean_object* v___dummy_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_Data_Trie_empty___redArg();
return v_res_70_;
}
}
static lean_object* _init_l_Lean_Data_Trie_empty___closed__0(void){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lean_Data_Trie_empty___redArg();
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_empty(lean_object* v_00_u03b1_72_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instEmptyCollection___redArg___boxed(lean_object* v___dummy_76_){
_start:
{
lean_object* v_res_77_; 
v_res_77_ = l_Lean_Data_Trie_instEmptyCollection___redArg();
return v_res_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instEmptyCollection(lean_object* v_00_u03b1_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instInhabited___redArg(){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instInhabited___redArg___boxed(lean_object* v___dummy_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Lean_Data_Trie_instInhabited___redArg();
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instInhabited(lean_object* v_00_u03b1_84_){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___lam__0(uint8_t v_c_86_, uint8_t v_b_87_, size_t v_____s_88_){
_start:
{
uint8_t v___x_89_; 
v___x_89_ = lean_uint8_dec_eq(v_b_87_, v_c_86_);
if (v___x_89_ == 0)
{
size_t v___x_90_; size_t v_i_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_90_ = ((size_t)1ULL);
v_i_91_ = lean_usize_add(v_____s_88_, v___x_90_);
v___x_92_ = lean_box_usize(v_i_91_);
v___x_93_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
return v___x_93_;
}
else
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = lean_box_usize(v_____s_88_);
v___x_95_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
return v___x_95_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___lam__0___boxed(lean_object* v_c_96_, lean_object* v_b_97_, lean_object* v_____s_98_){
_start:
{
uint8_t v_c_boxed_99_; uint8_t v_b_boxed_100_; size_t v_____s_145__boxed_101_; lean_object* v_res_102_; 
v_c_boxed_99_ = lean_unbox(v_c_96_);
v_b_boxed_100_ = lean_unbox(v_b_97_);
v_____s_145__boxed_101_ = lean_unbox_usize(v_____s_98_);
lean_dec(v_____s_98_);
v_res_102_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___lam__0(v_c_boxed_99_, v_b_boxed_100_, v_____s_145__boxed_101_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f(lean_object* v_cs_124_, uint8_t v_c_125_){
_start:
{
lean_object* v___x_126_; lean_object* v___f_127_; lean_object* v___x_128_; size_t v_i_129_; size_t v_sz_130_; lean_object* v___x_131_; lean_object* v___x_132_; size_t v___x_133_; uint8_t v___x_134_; 
v___x_126_ = lean_box(v_c_125_);
v___f_127_ = lean_alloc_closure((void*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___lam__0___boxed), 3, 1);
lean_closure_set(v___f_127_, 0, v___x_126_);
v___x_128_ = ((lean_object*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___closed__9));
v_i_129_ = ((size_t)0ULL);
v_sz_130_ = lean_sarray_size(v_cs_124_);
v___x_131_ = ((lean_object*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___boxed__const__1));
v___x_132_ = l_ByteArray_forInUnsafe_loop___redArg(v___x_128_, v_cs_124_, v___f_127_, v_sz_130_, v_i_129_, v___x_131_);
v___x_133_ = lean_unbox_usize(v___x_132_);
v___x_134_ = lean_usize_dec_lt(v___x_133_, v_sz_130_);
if (v___x_134_ == 0)
{
lean_object* v___x_135_; 
lean_dec(v___x_132_);
v___x_135_ = lean_box(0);
return v___x_135_;
}
else
{
size_t v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_136_ = lean_unbox_usize(v___x_132_);
lean_dec(v___x_132_);
v___x_137_ = lean_usize_to_nat(v___x_136_);
v___x_138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
return v___x_138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f___boxed(lean_object* v_cs_139_, lean_object* v_c_140_){
_start:
{
uint8_t v_c_boxed_141_; lean_object* v_res_142_; 
v_c_boxed_141_ = lean_unbox(v_c_140_);
v_res_142_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_findChildIdx_x3f(v_cs_139_, v_c_boxed_141_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(lean_object* v_s_143_, lean_object* v_f_144_, lean_object* v_i_145_){
_start:
{
lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_146_ = lean_string_utf8_byte_size(v_s_143_);
v___x_147_ = lean_nat_dec_lt(v_i_145_, v___x_146_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
lean_dec(v_i_145_);
v___x_148_ = lean_box(0);
v___x_149_ = lean_apply_1(v_f_144_, v___x_148_);
v___x_150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
v___x_151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
return v___x_151_;
}
else
{
uint8_t v_c_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v_t_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
lean_inc(v_i_145_);
v_c_152_ = lean_string_get_byte_fast(v_s_143_, v_i_145_);
v___x_153_ = lean_unsigned_to_nat(1u);
v___x_154_ = lean_nat_add(v_i_145_, v___x_153_);
lean_dec(v_i_145_);
v_t_155_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(v_s_143_, v_f_144_, v___x_154_);
v___x_156_ = lean_box(0);
v___x_157_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v_t_155_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*2, v_c_152_);
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg___boxed(lean_object* v_s_158_, lean_object* v_f_159_, lean_object* v_i_160_){
_start:
{
lean_object* v_res_161_; 
v_res_161_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(v_s_158_, v_f_159_, v_i_160_);
lean_dec_ref(v_s_158_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty(lean_object* v_00_u03b1_162_, lean_object* v_s_163_, lean_object* v_f_164_, lean_object* v_i_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(v_s_163_, v_f_164_, v_i_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___boxed(lean_object* v_00_u03b1_167_, lean_object* v_s_168_, lean_object* v_f_169_, lean_object* v_i_170_){
_start:
{
lean_object* v_res_171_; 
v_res_171_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty(v_00_u03b1_167_, v_s_168_, v_f_169_, v_i_170_);
lean_dec_ref(v_s_168_);
return v_res_171_;
}
}
LEAN_EXPORT size_t l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0(uint8_t v_c_172_, lean_object* v_as_173_, size_t v_sz_174_, size_t v_i_175_, size_t v_b_176_){
_start:
{
uint8_t v___x_177_; 
v___x_177_ = lean_usize_dec_lt(v_i_175_, v_sz_174_);
if (v___x_177_ == 0)
{
return v_b_176_;
}
else
{
uint8_t v_a_178_; uint8_t v___x_179_; 
v_a_178_ = lean_byte_array_uget(v_as_173_, v_i_175_);
v___x_179_ = lean_uint8_dec_eq(v_a_178_, v_c_172_);
if (v___x_179_ == 0)
{
size_t v___x_180_; size_t v_i_181_; size_t v___x_182_; 
v___x_180_ = ((size_t)1ULL);
v_i_181_ = lean_usize_add(v_b_176_, v___x_180_);
v___x_182_ = lean_usize_add(v_i_175_, v___x_180_);
v_i_175_ = v___x_182_;
v_b_176_ = v_i_181_;
goto _start;
}
else
{
return v_b_176_;
}
}
}
}
LEAN_EXPORT lean_object* l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0___boxed(lean_object* v_c_184_, lean_object* v_as_185_, lean_object* v_sz_186_, lean_object* v_i_187_, lean_object* v_b_188_){
_start:
{
uint8_t v_c_boxed_189_; size_t v_sz_boxed_190_; size_t v_i_boxed_191_; size_t v_b_boxed_192_; size_t v_res_193_; lean_object* v_r_194_; 
v_c_boxed_189_ = lean_unbox(v_c_184_);
v_sz_boxed_190_ = lean_unbox_usize(v_sz_186_);
lean_dec(v_sz_186_);
v_i_boxed_191_ = lean_unbox_usize(v_i_187_);
lean_dec(v_i_187_);
v_b_boxed_192_ = lean_unbox_usize(v_b_188_);
lean_dec(v_b_188_);
v_res_193_ = l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0(v_c_boxed_189_, v_as_185_, v_sz_boxed_190_, v_i_boxed_191_, v_b_boxed_192_);
lean_dec_ref(v_as_185_);
v_r_194_ = lean_box_usize(v_res_193_);
return v_r_194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg(lean_object* v_s_195_, lean_object* v_f_196_, lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
switch(lean_ptr_tag(v_x_198_))
{
case 0:
{
lean_object* v_a_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_215_; 
v_a_199_ = lean_ctor_get(v_x_198_, 0);
v_isSharedCheck_215_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_215_ == 0)
{
v___x_201_ = v_x_198_;
v_isShared_202_ = v_isSharedCheck_215_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_a_199_);
lean_dec(v_x_198_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_215_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_203_ = lean_string_utf8_byte_size(v_s_195_);
v___x_204_ = lean_nat_dec_lt(v_x_197_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_208_; 
lean_dec(v_x_197_);
v___x_205_ = lean_apply_1(v_f_196_, v_a_199_);
v___x_206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_206_, 0, v___x_205_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 0, v___x_206_);
v___x_208_ = v___x_201_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v___x_206_);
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
uint8_t v_c_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v_t_213_; lean_object* v___x_214_; 
lean_del_object(v___x_201_);
lean_inc(v_x_197_);
v_c_210_ = lean_string_get_byte_fast(v_s_195_, v_x_197_);
v___x_211_ = lean_unsigned_to_nat(1u);
v___x_212_ = lean_nat_add(v_x_197_, v___x_211_);
lean_dec(v_x_197_);
v_t_213_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(v_s_195_, v_f_196_, v___x_212_);
v___x_214_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v___x_214_, 0, v_a_199_);
lean_ctor_set(v___x_214_, 1, v_t_213_);
lean_ctor_set_uint8(v___x_214_, sizeof(void*)*2, v_c_210_);
return v___x_214_;
}
}
}
case 1:
{
lean_object* v_a_216_; uint8_t v_a_217_; lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_250_; 
v_a_216_ = lean_ctor_get(v_x_198_, 0);
v_a_217_ = lean_ctor_get_uint8(v_x_198_, sizeof(void*)*2);
v_a_218_ = lean_ctor_get(v_x_198_, 1);
v_isSharedCheck_250_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_250_ == 0)
{
v___x_220_ = v_x_198_;
v_isShared_221_ = v_isSharedCheck_250_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_inc(v_a_216_);
lean_dec(v_x_198_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_250_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_222_ = lean_string_utf8_byte_size(v_s_195_);
v___x_223_ = lean_nat_dec_lt(v_x_197_, v___x_222_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_227_; 
lean_dec(v_x_197_);
v___x_224_ = lean_apply_1(v_f_196_, v_a_216_);
v___x_225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 0, v___x_225_);
v___x_227_ = v___x_220_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_228_, 1, v_a_218_);
lean_ctor_set_uint8(v_reuseFailAlloc_228_, sizeof(void*)*2, v_a_217_);
v___x_227_ = v_reuseFailAlloc_228_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
return v___x_227_;
}
}
else
{
uint8_t v_c_229_; uint8_t v___x_230_; 
lean_inc(v_x_197_);
v_c_229_ = lean_string_get_byte_fast(v_s_195_, v_x_197_);
v___x_230_ = lean_uint8_dec_eq(v_c_229_, v_a_217_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v_t_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
lean_del_object(v___x_220_);
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_nat_add(v_x_197_, v___x_231_);
lean_dec(v_x_197_);
v_t_233_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(v_s_195_, v_f_196_, v___x_232_);
v___x_234_ = lean_unsigned_to_nat(2u);
v___x_235_ = lean_mk_empty_array_with_capacity(v___x_234_);
v___x_236_ = lean_box(v_c_229_);
lean_inc_ref(v___x_235_);
v___x_237_ = lean_array_push(v___x_235_, v___x_236_);
v___x_238_ = lean_box(v_a_217_);
v___x_239_ = lean_array_push(v___x_237_, v___x_238_);
v___x_240_ = lean_byte_array_mk(v___x_239_);
v___x_241_ = lean_array_push(v___x_235_, v_t_233_);
v___x_242_ = lean_array_push(v___x_241_, v_a_218_);
v___x_243_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_243_, 0, v_a_216_);
lean_ctor_set(v___x_243_, 1, v___x_240_);
lean_ctor_set(v___x_243_, 2, v___x_242_);
return v___x_243_;
}
else
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_248_; 
v___x_244_ = lean_unsigned_to_nat(1u);
v___x_245_ = lean_nat_add(v_x_197_, v___x_244_);
lean_dec(v_x_197_);
v___x_246_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg(v_s_195_, v_f_196_, v___x_245_, v_a_218_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 1, v___x_246_);
v___x_248_ = v___x_220_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(1, 2, 1);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_a_216_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v___x_246_);
lean_ctor_set_uint8(v_reuseFailAlloc_249_, sizeof(void*)*2, v_a_217_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
}
}
}
case 2:
{
lean_object* v_a_251_; lean_object* v_a_252_; lean_object* v_a_253_; lean_object* v___x_254_; uint8_t v___x_255_; 
v_a_251_ = lean_ctor_get(v_x_198_, 0);
v_a_252_ = lean_ctor_get(v_x_198_, 1);
v_a_253_ = lean_ctor_get(v_x_198_, 2);
v___x_254_ = lean_string_utf8_byte_size(v_s_195_);
v___x_255_ = lean_nat_dec_lt(v_x_197_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_264_; 
lean_inc_ref(v_a_253_);
lean_inc_ref(v_a_252_);
lean_inc(v_a_251_);
lean_dec(v_x_197_);
v_isSharedCheck_264_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_264_ == 0)
{
lean_object* v_unused_265_; lean_object* v_unused_266_; lean_object* v_unused_267_; 
v_unused_265_ = lean_ctor_get(v_x_198_, 2);
lean_dec(v_unused_265_);
v_unused_266_ = lean_ctor_get(v_x_198_, 1);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_x_198_, 0);
lean_dec(v_unused_267_);
v___x_257_ = v_x_198_;
v_isShared_258_ = v_isSharedCheck_264_;
goto v_resetjp_256_;
}
else
{
lean_dec(v_x_198_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_264_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_262_; 
v___x_259_ = lean_apply_1(v_f_196_, v_a_251_);
v___x_260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 0, v___x_260_);
v___x_262_ = v___x_257_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_a_252_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v_a_253_);
v___x_262_ = v_reuseFailAlloc_263_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
return v___x_262_;
}
}
}
else
{
uint8_t v_c_268_; size_t v_i_269_; size_t v_sz_270_; size_t v___x_271_; uint8_t v___x_272_; 
lean_inc(v_x_197_);
v_c_268_ = lean_string_get_byte_fast(v_s_195_, v_x_197_);
v_i_269_ = ((size_t)0ULL);
v_sz_270_ = lean_sarray_size(v_a_252_);
v___x_271_ = l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0(v_c_268_, v_a_252_, v_sz_270_, v_i_269_, v_i_269_);
v___x_272_ = lean_usize_dec_lt(v___x_271_, v_sz_270_);
if (v___x_272_ == 0)
{
lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_284_; 
lean_inc_ref(v_a_253_);
lean_inc_ref(v_a_252_);
lean_inc(v_a_251_);
v_isSharedCheck_284_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_284_ == 0)
{
lean_object* v_unused_285_; lean_object* v_unused_286_; lean_object* v_unused_287_; 
v_unused_285_ = lean_ctor_get(v_x_198_, 2);
lean_dec(v_unused_285_);
v_unused_286_ = lean_ctor_get(v_x_198_, 1);
lean_dec(v_unused_286_);
v_unused_287_ = lean_ctor_get(v_x_198_, 0);
lean_dec(v_unused_287_);
v___x_274_ = v_x_198_;
v_isShared_275_ = v_isSharedCheck_284_;
goto v_resetjp_273_;
}
else
{
lean_dec(v_x_198_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_284_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v_t_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_276_ = lean_unsigned_to_nat(1u);
v___x_277_ = lean_nat_add(v_x_197_, v___x_276_);
lean_dec(v_x_197_);
v_t_278_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_insertEmpty___redArg(v_s_195_, v_f_196_, v___x_277_);
v___x_279_ = lean_byte_array_push(v_a_252_, v_c_268_);
v___x_280_ = lean_array_push(v_a_253_, v_t_278_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 2, v___x_280_);
lean_ctor_set(v___x_274_, 1, v___x_279_);
v___x_282_ = v___x_274_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_a_251_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_283_, 2, v___x_280_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
else
{
lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_288_ = lean_usize_to_nat(v___x_271_);
v___x_289_ = lean_array_get_size(v_a_253_);
v___x_290_ = lean_nat_dec_lt(v___x_288_, v___x_289_);
if (v___x_290_ == 0)
{
lean_dec(v___x_288_);
lean_dec(v_x_197_);
lean_dec(v_f_196_);
return v_x_198_;
}
else
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_305_; 
lean_inc_ref(v_a_253_);
lean_inc_ref(v_a_252_);
lean_inc(v_a_251_);
v_isSharedCheck_305_ = !lean_is_exclusive(v_x_198_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; lean_object* v_unused_307_; lean_object* v_unused_308_; 
v_unused_306_ = lean_ctor_get(v_x_198_, 2);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_x_198_, 1);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_x_198_, 0);
lean_dec(v_unused_308_);
v___x_292_ = v_x_198_;
v_isShared_293_ = v_isSharedCheck_305_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_x_198_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_305_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v_xs_296_; lean_object* v_v_297_; lean_object* v___x_298_; lean_object* v_xs_x27_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_303_; 
v___x_294_ = lean_unsigned_to_nat(1u);
v___x_295_ = lean_nat_add(v_x_197_, v___x_294_);
lean_dec(v_x_197_);
v_xs_296_ = lean_ensure_exclusive_array(v_a_253_);
v_v_297_ = lean_array_fget_borrowed(v_xs_296_, v___x_288_);
v___x_298_ = lean_box(0);
v_xs_x27_299_ = lean_array_fset_exclusive_no_dec(v_xs_296_, v___x_288_, v___x_298_);
v___x_300_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg(v_s_195_, v_f_196_, v___x_295_, v_v_297_);
v___x_301_ = lean_array_fset(v_xs_x27_299_, v___x_288_, v___x_300_);
lean_dec(v___x_288_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 2, v___x_301_);
v___x_303_ = v___x_292_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_a_251_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_a_252_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v___x_301_);
v___x_303_ = v_reuseFailAlloc_304_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
return v___x_303_;
}
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg___boxed(lean_object* v_s_309_, lean_object* v_f_310_, lean_object* v_x_311_, lean_object* v_x_312_){
_start:
{
lean_object* v_res_313_; 
v_res_313_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg(v_s_309_, v_f_310_, v_x_311_, v_x_312_);
lean_dec_ref(v_s_309_);
return v_res_313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop(lean_object* v_00_u03b1_314_, lean_object* v_s_315_, lean_object* v_f_316_, lean_object* v_x_317_, lean_object* v_x_318_){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg(v_s_315_, v_f_316_, v_x_317_, v_x_318_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___boxed(lean_object* v_00_u03b1_320_, lean_object* v_s_321_, lean_object* v_f_322_, lean_object* v_x_323_, lean_object* v_x_324_){
_start:
{
lean_object* v_res_325_; 
v_res_325_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop(v_00_u03b1_320_, v_s_321_, v_f_322_, v_x_323_, v_x_324_);
lean_dec_ref(v_s_321_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert___redArg(lean_object* v_t_326_, lean_object* v_s_327_, lean_object* v_f_328_){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = lean_unsigned_to_nat(0u);
v___x_330_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop___redArg(v_s_327_, v_f_328_, v___x_329_, v_t_326_);
return v___x_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert___redArg___boxed(lean_object* v_t_331_, lean_object* v_s_332_, lean_object* v_f_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_Data_Trie_upsert___redArg(v_t_331_, v_s_332_, v_f_333_);
lean_dec_ref(v_s_332_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert(lean_object* v_00_u03b1_335_, lean_object* v_t_336_, lean_object* v_s_337_, lean_object* v_f_338_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_Data_Trie_upsert___redArg(v_t_336_, v_s_337_, v_f_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_upsert___boxed(lean_object* v_00_u03b1_340_, lean_object* v_t_341_, lean_object* v_s_342_, lean_object* v_f_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_Lean_Data_Trie_upsert(v_00_u03b1_340_, v_t_341_, v_s_342_, v_f_343_);
lean_dec_ref(v_s_342_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg___lam__0(lean_object* v_val_345_, lean_object* v_x_346_){
_start:
{
lean_inc(v_val_345_);
return v_val_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg___lam__0___boxed(lean_object* v_val_347_, lean_object* v_x_348_){
_start:
{
lean_object* v_res_349_; 
v_res_349_ = l_Lean_Data_Trie_insert___redArg___lam__0(v_val_347_, v_x_348_);
lean_dec(v_x_348_);
lean_dec(v_val_347_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg(lean_object* v_t_350_, lean_object* v_s_351_, lean_object* v_val_352_){
_start:
{
lean_object* v___f_353_; lean_object* v___x_354_; 
v___f_353_ = lean_alloc_closure((void*)(l_Lean_Data_Trie_insert___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_353_, 0, v_val_352_);
v___x_354_ = l_Lean_Data_Trie_upsert___redArg(v_t_350_, v_s_351_, v___f_353_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___redArg___boxed(lean_object* v_t_355_, lean_object* v_s_356_, lean_object* v_val_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_Data_Trie_insert___redArg(v_t_355_, v_s_356_, v_val_357_);
lean_dec_ref(v_s_356_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert(lean_object* v_00_u03b1_359_, lean_object* v_t_360_, lean_object* v_s_361_, lean_object* v_val_362_){
_start:
{
lean_object* v___x_363_; 
v___x_363_ = l_Lean_Data_Trie_insert___redArg(v_t_360_, v_s_361_, v_val_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_insert___boxed(lean_object* v_00_u03b1_364_, lean_object* v_t_365_, lean_object* v_s_366_, lean_object* v_val_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lean_Data_Trie_insert(v_00_u03b1_364_, v_t_365_, v_s_366_, v_val_367_);
lean_dec_ref(v_s_366_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___redArg(lean_object* v_s_369_, lean_object* v_x_370_, lean_object* v_x_371_){
_start:
{
switch(lean_ptr_tag(v_x_371_))
{
case 0:
{
lean_object* v_a_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v_a_372_ = lean_ctor_get(v_x_371_, 0);
v___x_373_ = lean_string_utf8_byte_size(v_s_369_);
v___x_374_ = lean_nat_dec_lt(v_x_370_, v___x_373_);
lean_dec(v_x_370_);
if (v___x_374_ == 0)
{
lean_inc(v_a_372_);
return v_a_372_;
}
else
{
lean_object* v___x_375_; 
v___x_375_ = lean_box(0);
return v___x_375_;
}
}
case 1:
{
lean_object* v_a_376_; uint8_t v_a_377_; lean_object* v_a_378_; lean_object* v___x_379_; uint8_t v___x_380_; 
v_a_376_ = lean_ctor_get(v_x_371_, 0);
v_a_377_ = lean_ctor_get_uint8(v_x_371_, sizeof(void*)*2);
v_a_378_ = lean_ctor_get(v_x_371_, 1);
v___x_379_ = lean_string_utf8_byte_size(v_s_369_);
v___x_380_ = lean_nat_dec_lt(v_x_370_, v___x_379_);
if (v___x_380_ == 0)
{
lean_dec(v_x_370_);
lean_inc(v_a_376_);
return v_a_376_;
}
else
{
uint8_t v_c_381_; uint8_t v___x_382_; 
lean_inc(v_x_370_);
v_c_381_ = lean_string_get_byte_fast(v_s_369_, v_x_370_);
v___x_382_ = lean_uint8_dec_eq(v_c_381_, v_a_377_);
if (v___x_382_ == 0)
{
lean_object* v___x_383_; 
lean_dec(v_x_370_);
v___x_383_ = lean_box(0);
return v___x_383_;
}
else
{
lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_384_ = lean_unsigned_to_nat(1u);
v___x_385_ = lean_nat_add(v_x_370_, v___x_384_);
lean_dec(v_x_370_);
v_x_370_ = v___x_385_;
v_x_371_ = v_a_378_;
goto _start;
}
}
}
case 2:
{
lean_object* v_a_387_; lean_object* v_a_388_; lean_object* v_a_389_; lean_object* v___x_390_; uint8_t v___x_391_; 
v_a_387_ = lean_ctor_get(v_x_371_, 0);
v_a_388_ = lean_ctor_get(v_x_371_, 1);
v_a_389_ = lean_ctor_get(v_x_371_, 2);
v___x_390_ = lean_string_utf8_byte_size(v_s_369_);
v___x_391_ = lean_nat_dec_lt(v_x_370_, v___x_390_);
if (v___x_391_ == 0)
{
lean_dec(v_x_370_);
lean_inc(v_a_387_);
return v_a_387_;
}
else
{
uint8_t v_c_392_; size_t v_i_393_; size_t v_sz_394_; size_t v___x_395_; uint8_t v___x_396_; 
lean_inc(v_x_370_);
v_c_392_ = lean_string_get_byte_fast(v_s_369_, v_x_370_);
v_i_393_ = ((size_t)0ULL);
v_sz_394_ = lean_sarray_size(v_a_388_);
v___x_395_ = l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0(v_c_392_, v_a_388_, v_sz_394_, v_i_393_, v_i_393_);
v___x_396_ = lean_usize_dec_lt(v___x_395_, v_sz_394_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; 
lean_dec(v_x_370_);
v___x_397_ = lean_box(0);
return v___x_397_;
}
else
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_398_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
v___x_399_ = lean_usize_to_nat(v___x_395_);
v___x_400_ = lean_unsigned_to_nat(1u);
v___x_401_ = lean_nat_add(v_x_370_, v___x_400_);
lean_dec(v_x_370_);
v___x_402_ = lean_array_get_borrowed(v___x_398_, v_a_389_, v___x_399_);
lean_dec(v___x_399_);
v_x_370_ = v___x_401_;
v_x_371_ = v___x_402_;
goto _start;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___redArg___boxed(lean_object* v_s_404_, lean_object* v_x_405_, lean_object* v_x_406_){
_start:
{
lean_object* v_res_407_; 
v_res_407_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___redArg(v_s_404_, v_x_405_, v_x_406_);
lean_dec_ref(v_x_406_);
lean_dec_ref(v_s_404_);
return v_res_407_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop(lean_object* v_00_u03b1_408_, lean_object* v_s_409_, lean_object* v_x_410_, lean_object* v_x_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___redArg(v_s_409_, v_x_410_, v_x_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___boxed(lean_object* v_00_u03b1_413_, lean_object* v_s_414_, lean_object* v_x_415_, lean_object* v_x_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop(v_00_u03b1_413_, v_s_414_, v_x_415_, v_x_416_);
lean_dec_ref(v_x_416_);
lean_dec_ref(v_s_414_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f___redArg(lean_object* v_t_418_, lean_object* v_s_419_){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = lean_unsigned_to_nat(0u);
v___x_421_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_find_x3f_loop___redArg(v_s_419_, v___x_420_, v_t_418_);
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f___redArg___boxed(lean_object* v_t_422_, lean_object* v_s_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_Lean_Data_Trie_find_x3f___redArg(v_t_422_, v_s_423_);
lean_dec_ref(v_s_423_);
lean_dec_ref(v_t_422_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f(lean_object* v_00_u03b1_425_, lean_object* v_t_426_, lean_object* v_s_427_){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l_Lean_Data_Trie_find_x3f___redArg(v_t_426_, v_s_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_find_x3f___boxed(lean_object* v_00_u03b1_429_, lean_object* v_t_430_, lean_object* v_s_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_Data_Trie_find_x3f(v_00_u03b1_429_, v_t_430_, v_s_431_);
lean_dec_ref(v_s_431_);
lean_dec_ref(v_t_430_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg(lean_object* v_a_433_, lean_object* v_a_434_){
_start:
{
switch(lean_ptr_tag(v_a_433_))
{
case 0:
{
lean_object* v_a_435_; 
v_a_435_ = lean_ctor_get(v_a_433_, 0);
if (lean_obj_tag(v_a_435_) == 1)
{
lean_object* v_val_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v_val_436_ = lean_ctor_get(v_a_435_, 0);
v___x_437_ = lean_box(0);
lean_inc(v_val_436_);
v___x_438_ = lean_array_push(v_a_434_, v_val_436_);
v___x_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
return v___x_439_;
}
else
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = lean_box(0);
v___x_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v_a_434_);
return v___x_441_;
}
}
case 1:
{
lean_object* v_a_442_; 
v_a_442_ = lean_ctor_get(v_a_433_, 0);
if (lean_obj_tag(v_a_442_) == 1)
{
lean_object* v_a_443_; lean_object* v_val_444_; lean_object* v___x_445_; 
v_a_443_ = lean_ctor_get(v_a_433_, 1);
v_val_444_ = lean_ctor_get(v_a_442_, 0);
lean_inc(v_val_444_);
v___x_445_ = lean_array_push(v_a_434_, v_val_444_);
v_a_433_ = v_a_443_;
v_a_434_ = v___x_445_;
goto _start;
}
else
{
lean_object* v_a_447_; 
v_a_447_ = lean_ctor_get(v_a_433_, 1);
v_a_433_ = v_a_447_;
goto _start;
}
}
case 2:
{
lean_object* v_a_449_; lean_object* v_a_450_; lean_object* v___y_452_; 
v_a_449_ = lean_ctor_get(v_a_433_, 0);
v_a_450_ = lean_ctor_get(v_a_433_, 2);
if (lean_obj_tag(v_a_449_) == 1)
{
lean_object* v_val_461_; lean_object* v___x_462_; 
v_val_461_ = lean_ctor_get(v_a_449_, 0);
lean_inc(v_val_461_);
v___x_462_ = lean_array_push(v_a_434_, v_val_461_);
v___y_452_ = v___x_462_;
goto v___jp_451_;
}
else
{
v___y_452_ = v_a_434_;
goto v___jp_451_;
}
v___jp_451_:
{
lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; uint8_t v___x_456_; 
v___x_453_ = lean_unsigned_to_nat(0u);
v___x_454_ = lean_array_get_size(v_a_450_);
v___x_455_ = lean_box(0);
v___x_456_ = lean_nat_dec_lt(v___x_453_, v___x_454_);
if (v___x_456_ == 0)
{
lean_object* v___x_457_; 
v___x_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_455_);
lean_ctor_set(v___x_457_, 1, v___y_452_);
return v___x_457_;
}
else
{
size_t v___x_458_; size_t v___x_459_; lean_object* v___x_460_; 
v___x_458_ = ((size_t)0ULL);
v___x_459_ = lean_usize_of_nat(v___x_454_);
v___x_460_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___redArg(v_a_450_, v___x_458_, v___x_459_, v___x_455_, v___y_452_);
return v___x_460_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___redArg(lean_object* v_as_463_, size_t v_i_464_, size_t v_stop_465_, lean_object* v_b_466_, lean_object* v___y_467_){
_start:
{
uint8_t v___x_468_; 
v___x_468_ = lean_usize_dec_eq(v_i_464_, v_stop_465_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v_fst_471_; lean_object* v_snd_472_; size_t v___x_473_; size_t v___x_474_; 
v___x_469_ = lean_array_uget_borrowed(v_as_463_, v_i_464_);
v___x_470_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg(v___x_469_, v___y_467_);
v_fst_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_fst_471_);
v_snd_472_ = lean_ctor_get(v___x_470_, 1);
lean_inc(v_snd_472_);
lean_dec_ref(v___x_470_);
v___x_473_ = ((size_t)1ULL);
v___x_474_ = lean_usize_add(v_i_464_, v___x_473_);
v_i_464_ = v___x_474_;
v_b_466_ = v_fst_471_;
v___y_467_ = v_snd_472_;
goto _start;
}
else
{
lean_object* v___x_476_; 
v___x_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_476_, 0, v_b_466_);
lean_ctor_set(v___x_476_, 1, v___y_467_);
return v___x_476_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___redArg___boxed(lean_object* v_as_477_, lean_object* v_i_478_, lean_object* v_stop_479_, lean_object* v_b_480_, lean_object* v___y_481_){
_start:
{
size_t v_i_boxed_482_; size_t v_stop_boxed_483_; lean_object* v_res_484_; 
v_i_boxed_482_ = lean_unbox_usize(v_i_478_);
lean_dec(v_i_478_);
v_stop_boxed_483_ = lean_unbox_usize(v_stop_479_);
lean_dec(v_stop_479_);
v_res_484_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___redArg(v_as_477_, v_i_boxed_482_, v_stop_boxed_483_, v_b_480_, v___y_481_);
lean_dec_ref(v_as_477_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg___boxed(lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg(v_a_485_, v_a_486_);
lean_dec_ref(v_a_485_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go(lean_object* v_00_u03b1_488_, lean_object* v_a_489_, lean_object* v_a_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg(v_a_489_, v_a_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___boxed(lean_object* v_00_u03b1_492_, lean_object* v_a_493_, lean_object* v_a_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go(v_00_u03b1_492_, v_a_493_, v_a_494_);
lean_dec_ref(v_a_493_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0(lean_object* v_00_u03b1_496_, lean_object* v_as_497_, size_t v_i_498_, size_t v_stop_499_, lean_object* v_b_500_, lean_object* v___y_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___redArg(v_as_497_, v_i_498_, v_stop_499_, v_b_500_, v___y_501_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0___boxed(lean_object* v_00_u03b1_503_, lean_object* v_as_504_, lean_object* v_i_505_, lean_object* v_stop_506_, lean_object* v_b_507_, lean_object* v___y_508_){
_start:
{
size_t v_i_boxed_509_; size_t v_stop_boxed_510_; lean_object* v_res_511_; 
v_i_boxed_509_ = lean_unbox_usize(v_i_505_);
lean_dec(v_i_505_);
v_stop_boxed_510_ = lean_unbox_usize(v_stop_506_);
lean_dec(v_stop_506_);
v_res_511_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_values_go_spec__0(v_00_u03b1_503_, v_as_504_, v_i_boxed_509_, v_stop_boxed_510_, v_b_507_, v___y_508_);
lean_dec_ref(v_as_504_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values___redArg(lean_object* v_t_514_){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v_snd_517_; 
v___x_515_ = ((lean_object*)(l_Lean_Data_Trie_values___redArg___closed__0));
v___x_516_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_values_go___redArg(v_t_514_, v___x_515_);
v_snd_517_ = lean_ctor_get(v___x_516_, 1);
lean_inc(v_snd_517_);
lean_dec_ref(v___x_516_);
return v_snd_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values___redArg___boxed(lean_object* v_t_518_){
_start:
{
lean_object* v_res_519_; 
v_res_519_ = l_Lean_Data_Trie_values___redArg(v_t_518_);
lean_dec_ref(v_t_518_);
return v_res_519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values(lean_object* v_00_u03b1_520_, lean_object* v_t_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = l_Lean_Data_Trie_values___redArg(v_t_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_values___boxed(lean_object* v_00_u03b1_523_, lean_object* v_t_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l_Lean_Data_Trie_values(v_00_u03b1_523_, v_t_524_);
lean_dec_ref(v_t_524_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg(lean_object* v_pre_528_, lean_object* v_t_529_, lean_object* v_i_530_){
_start:
{
lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_531_ = lean_string_utf8_byte_size(v_pre_528_);
v___x_532_ = lean_nat_dec_lt(v_i_530_, v___x_531_);
if (v___x_532_ == 0)
{
lean_object* v___x_533_; 
lean_dec(v_i_530_);
v___x_533_ = l_Lean_Data_Trie_values___redArg(v_t_529_);
return v___x_533_;
}
else
{
uint8_t v_c_534_; 
lean_inc(v_i_530_);
v_c_534_ = lean_string_get_byte_fast(v_pre_528_, v_i_530_);
switch(lean_ptr_tag(v_t_529_))
{
case 0:
{
lean_object* v___x_535_; 
lean_dec(v_i_530_);
v___x_535_ = ((lean_object*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___closed__0));
return v___x_535_;
}
case 1:
{
uint8_t v_a_536_; lean_object* v_a_537_; uint8_t v___x_538_; 
v_a_536_ = lean_ctor_get_uint8(v_t_529_, sizeof(void*)*2);
v_a_537_ = lean_ctor_get(v_t_529_, 1);
v___x_538_ = lean_uint8_dec_eq(v_c_534_, v_a_536_);
if (v___x_538_ == 0)
{
lean_object* v___x_539_; 
lean_dec(v_i_530_);
v___x_539_ = ((lean_object*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___closed__0));
return v___x_539_;
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = lean_nat_add(v_i_530_, v___x_540_);
lean_dec(v_i_530_);
v_t_529_ = v_a_537_;
v_i_530_ = v___x_541_;
goto _start;
}
}
case 2:
{
lean_object* v_a_543_; lean_object* v_a_544_; size_t v_i_545_; size_t v_sz_546_; size_t v___x_547_; uint8_t v___x_548_; 
v_a_543_ = lean_ctor_get(v_t_529_, 1);
v_a_544_ = lean_ctor_get(v_t_529_, 2);
v_i_545_ = ((size_t)0ULL);
v_sz_546_ = lean_sarray_size(v_a_543_);
v___x_547_ = l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0(v_c_534_, v_a_543_, v_sz_546_, v_i_545_, v_i_545_);
v___x_548_ = lean_usize_dec_lt(v___x_547_, v_sz_546_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; 
lean_dec(v_i_530_);
v___x_549_ = ((lean_object*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___closed__0));
return v___x_549_;
}
else
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_550_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
v___x_551_ = lean_usize_to_nat(v___x_547_);
v___x_552_ = lean_array_get_borrowed(v___x_550_, v_a_544_, v___x_551_);
lean_dec(v___x_551_);
v___x_553_ = lean_unsigned_to_nat(1u);
v___x_554_ = lean_nat_add(v_i_530_, v___x_553_);
lean_dec(v_i_530_);
v_t_529_ = v___x_552_;
v_i_530_ = v___x_554_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg___boxed(lean_object* v_pre_556_, lean_object* v_t_557_, lean_object* v_i_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg(v_pre_556_, v_t_557_, v_i_558_);
lean_dec_ref(v_t_557_);
lean_dec_ref(v_pre_556_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go(lean_object* v_00_u03b1_560_, lean_object* v_pre_561_, lean_object* v_t_562_, lean_object* v_i_563_){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg(v_pre_561_, v_t_562_, v_i_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___boxed(lean_object* v_00_u03b1_565_, lean_object* v_pre_566_, lean_object* v_t_567_, lean_object* v_i_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go(v_00_u03b1_565_, v_pre_566_, v_t_567_, v_i_568_);
lean_dec_ref(v_t_567_);
lean_dec_ref(v_pre_566_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix___redArg(lean_object* v_t_570_, lean_object* v_pre_571_){
_start:
{
lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_572_ = lean_unsigned_to_nat(0u);
v___x_573_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_findPrefix_go___redArg(v_pre_571_, v_t_570_, v___x_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix___redArg___boxed(lean_object* v_t_574_, lean_object* v_pre_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Lean_Data_Trie_findPrefix___redArg(v_t_574_, v_pre_575_);
lean_dec_ref(v_pre_575_);
lean_dec_ref(v_t_574_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix(lean_object* v_00_u03b1_577_, lean_object* v_t_578_, lean_object* v_pre_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l_Lean_Data_Trie_findPrefix___redArg(v_t_578_, v_pre_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_findPrefix___boxed(lean_object* v_00_u03b1_581_, lean_object* v_t_582_, lean_object* v_pre_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Lean_Data_Trie_findPrefix(v_00_u03b1_581_, v_t_582_, v_pre_583_);
lean_dec_ref(v_pre_583_);
lean_dec_ref(v_t_582_);
return v_res_584_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__12(void){
_start:
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__10));
v___x_612_ = l_Lean_mkAtom(v___x_611_);
return v___x_612_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__13(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_613_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__12, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__12_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__12);
v___x_614_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__5));
v___x_615_ = lean_array_push(v___x_614_, v___x_613_);
return v___x_615_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__17(void){
_start:
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_626_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__16));
v___x_627_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__5));
v___x_628_ = lean_array_push(v___x_627_, v___x_626_);
return v___x_628_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__18(void){
_start:
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_629_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__17, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__17_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__17);
v___x_630_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__15));
v___x_631_ = lean_box(2);
v___x_632_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v___x_630_);
lean_ctor_set(v___x_632_, 2, v___x_629_);
return v___x_632_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__19(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_633_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__18, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__18_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__18);
v___x_634_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__13, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__13_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__13);
v___x_635_ = lean_array_push(v___x_634_, v___x_633_);
return v___x_635_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__20(void){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_636_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__16));
v___x_637_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__19, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__19_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__19);
v___x_638_ = lean_array_push(v___x_637_, v___x_636_);
return v___x_638_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__21(void){
_start:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_639_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__16));
v___x_640_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__20, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__20_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__20);
v___x_641_ = lean_array_push(v___x_640_, v___x_639_);
return v___x_641_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__22(void){
_start:
{
lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_642_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__16));
v___x_643_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__21, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__21_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__21);
v___x_644_ = lean_array_push(v___x_643_, v___x_642_);
return v___x_644_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__23(void){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_645_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__16));
v___x_646_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__22, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__22_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__22);
v___x_647_ = lean_array_push(v___x_646_, v___x_645_);
return v___x_647_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__24(void){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_648_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__23, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__23_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__23);
v___x_649_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__11));
v___x_650_ = lean_box(2);
v___x_651_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
lean_ctor_set(v___x_651_, 1, v___x_649_);
lean_ctor_set(v___x_651_, 2, v___x_648_);
return v___x_651_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__25(void){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_652_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__24, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__24_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__24);
v___x_653_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__5));
v___x_654_ = lean_array_push(v___x_653_, v___x_652_);
return v___x_654_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__26(void){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_655_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__25, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__25_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__25);
v___x_656_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__9));
v___x_657_ = lean_box(2);
v___x_658_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_658_, 0, v___x_657_);
lean_ctor_set(v___x_658_, 1, v___x_656_);
lean_ctor_set(v___x_658_, 2, v___x_655_);
return v___x_658_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__27(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_659_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__26, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__26_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__26);
v___x_660_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__5));
v___x_661_ = lean_array_push(v___x_660_, v___x_659_);
return v___x_661_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__28(void){
_start:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_662_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__27, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__27_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__27);
v___x_663_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__7));
v___x_664_ = lean_box(2);
v___x_665_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_665_, 0, v___x_664_);
lean_ctor_set(v___x_665_, 1, v___x_663_);
lean_ctor_set(v___x_665_, 2, v___x_662_);
return v___x_665_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__29(void){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_666_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__28, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__28_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__28);
v___x_667_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__5));
v___x_668_ = lean_array_push(v___x_667_, v___x_666_);
return v___x_668_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__30(void){
_start:
{
lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_669_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__29, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__29_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__29);
v___x_670_ = ((lean_object*)(l_Lean_Data_Trie_matchPrefix___auto__1___closed__4));
v___x_671_ = lean_box(2);
v___x_672_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_672_, 0, v___x_671_);
lean_ctor_set(v___x_672_, 1, v___x_670_);
lean_ctor_set(v___x_672_, 2, v___x_669_);
return v___x_672_;
}
}
static lean_object* _init_l_Lean_Data_Trie_matchPrefix___auto__1(void){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = lean_obj_once(&l_Lean_Data_Trie_matchPrefix___auto__1___closed__30, &l_Lean_Data_Trie_matchPrefix___auto__1___closed__30_once, _init_l_Lean_Data_Trie_matchPrefix___auto__1___closed__30);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___redArg(lean_object* v_s_674_, lean_object* v_endByte_675_, lean_object* v_x_676_, lean_object* v_x_677_, lean_object* v_x_678_){
_start:
{
switch(lean_ptr_tag(v_x_676_))
{
case 0:
{
lean_object* v_a_679_; 
lean_dec(v_x_677_);
v_a_679_ = lean_ctor_get(v_x_676_, 0);
if (!lean_is_scalar(v_a_679_))
{
lean_inc_ref(v_a_679_);
return v_a_679_;
}
else
{
lean_inc(v_x_678_);
return v_x_678_;
}
}
case 1:
{
lean_object* v_a_680_; uint8_t v_a_681_; lean_object* v_a_682_; lean_object* v___y_684_; 
v_a_680_ = lean_ctor_get(v_x_676_, 0);
v_a_681_ = lean_ctor_get_uint8(v_x_676_, sizeof(void*)*2);
v_a_682_ = lean_ctor_get(v_x_676_, 1);
if (!lean_is_scalar(v_a_680_))
{
v___y_684_ = v_a_680_;
goto v___jp_683_;
}
else
{
v___y_684_ = v_x_678_;
goto v___jp_683_;
}
v___jp_683_:
{
uint8_t v___x_685_; 
v___x_685_ = lean_nat_dec_lt(v_x_677_, v_endByte_675_);
if (v___x_685_ == 0)
{
lean_dec(v_x_677_);
lean_inc(v___y_684_);
return v___y_684_;
}
else
{
uint8_t v_c_686_; uint8_t v___x_687_; 
lean_inc(v_x_677_);
v_c_686_ = lean_string_get_byte_fast(v_s_674_, v_x_677_);
v___x_687_ = lean_uint8_dec_eq(v_c_686_, v_a_681_);
if (v___x_687_ == 0)
{
lean_dec(v_x_677_);
lean_inc(v___y_684_);
return v___y_684_;
}
else
{
lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_688_ = lean_unsigned_to_nat(1u);
v___x_689_ = lean_nat_add(v_x_677_, v___x_688_);
lean_dec(v_x_677_);
v_x_676_ = v_a_682_;
v_x_677_ = v___x_689_;
v_x_678_ = v___y_684_;
goto _start;
}
}
}
}
case 2:
{
lean_object* v_a_691_; lean_object* v_a_692_; lean_object* v_a_693_; lean_object* v___x_694_; lean_object* v___y_696_; 
v_a_691_ = lean_ctor_get(v_x_676_, 0);
v_a_692_ = lean_ctor_get(v_x_676_, 1);
v_a_693_ = lean_ctor_get(v_x_676_, 2);
v___x_694_ = lean_obj_once(&l_Lean_Data_Trie_empty___closed__0, &l_Lean_Data_Trie_empty___closed__0_once, _init_l_Lean_Data_Trie_empty___closed__0);
if (!lean_is_scalar(v_a_691_))
{
v___y_696_ = v_a_691_;
goto v___jp_695_;
}
else
{
v___y_696_ = v_x_678_;
goto v___jp_695_;
}
v___jp_695_:
{
uint8_t v___x_697_; 
v___x_697_ = lean_nat_dec_lt(v_x_677_, v_endByte_675_);
if (v___x_697_ == 0)
{
lean_dec(v_x_677_);
lean_inc(v___y_696_);
return v___y_696_;
}
else
{
uint8_t v_c_698_; size_t v_i_699_; size_t v_sz_700_; size_t v___x_701_; uint8_t v___x_702_; 
lean_inc(v_x_677_);
v_c_698_ = lean_string_get_byte_fast(v_s_674_, v_x_677_);
v_i_699_ = ((size_t)0ULL);
v_sz_700_ = lean_sarray_size(v_a_692_);
v___x_701_ = l_ByteArray_forInUnsafe_loop___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_upsert_loop_spec__0(v_c_698_, v_a_692_, v_sz_700_, v_i_699_, v_i_699_);
v___x_702_ = lean_usize_dec_lt(v___x_701_, v_sz_700_);
if (v___x_702_ == 0)
{
lean_dec(v_x_677_);
lean_inc(v___y_696_);
return v___y_696_;
}
else
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_703_ = lean_usize_to_nat(v___x_701_);
v___x_704_ = lean_array_get_borrowed(v___x_694_, v_a_693_, v___x_703_);
lean_dec(v___x_703_);
v___x_705_ = lean_unsigned_to_nat(1u);
v___x_706_ = lean_nat_add(v_x_677_, v___x_705_);
lean_dec(v_x_677_);
v_x_676_ = v___x_704_;
v_x_677_ = v___x_706_;
v_x_678_ = v___y_696_;
goto _start;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___redArg___boxed(lean_object* v_s_708_, lean_object* v_endByte_709_, lean_object* v_x_710_, lean_object* v_x_711_, lean_object* v_x_712_){
_start:
{
lean_object* v_res_713_; 
v_res_713_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___redArg(v_s_708_, v_endByte_709_, v_x_710_, v_x_711_, v_x_712_);
lean_dec(v_x_712_);
lean_dec_ref(v_x_710_);
lean_dec(v_endByte_709_);
lean_dec_ref(v_s_708_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop(lean_object* v_00_u03b1_714_, lean_object* v_s_715_, lean_object* v_endByte_716_, lean_object* v_endByte__valid_717_, lean_object* v_x_718_, lean_object* v_x_719_, lean_object* v_x_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___redArg(v_s_715_, v_endByte_716_, v_x_718_, v_x_719_, v_x_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___boxed(lean_object* v_00_u03b1_722_, lean_object* v_s_723_, lean_object* v_endByte_724_, lean_object* v_endByte__valid_725_, lean_object* v_x_726_, lean_object* v_x_727_, lean_object* v_x_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop(v_00_u03b1_722_, v_s_723_, v_endByte_724_, v_endByte__valid_725_, v_x_726_, v_x_727_, v_x_728_);
lean_dec(v_x_728_);
lean_dec_ref(v_x_726_);
lean_dec(v_endByte_724_);
lean_dec_ref(v_s_723_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix___redArg(lean_object* v_s_730_, lean_object* v_t_731_, lean_object* v_i_732_, lean_object* v_endByte_733_){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = lean_box(0);
v___x_735_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_matchPrefix_loop___redArg(v_s_730_, v_endByte_733_, v_t_731_, v_i_732_, v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix___redArg___boxed(lean_object* v_s_736_, lean_object* v_t_737_, lean_object* v_i_738_, lean_object* v_endByte_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Lean_Data_Trie_matchPrefix___redArg(v_s_736_, v_t_737_, v_i_738_, v_endByte_739_);
lean_dec(v_endByte_739_);
lean_dec_ref(v_t_737_);
lean_dec_ref(v_s_736_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix(lean_object* v_00_u03b1_741_, lean_object* v_s_742_, lean_object* v_t_743_, lean_object* v_i_744_, lean_object* v_endByte_745_, lean_object* v_endByte__valid_746_){
_start:
{
lean_object* v___x_747_; 
v___x_747_ = l_Lean_Data_Trie_matchPrefix___redArg(v_s_742_, v_t_743_, v_i_744_, v_endByte_745_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_matchPrefix___boxed(lean_object* v_00_u03b1_748_, lean_object* v_s_749_, lean_object* v_t_750_, lean_object* v_i_751_, lean_object* v_endByte_752_, lean_object* v_endByte__valid_753_){
_start:
{
lean_object* v_res_754_; 
v_res_754_ = l_Lean_Data_Trie_matchPrefix(v_00_u03b1_748_, v_s_749_, v_t_750_, v_i_751_, v_endByte_752_, v_endByte__valid_753_);
lean_dec(v_endByte_752_);
lean_dec_ref(v_t_750_);
lean_dec_ref(v_s_749_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__0_spec__0(lean_object* v_x_755_, lean_object* v_x_756_, lean_object* v_x_757_){
_start:
{
if (!lean_is_scalar(v_x_757_))
{
lean_object* v_head_758_; lean_object* v_tail_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_768_; 
v_head_758_ = lean_ctor_get(v_x_757_, 0);
v_tail_759_ = lean_ctor_get(v_x_757_, 1);
v_isSharedCheck_768_ = !lean_is_exclusive(v_x_757_);
if (v_isSharedCheck_768_ == 0)
{
v___x_761_ = v_x_757_;
v_isShared_762_ = v_isSharedCheck_768_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_tail_759_);
lean_inc(v_head_758_);
lean_dec(v_x_757_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_768_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
lean_object* v___x_764_; 
lean_inc(v_x_755_);
if (v_isShared_762_ == 0)
{
lean_ctor_set_tag(v___x_761_, 5);
lean_ctor_set(v___x_761_, 1, v_x_755_);
lean_ctor_set(v___x_761_, 0, v_x_756_);
v___x_764_ = v___x_761_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_x_756_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_x_755_);
v___x_764_ = v_reuseFailAlloc_767_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
lean_object* v___x_765_; 
v___x_765_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_765_, 0, v___x_764_);
lean_ctor_set(v___x_765_, 1, v_head_758_);
v_x_756_ = v___x_765_;
v_x_757_ = v_tail_759_;
goto _start;
}
}
}
else
{
lean_dec(v_x_755_);
return v_x_756_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__0(lean_object* v_x_769_, lean_object* v_x_770_){
_start:
{
if (!lean_is_scalar(v_x_769_))
{
lean_object* v_tail_772_; 
v_tail_772_ = lean_ctor_get(v_x_769_, 1);
if (!lean_is_scalar(v_tail_772_))
{
lean_object* v_head_774_; lean_object* v___x_775_; 
lean_inc_ref(v_tail_772_);
v_head_774_ = lean_ctor_get(v_x_769_, 0);
lean_inc(v_head_774_);
lean_dec_ref_known(v_x_769_, 2);
v___x_775_ = l_List_foldl___at___00Std_Format_joinSep___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__0_spec__0(v_x_770_, v_head_774_, v_tail_772_);
return v___x_775_;
}
else
{
lean_object* v_head_773_; 
lean_dec(v_x_770_);
v_head_773_ = lean_ctor_get(v_x_769_, 0);
lean_inc(v_head_773_);
lean_dec_ref_known(v_x_769_, 2);
return v_head_773_;
}
}
else
{
lean_object* v___x_771_; 
lean_dec(v_x_770_);
v___x_771_ = lean_box(0);
return v___x_771_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__1(lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
if (!lean_is_scalar(v_a_776_))
{
lean_object* v_head_779_; lean_object* v_tail_780_; lean_object* v___x_781_; 
v_head_779_ = lean_ctor_get(v_a_776_, 0);
lean_inc(v_head_779_);
v_tail_780_ = lean_ctor_get(v_a_776_, 1);
lean_inc(v_tail_780_);
lean_dec_ref_known(v_a_776_, 2);
v___x_781_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_777_, v_head_779_);
v_a_776_ = v_tail_780_;
v_a_777_ = v___x_781_;
goto _start;
}
else
{
lean_object* v___x_778_; 
v___x_778_ = lean_array_to_list(v_a_777_);
return v___x_778_;
}
}
}
static lean_object* _init_l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = lean_unsigned_to_nat(4u);
v___x_784_ = lean_nat_to_int(v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___boxed(lean_object* v_c_785_, lean_object* v_t_786_){
_start:
{
uint8_t v_c_boxed_787_; lean_object* v_res_788_; 
v_c_boxed_787_ = lean_unbox(v_c_785_);
v_res_788_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0(v_c_boxed_787_, v_t_786_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(lean_object* v_x_791_){
_start:
{
switch(lean_ptr_tag(v_x_791_))
{
case 0:
{
lean_object* v___x_792_; 
lean_dec_ref_known(v_x_791_, 1);
v___x_792_ = lean_box(0);
return v___x_792_;
}
case 1:
{
uint8_t v_a_793_; lean_object* v_a_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v_a_793_ = lean_ctor_get_uint8(v_x_791_, sizeof(void*)*2);
v_a_794_ = lean_ctor_get(v_x_791_, 1);
lean_inc_ref(v_a_794_);
lean_dec_ref_known(v_x_791_, 2);
v___x_795_ = lean_uint8_to_nat(v_a_793_);
v___x_796_ = l_Nat_reprFast(v___x_795_);
v___x_797_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_797_, 0, v___x_796_);
v___x_798_ = lean_obj_once(&l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0, &l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0_once, _init_l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0);
v___x_799_ = lean_box(1);
v___x_800_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(v_a_794_);
v___x_801_ = l_Std_Format_joinSep___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__0(v___x_800_, v___x_799_);
v___x_802_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_802_, 0, v___x_798_);
lean_ctor_set(v___x_802_, 1, v___x_801_);
v___x_803_ = 0;
v___x_804_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_804_, 0, v___x_802_);
lean_ctor_set_uint8(v___x_804_, sizeof(void*)*1, v___x_803_);
v___x_805_ = lean_box(0);
v___x_806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_806_, 0, v___x_804_);
lean_ctor_set(v___x_806_, 1, v___x_805_);
v___x_807_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_807_, 0, v___x_797_);
lean_ctor_set(v___x_807_, 1, v___x_806_);
return v___x_807_;
}
case 2:
{
lean_object* v_a_808_; lean_object* v_a_809_; lean_object* v___f_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v_a_808_ = lean_ctor_get(v_x_791_, 1);
lean_inc_ref(v_a_808_);
v_a_809_ = lean_ctor_get(v_x_791_, 2);
lean_inc_ref(v_a_809_);
lean_dec_ref_known(v_x_791_, 3);
v___f_810_ = lean_alloc_closure((void*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___boxed), 2, 0);
v___x_811_ = l_ByteArray_toList(v_a_808_);
lean_dec_ref(v_a_808_);
v___x_812_ = lean_array_to_list(v_a_809_);
v___x_813_ = ((lean_object*)(l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___closed__0));
v___x_814_ = l___private_Init_Data_List_Impl_0__List_zipWithTR_go(lean_box(0), lean_box(0), lean_box(0), v___f_810_, v___x_811_, v___x_812_, v___x_813_);
v___x_815_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__1(v___x_814_, v___x_813_);
return v___x_815_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0(uint8_t v_c_816_, lean_object* v_t_817_){
_start:
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; uint8_t v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_818_ = lean_uint8_to_nat(v_c_816_);
v___x_819_ = l_Nat_reprFast(v___x_818_);
v___x_820_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_820_, 0, v___x_819_);
v___x_821_ = lean_obj_once(&l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0, &l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0_once, _init_l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg___lam__0___closed__0);
v___x_822_ = lean_box(1);
v___x_823_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(v_t_817_);
v___x_824_ = l_Std_Format_joinSep___at___00__private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux_spec__0(v___x_823_, v___x_822_);
v___x_825_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_821_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
v___x_826_ = 0;
v___x_827_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_827_, 0, v___x_825_);
lean_ctor_set_uint8(v___x_827_, sizeof(void*)*1, v___x_826_);
v___x_828_ = lean_box(0);
v___x_829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_829_, 0, v___x_827_);
lean_ctor_set(v___x_829_, 1, v___x_828_);
v___x_830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_830_, 0, v___x_820_);
lean_ctor_set(v___x_830_, 1, v___x_829_);
return v___x_830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux(lean_object* v_00_u03b1_831_, lean_object* v_x_832_){
_start:
{
lean_object* v___x_833_; 
v___x_833_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(v_x_832_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___private__1___redArg(lean_object* v_t_835_){
_start:
{
lean_object* v___f_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___f_836_ = ((lean_object*)(l_Lean_Data_Trie_instToString___private__1___redArg___closed__0));
v___x_837_ = lean_box(1);
v___x_838_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(v_t_835_);
v___x_839_ = l_Std_Format_joinSep___redArg(v___f_836_, v___x_838_, v___x_837_);
v___x_840_ = l_Std_Format_defWidth;
v___x_841_ = lean_unsigned_to_nat(0u);
v___x_842_ = l_Std_Format_pretty(v___x_839_, v___x_840_, v___x_841_, v___x_841_);
return v___x_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___private__1(lean_object* v_00_u03b1_843_, lean_object* v_t_844_){
_start:
{
lean_object* v___f_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v___f_845_ = ((lean_object*)(l_Lean_Data_Trie_instToString___private__1___redArg___closed__0));
v___x_846_ = lean_box(1);
v___x_847_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(v_t_844_);
v___x_848_ = l_Std_Format_joinSep___redArg(v___f_845_, v___x_847_, v___x_846_);
v___x_849_ = l_Std_Format_defWidth;
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = l_Std_Format_pretty(v___x_848_, v___x_849_, v___x_850_, v___x_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___redArg___lam__0(lean_object* v_t_852_){
_start:
{
lean_object* v___f_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
v___f_853_ = ((lean_object*)(l_Lean_Data_Trie_instToString___private__1___redArg___closed__0));
v___x_854_ = lean_box(1);
v___x_855_ = l___private_Lean_Data_Trie_0__Lean_Data_Trie_toStringAux___redArg(v_t_852_);
v___x_856_ = l_Std_Format_joinSep___redArg(v___f_853_, v___x_855_, v___x_854_);
v___x_857_ = l_Std_Format_defWidth;
v___x_858_ = lean_unsigned_to_nat(0u);
v___x_859_ = l_Std_Format_pretty(v___x_856_, v___x_857_, v___x_858_, v___x_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___redArg(){
_start:
{
lean_object* v___f_862_; 
v___f_862_ = ((lean_object*)(l_Lean_Data_Trie_instToString___redArg___closed__0));
return v___f_862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString___redArg___boxed(lean_object* v___dummy_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l_Lean_Data_Trie_instToString___redArg();
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Data_Trie_instToString(lean_object* v_00_u03b1_865_){
_start:
{
lean_object* v___f_866_; 
v___f_866_ = ((lean_object*)(l_Lean_Data_Trie_instToString___redArg___closed__0));
return v___f_866_;
}
}
lean_object* runtime_initialize_Lean_Data_Format(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Trie(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Trie(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Data_Trie_matchPrefix___auto__1 = _init_l_Lean_Data_Trie_matchPrefix___auto__1();
lean_mark_persistent(l_Lean_Data_Trie_matchPrefix___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Format(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Coe(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Trie(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Format(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Trie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Trie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Trie(builtin);
}
#ifdef __cplusplus
}
#endif
