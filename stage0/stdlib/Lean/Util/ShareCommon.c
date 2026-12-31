// Lean compiler output
// Module: Lean.Util.ShareCommon
// Imports: public import Init.ShareCommon public import Std.Data.HashSet.Basic public import Lean.Data.PersistentHashSet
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_ShareCommon_StateFactory_mk(lean_object*);
lean_object* lean_state_sharecommon(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_findEntry_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__0 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__0_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__1 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__1_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__2, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__2 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__2_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__3 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__3_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__4___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__4 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__4_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__5, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__5 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__0_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__1_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__2_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__3_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__4_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__5_value)}};
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__6 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__6_value;
static lean_once_cell_t l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1;
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ShareCommon_objectFactory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_objectFactory___elam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_objectFactory___closed__0 = (const lean_object*)&l_Lean_ShareCommon_objectFactory___closed__0_value;
static const lean_closure_object l_Lean_ShareCommon_objectFactory___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_objectFactory___elam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_objectFactory___closed__1 = (const lean_object*)&l_Lean_ShareCommon_objectFactory___closed__1_value;
static const lean_closure_object l_Lean_ShareCommon_objectFactory___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_objectFactory___elam__2, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_objectFactory___closed__2 = (const lean_object*)&l_Lean_ShareCommon_objectFactory___closed__2_value;
static const lean_closure_object l_Lean_ShareCommon_objectFactory___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_objectFactory___elam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_objectFactory___closed__3 = (const lean_object*)&l_Lean_ShareCommon_objectFactory___closed__3_value;
static const lean_closure_object l_Lean_ShareCommon_objectFactory___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_objectFactory___elam__4___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_objectFactory___closed__4 = (const lean_object*)&l_Lean_ShareCommon_objectFactory___closed__4_value;
static const lean_closure_object l_Lean_ShareCommon_objectFactory___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_objectFactory___elam__5, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_objectFactory___closed__5 = (const lean_object*)&l_Lean_ShareCommon_objectFactory___closed__5_value;
static const lean_ctor_object l_Lean_ShareCommon_objectFactory___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ShareCommon_objectFactory___closed__0_value),((lean_object*)&l_Lean_ShareCommon_objectFactory___closed__1_value),((lean_object*)&l_Lean_ShareCommon_objectFactory___closed__2_value),((lean_object*)&l_Lean_ShareCommon_objectFactory___closed__3_value),((lean_object*)&l_Lean_ShareCommon_objectFactory___closed__4_value),((lean_object*)&l_Lean_ShareCommon_objectFactory___closed__5_value)}};
static const lean_object* l_Lean_ShareCommon_objectFactory___closed__6 = (const lean_object*)&l_Lean_ShareCommon_objectFactory___closed__6_value;
static lean_once_cell_t l_Lean_ShareCommon_objectFactory___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ShareCommon_objectFactory___closed__7;
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory;
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__0 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__0_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__1 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__1_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__2, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__2 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__2_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__3 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__3_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__4 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__4_value;
static const lean_closure_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__5, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__5 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__0_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__1_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__2_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__3_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__4_value),((lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__5_value)}};
static const lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__6 = (const lean_object*)&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__6_value;
static lean_once_cell_t l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0;
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ShareCommon_persistentObjectFactory___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_persistentObjectFactory___elam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__0 = (const lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__0_value;
static const lean_closure_object l_Lean_ShareCommon_persistentObjectFactory___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_persistentObjectFactory___elam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__1 = (const lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__1_value;
static const lean_closure_object l_Lean_ShareCommon_persistentObjectFactory___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_persistentObjectFactory___elam__2, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__2 = (const lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__2_value;
static const lean_closure_object l_Lean_ShareCommon_persistentObjectFactory___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_persistentObjectFactory___elam__3___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__3 = (const lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__3_value;
static const lean_closure_object l_Lean_ShareCommon_persistentObjectFactory___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_persistentObjectFactory___elam__4___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__4 = (const lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__4_value;
static const lean_closure_object l_Lean_ShareCommon_persistentObjectFactory___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_persistentObjectFactory___elam__5, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__5 = (const lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__5_value;
static const lean_ctor_object l_Lean_ShareCommon_persistentObjectFactory___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__0_value),((lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__1_value),((lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__2_value),((lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__3_value),((lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__4_value),((lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__5_value)}};
static const lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__6 = (const lean_object*)&l_Lean_ShareCommon_persistentObjectFactory___closed__6_value;
static lean_once_cell_t l_Lean_ShareCommon_persistentObjectFactory___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ShareCommon_persistentObjectFactory___closed__7;
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0 = (const lean_object*)&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0_value;
static lean_once_cell_t l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__0(lean_object* v_00_u03b1_1_, lean_object* v_00_u03b2_2_, lean_object* v_inst_3_, lean_object* v_inst_4_, lean_object* v_x_5_){
_start:
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_6_ = lean_unsigned_to_nat(0u);
v___x_7_ = lean_unsigned_to_nat(4u);
v___x_8_ = lean_nat_mul(v_x_5_, v___x_7_);
v___x_9_ = lean_unsigned_to_nat(3u);
v___x_10_ = lean_nat_div(v___x_8_, v___x_9_);
lean_dec(v___x_8_);
v___x_11_ = l_Nat_nextPowerOfTwo(v___x_10_);
lean_dec(v___x_10_);
v___x_12_ = lean_box(0);
v___x_13_ = lean_mk_array(v___x_11_, v___x_12_);
v___x_14_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_14_, 0, v___x_6_);
lean_ctor_set(v___x_14_, 1, v___x_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__0___boxed(lean_object* v_00_u03b1_15_, lean_object* v_00_u03b2_16_, lean_object* v_inst_17_, lean_object* v_inst_18_, lean_object* v_x_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__0(v_00_u03b1_15_, v_00_u03b2_16_, v_inst_17_, v_inst_18_, v_x_19_);
lean_dec(v_x_19_);
lean_dec_ref(v_inst_18_);
lean_dec_ref(v_inst_17_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__1(lean_object* v_00_u03b1_21_, lean_object* v_00_u03b2_22_, lean_object* v_inst_23_, lean_object* v_inst_24_, lean_object* v_x_25_, lean_object* v___y_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v_inst_23_, v_inst_24_, v_x_25_, v___y_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__1___boxed(lean_object* v_00_u03b1_28_, lean_object* v_00_u03b2_29_, lean_object* v_inst_30_, lean_object* v_inst_31_, lean_object* v_x_32_, lean_object* v___y_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__1(v_00_u03b1_28_, v_00_u03b2_29_, v_inst_30_, v_inst_31_, v_x_32_, v___y_33_);
lean_dec_ref(v_x_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__2(lean_object* v_00_u03b1_35_, lean_object* v_00_u03b2_36_, lean_object* v_inst_37_, lean_object* v_inst_38_, lean_object* v_x_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v_inst_37_, v_inst_38_, v_x_39_, v___y_40_, v___y_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__3(lean_object* v_00_u03b1_43_, lean_object* v_inst_44_, lean_object* v_inst_45_, lean_object* v_x_46_){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_47_ = lean_unsigned_to_nat(0u);
v___x_48_ = lean_unsigned_to_nat(4u);
v___x_49_ = lean_nat_mul(v_x_46_, v___x_48_);
v___x_50_ = lean_unsigned_to_nat(3u);
v___x_51_ = lean_nat_div(v___x_49_, v___x_50_);
lean_dec(v___x_49_);
v___x_52_ = l_Nat_nextPowerOfTwo(v___x_51_);
lean_dec(v___x_51_);
v___x_53_ = lean_box(0);
v___x_54_ = lean_mk_array(v___x_52_, v___x_53_);
v___x_55_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_47_);
lean_ctor_set(v___x_55_, 1, v___x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__3___boxed(lean_object* v_00_u03b1_56_, lean_object* v_inst_57_, lean_object* v_inst_58_, lean_object* v_x_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__3(v_00_u03b1_56_, v_inst_57_, v_inst_58_, v_x_59_);
lean_dec(v_x_59_);
lean_dec_ref(v_inst_58_);
lean_dec_ref(v_inst_57_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__4(lean_object* v_00_u03b1_61_, lean_object* v_inst_62_, lean_object* v_inst_63_, lean_object* v_x_64_, lean_object* v___y_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(v_inst_62_, v_inst_63_, v_x_64_, v___y_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__4___boxed(lean_object* v_00_u03b1_67_, lean_object* v_inst_68_, lean_object* v_inst_69_, lean_object* v_x_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__4(v_00_u03b1_67_, v_inst_68_, v_inst_69_, v_x_70_, v___y_71_);
lean_dec_ref(v_x_70_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___lam__5(lean_object* v_00_u03b1_73_, lean_object* v_inst_74_, lean_object* v_inst_75_, lean_object* v_x_76_, lean_object* v___y_77_){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = lean_box(0);
v___x_79_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v_inst_74_, v_inst_75_, v_x_76_, v___y_77_, v___x_78_);
return v___x_79_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__7(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = ((lean_object*)(l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__6));
v___x_94_ = l_ShareCommon_StateFactory_mk(v___x_93_);
return v___x_94_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1(void){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = lean_obj_once(&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__7, &l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__7_once, _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1___closed__7);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0___redArg(lean_object* v_x_96_){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_97_ = lean_unsigned_to_nat(0u);
v___x_98_ = lean_unsigned_to_nat(4u);
v___x_99_ = lean_nat_mul(v_x_96_, v___x_98_);
v___x_100_ = lean_unsigned_to_nat(3u);
v___x_101_ = lean_nat_div(v___x_99_, v___x_100_);
lean_dec(v___x_99_);
v___x_102_ = l_Nat_nextPowerOfTwo(v___x_101_);
lean_dec(v___x_101_);
v___x_103_ = lean_box(0);
v___x_104_ = lean_mk_array(v___x_102_, v___x_103_);
v___x_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_97_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0___redArg___boxed(lean_object* v_x_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Lean_ShareCommon_objectFactory___elam__0___redArg(v_x_106_);
lean_dec(v_x_106_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0(lean_object* v_00_u03b1_108_, lean_object* v_00_u03b2_109_, lean_object* v_inst_110_, lean_object* v_inst_111_, lean_object* v_x_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Lean_ShareCommon_objectFactory___elam__0___redArg(v_x_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__0___boxed(lean_object* v_00_u03b1_114_, lean_object* v_00_u03b2_115_, lean_object* v_inst_116_, lean_object* v_inst_117_, lean_object* v_x_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l_Lean_ShareCommon_objectFactory___elam__0(v_00_u03b1_114_, v_00_u03b2_115_, v_inst_116_, v_inst_117_, v_x_118_);
lean_dec(v_x_118_);
lean_dec_ref(v_inst_117_);
lean_dec_ref(v_inst_116_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3___redArg(lean_object* v_x_120_){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_121_ = lean_unsigned_to_nat(0u);
v___x_122_ = lean_unsigned_to_nat(4u);
v___x_123_ = lean_nat_mul(v_x_120_, v___x_122_);
v___x_124_ = lean_unsigned_to_nat(3u);
v___x_125_ = lean_nat_div(v___x_123_, v___x_124_);
lean_dec(v___x_123_);
v___x_126_ = l_Nat_nextPowerOfTwo(v___x_125_);
lean_dec(v___x_125_);
v___x_127_ = lean_box(0);
v___x_128_ = lean_mk_array(v___x_126_, v___x_127_);
v___x_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_129_, 0, v___x_121_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3___redArg___boxed(lean_object* v_x_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_ShareCommon_objectFactory___elam__3___redArg(v_x_130_);
lean_dec(v_x_130_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3(lean_object* v_00_u03b1_132_, lean_object* v_inst_133_, lean_object* v_inst_134_, lean_object* v_x_135_){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_ShareCommon_objectFactory___elam__3___redArg(v_x_135_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__3___boxed(lean_object* v_00_u03b1_137_, lean_object* v_inst_138_, lean_object* v_inst_139_, lean_object* v_x_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_Lean_ShareCommon_objectFactory___elam__3(v_00_u03b1_137_, v_inst_138_, v_inst_139_, v_x_140_);
lean_dec(v_x_140_);
lean_dec_ref(v_inst_139_);
lean_dec_ref(v_inst_138_);
return v_res_141_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(lean_object* v_inst_142_, lean_object* v_a_143_, lean_object* v_x_144_){
_start:
{
if (!lean_is_scalar(v_x_144_))
{
lean_object* v_key_146_; lean_object* v_tail_147_; lean_object* v___x_148_; uint8_t v___x_149_; 
v_key_146_ = lean_ctor_get(v_x_144_, 0);
lean_inc(v_key_146_);
v_tail_147_ = lean_ctor_get(v_x_144_, 2);
lean_inc(v_tail_147_);
lean_dec_ref_known(v_x_144_, 3);
lean_inc_ref(v_inst_142_);
lean_inc(v_a_143_);
v___x_148_ = lean_apply_2(v_inst_142_, v_key_146_, v_a_143_);
v___x_149_ = lean_unbox(v___x_148_);
if (v___x_149_ == 0)
{
v_x_144_ = v_tail_147_;
goto _start;
}
else
{
uint8_t v___x_151_; 
lean_dec(v_tail_147_);
lean_dec(v_a_143_);
lean_dec_ref(v_inst_142_);
v___x_151_ = lean_unbox(v___x_148_);
return v___x_151_;
}
}
else
{
uint8_t v___x_145_; 
lean_dec(v_a_143_);
lean_dec_ref(v_inst_142_);
v___x_145_ = 0;
return v___x_145_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg___boxed(lean_object* v_inst_152_, lean_object* v_a_153_, lean_object* v_x_154_){
_start:
{
uint8_t v_res_155_; lean_object* v_r_156_; 
v_res_155_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(v_inst_152_, v_a_153_, v_x_154_);
v_r_156_ = lean_box(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13___redArg(lean_object* v_inst_157_, lean_object* v_x_158_, lean_object* v_x_159_){
_start:
{
if (!lean_is_scalar(v_x_159_))
{
lean_object* v_key_160_; lean_object* v_value_161_; lean_object* v_tail_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_187_; 
v_key_160_ = lean_ctor_get(v_x_159_, 0);
v_value_161_ = lean_ctor_get(v_x_159_, 1);
v_tail_162_ = lean_ctor_get(v_x_159_, 2);
v_isSharedCheck_187_ = !lean_is_exclusive(v_x_159_);
if (v_isSharedCheck_187_ == 0)
{
v___x_164_ = v_x_159_;
v_isShared_165_ = v_isSharedCheck_187_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_tail_162_);
lean_inc(v_value_161_);
lean_inc(v_key_160_);
lean_dec(v_x_159_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_187_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; lean_object* v___x_167_; uint64_t v___x_168_; uint64_t v___x_169_; uint64_t v___x_170_; uint64_t v___x_171_; uint64_t v_fold_172_; uint64_t v___x_173_; uint64_t v___x_174_; uint64_t v___x_175_; size_t v___x_176_; size_t v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; lean_object* v___x_181_; lean_object* v___x_183_; 
v___x_166_ = lean_array_get_size(v_x_158_);
lean_inc_ref(v_inst_157_);
lean_inc(v_key_160_);
v___x_167_ = lean_apply_1(v_inst_157_, v_key_160_);
v___x_168_ = 32ULL;
v___x_169_ = lean_unbox_uint64(v___x_167_);
v___x_170_ = lean_uint64_shift_right(v___x_169_, v___x_168_);
v___x_171_ = lean_unbox_uint64(v___x_167_);
lean_dec_ref(v___x_167_);
v_fold_172_ = lean_uint64_xor(v___x_171_, v___x_170_);
v___x_173_ = 16ULL;
v___x_174_ = lean_uint64_shift_right(v_fold_172_, v___x_173_);
v___x_175_ = lean_uint64_xor(v_fold_172_, v___x_174_);
v___x_176_ = lean_uint64_to_usize(v___x_175_);
v___x_177_ = lean_usize_of_nat(v___x_166_);
v___x_178_ = ((size_t)1ULL);
v___x_179_ = lean_usize_sub(v___x_177_, v___x_178_);
v___x_180_ = lean_usize_land(v___x_176_, v___x_179_);
v___x_181_ = lean_array_uget_borrowed(v_x_158_, v___x_180_);
lean_inc(v___x_181_);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 2, v___x_181_);
v___x_183_ = v___x_164_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_key_160_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_value_161_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v___x_181_);
v___x_183_ = v_reuseFailAlloc_186_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
lean_object* v___x_184_; 
v___x_184_ = lean_array_uset(v_x_158_, v___x_180_, v___x_183_);
v_x_158_ = v___x_184_;
v_x_159_ = v_tail_162_;
goto _start;
}
}
}
else
{
lean_dec_ref(v_inst_157_);
return v_x_158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10___redArg(lean_object* v_inst_188_, lean_object* v_i_189_, lean_object* v_source_190_, lean_object* v_target_191_){
_start:
{
lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_192_ = lean_array_get_size(v_source_190_);
v___x_193_ = lean_nat_dec_lt(v_i_189_, v___x_192_);
if (v___x_193_ == 0)
{
lean_dec_ref(v_source_190_);
lean_dec(v_i_189_);
lean_dec_ref(v_inst_188_);
return v_target_191_;
}
else
{
lean_object* v_xs_194_; lean_object* v_es_195_; lean_object* v___x_196_; lean_object* v_source_197_; lean_object* v_target_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v_xs_194_ = lean_ensure_exclusive_array(v_source_190_);
v_es_195_ = lean_array_fget_borrowed(v_xs_194_, v_i_189_);
v___x_196_ = lean_box(0);
v_source_197_ = lean_array_fset_exclusive_no_dec(v_xs_194_, v_i_189_, v___x_196_);
lean_inc_ref(v_inst_188_);
v_target_198_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13___redArg(v_inst_188_, v_target_191_, v_es_195_);
v___x_199_ = lean_unsigned_to_nat(1u);
v___x_200_ = lean_nat_add(v_i_189_, v___x_199_);
lean_dec(v_i_189_);
v_i_189_ = v___x_200_;
v_source_190_ = v_source_197_;
v_target_191_ = v_target_198_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(lean_object* v_inst_202_, lean_object* v_data_203_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v_nbuckets_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_204_ = lean_array_get_size(v_data_203_);
v___x_205_ = lean_unsigned_to_nat(2u);
v_nbuckets_206_ = lean_nat_mul(v___x_204_, v___x_205_);
v___x_207_ = lean_unsigned_to_nat(0u);
v___x_208_ = lean_box(0);
v___x_209_ = lean_mk_array(v_nbuckets_206_, v___x_208_);
v___x_210_ = lean_array_propagate_mark(v_data_203_, v___x_209_);
v___x_211_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10___redArg(v_inst_202_, v___x_207_, v_data_203_, v___x_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8___redArg(lean_object* v_inst_212_, lean_object* v_inst_213_, lean_object* v_m_214_, lean_object* v_a_215_, lean_object* v_b_216_){
_start:
{
lean_object* v_size_217_; lean_object* v_buckets_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint64_t v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v___x_224_; uint64_t v_fold_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; size_t v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; size_t v___x_233_; lean_object* v_bkt_234_; uint8_t v___x_235_; 
v_size_217_ = lean_ctor_get(v_m_214_, 0);
v_buckets_218_ = lean_ctor_get(v_m_214_, 1);
v___x_219_ = lean_array_get_size(v_buckets_218_);
lean_inc_ref(v_inst_213_);
lean_inc_n(v_a_215_, 2);
v___x_220_ = lean_apply_1(v_inst_213_, v_a_215_);
v___x_221_ = 32ULL;
v___x_222_ = lean_unbox_uint64(v___x_220_);
v___x_223_ = lean_uint64_shift_right(v___x_222_, v___x_221_);
v___x_224_ = lean_unbox_uint64(v___x_220_);
lean_dec_ref(v___x_220_);
v_fold_225_ = lean_uint64_xor(v___x_224_, v___x_223_);
v___x_226_ = 16ULL;
v___x_227_ = lean_uint64_shift_right(v_fold_225_, v___x_226_);
v___x_228_ = lean_uint64_xor(v_fold_225_, v___x_227_);
v___x_229_ = lean_uint64_to_usize(v___x_228_);
v___x_230_ = lean_usize_of_nat(v___x_219_);
v___x_231_ = ((size_t)1ULL);
v___x_232_ = lean_usize_sub(v___x_230_, v___x_231_);
v___x_233_ = lean_usize_land(v___x_229_, v___x_232_);
v_bkt_234_ = lean_array_uget_borrowed(v_buckets_218_, v___x_233_);
lean_inc(v_bkt_234_);
v___x_235_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(v_inst_212_, v_a_215_, v_bkt_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_256_; 
lean_inc_ref(v_buckets_218_);
lean_inc(v_size_217_);
v_isSharedCheck_256_ = !lean_is_exclusive(v_m_214_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; lean_object* v_unused_258_; 
v_unused_257_ = lean_ctor_get(v_m_214_, 1);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_m_214_, 0);
lean_dec(v_unused_258_);
v___x_237_ = v_m_214_;
v_isShared_238_ = v_isSharedCheck_256_;
goto v_resetjp_236_;
}
else
{
lean_dec(v_m_214_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_256_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v___x_239_; lean_object* v_size_x27_240_; lean_object* v___x_241_; lean_object* v_buckets_x27_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_239_ = lean_unsigned_to_nat(1u);
v_size_x27_240_ = lean_nat_add(v_size_217_, v___x_239_);
lean_dec(v_size_217_);
lean_inc(v_bkt_234_);
v___x_241_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_241_, 0, v_a_215_);
lean_ctor_set(v___x_241_, 1, v_b_216_);
lean_ctor_set(v___x_241_, 2, v_bkt_234_);
v_buckets_x27_242_ = lean_array_uset(v_buckets_218_, v___x_233_, v___x_241_);
v___x_243_ = lean_unsigned_to_nat(4u);
v___x_244_ = lean_nat_mul(v_size_x27_240_, v___x_243_);
v___x_245_ = lean_unsigned_to_nat(3u);
v___x_246_ = lean_nat_div(v___x_244_, v___x_245_);
lean_dec(v___x_244_);
v___x_247_ = lean_array_get_size(v_buckets_x27_242_);
v___x_248_ = lean_nat_dec_le(v___x_246_, v___x_247_);
lean_dec(v___x_246_);
if (v___x_248_ == 0)
{
lean_object* v_val_249_; lean_object* v___x_251_; 
v_val_249_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(v_inst_213_, v_buckets_x27_242_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 1, v_val_249_);
lean_ctor_set(v___x_237_, 0, v_size_x27_240_);
v___x_251_ = v___x_237_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_size_x27_240_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_val_249_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
else
{
lean_object* v___x_254_; 
lean_dec_ref(v_inst_213_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 1, v_buckets_x27_242_);
lean_ctor_set(v___x_237_, 0, v_size_x27_240_);
v___x_254_ = v___x_237_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_size_x27_240_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_buckets_x27_242_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
else
{
lean_dec(v_b_216_);
lean_dec(v_a_215_);
lean_dec_ref(v_inst_213_);
return v_m_214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__5___redArg(lean_object* v_inst_259_, lean_object* v_inst_260_, lean_object* v_x_261_, lean_object* v___y_262_){
_start:
{
lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_263_ = lean_box(0);
v___x_264_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8___redArg(v_inst_259_, v_inst_260_, v_x_261_, v___y_262_, v___x_263_);
return v___x_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__5(lean_object* v_00_u03b1_265_, lean_object* v_inst_266_, lean_object* v_inst_267_, lean_object* v_x_268_, lean_object* v___y_269_){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = l_Lean_ShareCommon_objectFactory___elam__5___redArg(v_inst_266_, v_inst_267_, v_x_268_, v___y_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(lean_object* v_inst_271_, lean_object* v_a_272_, lean_object* v_b_273_, lean_object* v_x_274_){
_start:
{
if (!lean_is_scalar(v_x_274_))
{
lean_object* v_key_275_; lean_object* v_value_276_; lean_object* v_tail_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_290_; 
v_key_275_ = lean_ctor_get(v_x_274_, 0);
v_value_276_ = lean_ctor_get(v_x_274_, 1);
v_tail_277_ = lean_ctor_get(v_x_274_, 2);
v_isSharedCheck_290_ = !lean_is_exclusive(v_x_274_);
if (v_isSharedCheck_290_ == 0)
{
v___x_279_ = v_x_274_;
v_isShared_280_ = v_isSharedCheck_290_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_tail_277_);
lean_inc(v_value_276_);
lean_inc(v_key_275_);
lean_dec(v_x_274_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_290_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; uint8_t v___x_282_; 
lean_inc_ref(v_inst_271_);
lean_inc(v_a_272_);
lean_inc(v_key_275_);
v___x_281_ = lean_apply_2(v_inst_271_, v_key_275_, v_a_272_);
v___x_282_ = lean_unbox(v___x_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; lean_object* v___x_285_; 
v___x_283_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(v_inst_271_, v_a_272_, v_b_273_, v_tail_277_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 2, v___x_283_);
v___x_285_ = v___x_279_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_key_275_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_value_276_);
lean_ctor_set(v_reuseFailAlloc_286_, 2, v___x_283_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
else
{
lean_object* v___x_288_; 
lean_dec(v_value_276_);
lean_dec(v_key_275_);
lean_dec_ref(v_inst_271_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v_b_273_);
lean_ctor_set(v___x_279_, 0, v_a_272_);
v___x_288_ = v___x_279_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_a_272_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_b_273_);
lean_ctor_set(v_reuseFailAlloc_289_, 2, v_tail_277_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
return v___x_288_;
}
}
}
}
else
{
lean_dec(v_b_273_);
lean_dec(v_a_272_);
lean_dec_ref(v_inst_271_);
return v_x_274_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(lean_object* v_inst_291_, lean_object* v_inst_292_, lean_object* v_m_293_, lean_object* v_a_294_, lean_object* v_b_295_){
_start:
{
lean_object* v_size_296_; lean_object* v_buckets_297_; lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_342_; 
v_size_296_ = lean_ctor_get(v_m_293_, 0);
v_buckets_297_ = lean_ctor_get(v_m_293_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_m_293_);
if (v_isSharedCheck_342_ == 0)
{
v___x_299_ = v_m_293_;
v_isShared_300_ = v_isSharedCheck_342_;
goto v_resetjp_298_;
}
else
{
lean_inc(v_buckets_297_);
lean_inc(v_size_296_);
lean_dec(v_m_293_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_342_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_301_; lean_object* v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v_fold_307_; uint64_t v___x_308_; uint64_t v___x_309_; uint64_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; lean_object* v_bkt_316_; uint8_t v___x_317_; 
v___x_301_ = lean_array_get_size(v_buckets_297_);
lean_inc_ref(v_inst_292_);
lean_inc_n(v_a_294_, 2);
v___x_302_ = lean_apply_1(v_inst_292_, v_a_294_);
v___x_303_ = 32ULL;
v___x_304_ = lean_unbox_uint64(v___x_302_);
v___x_305_ = lean_uint64_shift_right(v___x_304_, v___x_303_);
v___x_306_ = lean_unbox_uint64(v___x_302_);
lean_dec_ref(v___x_302_);
v_fold_307_ = lean_uint64_xor(v___x_306_, v___x_305_);
v___x_308_ = 16ULL;
v___x_309_ = lean_uint64_shift_right(v_fold_307_, v___x_308_);
v___x_310_ = lean_uint64_xor(v_fold_307_, v___x_309_);
v___x_311_ = lean_uint64_to_usize(v___x_310_);
v___x_312_ = lean_usize_of_nat(v___x_301_);
v___x_313_ = ((size_t)1ULL);
v___x_314_ = lean_usize_sub(v___x_312_, v___x_313_);
v___x_315_ = lean_usize_land(v___x_311_, v___x_314_);
v_bkt_316_ = lean_array_uget_borrowed(v_buckets_297_, v___x_315_);
lean_inc(v_bkt_316_);
lean_inc_ref(v_inst_291_);
v___x_317_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(v_inst_291_, v_a_294_, v_bkt_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; lean_object* v_size_x27_319_; lean_object* v___x_320_; lean_object* v_buckets_x27_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; uint8_t v___x_327_; 
lean_dec_ref(v_inst_291_);
v___x_318_ = lean_unsigned_to_nat(1u);
v_size_x27_319_ = lean_nat_add(v_size_296_, v___x_318_);
lean_dec(v_size_296_);
lean_inc(v_bkt_316_);
v___x_320_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_320_, 0, v_a_294_);
lean_ctor_set(v___x_320_, 1, v_b_295_);
lean_ctor_set(v___x_320_, 2, v_bkt_316_);
v_buckets_x27_321_ = lean_array_uset(v_buckets_297_, v___x_315_, v___x_320_);
v___x_322_ = lean_unsigned_to_nat(4u);
v___x_323_ = lean_nat_mul(v_size_x27_319_, v___x_322_);
v___x_324_ = lean_unsigned_to_nat(3u);
v___x_325_ = lean_nat_div(v___x_323_, v___x_324_);
lean_dec(v___x_323_);
v___x_326_ = lean_array_get_size(v_buckets_x27_321_);
v___x_327_ = lean_nat_dec_le(v___x_325_, v___x_326_);
lean_dec(v___x_325_);
if (v___x_327_ == 0)
{
lean_object* v_val_328_; lean_object* v___x_330_; 
v_val_328_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(v_inst_292_, v_buckets_x27_321_);
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 1, v_val_328_);
lean_ctor_set(v___x_299_, 0, v_size_x27_319_);
v___x_330_ = v___x_299_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_size_x27_319_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_val_328_);
v___x_330_ = v_reuseFailAlloc_331_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
return v___x_330_;
}
}
else
{
lean_object* v___x_333_; 
lean_dec_ref(v_inst_292_);
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 1, v_buckets_x27_321_);
lean_ctor_set(v___x_299_, 0, v_size_x27_319_);
v___x_333_ = v___x_299_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_size_x27_319_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_buckets_x27_321_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
else
{
lean_object* v___x_335_; lean_object* v_buckets_x27_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_340_; 
lean_inc(v_bkt_316_);
lean_dec_ref(v_inst_292_);
v___x_335_ = lean_box(0);
v_buckets_x27_336_ = lean_array_uset(v_buckets_297_, v___x_315_, v___x_335_);
v___x_337_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(v_inst_291_, v_a_294_, v_b_295_, v_bkt_316_);
v___x_338_ = lean_array_uset(v_buckets_x27_336_, v___x_315_, v___x_337_);
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 1, v___x_338_);
v___x_340_ = v___x_299_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_size_296_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v___x_338_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__2(lean_object* v_00_u03b1_343_, lean_object* v_00_u03b2_344_, lean_object* v_inst_345_, lean_object* v_inst_346_, lean_object* v_x_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(v_inst_345_, v_inst_346_, v_x_347_, v___y_348_, v___y_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11___redArg(lean_object* v_inst_351_, lean_object* v_a_352_, lean_object* v_x_353_){
_start:
{
if (!lean_is_scalar(v_x_353_))
{
lean_object* v_key_355_; lean_object* v_tail_356_; lean_object* v___x_357_; uint8_t v___x_358_; 
v_key_355_ = lean_ctor_get(v_x_353_, 0);
lean_inc_n(v_key_355_, 2);
v_tail_356_ = lean_ctor_get(v_x_353_, 2);
lean_inc(v_tail_356_);
lean_dec_ref_known(v_x_353_, 3);
lean_inc_ref(v_inst_351_);
lean_inc(v_a_352_);
v___x_357_ = lean_apply_2(v_inst_351_, v_key_355_, v_a_352_);
v___x_358_ = lean_unbox(v___x_357_);
if (v___x_358_ == 0)
{
lean_dec(v_key_355_);
v_x_353_ = v_tail_356_;
goto _start;
}
else
{
lean_object* v___x_360_; 
lean_dec(v_tail_356_);
lean_dec(v_a_352_);
lean_dec_ref(v_inst_351_);
v___x_360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_360_, 0, v_key_355_);
return v___x_360_;
}
}
else
{
lean_object* v___x_354_; 
lean_dec(v_a_352_);
lean_dec_ref(v_inst_351_);
v___x_354_ = lean_box(0);
return v___x_354_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_m_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_buckets_365_; lean_object* v___x_366_; lean_object* v___x_367_; uint64_t v___x_368_; uint64_t v___x_369_; uint64_t v___x_370_; uint64_t v___x_371_; uint64_t v_fold_372_; uint64_t v___x_373_; uint64_t v___x_374_; uint64_t v___x_375_; size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; size_t v___x_379_; size_t v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v_buckets_365_ = lean_ctor_get(v_m_363_, 1);
v___x_366_ = lean_array_get_size(v_buckets_365_);
lean_inc(v_a_364_);
v___x_367_ = lean_apply_1(v_inst_362_, v_a_364_);
v___x_368_ = 32ULL;
v___x_369_ = lean_unbox_uint64(v___x_367_);
v___x_370_ = lean_uint64_shift_right(v___x_369_, v___x_368_);
v___x_371_ = lean_unbox_uint64(v___x_367_);
lean_dec_ref(v___x_367_);
v_fold_372_ = lean_uint64_xor(v___x_371_, v___x_370_);
v___x_373_ = 16ULL;
v___x_374_ = lean_uint64_shift_right(v_fold_372_, v___x_373_);
v___x_375_ = lean_uint64_xor(v_fold_372_, v___x_374_);
v___x_376_ = lean_uint64_to_usize(v___x_375_);
v___x_377_ = lean_usize_of_nat(v___x_366_);
v___x_378_ = ((size_t)1ULL);
v___x_379_ = lean_usize_sub(v___x_377_, v___x_378_);
v___x_380_ = lean_usize_land(v___x_376_, v___x_379_);
v___x_381_ = lean_array_uget_borrowed(v_buckets_365_, v___x_380_);
lean_inc(v___x_381_);
v___x_382_ = l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11___redArg(v_inst_361_, v_a_364_, v___x_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg___boxed(lean_object* v_inst_383_, lean_object* v_inst_384_, lean_object* v_m_385_, lean_object* v_a_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_383_, v_inst_384_, v_m_385_, v_a_386_);
lean_dec_ref(v_m_385_);
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4(lean_object* v_00_u03b1_388_, lean_object* v_inst_389_, lean_object* v_inst_390_, lean_object* v_x_391_, lean_object* v___y_392_){
_start:
{
lean_object* v___x_393_; 
v___x_393_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_389_, v_inst_390_, v_x_391_, v___y_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___boxed(lean_object* v_00_u03b1_394_, lean_object* v_inst_395_, lean_object* v_inst_396_, lean_object* v_x_397_, lean_object* v___y_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_Lean_ShareCommon_objectFactory___elam__4(v_00_u03b1_394_, v_inst_395_, v_inst_396_, v_x_397_, v___y_398_);
lean_dec_ref(v_x_397_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3___redArg(lean_object* v_inst_400_, lean_object* v_a_401_, lean_object* v_x_402_){
_start:
{
if (!lean_is_scalar(v_x_402_))
{
lean_object* v_key_404_; lean_object* v_value_405_; lean_object* v_tail_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
v_key_404_ = lean_ctor_get(v_x_402_, 0);
lean_inc(v_key_404_);
v_value_405_ = lean_ctor_get(v_x_402_, 1);
lean_inc(v_value_405_);
v_tail_406_ = lean_ctor_get(v_x_402_, 2);
lean_inc(v_tail_406_);
lean_dec_ref_known(v_x_402_, 3);
lean_inc_ref(v_inst_400_);
lean_inc(v_a_401_);
v___x_407_ = lean_apply_2(v_inst_400_, v_key_404_, v_a_401_);
v___x_408_ = lean_unbox(v___x_407_);
if (v___x_408_ == 0)
{
lean_dec(v_value_405_);
v_x_402_ = v_tail_406_;
goto _start;
}
else
{
lean_object* v___x_410_; 
lean_dec(v_tail_406_);
lean_dec(v_a_401_);
lean_dec_ref(v_inst_400_);
v___x_410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_410_, 0, v_value_405_);
return v___x_410_;
}
}
else
{
lean_object* v___x_403_; 
lean_dec(v_a_401_);
lean_dec_ref(v_inst_400_);
v___x_403_ = lean_box(0);
return v___x_403_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(lean_object* v_inst_411_, lean_object* v_inst_412_, lean_object* v_m_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_buckets_415_; lean_object* v___x_416_; lean_object* v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v_fold_422_; uint64_t v___x_423_; uint64_t v___x_424_; uint64_t v___x_425_; size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; size_t v___x_429_; size_t v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v_buckets_415_ = lean_ctor_get(v_m_413_, 1);
v___x_416_ = lean_array_get_size(v_buckets_415_);
lean_inc(v_a_414_);
v___x_417_ = lean_apply_1(v_inst_412_, v_a_414_);
v___x_418_ = 32ULL;
v___x_419_ = lean_unbox_uint64(v___x_417_);
v___x_420_ = lean_uint64_shift_right(v___x_419_, v___x_418_);
v___x_421_ = lean_unbox_uint64(v___x_417_);
lean_dec_ref(v___x_417_);
v_fold_422_ = lean_uint64_xor(v___x_421_, v___x_420_);
v___x_423_ = 16ULL;
v___x_424_ = lean_uint64_shift_right(v_fold_422_, v___x_423_);
v___x_425_ = lean_uint64_xor(v_fold_422_, v___x_424_);
v___x_426_ = lean_uint64_to_usize(v___x_425_);
v___x_427_ = lean_usize_of_nat(v___x_416_);
v___x_428_ = ((size_t)1ULL);
v___x_429_ = lean_usize_sub(v___x_427_, v___x_428_);
v___x_430_ = lean_usize_land(v___x_426_, v___x_429_);
v___x_431_ = lean_array_uget_borrowed(v_buckets_415_, v___x_430_);
lean_inc(v___x_431_);
v___x_432_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3___redArg(v_inst_411_, v_a_414_, v___x_431_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg___boxed(lean_object* v_inst_433_, lean_object* v_inst_434_, lean_object* v_m_435_, lean_object* v_a_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_433_, v_inst_434_, v_m_435_, v_a_436_);
lean_dec_ref(v_m_435_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1(lean_object* v_00_u03b1_438_, lean_object* v_00_u03b2_439_, lean_object* v_inst_440_, lean_object* v_inst_441_, lean_object* v_x_442_, lean_object* v___y_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_440_, v_inst_441_, v_x_442_, v___y_443_);
return v___x_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___boxed(lean_object* v_00_u03b1_445_, lean_object* v_00_u03b2_446_, lean_object* v_inst_447_, lean_object* v_inst_448_, lean_object* v_x_449_, lean_object* v___y_450_){
_start:
{
lean_object* v_res_451_; 
v_res_451_ = l_Lean_ShareCommon_objectFactory___elam__1(v_00_u03b1_445_, v_00_u03b2_446_, v_inst_447_, v_inst_448_, v_x_449_, v___y_450_);
lean_dec_ref(v_x_449_);
return v_res_451_;
}
}
static lean_object* _init_l_Lean_ShareCommon_objectFactory___closed__7(void){
_start:
{
lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_465_ = ((lean_object*)(l_Lean_ShareCommon_objectFactory___closed__6));
v___x_466_ = l_ShareCommon_StateFactory_mk(v___x_465_);
return v___x_466_;
}
}
static lean_object* _init_l_Lean_ShareCommon_objectFactory(void){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = lean_obj_once(&l_Lean_ShareCommon_objectFactory___closed__7, &l_Lean_ShareCommon_objectFactory___closed__7_once, _init_l_Lean_ShareCommon_objectFactory___closed__7);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___redArg(lean_object* v_inst_468_, lean_object* v_inst_469_, lean_object* v_x_470_, lean_object* v___y_471_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_468_, v_inst_469_, v_x_470_, v___y_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___redArg___boxed(lean_object* v_inst_473_, lean_object* v_inst_474_, lean_object* v_x_475_, lean_object* v___y_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Lean_ShareCommon_objectFactory___elam__1___redArg(v_inst_473_, v_inst_474_, v_x_475_, v___y_476_);
lean_dec_ref(v_x_475_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__2___redArg(lean_object* v_inst_478_, lean_object* v_inst_479_, lean_object* v_x_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v___x_483_; 
v___x_483_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(v_inst_478_, v_inst_479_, v_x_480_, v___y_481_, v___y_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___redArg(lean_object* v_inst_484_, lean_object* v_inst_485_, lean_object* v_x_486_, lean_object* v___y_487_){
_start:
{
lean_object* v___x_488_; 
v___x_488_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_484_, v_inst_485_, v_x_486_, v___y_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___redArg___boxed(lean_object* v_inst_489_, lean_object* v_inst_490_, lean_object* v_x_491_, lean_object* v___y_492_){
_start:
{
lean_object* v_res_493_; 
v_res_493_ = l_Lean_ShareCommon_objectFactory___elam__4___redArg(v_inst_489_, v_inst_490_, v_x_491_, v___y_492_);
lean_dec_ref(v_x_491_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1(lean_object* v_00_u03b1_494_, lean_object* v_inst_495_, lean_object* v_inst_496_, lean_object* v_00_u03b2_497_, lean_object* v_m_498_, lean_object* v_a_499_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_495_, v_inst_496_, v_m_498_, v_a_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___boxed(lean_object* v_00_u03b1_501_, lean_object* v_inst_502_, lean_object* v_inst_503_, lean_object* v_00_u03b2_504_, lean_object* v_m_505_, lean_object* v_a_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1(v_00_u03b1_501_, v_inst_502_, v_inst_503_, v_00_u03b2_504_, v_m_505_, v_a_506_);
lean_dec_ref(v_m_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3(lean_object* v_00_u03b1_508_, lean_object* v_inst_509_, lean_object* v_inst_510_, lean_object* v_00_u03b2_511_, lean_object* v_m_512_, lean_object* v_a_513_, lean_object* v_b_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(v_inst_509_, v_inst_510_, v_m_512_, v_a_513_, v_b_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6(lean_object* v_00_u03b1_516_, lean_object* v_inst_517_, lean_object* v_inst_518_, lean_object* v_00_u03b2_519_, lean_object* v_m_520_, lean_object* v_a_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_517_, v_inst_518_, v_m_520_, v_a_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___boxed(lean_object* v_00_u03b1_523_, lean_object* v_inst_524_, lean_object* v_inst_525_, lean_object* v_00_u03b2_526_, lean_object* v_m_527_, lean_object* v_a_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6(v_00_u03b1_523_, v_inst_524_, v_inst_525_, v_00_u03b2_526_, v_m_527_, v_a_528_);
lean_dec_ref(v_m_527_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8(lean_object* v_00_u03b1_530_, lean_object* v_inst_531_, lean_object* v_inst_532_, lean_object* v_00_u03b2_533_, lean_object* v_m_534_, lean_object* v_a_535_, lean_object* v_b_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8___redArg(v_inst_531_, v_inst_532_, v_m_534_, v_a_535_, v_b_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3(lean_object* v_00_u03b1_538_, lean_object* v_inst_539_, lean_object* v_00_u03b2_540_, lean_object* v_a_541_, lean_object* v_x_542_){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3___redArg(v_inst_539_, v_a_541_, v_x_542_);
return v___x_543_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6(lean_object* v_00_u03b1_544_, lean_object* v_inst_545_, lean_object* v_00_u03b2_546_, lean_object* v_a_547_, lean_object* v_x_548_){
_start:
{
uint8_t v___x_549_; 
v___x_549_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(v_inst_545_, v_a_547_, v_x_548_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___boxed(lean_object* v_00_u03b1_550_, lean_object* v_inst_551_, lean_object* v_00_u03b2_552_, lean_object* v_a_553_, lean_object* v_x_554_){
_start:
{
uint8_t v_res_555_; lean_object* v_r_556_; 
v_res_555_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6(v_00_u03b1_550_, v_inst_551_, v_00_u03b2_552_, v_a_553_, v_x_554_);
v_r_556_ = lean_box(v_res_555_);
return v_r_556_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7(lean_object* v_00_u03b1_557_, lean_object* v_inst_558_, lean_object* v_00_u03b2_559_, lean_object* v_data_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(v_inst_558_, v_data_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8(lean_object* v_00_u03b1_562_, lean_object* v_inst_563_, lean_object* v_00_u03b2_564_, lean_object* v_a_565_, lean_object* v_b_566_, lean_object* v_x_567_){
_start:
{
lean_object* v___x_568_; 
v___x_568_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(v_inst_563_, v_a_565_, v_b_566_, v_x_567_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11(lean_object* v_00_u03b1_569_, lean_object* v_inst_570_, lean_object* v_00_u03b2_571_, lean_object* v_a_572_, lean_object* v_x_573_){
_start:
{
lean_object* v___x_574_; 
v___x_574_ = l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11___redArg(v_inst_570_, v_a_572_, v_x_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10(lean_object* v_00_u03b1_575_, lean_object* v_inst_576_, lean_object* v_00_u03b2_577_, lean_object* v_i_578_, lean_object* v_source_579_, lean_object* v_target_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10___redArg(v_inst_576_, v_i_578_, v_source_579_, v_target_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13(lean_object* v_00_u03b1_582_, lean_object* v_00_u03b2_583_, lean_object* v_inst_584_, lean_object* v_x_585_, lean_object* v_x_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13___redArg(v_inst_584_, v_x_585_, v_x_586_);
return v___x_587_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0(void){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0(lean_object* v_00_u03b1_589_, lean_object* v_00_u03b2_590_, lean_object* v_inst_591_, lean_object* v_inst_592_, lean_object* v_x_593_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = lean_obj_once(&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0, &l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0_once, _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0);
return v___x_594_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___boxed(lean_object* v_00_u03b1_595_, lean_object* v_00_u03b2_596_, lean_object* v_inst_597_, lean_object* v_inst_598_, lean_object* v_x_599_){
_start:
{
lean_object* v_res_600_; 
v_res_600_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0(v_00_u03b1_595_, v_00_u03b2_596_, v_inst_597_, v_inst_598_, v_x_599_);
lean_dec(v_x_599_);
lean_dec_ref(v_inst_598_);
lean_dec_ref(v_inst_597_);
return v_res_600_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1(lean_object* v_00_u03b1_601_, lean_object* v_00_u03b2_602_, lean_object* v_inst_603_, lean_object* v_inst_604_, lean_object* v_x_605_, lean_object* v___y_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_603_, v_inst_604_, v_x_605_, v___y_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1___boxed(lean_object* v_00_u03b1_608_, lean_object* v_00_u03b2_609_, lean_object* v_inst_610_, lean_object* v_inst_611_, lean_object* v_x_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1(v_00_u03b1_608_, v_00_u03b2_609_, v_inst_610_, v_inst_611_, v_x_612_, v___y_613_);
lean_dec_ref(v_x_612_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__2(lean_object* v_00_u03b1_615_, lean_object* v_00_u03b2_616_, lean_object* v_inst_617_, lean_object* v_inst_618_, lean_object* v_x_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_617_, v_inst_618_, v_x_619_, v___y_620_, v___y_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3(lean_object* v_00_u03b1_623_, lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_x_626_){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = lean_obj_once(&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0, &l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0_once, _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3___boxed(lean_object* v_00_u03b1_628_, lean_object* v_inst_629_, lean_object* v_inst_630_, lean_object* v_x_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3(v_00_u03b1_628_, v_inst_629_, v_inst_630_, v_x_631_);
lean_dec(v_x_631_);
lean_dec_ref(v_inst_630_);
lean_dec_ref(v_inst_629_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4(lean_object* v_00_u03b1_633_, lean_object* v_inst_634_, lean_object* v_inst_635_, lean_object* v_x_636_, lean_object* v___y_637_){
_start:
{
lean_object* v___x_638_; 
v___x_638_ = l_Lean_PersistentHashMap_findEntry_x3f___redArg(v_inst_634_, v_inst_635_, v_x_636_, v___y_637_);
if (!lean_is_scalar(v___x_638_))
{
lean_object* v_val_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_648_; 
v_val_640_ = lean_ctor_get(v___x_638_, 0);
v_isSharedCheck_648_ = !lean_is_exclusive(v___x_638_);
if (v_isSharedCheck_648_ == 0)
{
v___x_642_ = v___x_638_;
v_isShared_643_ = v_isSharedCheck_648_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_val_640_);
lean_dec(v___x_638_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_648_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v_fst_644_; lean_object* v___x_646_; 
v_fst_644_ = lean_ctor_get(v_val_640_, 0);
lean_inc(v_fst_644_);
lean_dec(v_val_640_);
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 0, v_fst_644_);
v___x_646_ = v___x_642_;
goto v_reusejp_645_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v_fst_644_);
v___x_646_ = v_reuseFailAlloc_647_;
goto v_reusejp_645_;
}
v_reusejp_645_:
{
return v___x_646_;
}
}
}
else
{
lean_object* v___x_639_; 
v___x_639_ = lean_box(0);
return v___x_639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4___boxed(lean_object* v_00_u03b1_649_, lean_object* v_inst_650_, lean_object* v_inst_651_, lean_object* v_x_652_, lean_object* v___y_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4(v_00_u03b1_649_, v_inst_650_, v_inst_651_, v_x_652_, v___y_653_);
lean_dec_ref(v_x_652_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__5(lean_object* v_00_u03b1_655_, lean_object* v_inst_656_, lean_object* v_inst_657_, lean_object* v_x_658_, lean_object* v___y_659_){
_start:
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = lean_box(0);
v___x_661_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_656_, v_inst_657_, v_x_658_, v___y_659_, v___x_660_);
return v___x_661_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = ((lean_object*)(l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__6));
v___x_676_ = l_ShareCommon_StateFactory_mk(v___x_675_);
return v___x_676_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1(void){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = lean_obj_once(&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7, &l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7_once, _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(lean_object* v_inst_678_, lean_object* v_keys_679_, lean_object* v_vals_680_, lean_object* v_k_681_, lean_object* v_miss_682_, size_t v_i_683_){
_start:
{
size_t v___x_684_; uint8_t v___x_685_; 
v___x_684_ = lean_array_size(v_keys_679_);
v___x_685_ = lean_usize_dec_lt(v_i_683_, v___x_684_);
if (v___x_685_ == 0)
{
lean_dec(v_k_681_);
lean_dec_ref(v_inst_678_);
lean_inc(v_miss_682_);
return v_miss_682_;
}
else
{
lean_object* v_key_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v_key_686_ = lean_array_uget_borrowed(v_keys_679_, v_i_683_);
lean_inc_ref(v_inst_678_);
lean_inc(v_key_686_);
lean_inc(v_k_681_);
v___x_687_ = lean_apply_2(v_inst_678_, v_k_681_, v_key_686_);
v___x_688_ = lean_unbox(v___x_687_);
if (v___x_688_ == 0)
{
size_t v___x_689_; size_t v___x_690_; 
v___x_689_ = ((size_t)1ULL);
v___x_690_ = lean_usize_add(v_i_683_, v___x_689_);
v_i_683_ = v___x_690_;
goto _start;
}
else
{
lean_object* v___x_692_; lean_object* v___x_693_; 
lean_dec(v_k_681_);
lean_dec_ref(v_inst_678_);
v___x_692_ = lean_array_uget_borrowed(v_vals_680_, v_i_683_);
lean_inc(v___x_692_);
v___x_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
return v___x_693_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg___boxed(lean_object* v_inst_694_, lean_object* v_keys_695_, lean_object* v_vals_696_, lean_object* v_k_697_, lean_object* v_miss_698_, lean_object* v_i_699_){
_start:
{
size_t v_i_boxed_700_; lean_object* v_res_701_; 
v_i_boxed_700_ = lean_unbox_usize(v_i_699_);
lean_dec(v_i_699_);
v_res_701_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_694_, v_keys_695_, v_vals_696_, v_k_697_, v_miss_698_, v_i_boxed_700_);
lean_dec(v_miss_698_);
lean_dec_ref(v_vals_696_);
lean_dec_ref(v_keys_695_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(lean_object* v_inst_702_, lean_object* v_x_703_, size_t v_x_704_, lean_object* v_x_705_){
_start:
{
if (lean_ptr_tag(v_x_703_) == 0)
{
lean_object* v_es_706_; lean_object* v___x_707_; size_t v___x_708_; size_t v___x_709_; lean_object* v_j_710_; lean_object* v___x_711_; 
v_es_706_ = lean_ctor_get(v_x_703_, 0);
lean_inc_ref(v_es_706_);
lean_dec_ref_known(v_x_703_, 1);
v___x_707_ = lean_box(2);
v___x_708_ = ((size_t)31ULL);
v___x_709_ = lean_usize_land(v_x_704_, v___x_708_);
v_j_710_ = lean_usize_to_nat(v___x_709_);
v___x_711_ = lean_array_get(v___x_707_, v_es_706_, v_j_710_);
lean_dec(v_j_710_);
lean_dec_ref(v_es_706_);
switch(lean_obj_tag(v___x_711_))
{
case 0:
{
lean_object* v_key_712_; lean_object* v_val_713_; lean_object* v___x_714_; uint8_t v___x_715_; 
v_key_712_ = lean_ctor_get(v___x_711_, 0);
lean_inc(v_key_712_);
v_val_713_ = lean_ctor_get(v___x_711_, 1);
lean_inc(v_val_713_);
lean_dec_ref_known(v___x_711_, 2);
v___x_714_ = lean_apply_2(v_inst_702_, v_x_705_, v_key_712_);
v___x_715_ = lean_unbox(v___x_714_);
if (v___x_715_ == 0)
{
lean_object* v___x_716_; 
lean_dec(v_val_713_);
v___x_716_ = lean_box(0);
return v___x_716_;
}
else
{
lean_object* v___x_717_; 
v___x_717_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_717_, 0, v_val_713_);
return v___x_717_;
}
}
case 1:
{
lean_object* v_node_718_; size_t v___x_719_; size_t v___x_720_; 
v_node_718_ = lean_ctor_get(v___x_711_, 0);
lean_inc(v_node_718_);
lean_dec_ref_known(v___x_711_, 1);
v___x_719_ = ((size_t)5ULL);
v___x_720_ = lean_usize_shift_right(v_x_704_, v___x_719_);
v_x_703_ = v_node_718_;
v_x_704_ = v___x_720_;
goto _start;
}
case 2:
{
lean_object* v___x_722_; 
lean_dec(v_x_705_);
lean_dec_ref(v_inst_702_);
v___x_722_ = lean_box(0);
return v___x_722_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_723_; lean_object* v_vs_724_; lean_object* v___x_725_; size_t v_i_726_; lean_object* v___x_727_; 
v_ks_723_ = lean_ctor_get(v_x_703_, 0);
lean_inc_ref(v_ks_723_);
v_vs_724_ = lean_ctor_get(v_x_703_, 1);
lean_inc_ref(v_vs_724_);
lean_dec_ref_known(v_x_703_, 2);
v___x_725_ = lean_box(0);
v_i_726_ = ((size_t)0ULL);
v___x_727_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_702_, v_ks_723_, v_vs_724_, v_x_705_, v___x_725_, v_i_726_);
lean_dec_ref(v_vs_724_);
lean_dec_ref(v_ks_723_);
return v___x_727_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg___boxed(lean_object* v_inst_728_, lean_object* v_x_729_, lean_object* v_x_730_, lean_object* v_x_731_){
_start:
{
size_t v_x_739__boxed_732_; lean_object* v_res_733_; 
v_x_739__boxed_732_ = lean_unbox_usize(v_x_730_);
lean_dec(v_x_730_);
v_res_733_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_728_, v_x_729_, v_x_739__boxed_732_, v_x_731_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(lean_object* v_inst_734_, lean_object* v_inst_735_, lean_object* v_x_736_, lean_object* v_x_737_){
_start:
{
lean_object* v___x_738_; uint64_t v___x_739_; size_t v___x_740_; lean_object* v___x_741_; 
lean_inc(v_x_737_);
v___x_738_ = lean_apply_1(v_inst_735_, v_x_737_);
v___x_739_ = lean_unbox_uint64(v___x_738_);
lean_dec_ref(v___x_738_);
v___x_740_ = lean_uint64_to_usize(v___x_739_);
lean_inc_ref(v_x_736_);
v___x_741_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_734_, v_x_736_, v___x_740_, v_x_737_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg___boxed(lean_object* v_inst_742_, lean_object* v_inst_743_, lean_object* v_x_744_, lean_object* v_x_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_742_, v_inst_743_, v_x_744_, v_x_745_);
lean_dec_ref(v_x_744_);
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1(lean_object* v_00_u03b1_747_, lean_object* v_00_u03b2_748_, lean_object* v_inst_749_, lean_object* v_inst_750_, lean_object* v_x_751_, lean_object* v___y_752_){
_start:
{
lean_object* v___x_753_; 
v___x_753_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_749_, v_inst_750_, v_x_751_, v___y_752_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___boxed(lean_object* v_00_u03b1_754_, lean_object* v_00_u03b2_755_, lean_object* v_inst_756_, lean_object* v_inst_757_, lean_object* v_x_758_, lean_object* v___y_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l_Lean_ShareCommon_persistentObjectFactory___elam__1(v_00_u03b1_754_, v_00_u03b2_755_, v_inst_756_, v_inst_757_, v_x_758_, v___y_759_);
lean_dec_ref(v_x_758_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(lean_object* v_inst_761_, lean_object* v_keys_762_, lean_object* v_vals_763_, lean_object* v_k_764_, lean_object* v_miss_765_, size_t v_i_766_){
_start:
{
size_t v___x_767_; uint8_t v___x_768_; 
v___x_767_ = lean_array_size(v_keys_762_);
v___x_768_ = lean_usize_dec_lt(v_i_766_, v___x_767_);
if (v___x_768_ == 0)
{
lean_dec(v_k_764_);
lean_dec_ref(v_inst_761_);
lean_inc(v_miss_765_);
return v_miss_765_;
}
else
{
lean_object* v_key_769_; lean_object* v___x_770_; uint8_t v___x_771_; 
v_key_769_ = lean_array_uget_borrowed(v_keys_762_, v_i_766_);
lean_inc_ref(v_inst_761_);
lean_inc(v_key_769_);
lean_inc(v_k_764_);
v___x_770_ = lean_apply_2(v_inst_761_, v_k_764_, v_key_769_);
v___x_771_ = lean_unbox(v___x_770_);
if (v___x_771_ == 0)
{
size_t v___x_772_; size_t v___x_773_; 
v___x_772_ = ((size_t)1ULL);
v___x_773_ = lean_usize_add(v_i_766_, v___x_772_);
v_i_766_ = v___x_773_;
goto _start;
}
else
{
lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; 
lean_dec(v_k_764_);
lean_dec_ref(v_inst_761_);
v___x_775_ = lean_array_uget_borrowed(v_vals_763_, v_i_766_);
lean_inc(v___x_775_);
lean_inc(v_key_769_);
v___x_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_776_, 0, v_key_769_);
lean_ctor_set(v___x_776_, 1, v___x_775_);
v___x_777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
return v___x_777_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg___boxed(lean_object* v_inst_778_, lean_object* v_keys_779_, lean_object* v_vals_780_, lean_object* v_k_781_, lean_object* v_miss_782_, lean_object* v_i_783_){
_start:
{
size_t v_i_boxed_784_; lean_object* v_res_785_; 
v_i_boxed_784_ = lean_unbox_usize(v_i_783_);
lean_dec(v_i_783_);
v_res_785_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_778_, v_keys_779_, v_vals_780_, v_k_781_, v_miss_782_, v_i_boxed_784_);
lean_dec(v_miss_782_);
lean_dec_ref(v_vals_780_);
lean_dec_ref(v_keys_779_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(lean_object* v_inst_786_, lean_object* v_x_787_, size_t v_x_788_, lean_object* v_x_789_){
_start:
{
if (lean_ptr_tag(v_x_787_) == 0)
{
lean_object* v_es_790_; lean_object* v___x_791_; size_t v___x_792_; size_t v___x_793_; lean_object* v_j_794_; lean_object* v___x_795_; 
v_es_790_ = lean_ctor_get(v_x_787_, 0);
lean_inc_ref(v_es_790_);
lean_dec_ref_known(v_x_787_, 1);
v___x_791_ = lean_box(2);
v___x_792_ = ((size_t)31ULL);
v___x_793_ = lean_usize_land(v_x_788_, v___x_792_);
v_j_794_ = lean_usize_to_nat(v___x_793_);
v___x_795_ = lean_array_get(v___x_791_, v_es_790_, v_j_794_);
lean_dec(v_j_794_);
lean_dec_ref(v_es_790_);
switch(lean_obj_tag(v___x_795_))
{
case 0:
{
lean_object* v_key_796_; lean_object* v_val_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
v_key_796_ = lean_ctor_get(v___x_795_, 0);
lean_inc_n(v_key_796_, 2);
v_val_797_ = lean_ctor_get(v___x_795_, 1);
lean_inc(v_val_797_);
lean_dec_ref_known(v___x_795_, 2);
v___x_798_ = lean_apply_2(v_inst_786_, v_x_789_, v_key_796_);
v___x_799_ = lean_unbox(v___x_798_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; 
lean_dec(v_val_797_);
lean_dec(v_key_796_);
v___x_800_ = lean_box(0);
return v___x_800_;
}
else
{
lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v_key_796_);
lean_ctor_set(v___x_801_, 1, v_val_797_);
v___x_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_802_, 0, v___x_801_);
return v___x_802_;
}
}
case 1:
{
lean_object* v_node_803_; size_t v___x_804_; size_t v___x_805_; 
v_node_803_ = lean_ctor_get(v___x_795_, 0);
lean_inc(v_node_803_);
lean_dec_ref_known(v___x_795_, 1);
v___x_804_ = ((size_t)5ULL);
v___x_805_ = lean_usize_shift_right(v_x_788_, v___x_804_);
v_x_787_ = v_node_803_;
v_x_788_ = v___x_805_;
goto _start;
}
case 2:
{
lean_object* v___x_807_; 
lean_dec(v_x_789_);
lean_dec_ref(v_inst_786_);
v___x_807_ = lean_box(0);
return v___x_807_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_808_; lean_object* v_vs_809_; lean_object* v___x_810_; size_t v_i_811_; lean_object* v___x_812_; 
v_ks_808_ = lean_ctor_get(v_x_787_, 0);
lean_inc_ref(v_ks_808_);
v_vs_809_ = lean_ctor_get(v_x_787_, 1);
lean_inc_ref(v_vs_809_);
lean_dec_ref_known(v_x_787_, 2);
v___x_810_ = lean_box(0);
v_i_811_ = ((size_t)0ULL);
v___x_812_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_786_, v_ks_808_, v_vs_809_, v_x_789_, v___x_810_, v_i_811_);
lean_dec_ref(v_vs_809_);
lean_dec_ref(v_ks_808_);
return v___x_812_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg___boxed(lean_object* v_inst_813_, lean_object* v_x_814_, lean_object* v_x_815_, lean_object* v_x_816_){
_start:
{
size_t v_x_854__boxed_817_; lean_object* v_res_818_; 
v_x_854__boxed_817_ = lean_unbox_usize(v_x_815_);
lean_dec(v_x_815_);
v_res_818_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_813_, v_x_814_, v_x_854__boxed_817_, v_x_816_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(lean_object* v_inst_819_, lean_object* v_inst_820_, lean_object* v_x_821_, lean_object* v_x_822_){
_start:
{
lean_object* v___x_823_; uint64_t v___x_824_; size_t v___x_825_; lean_object* v___x_826_; 
lean_inc(v_x_822_);
v___x_823_ = lean_apply_1(v_inst_820_, v_x_822_);
v___x_824_ = lean_unbox_uint64(v___x_823_);
lean_dec_ref(v___x_823_);
v___x_825_ = lean_uint64_to_usize(v___x_824_);
lean_inc_ref(v_x_821_);
v___x_826_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_819_, v_x_821_, v___x_825_, v_x_822_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg___boxed(lean_object* v_inst_827_, lean_object* v_inst_828_, lean_object* v_x_829_, lean_object* v_x_830_){
_start:
{
lean_object* v_res_831_; 
v_res_831_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_827_, v_inst_828_, v_x_829_, v_x_830_);
lean_dec_ref(v_x_829_);
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(lean_object* v_inst_832_, lean_object* v_inst_833_, lean_object* v_x_834_, lean_object* v___y_835_){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_832_, v_inst_833_, v_x_834_, v___y_835_);
if (!lean_is_scalar(v___x_836_))
{
lean_object* v_val_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_846_; 
v_val_838_ = lean_ctor_get(v___x_836_, 0);
v_isSharedCheck_846_ = !lean_is_exclusive(v___x_836_);
if (v_isSharedCheck_846_ == 0)
{
v___x_840_ = v___x_836_;
v_isShared_841_ = v_isSharedCheck_846_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_val_838_);
lean_dec(v___x_836_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_846_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v_fst_842_; lean_object* v___x_844_; 
v_fst_842_ = lean_ctor_get(v_val_838_, 0);
lean_inc(v_fst_842_);
lean_dec(v_val_838_);
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 0, v_fst_842_);
v___x_844_ = v___x_840_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_fst_842_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
}
else
{
lean_object* v___x_837_; 
v___x_837_ = lean_box(0);
return v___x_837_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg___boxed(lean_object* v_inst_847_, lean_object* v_inst_848_, lean_object* v_x_849_, lean_object* v___y_850_){
_start:
{
lean_object* v_res_851_; 
v_res_851_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(v_inst_847_, v_inst_848_, v_x_849_, v___y_850_);
lean_dec_ref(v_x_849_);
return v_res_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4(lean_object* v_00_u03b1_852_, lean_object* v_inst_853_, lean_object* v_inst_854_, lean_object* v_x_855_, lean_object* v___y_856_){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(v_inst_853_, v_inst_854_, v_x_855_, v___y_856_);
return v___x_857_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___boxed(lean_object* v_00_u03b1_858_, lean_object* v_inst_859_, lean_object* v_inst_860_, lean_object* v_x_861_, lean_object* v___y_862_){
_start:
{
lean_object* v_res_863_; 
v_res_863_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4(v_00_u03b1_858_, v_inst_859_, v_inst_860_, v_x_861_, v___y_862_);
lean_dec_ref(v_x_861_);
return v_res_863_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_864_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_865_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0);
v___x_866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_866_, 0, v___x_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg(){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___boxed(lean_object* v___dummy_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg();
return v_res_870_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0(void){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg();
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0(lean_object* v_00_u03b1_872_, lean_object* v_00_u03b2_873_, lean_object* v_inst_874_, lean_object* v_inst_875_, lean_object* v_x_876_){
_start:
{
lean_object* v___x_877_; 
v___x_877_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___boxed(lean_object* v_00_u03b1_878_, lean_object* v_00_u03b2_879_, lean_object* v_inst_880_, lean_object* v_inst_881_, lean_object* v_x_882_){
_start:
{
lean_object* v_res_883_; 
v_res_883_ = l_Lean_ShareCommon_persistentObjectFactory___elam__0(v_00_u03b1_878_, v_00_u03b2_879_, v_inst_880_, v_inst_881_, v_x_882_);
lean_dec(v_x_882_);
lean_dec_ref(v_inst_881_);
lean_dec_ref(v_inst_880_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3(lean_object* v_00_u03b1_884_, lean_object* v_inst_885_, lean_object* v_inst_886_, lean_object* v_x_887_){
_start:
{
lean_object* v___x_888_; 
v___x_888_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_888_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___boxed(lean_object* v_00_u03b1_889_, lean_object* v_inst_890_, lean_object* v_inst_891_, lean_object* v_x_892_){
_start:
{
lean_object* v_res_893_; 
v_res_893_ = l_Lean_ShareCommon_persistentObjectFactory___elam__3(v_00_u03b1_889_, v_inst_890_, v_inst_891_, v_x_892_);
lean_dec(v_x_892_);
lean_dec_ref(v_inst_891_);
lean_dec_ref(v_inst_890_);
return v_res_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(lean_object* v_inst_894_, lean_object* v_x_895_, lean_object* v_x_896_, lean_object* v_x_897_, lean_object* v_x_898_){
_start:
{
lean_object* v_ks_899_; lean_object* v_vs_900_; lean_object* v___x_902_; uint8_t v_isShared_903_; uint8_t v_isSharedCheck_925_; 
v_ks_899_ = lean_ctor_get(v_x_895_, 0);
v_vs_900_ = lean_ctor_get(v_x_895_, 1);
v_isSharedCheck_925_ = !lean_is_exclusive(v_x_895_);
if (v_isSharedCheck_925_ == 0)
{
v___x_902_ = v_x_895_;
v_isShared_903_ = v_isSharedCheck_925_;
goto v_resetjp_901_;
}
else
{
lean_inc(v_vs_900_);
lean_inc(v_ks_899_);
lean_dec(v_x_895_);
v___x_902_ = lean_box(0);
v_isShared_903_ = v_isSharedCheck_925_;
goto v_resetjp_901_;
}
v_resetjp_901_:
{
lean_object* v___x_904_; uint8_t v___x_905_; 
v___x_904_ = lean_array_get_size(v_ks_899_);
v___x_905_ = lean_nat_dec_lt(v_x_896_, v___x_904_);
if (v___x_905_ == 0)
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_909_; 
lean_dec(v_x_896_);
lean_dec_ref(v_inst_894_);
v___x_906_ = lean_array_push(v_ks_899_, v_x_897_);
v___x_907_ = lean_array_push(v_vs_900_, v_x_898_);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 1, v___x_907_);
lean_ctor_set(v___x_902_, 0, v___x_906_);
v___x_909_ = v___x_902_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_906_);
lean_ctor_set(v_reuseFailAlloc_910_, 1, v___x_907_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
else
{
lean_object* v_k_x27_911_; lean_object* v___x_912_; uint8_t v___x_913_; 
v_k_x27_911_ = lean_array_fget_borrowed(v_ks_899_, v_x_896_);
lean_inc_ref(v_inst_894_);
lean_inc(v_k_x27_911_);
lean_inc(v_x_897_);
v___x_912_ = lean_apply_2(v_inst_894_, v_x_897_, v_k_x27_911_);
v___x_913_ = lean_unbox(v___x_912_);
if (v___x_913_ == 0)
{
lean_object* v___x_915_; 
if (v_isShared_903_ == 0)
{
v___x_915_ = v___x_902_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_ks_899_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_vs_900_);
v___x_915_ = v_reuseFailAlloc_919_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = lean_unsigned_to_nat(1u);
v___x_917_ = lean_nat_add(v_x_896_, v___x_916_);
lean_dec(v_x_896_);
v_x_895_ = v___x_915_;
v_x_896_ = v___x_917_;
goto _start;
}
}
else
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_923_; 
lean_dec_ref(v_inst_894_);
v___x_920_ = lean_array_fset(v_ks_899_, v_x_896_, v_x_897_);
v___x_921_ = lean_array_fset(v_vs_900_, v_x_896_, v_x_898_);
lean_dec(v_x_896_);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 1, v___x_921_);
lean_ctor_set(v___x_902_, 0, v___x_920_);
v___x_923_ = v___x_902_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_920_);
lean_ctor_set(v_reuseFailAlloc_924_, 1, v___x_921_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(lean_object* v_inst_926_, lean_object* v_n_927_, lean_object* v_k_928_, lean_object* v_v_929_){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_930_ = lean_unsigned_to_nat(0u);
v___x_931_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(v_inst_926_, v_n_927_, v___x_930_, v_k_928_, v_v_929_);
return v___x_931_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_932_; 
v___x_932_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(lean_object* v_inst_933_, lean_object* v_inst_934_, lean_object* v_x_935_, size_t v_x_936_, size_t v_x_937_, lean_object* v_x_938_, lean_object* v_x_939_){
_start:
{
if (lean_ptr_tag(v_x_935_) == 0)
{
lean_object* v_es_940_; size_t v___x_941_; size_t v___x_942_; lean_object* v_j_943_; lean_object* v___x_944_; uint8_t v___x_945_; 
v_es_940_ = lean_ctor_get(v_x_935_, 0);
v___x_941_ = ((size_t)31ULL);
v___x_942_ = lean_usize_land(v_x_936_, v___x_941_);
v_j_943_ = lean_usize_to_nat(v___x_942_);
v___x_944_ = lean_array_get_size(v_es_940_);
v___x_945_ = lean_nat_dec_lt(v_j_943_, v___x_944_);
if (v___x_945_ == 0)
{
lean_dec(v_j_943_);
lean_dec(v_x_939_);
lean_dec(v_x_938_);
lean_dec_ref(v_inst_934_);
lean_dec_ref(v_inst_933_);
return v_x_935_;
}
else
{
lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_986_; 
lean_inc_ref(v_es_940_);
v_isSharedCheck_986_ = !lean_is_exclusive(v_x_935_);
if (v_isSharedCheck_986_ == 0)
{
lean_object* v_unused_987_; 
v_unused_987_ = lean_ctor_get(v_x_935_, 0);
lean_dec(v_unused_987_);
v___x_947_ = v_x_935_;
v_isShared_948_ = v_isSharedCheck_986_;
goto v_resetjp_946_;
}
else
{
lean_dec(v_x_935_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_986_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v_xs_949_; lean_object* v_v_950_; lean_object* v___x_951_; lean_object* v_xs_x27_952_; lean_object* v___y_954_; 
v_xs_949_ = lean_ensure_exclusive_array(v_es_940_);
v_v_950_ = lean_array_fget_borrowed(v_xs_949_, v_j_943_);
v___x_951_ = lean_box(0);
v_xs_x27_952_ = lean_array_fset_exclusive_no_dec(v_xs_949_, v_j_943_, v___x_951_);
switch(lean_obj_tag(v_v_950_))
{
case 0:
{
lean_object* v_key_959_; lean_object* v_val_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_971_; 
lean_dec_ref(v_inst_934_);
v_key_959_ = lean_ctor_get(v_v_950_, 0);
v_val_960_ = lean_ctor_get(v_v_950_, 1);
v_isSharedCheck_971_ = !lean_is_exclusive(v_v_950_);
if (v_isSharedCheck_971_ == 0)
{
v___x_962_ = v_v_950_;
v_isShared_963_ = v_isSharedCheck_971_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_val_960_);
lean_inc(v_key_959_);
lean_dec(v_v_950_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_971_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v___x_964_; uint8_t v___x_965_; 
lean_inc(v_key_959_);
lean_inc(v_x_938_);
v___x_964_ = lean_apply_2(v_inst_933_, v_x_938_, v_key_959_);
v___x_965_ = lean_unbox(v___x_964_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; lean_object* v___x_967_; 
lean_del_object(v___x_962_);
v___x_966_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_959_, v_val_960_, v_x_938_, v_x_939_);
v___x_967_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
v___y_954_ = v___x_967_;
goto v___jp_953_;
}
else
{
lean_object* v___x_969_; 
lean_dec(v_val_960_);
lean_dec(v_key_959_);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 1, v_x_939_);
lean_ctor_set(v___x_962_, 0, v_x_938_);
v___x_969_ = v___x_962_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_x_938_);
lean_ctor_set(v_reuseFailAlloc_970_, 1, v_x_939_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
v___y_954_ = v___x_969_;
goto v___jp_953_;
}
}
}
}
case 1:
{
lean_object* v_node_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_984_; 
v_node_972_ = lean_ctor_get(v_v_950_, 0);
v_isSharedCheck_984_ = !lean_is_exclusive(v_v_950_);
if (v_isSharedCheck_984_ == 0)
{
v___x_974_ = v_v_950_;
v_isShared_975_ = v_isSharedCheck_984_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_node_972_);
lean_dec(v_v_950_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_984_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
size_t v___x_976_; size_t v___x_977_; size_t v___x_978_; size_t v___x_979_; lean_object* v___x_980_; lean_object* v___x_982_; 
v___x_976_ = ((size_t)5ULL);
v___x_977_ = lean_usize_shift_right(v_x_936_, v___x_976_);
v___x_978_ = ((size_t)1ULL);
v___x_979_ = lean_usize_add(v_x_937_, v___x_978_);
v___x_980_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_933_, v_inst_934_, v_node_972_, v___x_977_, v___x_979_, v_x_938_, v_x_939_);
if (v_isShared_975_ == 0)
{
lean_ctor_set(v___x_974_, 0, v___x_980_);
v___x_982_ = v___x_974_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v___x_980_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
v___y_954_ = v___x_982_;
goto v___jp_953_;
}
}
}
case 2:
{
lean_object* v___x_985_; 
lean_dec_ref(v_inst_934_);
lean_dec_ref(v_inst_933_);
v___x_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_985_, 0, v_x_938_);
lean_ctor_set(v___x_985_, 1, v_x_939_);
v___y_954_ = v___x_985_;
goto v___jp_953_;
}
default: LEAN_UNREACHABLE();
}
v___jp_953_:
{
lean_object* v___x_955_; lean_object* v___x_957_; 
v___x_955_ = lean_array_fset(v_xs_x27_952_, v_j_943_, v___y_954_);
lean_dec(v_j_943_);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 0, v___x_955_);
v___x_957_ = v___x_947_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v___x_955_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
}
else
{
lean_object* v_ks_988_; lean_object* v_vs_989_; lean_object* v___x_991_; uint8_t v_isShared_992_; uint8_t v_isSharedCheck_1007_; 
v_ks_988_ = lean_ctor_get(v_x_935_, 0);
v_vs_989_ = lean_ctor_get(v_x_935_, 1);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_x_935_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_991_ = v_x_935_;
v_isShared_992_ = v_isSharedCheck_1007_;
goto v_resetjp_990_;
}
else
{
lean_inc(v_vs_989_);
lean_inc(v_ks_988_);
lean_dec(v_x_935_);
v___x_991_ = lean_box(0);
v_isShared_992_ = v_isSharedCheck_1007_;
goto v_resetjp_990_;
}
v_resetjp_990_:
{
lean_object* v___x_994_; 
if (v_isShared_992_ == 0)
{
v___x_994_ = v___x_991_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_ks_988_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_vs_989_);
v___x_994_ = v_reuseFailAlloc_1006_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v_newNode_995_; size_t v___x_996_; uint8_t v___x_997_; 
lean_inc_ref(v_inst_933_);
v_newNode_995_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(v_inst_933_, v___x_994_, v_x_938_, v_x_939_);
v___x_996_ = ((size_t)7ULL);
v___x_997_ = lean_usize_dec_le(v___x_996_, v_x_937_);
if (v___x_997_ == 0)
{
lean_object* v___x_998_; lean_object* v___x_999_; uint8_t v___x_1000_; 
v___x_998_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_995_);
v___x_999_ = lean_unsigned_to_nat(4u);
v___x_1000_ = lean_nat_dec_lt(v___x_998_, v___x_999_);
lean_dec(v___x_998_);
if (v___x_1000_ == 0)
{
lean_object* v_ks_1001_; lean_object* v_vs_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v_ks_1001_ = lean_ctor_get(v_newNode_995_, 0);
lean_inc_ref(v_ks_1001_);
v_vs_1002_ = lean_ctor_get(v_newNode_995_, 1);
lean_inc_ref(v_vs_1002_);
lean_dec_ref(v_newNode_995_);
v___x_1003_ = lean_unsigned_to_nat(0u);
v___x_1004_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0);
v___x_1005_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_933_, v_inst_934_, v_x_937_, v_ks_1001_, v_vs_1002_, v___x_1003_, v___x_1004_);
lean_dec_ref(v_vs_1002_);
lean_dec_ref(v_ks_1001_);
return v___x_1005_;
}
else
{
lean_dec_ref(v_inst_934_);
lean_dec_ref(v_inst_933_);
return v_newNode_995_;
}
}
else
{
lean_dec_ref(v_inst_934_);
lean_dec_ref(v_inst_933_);
return v_newNode_995_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(lean_object* v_inst_1008_, lean_object* v_inst_1009_, size_t v_depth_1010_, lean_object* v_keys_1011_, lean_object* v_vals_1012_, lean_object* v_i_1013_, lean_object* v_entries_1014_){
_start:
{
lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1015_ = lean_array_get_size(v_keys_1011_);
v___x_1016_ = lean_nat_dec_lt(v_i_1013_, v___x_1015_);
if (v___x_1016_ == 0)
{
lean_dec(v_i_1013_);
lean_dec_ref(v_inst_1009_);
lean_dec_ref(v_inst_1008_);
return v_entries_1014_;
}
else
{
lean_object* v_k_1017_; lean_object* v_v_1018_; lean_object* v___x_1019_; uint64_t v___x_1020_; size_t v_h_1021_; size_t v___x_1022_; lean_object* v___x_1023_; size_t v___x_1024_; size_t v___x_1025_; size_t v___x_1026_; size_t v_h_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v_k_1017_ = lean_array_fget_borrowed(v_keys_1011_, v_i_1013_);
v_v_1018_ = lean_array_fget_borrowed(v_vals_1012_, v_i_1013_);
lean_inc_ref_n(v_inst_1009_, 2);
lean_inc_n(v_k_1017_, 2);
v___x_1019_ = lean_apply_1(v_inst_1009_, v_k_1017_);
v___x_1020_ = lean_unbox_uint64(v___x_1019_);
lean_dec_ref(v___x_1019_);
v_h_1021_ = lean_uint64_to_usize(v___x_1020_);
v___x_1022_ = ((size_t)5ULL);
v___x_1023_ = lean_unsigned_to_nat(1u);
v___x_1024_ = ((size_t)1ULL);
v___x_1025_ = lean_usize_sub(v_depth_1010_, v___x_1024_);
v___x_1026_ = lean_usize_mul(v___x_1022_, v___x_1025_);
v_h_1027_ = lean_usize_shift_right(v_h_1021_, v___x_1026_);
v___x_1028_ = lean_nat_add(v_i_1013_, v___x_1023_);
lean_dec(v_i_1013_);
lean_inc(v_v_1018_);
lean_inc_ref(v_inst_1008_);
v___x_1029_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1008_, v_inst_1009_, v_entries_1014_, v_h_1027_, v_depth_1010_, v_k_1017_, v_v_1018_);
v_i_1013_ = v___x_1028_;
v_entries_1014_ = v___x_1029_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg___boxed(lean_object* v_inst_1031_, lean_object* v_inst_1032_, lean_object* v_depth_1033_, lean_object* v_keys_1034_, lean_object* v_vals_1035_, lean_object* v_i_1036_, lean_object* v_entries_1037_){
_start:
{
size_t v_depth_boxed_1038_; lean_object* v_res_1039_; 
v_depth_boxed_1038_ = lean_unbox_usize(v_depth_1033_);
lean_dec(v_depth_1033_);
v_res_1039_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_1031_, v_inst_1032_, v_depth_boxed_1038_, v_keys_1034_, v_vals_1035_, v_i_1036_, v_entries_1037_);
lean_dec_ref(v_vals_1035_);
lean_dec_ref(v_keys_1034_);
return v_res_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___boxed(lean_object* v_inst_1040_, lean_object* v_inst_1041_, lean_object* v_x_1042_, lean_object* v_x_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_){
_start:
{
size_t v_x_1111__boxed_1047_; size_t v_x_1112__boxed_1048_; lean_object* v_res_1049_; 
v_x_1111__boxed_1047_ = lean_unbox_usize(v_x_1043_);
lean_dec(v_x_1043_);
v_x_1112__boxed_1048_ = lean_unbox_usize(v_x_1044_);
lean_dec(v_x_1044_);
v_res_1049_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1040_, v_inst_1041_, v_x_1042_, v_x_1111__boxed_1047_, v_x_1112__boxed_1048_, v_x_1045_, v_x_1046_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(lean_object* v_inst_1050_, lean_object* v_inst_1051_, lean_object* v_x_1052_, lean_object* v_x_1053_, lean_object* v_x_1054_){
_start:
{
lean_object* v___x_1055_; uint64_t v___x_1056_; size_t v___x_1057_; size_t v___x_1058_; lean_object* v___x_1059_; 
lean_inc_ref(v_inst_1051_);
lean_inc(v_x_1053_);
v___x_1055_ = lean_apply_1(v_inst_1051_, v_x_1053_);
v___x_1056_ = lean_unbox_uint64(v___x_1055_);
lean_dec_ref(v___x_1055_);
v___x_1057_ = lean_uint64_to_usize(v___x_1056_);
v___x_1058_ = ((size_t)1ULL);
v___x_1059_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1050_, v_inst_1051_, v_x_1052_, v___x_1057_, v___x_1058_, v_x_1053_, v_x_1054_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2(lean_object* v_00_u03b1_1060_, lean_object* v_00_u03b2_1061_, lean_object* v_inst_1062_, lean_object* v_inst_1063_, lean_object* v_x_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v___x_1067_; 
v___x_1067_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1062_, v_inst_1063_, v_x_1064_, v___y_1065_, v___y_1066_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5___redArg(lean_object* v_inst_1068_, lean_object* v_inst_1069_, lean_object* v_x_1070_, lean_object* v___y_1071_){
_start:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; 
v___x_1072_ = lean_box(0);
v___x_1073_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1068_, v_inst_1069_, v_x_1070_, v___y_1071_, v___x_1072_);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5(lean_object* v_00_u03b1_1074_, lean_object* v_inst_1075_, lean_object* v_inst_1076_, lean_object* v_x_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v___x_1079_; 
v___x_1079_ = l_Lean_ShareCommon_persistentObjectFactory___elam__5___redArg(v_inst_1075_, v_inst_1076_, v_x_1077_, v___y_1078_);
return v___x_1079_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory___closed__7(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = ((lean_object*)(l_Lean_ShareCommon_persistentObjectFactory___closed__6));
v___x_1094_ = l_ShareCommon_StateFactory_mk(v___x_1093_);
return v___x_1094_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory(void){
_start:
{
lean_object* v___x_1095_; 
v___x_1095_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___closed__7, &l_Lean_ShareCommon_persistentObjectFactory___closed__7_once, _init_l_Lean_ShareCommon_persistentObjectFactory___closed__7);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0(lean_object* v_00_u03b1_1096_, lean_object* v_inst_1097_, lean_object* v_inst_1098_, lean_object* v_00_u03b2_1099_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___boxed(lean_object* v_00_u03b1_1101_, lean_object* v_inst_1102_, lean_object* v_inst_1103_, lean_object* v_00_u03b2_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0(v_00_u03b1_1101_, v_inst_1102_, v_inst_1103_, v_00_u03b2_1104_);
lean_dec_ref(v_inst_1103_);
lean_dec_ref(v_inst_1102_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg(lean_object* v_inst_1106_, lean_object* v_inst_1107_){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg___boxed(lean_object* v_inst_1109_, lean_object* v_inst_1110_){
_start:
{
lean_object* v_res_1111_; 
v_res_1111_ = l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg(v_inst_1109_, v_inst_1110_);
lean_dec_ref(v_inst_1110_);
lean_dec_ref(v_inst_1109_);
return v_res_1111_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg(lean_object* v_inst_1112_, lean_object* v_inst_1113_, lean_object* v_x_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_1112_, v_inst_1113_, v_x_1114_, v___y_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg___boxed(lean_object* v_inst_1117_, lean_object* v_inst_1118_, lean_object* v_x_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v_res_1121_; 
v_res_1121_ = l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg(v_inst_1117_, v_inst_1118_, v_x_1119_, v___y_1120_);
lean_dec_ref(v_x_1119_);
return v_res_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2___redArg(lean_object* v_inst_1122_, lean_object* v_inst_1123_, lean_object* v_x_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v___x_1127_; 
v___x_1127_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1122_, v_inst_1123_, v_x_1124_, v___y_1125_, v___y_1126_);
return v___x_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg(lean_object* v_inst_1128_, lean_object* v_inst_1129_){
_start:
{
lean_object* v___x_1130_; 
v___x_1130_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg___boxed(lean_object* v_inst_1131_, lean_object* v_inst_1132_){
_start:
{
lean_object* v_res_1133_; 
v_res_1133_ = l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg(v_inst_1131_, v_inst_1132_);
lean_dec_ref(v_inst_1132_);
lean_dec_ref(v_inst_1131_);
return v_res_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2(lean_object* v_00_u03b1_1134_, lean_object* v_inst_1135_, lean_object* v_inst_1136_, lean_object* v_00_u03b2_1137_, lean_object* v_x_1138_, lean_object* v_x_1139_){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_1135_, v_inst_1136_, v_x_1138_, v_x_1139_);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___boxed(lean_object* v_00_u03b1_1141_, lean_object* v_inst_1142_, lean_object* v_inst_1143_, lean_object* v_00_u03b2_1144_, lean_object* v_x_1145_, lean_object* v_x_1146_){
_start:
{
lean_object* v_res_1147_; 
v_res_1147_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2(v_00_u03b1_1141_, v_inst_1142_, v_inst_1143_, v_00_u03b2_1144_, v_x_1145_, v_x_1146_);
lean_dec_ref(v_x_1145_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4(lean_object* v_00_u03b1_1148_, lean_object* v_inst_1149_, lean_object* v_inst_1150_, lean_object* v_00_u03b2_1151_, lean_object* v_x_1152_, lean_object* v_x_1153_, lean_object* v_x_1154_){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1149_, v_inst_1150_, v_x_1152_, v_x_1153_, v_x_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7(lean_object* v_00_u03b1_1156_, lean_object* v_inst_1157_, lean_object* v_inst_1158_, lean_object* v_00_u03b2_1159_, lean_object* v_x_1160_, lean_object* v_x_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_1157_, v_inst_1158_, v_x_1160_, v_x_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___boxed(lean_object* v_00_u03b1_1163_, lean_object* v_inst_1164_, lean_object* v_inst_1165_, lean_object* v_00_u03b2_1166_, lean_object* v_x_1167_, lean_object* v_x_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7(v_00_u03b1_1163_, v_inst_1164_, v_inst_1165_, v_00_u03b2_1166_, v_x_1167_, v_x_1168_);
lean_dec_ref(v_x_1167_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3(lean_object* v_00_u03b1_1170_, lean_object* v_inst_1171_, lean_object* v_00_u03b2_1172_, lean_object* v_x_1173_, size_t v_x_1174_, lean_object* v_x_1175_){
_start:
{
lean_object* v___x_1176_; 
lean_inc_ref(v_x_1173_);
v___x_1176_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_1171_, v_x_1173_, v_x_1174_, v_x_1175_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1177_, lean_object* v_inst_1178_, lean_object* v_00_u03b2_1179_, lean_object* v_x_1180_, lean_object* v_x_1181_, lean_object* v_x_1182_){
_start:
{
size_t v_x_1490__boxed_1183_; lean_object* v_res_1184_; 
v_x_1490__boxed_1183_ = lean_unbox_usize(v_x_1181_);
lean_dec(v_x_1181_);
v_res_1184_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3(v_00_u03b1_1177_, v_inst_1178_, v_00_u03b2_1179_, v_x_1180_, v_x_1490__boxed_1183_, v_x_1182_);
lean_dec_ref(v_x_1180_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6(lean_object* v_00_u03b1_1185_, lean_object* v_inst_1186_, lean_object* v_inst_1187_, lean_object* v_00_u03b2_1188_, lean_object* v_x_1189_, size_t v_x_1190_, size_t v_x_1191_, lean_object* v_x_1192_, lean_object* v_x_1193_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1186_, v_inst_1187_, v_x_1189_, v_x_1190_, v_x_1191_, v_x_1192_, v_x_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1195_, lean_object* v_inst_1196_, lean_object* v_inst_1197_, lean_object* v_00_u03b2_1198_, lean_object* v_x_1199_, lean_object* v_x_1200_, lean_object* v_x_1201_, lean_object* v_x_1202_, lean_object* v_x_1203_){
_start:
{
size_t v_x_1508__boxed_1204_; size_t v_x_1509__boxed_1205_; lean_object* v_res_1206_; 
v_x_1508__boxed_1204_ = lean_unbox_usize(v_x_1200_);
lean_dec(v_x_1200_);
v_x_1509__boxed_1205_ = lean_unbox_usize(v_x_1201_);
lean_dec(v_x_1201_);
v_res_1206_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6(v_00_u03b1_1195_, v_inst_1196_, v_inst_1197_, v_00_u03b2_1198_, v_x_1199_, v_x_1508__boxed_1204_, v_x_1509__boxed_1205_, v_x_1202_, v_x_1203_);
return v_res_1206_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10(lean_object* v_00_u03b1_1207_, lean_object* v_inst_1208_, lean_object* v_00_u03b2_1209_, lean_object* v_x_1210_, size_t v_x_1211_, lean_object* v_x_1212_){
_start:
{
lean_object* v___x_1213_; 
lean_inc_ref(v_x_1210_);
v___x_1213_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_1208_, v_x_1210_, v_x_1211_, v_x_1212_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1214_, lean_object* v_inst_1215_, lean_object* v_00_u03b2_1216_, lean_object* v_x_1217_, lean_object* v_x_1218_, lean_object* v_x_1219_){
_start:
{
size_t v_x_1533__boxed_1220_; lean_object* v_res_1221_; 
v_x_1533__boxed_1220_ = lean_unbox_usize(v_x_1218_);
lean_dec(v_x_1218_);
v_res_1221_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10(v_00_u03b1_1214_, v_inst_1215_, v_00_u03b2_1216_, v_x_1217_, v_x_1533__boxed_1220_, v_x_1219_);
lean_dec_ref(v_x_1217_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(lean_object* v_00_u03b1_1222_, lean_object* v_00_u03b2_1223_, lean_object* v_inst_1224_, lean_object* v_keys_1225_, lean_object* v_vals_1226_, lean_object* v_heq_1227_, lean_object* v_k_1228_, lean_object* v_miss_1229_, size_t v_i_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_1224_, v_keys_1225_, v_vals_1226_, v_k_1228_, v_miss_1229_, v_i_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___boxed(lean_object* v_00_u03b1_1232_, lean_object* v_00_u03b2_1233_, lean_object* v_inst_1234_, lean_object* v_keys_1235_, lean_object* v_vals_1236_, lean_object* v_heq_1237_, lean_object* v_k_1238_, lean_object* v_miss_1239_, lean_object* v_i_1240_){
_start:
{
size_t v_i_boxed_1241_; lean_object* v_res_1242_; 
v_i_boxed_1241_ = lean_unbox_usize(v_i_1240_);
lean_dec(v_i_1240_);
v_res_1242_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(v_00_u03b1_1232_, v_00_u03b2_1233_, v_inst_1234_, v_keys_1235_, v_vals_1236_, v_heq_1237_, v_k_1238_, v_miss_1239_, v_i_boxed_1241_);
lean_dec(v_miss_1239_);
lean_dec_ref(v_vals_1236_);
lean_dec_ref(v_keys_1235_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11(lean_object* v_00_u03b1_1243_, lean_object* v_inst_1244_, lean_object* v_00_u03b2_1245_, lean_object* v_n_1246_, lean_object* v_k_1247_, lean_object* v_v_1248_){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(v_inst_1244_, v_n_1246_, v_k_1247_, v_v_1248_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(lean_object* v_00_u03b1_1250_, lean_object* v_inst_1251_, lean_object* v_inst_1252_, lean_object* v_00_u03b2_1253_, size_t v_depth_1254_, lean_object* v_keys_1255_, lean_object* v_vals_1256_, lean_object* v_heq_1257_, lean_object* v_i_1258_, lean_object* v_entries_1259_){
_start:
{
lean_object* v___x_1260_; 
v___x_1260_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_1251_, v_inst_1252_, v_depth_1254_, v_keys_1255_, v_vals_1256_, v_i_1258_, v_entries_1259_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___boxed(lean_object* v_00_u03b1_1261_, lean_object* v_inst_1262_, lean_object* v_inst_1263_, lean_object* v_00_u03b2_1264_, lean_object* v_depth_1265_, lean_object* v_keys_1266_, lean_object* v_vals_1267_, lean_object* v_heq_1268_, lean_object* v_i_1269_, lean_object* v_entries_1270_){
_start:
{
size_t v_depth_boxed_1271_; lean_object* v_res_1272_; 
v_depth_boxed_1271_ = lean_unbox_usize(v_depth_1265_);
lean_dec(v_depth_1265_);
v_res_1272_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(v_00_u03b1_1261_, v_inst_1262_, v_inst_1263_, v_00_u03b2_1264_, v_depth_boxed_1271_, v_keys_1266_, v_vals_1267_, v_heq_1268_, v_i_1269_, v_entries_1270_);
lean_dec_ref(v_vals_1267_);
lean_dec_ref(v_keys_1266_);
return v_res_1272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(lean_object* v_00_u03b1_1273_, lean_object* v_00_u03b2_1274_, lean_object* v_inst_1275_, lean_object* v_keys_1276_, lean_object* v_vals_1277_, lean_object* v_heq_1278_, lean_object* v_k_1279_, lean_object* v_miss_1280_, size_t v_i_1281_){
_start:
{
lean_object* v___x_1282_; 
v___x_1282_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_1275_, v_keys_1276_, v_vals_1277_, v_k_1279_, v_miss_1280_, v_i_1281_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___boxed(lean_object* v_00_u03b1_1283_, lean_object* v_00_u03b2_1284_, lean_object* v_inst_1285_, lean_object* v_keys_1286_, lean_object* v_vals_1287_, lean_object* v_heq_1288_, lean_object* v_k_1289_, lean_object* v_miss_1290_, lean_object* v_i_1291_){
_start:
{
size_t v_i_boxed_1292_; lean_object* v_res_1293_; 
v_i_boxed_1292_ = lean_unbox_usize(v_i_1291_);
lean_dec(v_i_1291_);
v_res_1293_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(v_00_u03b1_1283_, v_00_u03b2_1284_, v_inst_1285_, v_keys_1286_, v_vals_1287_, v_heq_1288_, v_k_1289_, v_miss_1290_, v_i_boxed_1292_);
lean_dec(v_miss_1290_);
lean_dec_ref(v_vals_1287_);
lean_dec_ref(v_keys_1286_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13(lean_object* v_00_u03b1_1294_, lean_object* v_inst_1295_, lean_object* v_00_u03b2_1296_, lean_object* v_x_1297_, lean_object* v_x_1298_, lean_object* v_x_1299_, lean_object* v_x_1300_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(v_inst_1295_, v_x_1297_, v_x_1298_, v_x_1299_, v_x_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(lean_object* v_inst_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_){
_start:
{
lean_object* v_toApplicative_1305_; lean_object* v_toPure_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_toApplicative_1305_ = lean_ctor_get(v_inst_1302_, 0);
lean_inc_ref(v_toApplicative_1305_);
lean_dec_ref(v_inst_1302_);
v_toPure_1306_ = lean_ctor_get(v_toApplicative_1305_, 1);
lean_inc(v_toPure_1306_);
lean_dec_ref(v_toApplicative_1305_);
v___x_1307_ = l_Lean_ShareCommon_objectFactory;
v___x_1308_ = lean_state_sharecommon(v___x_1307_, v_a_1304_, v_a_1303_);
v___x_1309_ = lean_apply_2(v_toPure_1306_, lean_box(0), v___x_1308_);
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon(lean_object* v_m_1310_, lean_object* v_00_u03b1_1311_, lean_object* v_inst_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(v_inst_1312_, v_a_1313_, v_a_1314_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(lean_object* v_inst_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_){
_start:
{
lean_object* v_toApplicative_1319_; lean_object* v_toPure_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
v_toApplicative_1319_ = lean_ctor_get(v_inst_1316_, 0);
lean_inc_ref(v_toApplicative_1319_);
lean_dec_ref(v_inst_1316_);
v_toPure_1320_ = lean_ctor_get(v_toApplicative_1319_, 1);
lean_inc(v_toPure_1320_);
lean_dec_ref(v_toApplicative_1319_);
v___x_1321_ = l_Lean_ShareCommon_persistentObjectFactory;
v___x_1322_ = lean_state_sharecommon(v___x_1321_, v_a_1318_, v_a_1317_);
v___x_1323_ = lean_apply_2(v_toPure_1320_, lean_box(0), v___x_1322_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon(lean_object* v_m_1324_, lean_object* v_00_u03b1_1325_, lean_object* v_inst_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(v_inst_1326_, v_a_1327_, v_a_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0(lean_object* v_inst_1330_, lean_object* v_00_u03b1_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
lean_object* v___x_1334_; 
v___x_1334_ = l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(v_inst_1330_, v___y_1332_, v___y_1333_);
return v___x_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg(lean_object* v_inst_1335_){
_start:
{
lean_object* v___f_1336_; 
v___f_1336_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1336_, 0, v_inst_1335_);
return v___f_1336_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon(lean_object* v_m_1337_, lean_object* v_inst_1338_){
_start:
{
lean_object* v___f_1339_; 
v___f_1339_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1339_, 0, v_inst_1338_);
return v___f_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0(lean_object* v_inst_1340_, lean_object* v_00_u03b1_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
lean_object* v___x_1344_; 
v___x_1344_ = l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(v_inst_1340_, v___y_1342_, v___y_1343_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg(lean_object* v_inst_1345_){
_start:
{
lean_object* v___f_1346_; 
v___f_1346_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1346_, 0, v_inst_1345_);
return v___f_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon(lean_object* v_m_1347_, lean_object* v_inst_1348_){
_start:
{
lean_object* v___f_1349_; 
v___f_1349_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1349_, 0, v_inst_1348_);
return v___f_1349_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0(lean_object* v_x_1350_){
_start:
{
lean_object* v_fst_1351_; 
v_fst_1351_ = lean_ctor_get(v_x_1350_, 0);
lean_inc(v_fst_1351_);
return v_fst_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0___boxed(lean_object* v_x_1352_){
_start:
{
lean_object* v_res_1353_; 
v_res_1353_ = l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0(v_x_1352_);
lean_dec_ref(v_x_1352_);
return v_res_1353_;
}
}
static lean_object* _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1355_ = l_Lean_ShareCommon_objectFactory;
v___x_1356_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_1355_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg(lean_object* v_inst_1357_, lean_object* v_x_1358_){
_start:
{
lean_object* v_toApplicative_1359_; lean_object* v_toFunctor_1360_; lean_object* v_map_1361_; lean_object* v___f_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v_toApplicative_1359_ = lean_ctor_get(v_inst_1357_, 0);
lean_inc_ref(v_toApplicative_1359_);
lean_dec_ref(v_inst_1357_);
v_toFunctor_1360_ = lean_ctor_get(v_toApplicative_1359_, 0);
lean_inc_ref(v_toFunctor_1360_);
lean_dec_ref(v_toApplicative_1359_);
v_map_1361_ = lean_ctor_get(v_toFunctor_1360_, 0);
lean_inc(v_map_1361_);
lean_dec_ref(v_toFunctor_1360_);
v___f_1362_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1363_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1364_ = lean_apply_1(v_x_1358_, v___x_1363_);
v___x_1365_ = lean_apply_4(v_map_1361_, lean_box(0), lean_box(0), v___f_1362_, v___x_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run(lean_object* v_m_1366_, lean_object* v_00_u03b1_1367_, lean_object* v_inst_1368_, lean_object* v_x_1369_){
_start:
{
lean_object* v_toApplicative_1370_; lean_object* v_toFunctor_1371_; lean_object* v_map_1372_; lean_object* v___f_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; 
v_toApplicative_1370_ = lean_ctor_get(v_inst_1368_, 0);
lean_inc_ref(v_toApplicative_1370_);
lean_dec_ref(v_inst_1368_);
v_toFunctor_1371_ = lean_ctor_get(v_toApplicative_1370_, 0);
lean_inc_ref(v_toFunctor_1371_);
lean_dec_ref(v_toApplicative_1370_);
v_map_1372_ = lean_ctor_get(v_toFunctor_1371_, 0);
lean_inc(v_map_1372_);
lean_dec_ref(v_toFunctor_1371_);
v___f_1373_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1374_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1375_ = lean_apply_1(v_x_1369_, v___x_1374_);
v___x_1376_ = lean_apply_4(v_map_1372_, lean_box(0), lean_box(0), v___f_1373_, v___x_1375_);
return v___x_1376_;
}
}
static lean_object* _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = l_Lean_ShareCommon_persistentObjectFactory;
v___x_1378_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run___redArg(lean_object* v_inst_1379_, lean_object* v_x_1380_){
_start:
{
lean_object* v_toApplicative_1381_; lean_object* v_toFunctor_1382_; lean_object* v_map_1383_; lean_object* v___f_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v_toApplicative_1381_ = lean_ctor_get(v_inst_1379_, 0);
lean_inc_ref(v_toApplicative_1381_);
lean_dec_ref(v_inst_1379_);
v_toFunctor_1382_ = lean_ctor_get(v_toApplicative_1381_, 0);
lean_inc_ref(v_toFunctor_1382_);
lean_dec_ref(v_toApplicative_1381_);
v_map_1383_ = lean_ctor_get(v_toFunctor_1382_, 0);
lean_inc(v_map_1383_);
lean_dec_ref(v_toFunctor_1382_);
v___f_1384_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1385_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1386_ = lean_apply_1(v_x_1380_, v___x_1385_);
v___x_1387_ = lean_apply_4(v_map_1383_, lean_box(0), lean_box(0), v___f_1384_, v___x_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run(lean_object* v_m_1388_, lean_object* v_00_u03b1_1389_, lean_object* v_inst_1390_, lean_object* v_x_1391_){
_start:
{
lean_object* v_toApplicative_1392_; lean_object* v_toFunctor_1393_; lean_object* v_map_1394_; lean_object* v___f_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
v_toApplicative_1392_ = lean_ctor_get(v_inst_1390_, 0);
lean_inc_ref(v_toApplicative_1392_);
lean_dec_ref(v_inst_1390_);
v_toFunctor_1393_ = lean_ctor_get(v_toApplicative_1392_, 0);
lean_inc_ref(v_toFunctor_1393_);
lean_dec_ref(v_toApplicative_1392_);
v_map_1394_ = lean_ctor_get(v_toFunctor_1393_, 0);
lean_inc(v_map_1394_);
lean_dec_ref(v_toFunctor_1393_);
v___f_1395_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1396_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1397_ = lean_apply_1(v_x_1391_, v___x_1396_);
v___x_1398_ = lean_apply_4(v_map_1394_, lean_box(0), lean_box(0), v___f_1395_, v___x_1397_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run___redArg(lean_object* v_a_1399_){
_start:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v_fst_1402_; 
v___x_1400_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1401_ = lean_apply_1(v_a_1399_, v___x_1400_);
v_fst_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_fst_1402_);
lean_dec_ref(v___x_1401_);
return v_fst_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run(lean_object* v_00_u03b1_1403_, lean_object* v_a_1404_){
_start:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v_fst_1407_; 
v___x_1405_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1406_ = lean_apply_1(v_a_1404_, v___x_1405_);
v_fst_1407_ = lean_ctor_get(v___x_1406_, 0);
lean_inc(v_fst_1407_);
lean_dec_ref(v___x_1406_);
return v_fst_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run___redArg(lean_object* v_a_1408_){
_start:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v_fst_1411_; 
v___x_1409_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1410_ = lean_apply_1(v_a_1408_, v___x_1409_);
v_fst_1411_ = lean_ctor_get(v___x_1410_, 0);
lean_inc(v_fst_1411_);
lean_dec_ref(v___x_1410_);
return v_fst_1411_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run(lean_object* v_00_u03b1_1412_, lean_object* v_a_1413_){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v_fst_1416_; 
v___x_1414_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1415_ = lean_apply_1(v_a_1413_, v___x_1414_);
v_fst_1416_ = lean_ctor_get(v___x_1415_, 0);
lean_inc(v_fst_1416_);
lean_dec_ref(v___x_1415_);
return v_fst_1416_;
}
}
lean_object* runtime_initialize_Init_ShareCommon(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_PersistentHashSet(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_ShareCommon(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_ShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_PersistentHashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1 = _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1();
lean_mark_persistent(l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_objectFactory_unsafe__1);
l_Lean_ShareCommon_objectFactory = _init_l_Lean_ShareCommon_objectFactory();
lean_mark_persistent(l_Lean_ShareCommon_objectFactory);
l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1 = _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1();
lean_mark_persistent(l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1);
l_Lean_ShareCommon_persistentObjectFactory = _init_l_Lean_ShareCommon_persistentObjectFactory();
lean_mark_persistent(l_Lean_ShareCommon_persistentObjectFactory);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_ShareCommon(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_ShareCommon(uint8_t builtin);
lean_object* initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* initialize_Lean_Data_PersistentHashSet(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_ShareCommon(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_ShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_PersistentHashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_ShareCommon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_ShareCommon(builtin);
}
#ifdef __cplusplus
}
#endif
