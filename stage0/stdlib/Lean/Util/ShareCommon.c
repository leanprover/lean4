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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_ShareCommon_StateFactory_mk(lean_object*);
lean_object* lean_state_sharecommon(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(lean_object* v_inst_678_, lean_object* v_keys_679_, lean_object* v_vals_680_, lean_object* v_i_681_, lean_object* v_k_682_){
_start:
{
lean_object* v___x_683_; uint8_t v___x_684_; 
v___x_683_ = lean_array_get_size(v_keys_679_);
v___x_684_ = lean_nat_dec_lt(v_i_681_, v___x_683_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; 
lean_dec(v_k_682_);
lean_dec(v_i_681_);
lean_dec_ref(v_inst_678_);
v___x_685_ = lean_box(0);
return v___x_685_;
}
else
{
lean_object* v_k_x27_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v_k_x27_686_ = lean_array_fget_borrowed(v_keys_679_, v_i_681_);
lean_inc_ref(v_inst_678_);
lean_inc(v_k_x27_686_);
lean_inc(v_k_682_);
v___x_687_ = lean_apply_2(v_inst_678_, v_k_682_, v_k_x27_686_);
v___x_688_ = lean_unbox(v___x_687_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_689_ = lean_unsigned_to_nat(1u);
v___x_690_ = lean_nat_add(v_i_681_, v___x_689_);
lean_dec(v_i_681_);
v_i_681_ = v___x_690_;
goto _start;
}
else
{
lean_object* v___x_692_; lean_object* v___x_693_; 
lean_dec(v_k_682_);
lean_dec_ref(v_inst_678_);
v___x_692_ = lean_array_fget_borrowed(v_vals_680_, v_i_681_);
lean_dec(v_i_681_);
lean_inc(v___x_692_);
v___x_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_693_, 0, v___x_692_);
return v___x_693_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg___boxed(lean_object* v_inst_694_, lean_object* v_keys_695_, lean_object* v_vals_696_, lean_object* v_i_697_, lean_object* v_k_698_){
_start:
{
lean_object* v_res_699_; 
v_res_699_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_694_, v_keys_695_, v_vals_696_, v_i_697_, v_k_698_);
lean_dec_ref(v_vals_696_);
lean_dec_ref(v_keys_695_);
return v_res_699_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(lean_object* v_inst_700_, lean_object* v_x_701_, size_t v_x_702_, lean_object* v_x_703_){
_start:
{
if (lean_ptr_tag(v_x_701_) == 0)
{
lean_object* v_es_704_; lean_object* v___x_705_; size_t v___x_706_; size_t v___x_707_; lean_object* v_j_708_; lean_object* v___x_709_; 
v_es_704_ = lean_ctor_get(v_x_701_, 0);
lean_inc_ref(v_es_704_);
lean_dec_ref_known(v_x_701_, 1);
v___x_705_ = lean_box(2);
v___x_706_ = ((size_t)31ULL);
v___x_707_ = lean_usize_land(v_x_702_, v___x_706_);
v_j_708_ = lean_usize_to_nat(v___x_707_);
v___x_709_ = lean_array_get(v___x_705_, v_es_704_, v_j_708_);
lean_dec(v_j_708_);
lean_dec_ref(v_es_704_);
switch(lean_obj_tag(v___x_709_))
{
case 0:
{
lean_object* v_key_710_; lean_object* v_val_711_; lean_object* v___x_712_; uint8_t v___x_713_; 
v_key_710_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_key_710_);
v_val_711_ = lean_ctor_get(v___x_709_, 1);
lean_inc(v_val_711_);
lean_dec_ref_known(v___x_709_, 2);
v___x_712_ = lean_apply_2(v_inst_700_, v_x_703_, v_key_710_);
v___x_713_ = lean_unbox(v___x_712_);
if (v___x_713_ == 0)
{
lean_object* v___x_714_; 
lean_dec(v_val_711_);
v___x_714_ = lean_box(0);
return v___x_714_;
}
else
{
lean_object* v___x_715_; 
v___x_715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_715_, 0, v_val_711_);
return v___x_715_;
}
}
case 1:
{
lean_object* v_node_716_; size_t v___x_717_; size_t v___x_718_; 
v_node_716_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_node_716_);
lean_dec_ref_known(v___x_709_, 1);
v___x_717_ = ((size_t)5ULL);
v___x_718_ = lean_usize_shift_right(v_x_702_, v___x_717_);
v_x_701_ = v_node_716_;
v_x_702_ = v___x_718_;
goto _start;
}
default: 
{
lean_object* v___x_720_; 
lean_dec(v_x_703_);
lean_dec_ref(v_inst_700_);
v___x_720_ = lean_box(0);
return v___x_720_;
}
}
}
else
{
lean_object* v_ks_721_; lean_object* v_vs_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v_ks_721_ = lean_ctor_get(v_x_701_, 0);
lean_inc_ref(v_ks_721_);
v_vs_722_ = lean_ctor_get(v_x_701_, 1);
lean_inc_ref(v_vs_722_);
lean_dec_ref_known(v_x_701_, 2);
v___x_723_ = lean_unsigned_to_nat(0u);
v___x_724_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_700_, v_ks_721_, v_vs_722_, v___x_723_, v_x_703_);
lean_dec_ref(v_vs_722_);
lean_dec_ref(v_ks_721_);
return v___x_724_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg___boxed(lean_object* v_inst_725_, lean_object* v_x_726_, lean_object* v_x_727_, lean_object* v_x_728_){
_start:
{
size_t v_x_702__boxed_729_; lean_object* v_res_730_; 
v_x_702__boxed_729_ = lean_unbox_usize(v_x_727_);
lean_dec(v_x_727_);
v_res_730_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_725_, v_x_726_, v_x_702__boxed_729_, v_x_728_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(lean_object* v_inst_731_, lean_object* v_inst_732_, lean_object* v_x_733_, lean_object* v_x_734_){
_start:
{
lean_object* v___x_735_; uint64_t v___x_736_; size_t v___x_737_; lean_object* v___x_738_; 
lean_inc(v_x_734_);
v___x_735_ = lean_apply_1(v_inst_732_, v_x_734_);
v___x_736_ = lean_unbox_uint64(v___x_735_);
lean_dec_ref(v___x_735_);
v___x_737_ = lean_uint64_to_usize(v___x_736_);
lean_inc_ref(v_x_733_);
v___x_738_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_731_, v_x_733_, v___x_737_, v_x_734_);
return v___x_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg___boxed(lean_object* v_inst_739_, lean_object* v_inst_740_, lean_object* v_x_741_, lean_object* v_x_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_739_, v_inst_740_, v_x_741_, v_x_742_);
lean_dec_ref(v_x_741_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1(lean_object* v_00_u03b1_744_, lean_object* v_00_u03b2_745_, lean_object* v_inst_746_, lean_object* v_inst_747_, lean_object* v_x_748_, lean_object* v___y_749_){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_746_, v_inst_747_, v_x_748_, v___y_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___boxed(lean_object* v_00_u03b1_751_, lean_object* v_00_u03b2_752_, lean_object* v_inst_753_, lean_object* v_inst_754_, lean_object* v_x_755_, lean_object* v___y_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_Lean_ShareCommon_persistentObjectFactory___elam__1(v_00_u03b1_751_, v_00_u03b2_752_, v_inst_753_, v_inst_754_, v_x_755_, v___y_756_);
lean_dec_ref(v_x_755_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(lean_object* v_inst_758_, lean_object* v_keys_759_, lean_object* v_vals_760_, lean_object* v_i_761_, lean_object* v_k_762_){
_start:
{
lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_763_ = lean_array_get_size(v_keys_759_);
v___x_764_ = lean_nat_dec_lt(v_i_761_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; 
lean_dec(v_k_762_);
lean_dec(v_i_761_);
lean_dec_ref(v_inst_758_);
v___x_765_ = lean_box(0);
return v___x_765_;
}
else
{
lean_object* v_k_x27_766_; lean_object* v___x_767_; uint8_t v___x_768_; 
v_k_x27_766_ = lean_array_fget_borrowed(v_keys_759_, v_i_761_);
lean_inc_ref(v_inst_758_);
lean_inc(v_k_x27_766_);
lean_inc(v_k_762_);
v___x_767_ = lean_apply_2(v_inst_758_, v_k_762_, v_k_x27_766_);
v___x_768_ = lean_unbox(v___x_767_);
if (v___x_768_ == 0)
{
lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_769_ = lean_unsigned_to_nat(1u);
v___x_770_ = lean_nat_add(v_i_761_, v___x_769_);
lean_dec(v_i_761_);
v_i_761_ = v___x_770_;
goto _start;
}
else
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
lean_dec(v_k_762_);
lean_dec_ref(v_inst_758_);
v___x_772_ = lean_array_fget_borrowed(v_vals_760_, v_i_761_);
lean_dec(v_i_761_);
lean_inc(v___x_772_);
lean_inc(v_k_x27_766_);
v___x_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_773_, 0, v_k_x27_766_);
lean_ctor_set(v___x_773_, 1, v___x_772_);
v___x_774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
return v___x_774_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg___boxed(lean_object* v_inst_775_, lean_object* v_keys_776_, lean_object* v_vals_777_, lean_object* v_i_778_, lean_object* v_k_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_775_, v_keys_776_, v_vals_777_, v_i_778_, v_k_779_);
lean_dec_ref(v_vals_777_);
lean_dec_ref(v_keys_776_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(lean_object* v_inst_781_, lean_object* v_x_782_, size_t v_x_783_, lean_object* v_x_784_){
_start:
{
if (lean_ptr_tag(v_x_782_) == 0)
{
lean_object* v_es_785_; lean_object* v___x_786_; size_t v___x_787_; size_t v___x_788_; lean_object* v_j_789_; lean_object* v___x_790_; 
v_es_785_ = lean_ctor_get(v_x_782_, 0);
lean_inc_ref(v_es_785_);
lean_dec_ref_known(v_x_782_, 1);
v___x_786_ = lean_box(2);
v___x_787_ = ((size_t)31ULL);
v___x_788_ = lean_usize_land(v_x_783_, v___x_787_);
v_j_789_ = lean_usize_to_nat(v___x_788_);
v___x_790_ = lean_array_get(v___x_786_, v_es_785_, v_j_789_);
lean_dec(v_j_789_);
lean_dec_ref(v_es_785_);
switch(lean_obj_tag(v___x_790_))
{
case 0:
{
lean_object* v_key_791_; lean_object* v_val_792_; lean_object* v___x_793_; uint8_t v___x_794_; 
v_key_791_ = lean_ctor_get(v___x_790_, 0);
lean_inc_n(v_key_791_, 2);
v_val_792_ = lean_ctor_get(v___x_790_, 1);
lean_inc(v_val_792_);
lean_dec_ref_known(v___x_790_, 2);
v___x_793_ = lean_apply_2(v_inst_781_, v_x_784_, v_key_791_);
v___x_794_ = lean_unbox(v___x_793_);
if (v___x_794_ == 0)
{
lean_object* v___x_795_; 
lean_dec(v_val_792_);
lean_dec(v_key_791_);
v___x_795_ = lean_box(0);
return v___x_795_;
}
else
{
lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_796_, 0, v_key_791_);
lean_ctor_set(v___x_796_, 1, v_val_792_);
v___x_797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_797_, 0, v___x_796_);
return v___x_797_;
}
}
case 1:
{
lean_object* v_node_798_; size_t v___x_799_; size_t v___x_800_; 
v_node_798_ = lean_ctor_get(v___x_790_, 0);
lean_inc(v_node_798_);
lean_dec_ref_known(v___x_790_, 1);
v___x_799_ = ((size_t)5ULL);
v___x_800_ = lean_usize_shift_right(v_x_783_, v___x_799_);
v_x_782_ = v_node_798_;
v_x_783_ = v___x_800_;
goto _start;
}
default: 
{
lean_object* v___x_802_; 
lean_dec(v_x_784_);
lean_dec_ref(v_inst_781_);
v___x_802_ = lean_box(0);
return v___x_802_;
}
}
}
else
{
lean_object* v_ks_803_; lean_object* v_vs_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v_ks_803_ = lean_ctor_get(v_x_782_, 0);
lean_inc_ref(v_ks_803_);
v_vs_804_ = lean_ctor_get(v_x_782_, 1);
lean_inc_ref(v_vs_804_);
lean_dec_ref_known(v_x_782_, 2);
v___x_805_ = lean_unsigned_to_nat(0u);
v___x_806_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_781_, v_ks_803_, v_vs_804_, v___x_805_, v_x_784_);
lean_dec_ref(v_vs_804_);
lean_dec_ref(v_ks_803_);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg___boxed(lean_object* v_inst_807_, lean_object* v_x_808_, lean_object* v_x_809_, lean_object* v_x_810_){
_start:
{
size_t v_x_819__boxed_811_; lean_object* v_res_812_; 
v_x_819__boxed_811_ = lean_unbox_usize(v_x_809_);
lean_dec(v_x_809_);
v_res_812_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_807_, v_x_808_, v_x_819__boxed_811_, v_x_810_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(lean_object* v_inst_813_, lean_object* v_inst_814_, lean_object* v_x_815_, lean_object* v_x_816_){
_start:
{
lean_object* v___x_817_; uint64_t v___x_818_; size_t v___x_819_; lean_object* v___x_820_; 
lean_inc(v_x_816_);
v___x_817_ = lean_apply_1(v_inst_814_, v_x_816_);
v___x_818_ = lean_unbox_uint64(v___x_817_);
lean_dec_ref(v___x_817_);
v___x_819_ = lean_uint64_to_usize(v___x_818_);
lean_inc_ref(v_x_815_);
v___x_820_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_813_, v_x_815_, v___x_819_, v_x_816_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg___boxed(lean_object* v_inst_821_, lean_object* v_inst_822_, lean_object* v_x_823_, lean_object* v_x_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_821_, v_inst_822_, v_x_823_, v_x_824_);
lean_dec_ref(v_x_823_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(lean_object* v_inst_826_, lean_object* v_inst_827_, lean_object* v_x_828_, lean_object* v___y_829_){
_start:
{
lean_object* v___x_830_; 
v___x_830_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_826_, v_inst_827_, v_x_828_, v___y_829_);
if (!lean_is_scalar(v___x_830_))
{
lean_object* v_val_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_840_; 
v_val_832_ = lean_ctor_get(v___x_830_, 0);
v_isSharedCheck_840_ = !lean_is_exclusive(v___x_830_);
if (v_isSharedCheck_840_ == 0)
{
v___x_834_ = v___x_830_;
v_isShared_835_ = v_isSharedCheck_840_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_val_832_);
lean_dec(v___x_830_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_840_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v_fst_836_; lean_object* v___x_838_; 
v_fst_836_ = lean_ctor_get(v_val_832_, 0);
lean_inc(v_fst_836_);
lean_dec(v_val_832_);
if (v_isShared_835_ == 0)
{
lean_ctor_set(v___x_834_, 0, v_fst_836_);
v___x_838_ = v___x_834_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_839_; 
v_reuseFailAlloc_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_839_, 0, v_fst_836_);
v___x_838_ = v_reuseFailAlloc_839_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
return v___x_838_;
}
}
}
else
{
lean_object* v___x_831_; 
v___x_831_ = lean_box(0);
return v___x_831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg___boxed(lean_object* v_inst_841_, lean_object* v_inst_842_, lean_object* v_x_843_, lean_object* v___y_844_){
_start:
{
lean_object* v_res_845_; 
v_res_845_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(v_inst_841_, v_inst_842_, v_x_843_, v___y_844_);
lean_dec_ref(v_x_843_);
return v_res_845_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4(lean_object* v_00_u03b1_846_, lean_object* v_inst_847_, lean_object* v_inst_848_, lean_object* v_x_849_, lean_object* v___y_850_){
_start:
{
lean_object* v___x_851_; 
v___x_851_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(v_inst_847_, v_inst_848_, v_x_849_, v___y_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___boxed(lean_object* v_00_u03b1_852_, lean_object* v_inst_853_, lean_object* v_inst_854_, lean_object* v_x_855_, lean_object* v___y_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4(v_00_u03b1_852_, v_inst_853_, v_inst_854_, v_x_855_, v___y_856_);
lean_dec_ref(v_x_855_);
return v_res_857_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_858_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; 
v___x_859_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0);
v___x_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg(){
_start:
{
lean_object* v___x_862_; 
v___x_862_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1);
return v___x_862_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___boxed(lean_object* v___dummy_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg();
return v_res_864_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0(void){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg();
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0(lean_object* v_00_u03b1_866_, lean_object* v_00_u03b2_867_, lean_object* v_inst_868_, lean_object* v_inst_869_, lean_object* v_x_870_){
_start:
{
lean_object* v___x_871_; 
v___x_871_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___boxed(lean_object* v_00_u03b1_872_, lean_object* v_00_u03b2_873_, lean_object* v_inst_874_, lean_object* v_inst_875_, lean_object* v_x_876_){
_start:
{
lean_object* v_res_877_; 
v_res_877_ = l_Lean_ShareCommon_persistentObjectFactory___elam__0(v_00_u03b1_872_, v_00_u03b2_873_, v_inst_874_, v_inst_875_, v_x_876_);
lean_dec(v_x_876_);
lean_dec_ref(v_inst_875_);
lean_dec_ref(v_inst_874_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3(lean_object* v_00_u03b1_878_, lean_object* v_inst_879_, lean_object* v_inst_880_, lean_object* v_x_881_){
_start:
{
lean_object* v___x_882_; 
v___x_882_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___boxed(lean_object* v_00_u03b1_883_, lean_object* v_inst_884_, lean_object* v_inst_885_, lean_object* v_x_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_Lean_ShareCommon_persistentObjectFactory___elam__3(v_00_u03b1_883_, v_inst_884_, v_inst_885_, v_x_886_);
lean_dec(v_x_886_);
lean_dec_ref(v_inst_885_);
lean_dec_ref(v_inst_884_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(lean_object* v_inst_888_, lean_object* v_x_889_, lean_object* v_x_890_, lean_object* v_x_891_, lean_object* v_x_892_){
_start:
{
lean_object* v_ks_893_; lean_object* v_vs_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_919_; 
v_ks_893_ = lean_ctor_get(v_x_889_, 0);
v_vs_894_ = lean_ctor_get(v_x_889_, 1);
v_isSharedCheck_919_ = !lean_is_exclusive(v_x_889_);
if (v_isSharedCheck_919_ == 0)
{
v___x_896_ = v_x_889_;
v_isShared_897_ = v_isSharedCheck_919_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_vs_894_);
lean_inc(v_ks_893_);
lean_dec(v_x_889_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_919_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_898_; uint8_t v___x_899_; 
v___x_898_ = lean_array_get_size(v_ks_893_);
v___x_899_ = lean_nat_dec_lt(v_x_890_, v___x_898_);
if (v___x_899_ == 0)
{
lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_903_; 
lean_dec(v_x_890_);
lean_dec_ref(v_inst_888_);
v___x_900_ = lean_array_push(v_ks_893_, v_x_891_);
v___x_901_ = lean_array_push(v_vs_894_, v_x_892_);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 1, v___x_901_);
lean_ctor_set(v___x_896_, 0, v___x_900_);
v___x_903_ = v___x_896_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_904_; 
v_reuseFailAlloc_904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_904_, 0, v___x_900_);
lean_ctor_set(v_reuseFailAlloc_904_, 1, v___x_901_);
v___x_903_ = v_reuseFailAlloc_904_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
return v___x_903_;
}
}
else
{
lean_object* v_k_x27_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v_k_x27_905_ = lean_array_fget_borrowed(v_ks_893_, v_x_890_);
lean_inc_ref(v_inst_888_);
lean_inc(v_k_x27_905_);
lean_inc(v_x_891_);
v___x_906_ = lean_apply_2(v_inst_888_, v_x_891_, v_k_x27_905_);
v___x_907_ = lean_unbox(v___x_906_);
if (v___x_907_ == 0)
{
lean_object* v___x_909_; 
if (v_isShared_897_ == 0)
{
v___x_909_ = v___x_896_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_913_; 
v_reuseFailAlloc_913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_913_, 0, v_ks_893_);
lean_ctor_set(v_reuseFailAlloc_913_, 1, v_vs_894_);
v___x_909_ = v_reuseFailAlloc_913_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_910_ = lean_unsigned_to_nat(1u);
v___x_911_ = lean_nat_add(v_x_890_, v___x_910_);
lean_dec(v_x_890_);
v_x_889_ = v___x_909_;
v_x_890_ = v___x_911_;
goto _start;
}
}
else
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_917_; 
lean_dec_ref(v_inst_888_);
v___x_914_ = lean_array_fset(v_ks_893_, v_x_890_, v_x_891_);
v___x_915_ = lean_array_fset(v_vs_894_, v_x_890_, v_x_892_);
lean_dec(v_x_890_);
if (v_isShared_897_ == 0)
{
lean_ctor_set(v___x_896_, 1, v___x_915_);
lean_ctor_set(v___x_896_, 0, v___x_914_);
v___x_917_ = v___x_896_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___x_914_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v___x_915_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(lean_object* v_inst_920_, lean_object* v_n_921_, lean_object* v_k_922_, lean_object* v_v_923_){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = lean_unsigned_to_nat(0u);
v___x_925_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(v_inst_920_, v_n_921_, v___x_924_, v_k_922_, v_v_923_);
return v___x_925_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_926_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(lean_object* v_inst_927_, lean_object* v_inst_928_, lean_object* v_x_929_, size_t v_x_930_, size_t v_x_931_, lean_object* v_x_932_, lean_object* v_x_933_){
_start:
{
if (lean_ptr_tag(v_x_929_) == 0)
{
lean_object* v_es_934_; size_t v___x_935_; size_t v___x_936_; lean_object* v_j_937_; lean_object* v___x_938_; uint8_t v___x_939_; 
v_es_934_ = lean_ctor_get(v_x_929_, 0);
v___x_935_ = ((size_t)31ULL);
v___x_936_ = lean_usize_land(v_x_930_, v___x_935_);
v_j_937_ = lean_usize_to_nat(v___x_936_);
v___x_938_ = lean_array_get_size(v_es_934_);
v___x_939_ = lean_nat_dec_lt(v_j_937_, v___x_938_);
if (v___x_939_ == 0)
{
lean_dec(v_j_937_);
lean_dec(v_x_933_);
lean_dec(v_x_932_);
lean_dec_ref(v_inst_928_);
lean_dec_ref(v_inst_927_);
return v_x_929_;
}
else
{
lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_980_; 
lean_inc_ref(v_es_934_);
v_isSharedCheck_980_ = !lean_is_exclusive(v_x_929_);
if (v_isSharedCheck_980_ == 0)
{
lean_object* v_unused_981_; 
v_unused_981_ = lean_ctor_get(v_x_929_, 0);
lean_dec(v_unused_981_);
v___x_941_ = v_x_929_;
v_isShared_942_ = v_isSharedCheck_980_;
goto v_resetjp_940_;
}
else
{
lean_dec(v_x_929_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_980_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v_xs_943_; lean_object* v_v_944_; lean_object* v___x_945_; lean_object* v_xs_x27_946_; lean_object* v___y_948_; 
v_xs_943_ = lean_ensure_exclusive_array(v_es_934_);
v_v_944_ = lean_array_fget_borrowed(v_xs_943_, v_j_937_);
v___x_945_ = lean_box(0);
v_xs_x27_946_ = lean_array_fset_exclusive_no_dec(v_xs_943_, v_j_937_, v___x_945_);
switch(lean_obj_tag(v_v_944_))
{
case 0:
{
lean_object* v_key_953_; lean_object* v_val_954_; lean_object* v___x_956_; uint8_t v_isShared_957_; uint8_t v_isSharedCheck_965_; 
lean_dec_ref(v_inst_928_);
v_key_953_ = lean_ctor_get(v_v_944_, 0);
v_val_954_ = lean_ctor_get(v_v_944_, 1);
v_isSharedCheck_965_ = !lean_is_exclusive(v_v_944_);
if (v_isSharedCheck_965_ == 0)
{
v___x_956_ = v_v_944_;
v_isShared_957_ = v_isSharedCheck_965_;
goto v_resetjp_955_;
}
else
{
lean_inc(v_val_954_);
lean_inc(v_key_953_);
lean_dec(v_v_944_);
v___x_956_ = lean_box(0);
v_isShared_957_ = v_isSharedCheck_965_;
goto v_resetjp_955_;
}
v_resetjp_955_:
{
lean_object* v___x_958_; uint8_t v___x_959_; 
lean_inc(v_key_953_);
lean_inc(v_x_932_);
v___x_958_ = lean_apply_2(v_inst_927_, v_x_932_, v_key_953_);
v___x_959_ = lean_unbox(v___x_958_);
if (v___x_959_ == 0)
{
lean_object* v___x_960_; lean_object* v___x_961_; 
lean_del_object(v___x_956_);
v___x_960_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_953_, v_val_954_, v_x_932_, v_x_933_);
v___x_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_961_, 0, v___x_960_);
v___y_948_ = v___x_961_;
goto v___jp_947_;
}
else
{
lean_object* v___x_963_; 
lean_dec(v_val_954_);
lean_dec(v_key_953_);
if (v_isShared_957_ == 0)
{
lean_ctor_set(v___x_956_, 1, v_x_933_);
lean_ctor_set(v___x_956_, 0, v_x_932_);
v___x_963_ = v___x_956_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_x_932_);
lean_ctor_set(v_reuseFailAlloc_964_, 1, v_x_933_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
v___y_948_ = v___x_963_;
goto v___jp_947_;
}
}
}
}
case 1:
{
lean_object* v_node_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_978_; 
v_node_966_ = lean_ctor_get(v_v_944_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v_v_944_);
if (v_isSharedCheck_978_ == 0)
{
v___x_968_ = v_v_944_;
v_isShared_969_ = v_isSharedCheck_978_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_node_966_);
lean_dec(v_v_944_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_978_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
size_t v___x_970_; size_t v___x_971_; size_t v___x_972_; size_t v___x_973_; lean_object* v___x_974_; lean_object* v___x_976_; 
v___x_970_ = ((size_t)5ULL);
v___x_971_ = lean_usize_shift_right(v_x_930_, v___x_970_);
v___x_972_ = ((size_t)1ULL);
v___x_973_ = lean_usize_add(v_x_931_, v___x_972_);
v___x_974_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_927_, v_inst_928_, v_node_966_, v___x_971_, v___x_973_, v_x_932_, v_x_933_);
if (v_isShared_969_ == 0)
{
lean_ctor_set(v___x_968_, 0, v___x_974_);
v___x_976_ = v___x_968_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v___x_974_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
v___y_948_ = v___x_976_;
goto v___jp_947_;
}
}
}
default: 
{
lean_object* v___x_979_; 
lean_dec_ref(v_inst_928_);
lean_dec_ref(v_inst_927_);
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v_x_932_);
lean_ctor_set(v___x_979_, 1, v_x_933_);
v___y_948_ = v___x_979_;
goto v___jp_947_;
}
}
v___jp_947_:
{
lean_object* v___x_949_; lean_object* v___x_951_; 
v___x_949_ = lean_array_fset(v_xs_x27_946_, v_j_937_, v___y_948_);
lean_dec(v_j_937_);
if (v_isShared_942_ == 0)
{
lean_ctor_set(v___x_941_, 0, v___x_949_);
v___x_951_ = v___x_941_;
goto v_reusejp_950_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v___x_949_);
v___x_951_ = v_reuseFailAlloc_952_;
goto v_reusejp_950_;
}
v_reusejp_950_:
{
return v___x_951_;
}
}
}
}
}
else
{
lean_object* v_ks_982_; lean_object* v_vs_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_1001_; 
v_ks_982_ = lean_ctor_get(v_x_929_, 0);
v_vs_983_ = lean_ctor_get(v_x_929_, 1);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_x_929_);
if (v_isSharedCheck_1001_ == 0)
{
v___x_985_ = v_x_929_;
v_isShared_986_ = v_isSharedCheck_1001_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_vs_983_);
lean_inc(v_ks_982_);
lean_dec(v_x_929_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_1001_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v___x_988_; 
if (v_isShared_986_ == 0)
{
v___x_988_ = v___x_985_;
goto v_reusejp_987_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_ks_982_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v_vs_983_);
v___x_988_ = v_reuseFailAlloc_1000_;
goto v_reusejp_987_;
}
v_reusejp_987_:
{
lean_object* v_newNode_989_; size_t v___x_990_; uint8_t v___x_991_; 
lean_inc_ref(v_inst_927_);
v_newNode_989_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(v_inst_927_, v___x_988_, v_x_932_, v_x_933_);
v___x_990_ = ((size_t)7ULL);
v___x_991_ = lean_usize_dec_le(v___x_990_, v_x_931_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___x_994_; 
v___x_992_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_989_);
v___x_993_ = lean_unsigned_to_nat(4u);
v___x_994_ = lean_nat_dec_lt(v___x_992_, v___x_993_);
lean_dec(v___x_992_);
if (v___x_994_ == 0)
{
lean_object* v_ks_995_; lean_object* v_vs_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; 
v_ks_995_ = lean_ctor_get(v_newNode_989_, 0);
lean_inc_ref(v_ks_995_);
v_vs_996_ = lean_ctor_get(v_newNode_989_, 1);
lean_inc_ref(v_vs_996_);
lean_dec_ref(v_newNode_989_);
v___x_997_ = lean_unsigned_to_nat(0u);
v___x_998_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0);
v___x_999_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_927_, v_inst_928_, v_x_931_, v_ks_995_, v_vs_996_, v___x_997_, v___x_998_);
lean_dec_ref(v_vs_996_);
lean_dec_ref(v_ks_995_);
return v___x_999_;
}
else
{
lean_dec_ref(v_inst_928_);
lean_dec_ref(v_inst_927_);
return v_newNode_989_;
}
}
else
{
lean_dec_ref(v_inst_928_);
lean_dec_ref(v_inst_927_);
return v_newNode_989_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(lean_object* v_inst_1002_, lean_object* v_inst_1003_, size_t v_depth_1004_, lean_object* v_keys_1005_, lean_object* v_vals_1006_, lean_object* v_i_1007_, lean_object* v_entries_1008_){
_start:
{
lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1009_ = lean_array_get_size(v_keys_1005_);
v___x_1010_ = lean_nat_dec_lt(v_i_1007_, v___x_1009_);
if (v___x_1010_ == 0)
{
lean_dec(v_i_1007_);
lean_dec_ref(v_inst_1003_);
lean_dec_ref(v_inst_1002_);
return v_entries_1008_;
}
else
{
lean_object* v_k_1011_; lean_object* v_v_1012_; lean_object* v___x_1013_; uint64_t v___x_1014_; size_t v_h_1015_; size_t v___x_1016_; lean_object* v___x_1017_; size_t v___x_1018_; size_t v___x_1019_; size_t v___x_1020_; size_t v_h_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v_k_1011_ = lean_array_fget_borrowed(v_keys_1005_, v_i_1007_);
v_v_1012_ = lean_array_fget_borrowed(v_vals_1006_, v_i_1007_);
lean_inc_ref_n(v_inst_1003_, 2);
lean_inc_n(v_k_1011_, 2);
v___x_1013_ = lean_apply_1(v_inst_1003_, v_k_1011_);
v___x_1014_ = lean_unbox_uint64(v___x_1013_);
lean_dec_ref(v___x_1013_);
v_h_1015_ = lean_uint64_to_usize(v___x_1014_);
v___x_1016_ = ((size_t)5ULL);
v___x_1017_ = lean_unsigned_to_nat(1u);
v___x_1018_ = ((size_t)1ULL);
v___x_1019_ = lean_usize_sub(v_depth_1004_, v___x_1018_);
v___x_1020_ = lean_usize_mul(v___x_1016_, v___x_1019_);
v_h_1021_ = lean_usize_shift_right(v_h_1015_, v___x_1020_);
v___x_1022_ = lean_nat_add(v_i_1007_, v___x_1017_);
lean_dec(v_i_1007_);
lean_inc(v_v_1012_);
lean_inc_ref(v_inst_1002_);
v___x_1023_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1002_, v_inst_1003_, v_entries_1008_, v_h_1021_, v_depth_1004_, v_k_1011_, v_v_1012_);
v_i_1007_ = v___x_1022_;
v_entries_1008_ = v___x_1023_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg___boxed(lean_object* v_inst_1025_, lean_object* v_inst_1026_, lean_object* v_depth_1027_, lean_object* v_keys_1028_, lean_object* v_vals_1029_, lean_object* v_i_1030_, lean_object* v_entries_1031_){
_start:
{
size_t v_depth_boxed_1032_; lean_object* v_res_1033_; 
v_depth_boxed_1032_ = lean_unbox_usize(v_depth_1027_);
lean_dec(v_depth_1027_);
v_res_1033_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_1025_, v_inst_1026_, v_depth_boxed_1032_, v_keys_1028_, v_vals_1029_, v_i_1030_, v_entries_1031_);
lean_dec_ref(v_vals_1029_);
lean_dec_ref(v_keys_1028_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___boxed(lean_object* v_inst_1034_, lean_object* v_inst_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_, lean_object* v_x_1039_, lean_object* v_x_1040_){
_start:
{
size_t v_x_1076__boxed_1041_; size_t v_x_1077__boxed_1042_; lean_object* v_res_1043_; 
v_x_1076__boxed_1041_ = lean_unbox_usize(v_x_1037_);
lean_dec(v_x_1037_);
v_x_1077__boxed_1042_ = lean_unbox_usize(v_x_1038_);
lean_dec(v_x_1038_);
v_res_1043_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1034_, v_inst_1035_, v_x_1036_, v_x_1076__boxed_1041_, v_x_1077__boxed_1042_, v_x_1039_, v_x_1040_);
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(lean_object* v_inst_1044_, lean_object* v_inst_1045_, lean_object* v_x_1046_, lean_object* v_x_1047_, lean_object* v_x_1048_){
_start:
{
lean_object* v___x_1049_; uint64_t v___x_1050_; size_t v___x_1051_; size_t v___x_1052_; lean_object* v___x_1053_; 
lean_inc_ref(v_inst_1045_);
lean_inc(v_x_1047_);
v___x_1049_ = lean_apply_1(v_inst_1045_, v_x_1047_);
v___x_1050_ = lean_unbox_uint64(v___x_1049_);
lean_dec_ref(v___x_1049_);
v___x_1051_ = lean_uint64_to_usize(v___x_1050_);
v___x_1052_ = ((size_t)1ULL);
v___x_1053_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1044_, v_inst_1045_, v_x_1046_, v___x_1051_, v___x_1052_, v_x_1047_, v_x_1048_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2(lean_object* v_00_u03b1_1054_, lean_object* v_00_u03b2_1055_, lean_object* v_inst_1056_, lean_object* v_inst_1057_, lean_object* v_x_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v___x_1061_; 
v___x_1061_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1056_, v_inst_1057_, v_x_1058_, v___y_1059_, v___y_1060_);
return v___x_1061_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5___redArg(lean_object* v_inst_1062_, lean_object* v_inst_1063_, lean_object* v_x_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1066_ = lean_box(0);
v___x_1067_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1062_, v_inst_1063_, v_x_1064_, v___y_1065_, v___x_1066_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5(lean_object* v_00_u03b1_1068_, lean_object* v_inst_1069_, lean_object* v_inst_1070_, lean_object* v_x_1071_, lean_object* v___y_1072_){
_start:
{
lean_object* v___x_1073_; 
v___x_1073_ = l_Lean_ShareCommon_persistentObjectFactory___elam__5___redArg(v_inst_1069_, v_inst_1070_, v_x_1071_, v___y_1072_);
return v___x_1073_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory___closed__7(void){
_start:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1087_ = ((lean_object*)(l_Lean_ShareCommon_persistentObjectFactory___closed__6));
v___x_1088_ = l_ShareCommon_StateFactory_mk(v___x_1087_);
return v___x_1088_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory(void){
_start:
{
lean_object* v___x_1089_; 
v___x_1089_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___closed__7, &l_Lean_ShareCommon_persistentObjectFactory___closed__7_once, _init_l_Lean_ShareCommon_persistentObjectFactory___closed__7);
return v___x_1089_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0(lean_object* v_00_u03b1_1090_, lean_object* v_inst_1091_, lean_object* v_inst_1092_, lean_object* v_00_u03b2_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___boxed(lean_object* v_00_u03b1_1095_, lean_object* v_inst_1096_, lean_object* v_inst_1097_, lean_object* v_00_u03b2_1098_){
_start:
{
lean_object* v_res_1099_; 
v_res_1099_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0(v_00_u03b1_1095_, v_inst_1096_, v_inst_1097_, v_00_u03b2_1098_);
lean_dec_ref(v_inst_1097_);
lean_dec_ref(v_inst_1096_);
return v_res_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg(lean_object* v_inst_1100_, lean_object* v_inst_1101_){
_start:
{
lean_object* v___x_1102_; 
v___x_1102_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg___boxed(lean_object* v_inst_1103_, lean_object* v_inst_1104_){
_start:
{
lean_object* v_res_1105_; 
v_res_1105_ = l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg(v_inst_1103_, v_inst_1104_);
lean_dec_ref(v_inst_1104_);
lean_dec_ref(v_inst_1103_);
return v_res_1105_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg(lean_object* v_inst_1106_, lean_object* v_inst_1107_, lean_object* v_x_1108_, lean_object* v___y_1109_){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_1106_, v_inst_1107_, v_x_1108_, v___y_1109_);
return v___x_1110_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg___boxed(lean_object* v_inst_1111_, lean_object* v_inst_1112_, lean_object* v_x_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v_res_1115_; 
v_res_1115_ = l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg(v_inst_1111_, v_inst_1112_, v_x_1113_, v___y_1114_);
lean_dec_ref(v_x_1113_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2___redArg(lean_object* v_inst_1116_, lean_object* v_inst_1117_, lean_object* v_x_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___x_1121_; 
v___x_1121_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1116_, v_inst_1117_, v_x_1118_, v___y_1119_, v___y_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg(lean_object* v_inst_1122_, lean_object* v_inst_1123_){
_start:
{
lean_object* v___x_1124_; 
v___x_1124_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg___boxed(lean_object* v_inst_1125_, lean_object* v_inst_1126_){
_start:
{
lean_object* v_res_1127_; 
v_res_1127_ = l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg(v_inst_1125_, v_inst_1126_);
lean_dec_ref(v_inst_1126_);
lean_dec_ref(v_inst_1125_);
return v_res_1127_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2(lean_object* v_00_u03b1_1128_, lean_object* v_inst_1129_, lean_object* v_inst_1130_, lean_object* v_00_u03b2_1131_, lean_object* v_x_1132_, lean_object* v_x_1133_){
_start:
{
lean_object* v___x_1134_; 
v___x_1134_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_1129_, v_inst_1130_, v_x_1132_, v_x_1133_);
return v___x_1134_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___boxed(lean_object* v_00_u03b1_1135_, lean_object* v_inst_1136_, lean_object* v_inst_1137_, lean_object* v_00_u03b2_1138_, lean_object* v_x_1139_, lean_object* v_x_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2(v_00_u03b1_1135_, v_inst_1136_, v_inst_1137_, v_00_u03b2_1138_, v_x_1139_, v_x_1140_);
lean_dec_ref(v_x_1139_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4(lean_object* v_00_u03b1_1142_, lean_object* v_inst_1143_, lean_object* v_inst_1144_, lean_object* v_00_u03b2_1145_, lean_object* v_x_1146_, lean_object* v_x_1147_, lean_object* v_x_1148_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1143_, v_inst_1144_, v_x_1146_, v_x_1147_, v_x_1148_);
return v___x_1149_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7(lean_object* v_00_u03b1_1150_, lean_object* v_inst_1151_, lean_object* v_inst_1152_, lean_object* v_00_u03b2_1153_, lean_object* v_x_1154_, lean_object* v_x_1155_){
_start:
{
lean_object* v___x_1156_; 
v___x_1156_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_1151_, v_inst_1152_, v_x_1154_, v_x_1155_);
return v___x_1156_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___boxed(lean_object* v_00_u03b1_1157_, lean_object* v_inst_1158_, lean_object* v_inst_1159_, lean_object* v_00_u03b2_1160_, lean_object* v_x_1161_, lean_object* v_x_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7(v_00_u03b1_1157_, v_inst_1158_, v_inst_1159_, v_00_u03b2_1160_, v_x_1161_, v_x_1162_);
lean_dec_ref(v_x_1161_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3(lean_object* v_00_u03b1_1164_, lean_object* v_inst_1165_, lean_object* v_00_u03b2_1166_, lean_object* v_x_1167_, size_t v_x_1168_, lean_object* v_x_1169_){
_start:
{
lean_object* v___x_1170_; 
lean_inc_ref(v_x_1167_);
v___x_1170_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_1165_, v_x_1167_, v_x_1168_, v_x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1171_, lean_object* v_inst_1172_, lean_object* v_00_u03b2_1173_, lean_object* v_x_1174_, lean_object* v_x_1175_, lean_object* v_x_1176_){
_start:
{
size_t v_x_1455__boxed_1177_; lean_object* v_res_1178_; 
v_x_1455__boxed_1177_ = lean_unbox_usize(v_x_1175_);
lean_dec(v_x_1175_);
v_res_1178_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3(v_00_u03b1_1171_, v_inst_1172_, v_00_u03b2_1173_, v_x_1174_, v_x_1455__boxed_1177_, v_x_1176_);
lean_dec_ref(v_x_1174_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6(lean_object* v_00_u03b1_1179_, lean_object* v_inst_1180_, lean_object* v_inst_1181_, lean_object* v_00_u03b2_1182_, lean_object* v_x_1183_, size_t v_x_1184_, size_t v_x_1185_, lean_object* v_x_1186_, lean_object* v_x_1187_){
_start:
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1180_, v_inst_1181_, v_x_1183_, v_x_1184_, v_x_1185_, v_x_1186_, v_x_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1189_, lean_object* v_inst_1190_, lean_object* v_inst_1191_, lean_object* v_00_u03b2_1192_, lean_object* v_x_1193_, lean_object* v_x_1194_, lean_object* v_x_1195_, lean_object* v_x_1196_, lean_object* v_x_1197_){
_start:
{
size_t v_x_1473__boxed_1198_; size_t v_x_1474__boxed_1199_; lean_object* v_res_1200_; 
v_x_1473__boxed_1198_ = lean_unbox_usize(v_x_1194_);
lean_dec(v_x_1194_);
v_x_1474__boxed_1199_ = lean_unbox_usize(v_x_1195_);
lean_dec(v_x_1195_);
v_res_1200_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6(v_00_u03b1_1189_, v_inst_1190_, v_inst_1191_, v_00_u03b2_1192_, v_x_1193_, v_x_1473__boxed_1198_, v_x_1474__boxed_1199_, v_x_1196_, v_x_1197_);
return v_res_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10(lean_object* v_00_u03b1_1201_, lean_object* v_inst_1202_, lean_object* v_00_u03b2_1203_, lean_object* v_x_1204_, size_t v_x_1205_, lean_object* v_x_1206_){
_start:
{
lean_object* v___x_1207_; 
lean_inc_ref(v_x_1204_);
v___x_1207_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_1202_, v_x_1204_, v_x_1205_, v_x_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1208_, lean_object* v_inst_1209_, lean_object* v_00_u03b2_1210_, lean_object* v_x_1211_, lean_object* v_x_1212_, lean_object* v_x_1213_){
_start:
{
size_t v_x_1498__boxed_1214_; lean_object* v_res_1215_; 
v_x_1498__boxed_1214_ = lean_unbox_usize(v_x_1212_);
lean_dec(v_x_1212_);
v_res_1215_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10(v_00_u03b1_1208_, v_inst_1209_, v_00_u03b2_1210_, v_x_1211_, v_x_1498__boxed_1214_, v_x_1213_);
lean_dec_ref(v_x_1211_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(lean_object* v_00_u03b1_1216_, lean_object* v_inst_1217_, lean_object* v_00_u03b2_1218_, lean_object* v_keys_1219_, lean_object* v_vals_1220_, lean_object* v_heq_1221_, lean_object* v_i_1222_, lean_object* v_k_1223_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_1217_, v_keys_1219_, v_vals_1220_, v_i_1222_, v_k_1223_);
return v___x_1224_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___boxed(lean_object* v_00_u03b1_1225_, lean_object* v_inst_1226_, lean_object* v_00_u03b2_1227_, lean_object* v_keys_1228_, lean_object* v_vals_1229_, lean_object* v_heq_1230_, lean_object* v_i_1231_, lean_object* v_k_1232_){
_start:
{
lean_object* v_res_1233_; 
v_res_1233_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(v_00_u03b1_1225_, v_inst_1226_, v_00_u03b2_1227_, v_keys_1228_, v_vals_1229_, v_heq_1230_, v_i_1231_, v_k_1232_);
lean_dec_ref(v_vals_1229_);
lean_dec_ref(v_keys_1228_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11(lean_object* v_00_u03b1_1234_, lean_object* v_inst_1235_, lean_object* v_00_u03b2_1236_, lean_object* v_n_1237_, lean_object* v_k_1238_, lean_object* v_v_1239_){
_start:
{
lean_object* v___x_1240_; 
v___x_1240_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(v_inst_1235_, v_n_1237_, v_k_1238_, v_v_1239_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(lean_object* v_00_u03b1_1241_, lean_object* v_inst_1242_, lean_object* v_inst_1243_, lean_object* v_00_u03b2_1244_, size_t v_depth_1245_, lean_object* v_keys_1246_, lean_object* v_vals_1247_, lean_object* v_heq_1248_, lean_object* v_i_1249_, lean_object* v_entries_1250_){
_start:
{
lean_object* v___x_1251_; 
v___x_1251_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_1242_, v_inst_1243_, v_depth_1245_, v_keys_1246_, v_vals_1247_, v_i_1249_, v_entries_1250_);
return v___x_1251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___boxed(lean_object* v_00_u03b1_1252_, lean_object* v_inst_1253_, lean_object* v_inst_1254_, lean_object* v_00_u03b2_1255_, lean_object* v_depth_1256_, lean_object* v_keys_1257_, lean_object* v_vals_1258_, lean_object* v_heq_1259_, lean_object* v_i_1260_, lean_object* v_entries_1261_){
_start:
{
size_t v_depth_boxed_1262_; lean_object* v_res_1263_; 
v_depth_boxed_1262_ = lean_unbox_usize(v_depth_1256_);
lean_dec(v_depth_1256_);
v_res_1263_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(v_00_u03b1_1252_, v_inst_1253_, v_inst_1254_, v_00_u03b2_1255_, v_depth_boxed_1262_, v_keys_1257_, v_vals_1258_, v_heq_1259_, v_i_1260_, v_entries_1261_);
lean_dec_ref(v_vals_1258_);
lean_dec_ref(v_keys_1257_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(lean_object* v_00_u03b1_1264_, lean_object* v_inst_1265_, lean_object* v_00_u03b2_1266_, lean_object* v_keys_1267_, lean_object* v_vals_1268_, lean_object* v_heq_1269_, lean_object* v_i_1270_, lean_object* v_k_1271_){
_start:
{
lean_object* v___x_1272_; 
v___x_1272_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_1265_, v_keys_1267_, v_vals_1268_, v_i_1270_, v_k_1271_);
return v___x_1272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___boxed(lean_object* v_00_u03b1_1273_, lean_object* v_inst_1274_, lean_object* v_00_u03b2_1275_, lean_object* v_keys_1276_, lean_object* v_vals_1277_, lean_object* v_heq_1278_, lean_object* v_i_1279_, lean_object* v_k_1280_){
_start:
{
lean_object* v_res_1281_; 
v_res_1281_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(v_00_u03b1_1273_, v_inst_1274_, v_00_u03b2_1275_, v_keys_1276_, v_vals_1277_, v_heq_1278_, v_i_1279_, v_k_1280_);
lean_dec_ref(v_vals_1277_);
lean_dec_ref(v_keys_1276_);
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13(lean_object* v_00_u03b1_1282_, lean_object* v_inst_1283_, lean_object* v_00_u03b2_1284_, lean_object* v_x_1285_, lean_object* v_x_1286_, lean_object* v_x_1287_, lean_object* v_x_1288_){
_start:
{
lean_object* v___x_1289_; 
v___x_1289_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(v_inst_1283_, v_x_1285_, v_x_1286_, v_x_1287_, v_x_1288_);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(lean_object* v_inst_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v_toApplicative_1293_; lean_object* v_toPure_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v_toApplicative_1293_ = lean_ctor_get(v_inst_1290_, 0);
lean_inc_ref(v_toApplicative_1293_);
lean_dec_ref(v_inst_1290_);
v_toPure_1294_ = lean_ctor_get(v_toApplicative_1293_, 1);
lean_inc(v_toPure_1294_);
lean_dec_ref(v_toApplicative_1293_);
v___x_1295_ = l_Lean_ShareCommon_objectFactory;
v___x_1296_ = lean_state_sharecommon(v___x_1295_, v_a_1292_, v_a_1291_);
v___x_1297_ = lean_apply_2(v_toPure_1294_, lean_box(0), v___x_1296_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon(lean_object* v_m_1298_, lean_object* v_00_u03b1_1299_, lean_object* v_inst_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_){
_start:
{
lean_object* v___x_1303_; 
v___x_1303_ = l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(v_inst_1300_, v_a_1301_, v_a_1302_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(lean_object* v_inst_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_){
_start:
{
lean_object* v_toApplicative_1307_; lean_object* v_toPure_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v_toApplicative_1307_ = lean_ctor_get(v_inst_1304_, 0);
lean_inc_ref(v_toApplicative_1307_);
lean_dec_ref(v_inst_1304_);
v_toPure_1308_ = lean_ctor_get(v_toApplicative_1307_, 1);
lean_inc(v_toPure_1308_);
lean_dec_ref(v_toApplicative_1307_);
v___x_1309_ = l_Lean_ShareCommon_persistentObjectFactory;
v___x_1310_ = lean_state_sharecommon(v___x_1309_, v_a_1306_, v_a_1305_);
v___x_1311_ = lean_apply_2(v_toPure_1308_, lean_box(0), v___x_1310_);
return v___x_1311_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon(lean_object* v_m_1312_, lean_object* v_00_u03b1_1313_, lean_object* v_inst_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v___x_1317_; 
v___x_1317_ = l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(v_inst_1314_, v_a_1315_, v_a_1316_);
return v___x_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0(lean_object* v_inst_1318_, lean_object* v_00_u03b1_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v___x_1322_; 
v___x_1322_ = l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(v_inst_1318_, v___y_1320_, v___y_1321_);
return v___x_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg(lean_object* v_inst_1323_){
_start:
{
lean_object* v___f_1324_; 
v___f_1324_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1324_, 0, v_inst_1323_);
return v___f_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon(lean_object* v_m_1325_, lean_object* v_inst_1326_){
_start:
{
lean_object* v___f_1327_; 
v___f_1327_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1327_, 0, v_inst_1326_);
return v___f_1327_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0(lean_object* v_inst_1328_, lean_object* v_00_u03b1_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(v_inst_1328_, v___y_1330_, v___y_1331_);
return v___x_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg(lean_object* v_inst_1333_){
_start:
{
lean_object* v___f_1334_; 
v___f_1334_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1334_, 0, v_inst_1333_);
return v___f_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon(lean_object* v_m_1335_, lean_object* v_inst_1336_){
_start:
{
lean_object* v___f_1337_; 
v___f_1337_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1337_, 0, v_inst_1336_);
return v___f_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0(lean_object* v_x_1338_){
_start:
{
lean_object* v_fst_1339_; 
v_fst_1339_ = lean_ctor_get(v_x_1338_, 0);
lean_inc(v_fst_1339_);
return v_fst_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0___boxed(lean_object* v_x_1340_){
_start:
{
lean_object* v_res_1341_; 
v_res_1341_ = l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0(v_x_1340_);
lean_dec_ref(v_x_1340_);
return v_res_1341_;
}
}
static lean_object* _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1343_ = l_Lean_ShareCommon_objectFactory;
v___x_1344_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_1343_);
return v___x_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg(lean_object* v_inst_1345_, lean_object* v_x_1346_){
_start:
{
lean_object* v_toApplicative_1347_; lean_object* v_toFunctor_1348_; lean_object* v_map_1349_; lean_object* v___f_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v_toApplicative_1347_ = lean_ctor_get(v_inst_1345_, 0);
lean_inc_ref(v_toApplicative_1347_);
lean_dec_ref(v_inst_1345_);
v_toFunctor_1348_ = lean_ctor_get(v_toApplicative_1347_, 0);
lean_inc_ref(v_toFunctor_1348_);
lean_dec_ref(v_toApplicative_1347_);
v_map_1349_ = lean_ctor_get(v_toFunctor_1348_, 0);
lean_inc(v_map_1349_);
lean_dec_ref(v_toFunctor_1348_);
v___f_1350_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1351_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1352_ = lean_apply_1(v_x_1346_, v___x_1351_);
v___x_1353_ = lean_apply_4(v_map_1349_, lean_box(0), lean_box(0), v___f_1350_, v___x_1352_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run(lean_object* v_m_1354_, lean_object* v_00_u03b1_1355_, lean_object* v_inst_1356_, lean_object* v_x_1357_){
_start:
{
lean_object* v_toApplicative_1358_; lean_object* v_toFunctor_1359_; lean_object* v_map_1360_; lean_object* v___f_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v_toApplicative_1358_ = lean_ctor_get(v_inst_1356_, 0);
lean_inc_ref(v_toApplicative_1358_);
lean_dec_ref(v_inst_1356_);
v_toFunctor_1359_ = lean_ctor_get(v_toApplicative_1358_, 0);
lean_inc_ref(v_toFunctor_1359_);
lean_dec_ref(v_toApplicative_1358_);
v_map_1360_ = lean_ctor_get(v_toFunctor_1359_, 0);
lean_inc(v_map_1360_);
lean_dec_ref(v_toFunctor_1359_);
v___f_1361_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1362_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1363_ = lean_apply_1(v_x_1357_, v___x_1362_);
v___x_1364_ = lean_apply_4(v_map_1360_, lean_box(0), lean_box(0), v___f_1361_, v___x_1363_);
return v___x_1364_;
}
}
static lean_object* _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1365_ = l_Lean_ShareCommon_persistentObjectFactory;
v___x_1366_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_1365_);
return v___x_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run___redArg(lean_object* v_inst_1367_, lean_object* v_x_1368_){
_start:
{
lean_object* v_toApplicative_1369_; lean_object* v_toFunctor_1370_; lean_object* v_map_1371_; lean_object* v___f_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v_toApplicative_1369_ = lean_ctor_get(v_inst_1367_, 0);
lean_inc_ref(v_toApplicative_1369_);
lean_dec_ref(v_inst_1367_);
v_toFunctor_1370_ = lean_ctor_get(v_toApplicative_1369_, 0);
lean_inc_ref(v_toFunctor_1370_);
lean_dec_ref(v_toApplicative_1369_);
v_map_1371_ = lean_ctor_get(v_toFunctor_1370_, 0);
lean_inc(v_map_1371_);
lean_dec_ref(v_toFunctor_1370_);
v___f_1372_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1373_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1374_ = lean_apply_1(v_x_1368_, v___x_1373_);
v___x_1375_ = lean_apply_4(v_map_1371_, lean_box(0), lean_box(0), v___f_1372_, v___x_1374_);
return v___x_1375_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run(lean_object* v_m_1376_, lean_object* v_00_u03b1_1377_, lean_object* v_inst_1378_, lean_object* v_x_1379_){
_start:
{
lean_object* v_toApplicative_1380_; lean_object* v_toFunctor_1381_; lean_object* v_map_1382_; lean_object* v___f_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; 
v_toApplicative_1380_ = lean_ctor_get(v_inst_1378_, 0);
lean_inc_ref(v_toApplicative_1380_);
lean_dec_ref(v_inst_1378_);
v_toFunctor_1381_ = lean_ctor_get(v_toApplicative_1380_, 0);
lean_inc_ref(v_toFunctor_1381_);
lean_dec_ref(v_toApplicative_1380_);
v_map_1382_ = lean_ctor_get(v_toFunctor_1381_, 0);
lean_inc(v_map_1382_);
lean_dec_ref(v_toFunctor_1381_);
v___f_1383_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1384_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1385_ = lean_apply_1(v_x_1379_, v___x_1384_);
v___x_1386_ = lean_apply_4(v_map_1382_, lean_box(0), lean_box(0), v___f_1383_, v___x_1385_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run___redArg(lean_object* v_a_1387_){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v_fst_1390_; 
v___x_1388_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1389_ = lean_apply_1(v_a_1387_, v___x_1388_);
v_fst_1390_ = lean_ctor_get(v___x_1389_, 0);
lean_inc(v_fst_1390_);
lean_dec_ref(v___x_1389_);
return v_fst_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run(lean_object* v_00_u03b1_1391_, lean_object* v_a_1392_){
_start:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v_fst_1395_; 
v___x_1393_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1394_ = lean_apply_1(v_a_1392_, v___x_1393_);
v_fst_1395_ = lean_ctor_get(v___x_1394_, 0);
lean_inc(v_fst_1395_);
lean_dec_ref(v___x_1394_);
return v_fst_1395_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run___redArg(lean_object* v_a_1396_){
_start:
{
lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v_fst_1399_; 
v___x_1397_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1398_ = lean_apply_1(v_a_1396_, v___x_1397_);
v_fst_1399_ = lean_ctor_get(v___x_1398_, 0);
lean_inc(v_fst_1399_);
lean_dec_ref(v___x_1398_);
return v_fst_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run(lean_object* v_00_u03b1_1400_, lean_object* v_a_1401_){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v_fst_1404_; 
v___x_1402_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1403_ = lean_apply_1(v_a_1401_, v___x_1402_);
v_fst_1404_ = lean_ctor_get(v___x_1403_, 0);
lean_inc(v_fst_1404_);
lean_dec_ref(v___x_1403_);
return v_fst_1404_;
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
