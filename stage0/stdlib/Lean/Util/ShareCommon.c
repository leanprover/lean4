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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_144_) == 0)
{
uint8_t v___x_145_; 
lean_dec(v_a_143_);
lean_dec_ref(v_inst_142_);
v___x_145_ = 0;
return v___x_145_;
}
else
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
if (lean_obj_tag(v_x_159_) == 0)
{
lean_dec_ref(v_inst_157_);
return v_x_158_;
}
else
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
lean_object* v_es_194_; lean_object* v___x_195_; lean_object* v_source_196_; lean_object* v_target_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v_es_194_ = lean_array_fget(v_source_190_, v_i_189_);
v___x_195_ = lean_box(0);
v_source_196_ = lean_array_fset(v_source_190_, v_i_189_, v___x_195_);
lean_inc_ref(v_inst_188_);
v_target_197_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13___redArg(v_inst_188_, v_target_191_, v_es_194_);
v___x_198_ = lean_unsigned_to_nat(1u);
v___x_199_ = lean_nat_add(v_i_189_, v___x_198_);
lean_dec(v_i_189_);
v_i_189_ = v___x_199_;
v_source_190_ = v_source_196_;
v_target_191_ = v_target_197_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(lean_object* v_inst_201_, lean_object* v_data_202_){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v_nbuckets_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_203_ = lean_array_get_size(v_data_202_);
v___x_204_ = lean_unsigned_to_nat(2u);
v_nbuckets_205_ = lean_nat_mul(v___x_203_, v___x_204_);
v___x_206_ = lean_unsigned_to_nat(0u);
v___x_207_ = lean_box(0);
v___x_208_ = lean_mk_array(v_nbuckets_205_, v___x_207_);
v___x_209_ = lean_array_propagate_mark(v_data_202_, v___x_208_);
v___x_210_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10___redArg(v_inst_201_, v___x_206_, v_data_202_, v___x_209_);
return v___x_210_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8___redArg(lean_object* v_inst_211_, lean_object* v_inst_212_, lean_object* v_m_213_, lean_object* v_a_214_, lean_object* v_b_215_){
_start:
{
lean_object* v_size_216_; lean_object* v_buckets_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint64_t v___x_220_; uint64_t v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v_fold_224_; uint64_t v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; size_t v___x_228_; size_t v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; lean_object* v_bkt_233_; uint8_t v___x_234_; 
v_size_216_ = lean_ctor_get(v_m_213_, 0);
v_buckets_217_ = lean_ctor_get(v_m_213_, 1);
v___x_218_ = lean_array_get_size(v_buckets_217_);
lean_inc_ref(v_inst_212_);
lean_inc_n(v_a_214_, 2);
v___x_219_ = lean_apply_1(v_inst_212_, v_a_214_);
v___x_220_ = 32ULL;
v___x_221_ = lean_unbox_uint64(v___x_219_);
v___x_222_ = lean_uint64_shift_right(v___x_221_, v___x_220_);
v___x_223_ = lean_unbox_uint64(v___x_219_);
lean_dec_ref(v___x_219_);
v_fold_224_ = lean_uint64_xor(v___x_223_, v___x_222_);
v___x_225_ = 16ULL;
v___x_226_ = lean_uint64_shift_right(v_fold_224_, v___x_225_);
v___x_227_ = lean_uint64_xor(v_fold_224_, v___x_226_);
v___x_228_ = lean_uint64_to_usize(v___x_227_);
v___x_229_ = lean_usize_of_nat(v___x_218_);
v___x_230_ = ((size_t)1ULL);
v___x_231_ = lean_usize_sub(v___x_229_, v___x_230_);
v___x_232_ = lean_usize_land(v___x_228_, v___x_231_);
v_bkt_233_ = lean_array_uget_borrowed(v_buckets_217_, v___x_232_);
lean_inc(v_bkt_233_);
v___x_234_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(v_inst_211_, v_a_214_, v_bkt_233_);
if (v___x_234_ == 0)
{
lean_object* v___x_236_; uint8_t v_isShared_237_; uint8_t v_isSharedCheck_255_; 
lean_inc_ref(v_buckets_217_);
lean_inc(v_size_216_);
v_isSharedCheck_255_ = !lean_is_exclusive(v_m_213_);
if (v_isSharedCheck_255_ == 0)
{
lean_object* v_unused_256_; lean_object* v_unused_257_; 
v_unused_256_ = lean_ctor_get(v_m_213_, 1);
lean_dec(v_unused_256_);
v_unused_257_ = lean_ctor_get(v_m_213_, 0);
lean_dec(v_unused_257_);
v___x_236_ = v_m_213_;
v_isShared_237_ = v_isSharedCheck_255_;
goto v_resetjp_235_;
}
else
{
lean_dec(v_m_213_);
v___x_236_ = lean_box(0);
v_isShared_237_ = v_isSharedCheck_255_;
goto v_resetjp_235_;
}
v_resetjp_235_:
{
lean_object* v___x_238_; lean_object* v_size_x27_239_; lean_object* v___x_240_; lean_object* v_buckets_x27_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_238_ = lean_unsigned_to_nat(1u);
v_size_x27_239_ = lean_nat_add(v_size_216_, v___x_238_);
lean_dec(v_size_216_);
lean_inc(v_bkt_233_);
v___x_240_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_240_, 0, v_a_214_);
lean_ctor_set(v___x_240_, 1, v_b_215_);
lean_ctor_set(v___x_240_, 2, v_bkt_233_);
v_buckets_x27_241_ = lean_array_uset(v_buckets_217_, v___x_232_, v___x_240_);
v___x_242_ = lean_unsigned_to_nat(4u);
v___x_243_ = lean_nat_mul(v_size_x27_239_, v___x_242_);
v___x_244_ = lean_unsigned_to_nat(3u);
v___x_245_ = lean_nat_div(v___x_243_, v___x_244_);
lean_dec(v___x_243_);
v___x_246_ = lean_array_get_size(v_buckets_x27_241_);
v___x_247_ = lean_nat_dec_le(v___x_245_, v___x_246_);
lean_dec(v___x_245_);
if (v___x_247_ == 0)
{
lean_object* v_val_248_; lean_object* v___x_250_; 
v_val_248_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(v_inst_212_, v_buckets_x27_241_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 1, v_val_248_);
lean_ctor_set(v___x_236_, 0, v_size_x27_239_);
v___x_250_ = v___x_236_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_size_x27_239_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_val_248_);
v___x_250_ = v_reuseFailAlloc_251_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
return v___x_250_;
}
}
else
{
lean_object* v___x_253_; 
lean_dec_ref(v_inst_212_);
if (v_isShared_237_ == 0)
{
lean_ctor_set(v___x_236_, 1, v_buckets_x27_241_);
lean_ctor_set(v___x_236_, 0, v_size_x27_239_);
v___x_253_ = v___x_236_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_size_x27_239_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_buckets_x27_241_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
return v___x_253_;
}
}
}
}
else
{
lean_dec(v_b_215_);
lean_dec(v_a_214_);
lean_dec_ref(v_inst_212_);
return v_m_213_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__5___redArg(lean_object* v_inst_258_, lean_object* v_inst_259_, lean_object* v_x_260_, lean_object* v___y_261_){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_262_ = lean_box(0);
v___x_263_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8___redArg(v_inst_258_, v_inst_259_, v_x_260_, v___y_261_, v___x_262_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__5(lean_object* v_00_u03b1_264_, lean_object* v_inst_265_, lean_object* v_inst_266_, lean_object* v_x_267_, lean_object* v___y_268_){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = l_Lean_ShareCommon_objectFactory___elam__5___redArg(v_inst_265_, v_inst_266_, v_x_267_, v___y_268_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(lean_object* v_inst_270_, lean_object* v_a_271_, lean_object* v_b_272_, lean_object* v_x_273_){
_start:
{
if (lean_obj_tag(v_x_273_) == 0)
{
lean_dec(v_b_272_);
lean_dec(v_a_271_);
lean_dec_ref(v_inst_270_);
return v_x_273_;
}
else
{
lean_object* v_key_274_; lean_object* v_value_275_; lean_object* v_tail_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_289_; 
v_key_274_ = lean_ctor_get(v_x_273_, 0);
v_value_275_ = lean_ctor_get(v_x_273_, 1);
v_tail_276_ = lean_ctor_get(v_x_273_, 2);
v_isSharedCheck_289_ = !lean_is_exclusive(v_x_273_);
if (v_isSharedCheck_289_ == 0)
{
v___x_278_ = v_x_273_;
v_isShared_279_ = v_isSharedCheck_289_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_tail_276_);
lean_inc(v_value_275_);
lean_inc(v_key_274_);
lean_dec(v_x_273_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_289_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_280_; uint8_t v___x_281_; 
lean_inc_ref(v_inst_270_);
lean_inc(v_a_271_);
lean_inc(v_key_274_);
v___x_280_ = lean_apply_2(v_inst_270_, v_key_274_, v_a_271_);
v___x_281_ = lean_unbox(v___x_280_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_282_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(v_inst_270_, v_a_271_, v_b_272_, v_tail_276_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 2, v___x_282_);
v___x_284_ = v___x_278_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v_key_274_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_value_275_);
lean_ctor_set(v_reuseFailAlloc_285_, 2, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
else
{
lean_object* v___x_287_; 
lean_dec(v_value_275_);
lean_dec(v_key_274_);
lean_dec_ref(v_inst_270_);
if (v_isShared_279_ == 0)
{
lean_ctor_set(v___x_278_, 1, v_b_272_);
lean_ctor_set(v___x_278_, 0, v_a_271_);
v___x_287_ = v___x_278_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v_a_271_);
lean_ctor_set(v_reuseFailAlloc_288_, 1, v_b_272_);
lean_ctor_set(v_reuseFailAlloc_288_, 2, v_tail_276_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(lean_object* v_inst_290_, lean_object* v_inst_291_, lean_object* v_m_292_, lean_object* v_a_293_, lean_object* v_b_294_){
_start:
{
lean_object* v_size_295_; lean_object* v_buckets_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_341_; 
v_size_295_ = lean_ctor_get(v_m_292_, 0);
v_buckets_296_ = lean_ctor_get(v_m_292_, 1);
v_isSharedCheck_341_ = !lean_is_exclusive(v_m_292_);
if (v_isSharedCheck_341_ == 0)
{
v___x_298_ = v_m_292_;
v_isShared_299_ = v_isSharedCheck_341_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_buckets_296_);
lean_inc(v_size_295_);
lean_dec(v_m_292_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_341_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v___x_300_; lean_object* v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v_fold_306_; uint64_t v___x_307_; uint64_t v___x_308_; uint64_t v___x_309_; size_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; lean_object* v_bkt_315_; uint8_t v___x_316_; 
v___x_300_ = lean_array_get_size(v_buckets_296_);
lean_inc_ref(v_inst_291_);
lean_inc_n(v_a_293_, 2);
v___x_301_ = lean_apply_1(v_inst_291_, v_a_293_);
v___x_302_ = 32ULL;
v___x_303_ = lean_unbox_uint64(v___x_301_);
v___x_304_ = lean_uint64_shift_right(v___x_303_, v___x_302_);
v___x_305_ = lean_unbox_uint64(v___x_301_);
lean_dec_ref(v___x_301_);
v_fold_306_ = lean_uint64_xor(v___x_305_, v___x_304_);
v___x_307_ = 16ULL;
v___x_308_ = lean_uint64_shift_right(v_fold_306_, v___x_307_);
v___x_309_ = lean_uint64_xor(v_fold_306_, v___x_308_);
v___x_310_ = lean_uint64_to_usize(v___x_309_);
v___x_311_ = lean_usize_of_nat(v___x_300_);
v___x_312_ = ((size_t)1ULL);
v___x_313_ = lean_usize_sub(v___x_311_, v___x_312_);
v___x_314_ = lean_usize_land(v___x_310_, v___x_313_);
v_bkt_315_ = lean_array_uget_borrowed(v_buckets_296_, v___x_314_);
lean_inc(v_bkt_315_);
lean_inc_ref(v_inst_290_);
v___x_316_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(v_inst_290_, v_a_293_, v_bkt_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; lean_object* v_size_x27_318_; lean_object* v___x_319_; lean_object* v_buckets_x27_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; uint8_t v___x_326_; 
lean_dec_ref(v_inst_290_);
v___x_317_ = lean_unsigned_to_nat(1u);
v_size_x27_318_ = lean_nat_add(v_size_295_, v___x_317_);
lean_dec(v_size_295_);
lean_inc(v_bkt_315_);
v___x_319_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_319_, 0, v_a_293_);
lean_ctor_set(v___x_319_, 1, v_b_294_);
lean_ctor_set(v___x_319_, 2, v_bkt_315_);
v_buckets_x27_320_ = lean_array_uset(v_buckets_296_, v___x_314_, v___x_319_);
v___x_321_ = lean_unsigned_to_nat(4u);
v___x_322_ = lean_nat_mul(v_size_x27_318_, v___x_321_);
v___x_323_ = lean_unsigned_to_nat(3u);
v___x_324_ = lean_nat_div(v___x_322_, v___x_323_);
lean_dec(v___x_322_);
v___x_325_ = lean_array_get_size(v_buckets_x27_320_);
v___x_326_ = lean_nat_dec_le(v___x_324_, v___x_325_);
lean_dec(v___x_324_);
if (v___x_326_ == 0)
{
lean_object* v_val_327_; lean_object* v___x_329_; 
v_val_327_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(v_inst_291_, v_buckets_x27_320_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 1, v_val_327_);
lean_ctor_set(v___x_298_, 0, v_size_x27_318_);
v___x_329_ = v___x_298_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_size_x27_318_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_val_327_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
else
{
lean_object* v___x_332_; 
lean_dec_ref(v_inst_291_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 1, v_buckets_x27_320_);
lean_ctor_set(v___x_298_, 0, v_size_x27_318_);
v___x_332_ = v___x_298_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_size_x27_318_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v_buckets_x27_320_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
}
else
{
lean_object* v___x_334_; lean_object* v_buckets_x27_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_339_; 
lean_inc(v_bkt_315_);
lean_dec_ref(v_inst_291_);
v___x_334_ = lean_box(0);
v_buckets_x27_335_ = lean_array_uset(v_buckets_296_, v___x_314_, v___x_334_);
v___x_336_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(v_inst_290_, v_a_293_, v_b_294_, v_bkt_315_);
v___x_337_ = lean_array_uset(v_buckets_x27_335_, v___x_314_, v___x_336_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 1, v___x_337_);
v___x_339_ = v___x_298_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v_size_295_);
lean_ctor_set(v_reuseFailAlloc_340_, 1, v___x_337_);
v___x_339_ = v_reuseFailAlloc_340_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
return v___x_339_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__2(lean_object* v_00_u03b1_342_, lean_object* v_00_u03b2_343_, lean_object* v_inst_344_, lean_object* v_inst_345_, lean_object* v_x_346_, lean_object* v___y_347_, lean_object* v___y_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(v_inst_344_, v_inst_345_, v_x_346_, v___y_347_, v___y_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11___redArg(lean_object* v_inst_350_, lean_object* v_a_351_, lean_object* v_x_352_){
_start:
{
if (lean_obj_tag(v_x_352_) == 0)
{
lean_object* v___x_353_; 
lean_dec(v_a_351_);
lean_dec_ref(v_inst_350_);
v___x_353_ = lean_box(0);
return v___x_353_;
}
else
{
lean_object* v_key_354_; lean_object* v_tail_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v_key_354_ = lean_ctor_get(v_x_352_, 0);
lean_inc_n(v_key_354_, 2);
v_tail_355_ = lean_ctor_get(v_x_352_, 2);
lean_inc(v_tail_355_);
lean_dec_ref_known(v_x_352_, 3);
lean_inc_ref(v_inst_350_);
lean_inc(v_a_351_);
v___x_356_ = lean_apply_2(v_inst_350_, v_key_354_, v_a_351_);
v___x_357_ = lean_unbox(v___x_356_);
if (v___x_357_ == 0)
{
lean_dec(v_key_354_);
v_x_352_ = v_tail_355_;
goto _start;
}
else
{
lean_object* v___x_359_; 
lean_dec(v_tail_355_);
lean_dec(v_a_351_);
lean_dec_ref(v_inst_350_);
v___x_359_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_359_, 0, v_key_354_);
return v___x_359_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(lean_object* v_inst_360_, lean_object* v_inst_361_, lean_object* v_m_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_buckets_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint64_t v___x_367_; uint64_t v___x_368_; uint64_t v___x_369_; uint64_t v___x_370_; uint64_t v_fold_371_; uint64_t v___x_372_; uint64_t v___x_373_; uint64_t v___x_374_; size_t v___x_375_; size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; size_t v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_buckets_364_ = lean_ctor_get(v_m_362_, 1);
v___x_365_ = lean_array_get_size(v_buckets_364_);
lean_inc(v_a_363_);
v___x_366_ = lean_apply_1(v_inst_361_, v_a_363_);
v___x_367_ = 32ULL;
v___x_368_ = lean_unbox_uint64(v___x_366_);
v___x_369_ = lean_uint64_shift_right(v___x_368_, v___x_367_);
v___x_370_ = lean_unbox_uint64(v___x_366_);
lean_dec_ref(v___x_366_);
v_fold_371_ = lean_uint64_xor(v___x_370_, v___x_369_);
v___x_372_ = 16ULL;
v___x_373_ = lean_uint64_shift_right(v_fold_371_, v___x_372_);
v___x_374_ = lean_uint64_xor(v_fold_371_, v___x_373_);
v___x_375_ = lean_uint64_to_usize(v___x_374_);
v___x_376_ = lean_usize_of_nat(v___x_365_);
v___x_377_ = ((size_t)1ULL);
v___x_378_ = lean_usize_sub(v___x_376_, v___x_377_);
v___x_379_ = lean_usize_land(v___x_375_, v___x_378_);
v___x_380_ = lean_array_uget_borrowed(v_buckets_364_, v___x_379_);
lean_inc(v___x_380_);
v___x_381_ = l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11___redArg(v_inst_360_, v_a_363_, v___x_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg___boxed(lean_object* v_inst_382_, lean_object* v_inst_383_, lean_object* v_m_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_382_, v_inst_383_, v_m_384_, v_a_385_);
lean_dec_ref(v_m_384_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4(lean_object* v_00_u03b1_387_, lean_object* v_inst_388_, lean_object* v_inst_389_, lean_object* v_x_390_, lean_object* v___y_391_){
_start:
{
lean_object* v___x_392_; 
v___x_392_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_388_, v_inst_389_, v_x_390_, v___y_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___boxed(lean_object* v_00_u03b1_393_, lean_object* v_inst_394_, lean_object* v_inst_395_, lean_object* v_x_396_, lean_object* v___y_397_){
_start:
{
lean_object* v_res_398_; 
v_res_398_ = l_Lean_ShareCommon_objectFactory___elam__4(v_00_u03b1_393_, v_inst_394_, v_inst_395_, v_x_396_, v___y_397_);
lean_dec_ref(v_x_396_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3___redArg(lean_object* v_inst_399_, lean_object* v_a_400_, lean_object* v_x_401_){
_start:
{
if (lean_obj_tag(v_x_401_) == 0)
{
lean_object* v___x_402_; 
lean_dec(v_a_400_);
lean_dec_ref(v_inst_399_);
v___x_402_ = lean_box(0);
return v___x_402_;
}
else
{
lean_object* v_key_403_; lean_object* v_value_404_; lean_object* v_tail_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v_key_403_ = lean_ctor_get(v_x_401_, 0);
lean_inc(v_key_403_);
v_value_404_ = lean_ctor_get(v_x_401_, 1);
lean_inc(v_value_404_);
v_tail_405_ = lean_ctor_get(v_x_401_, 2);
lean_inc(v_tail_405_);
lean_dec_ref_known(v_x_401_, 3);
lean_inc_ref(v_inst_399_);
lean_inc(v_a_400_);
v___x_406_ = lean_apply_2(v_inst_399_, v_key_403_, v_a_400_);
v___x_407_ = lean_unbox(v___x_406_);
if (v___x_407_ == 0)
{
lean_dec(v_value_404_);
v_x_401_ = v_tail_405_;
goto _start;
}
else
{
lean_object* v___x_409_; 
lean_dec(v_tail_405_);
lean_dec(v_a_400_);
lean_dec_ref(v_inst_399_);
v___x_409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_409_, 0, v_value_404_);
return v___x_409_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(lean_object* v_inst_410_, lean_object* v_inst_411_, lean_object* v_m_412_, lean_object* v_a_413_){
_start:
{
lean_object* v_buckets_414_; lean_object* v___x_415_; lean_object* v___x_416_; uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v_fold_421_; uint64_t v___x_422_; uint64_t v___x_423_; uint64_t v___x_424_; size_t v___x_425_; size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; size_t v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v_buckets_414_ = lean_ctor_get(v_m_412_, 1);
v___x_415_ = lean_array_get_size(v_buckets_414_);
lean_inc(v_a_413_);
v___x_416_ = lean_apply_1(v_inst_411_, v_a_413_);
v___x_417_ = 32ULL;
v___x_418_ = lean_unbox_uint64(v___x_416_);
v___x_419_ = lean_uint64_shift_right(v___x_418_, v___x_417_);
v___x_420_ = lean_unbox_uint64(v___x_416_);
lean_dec_ref(v___x_416_);
v_fold_421_ = lean_uint64_xor(v___x_420_, v___x_419_);
v___x_422_ = 16ULL;
v___x_423_ = lean_uint64_shift_right(v_fold_421_, v___x_422_);
v___x_424_ = lean_uint64_xor(v_fold_421_, v___x_423_);
v___x_425_ = lean_uint64_to_usize(v___x_424_);
v___x_426_ = lean_usize_of_nat(v___x_415_);
v___x_427_ = ((size_t)1ULL);
v___x_428_ = lean_usize_sub(v___x_426_, v___x_427_);
v___x_429_ = lean_usize_land(v___x_425_, v___x_428_);
v___x_430_ = lean_array_uget_borrowed(v_buckets_414_, v___x_429_);
lean_inc(v___x_430_);
v___x_431_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3___redArg(v_inst_410_, v_a_413_, v___x_430_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg___boxed(lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_m_434_, lean_object* v_a_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_432_, v_inst_433_, v_m_434_, v_a_435_);
lean_dec_ref(v_m_434_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1(lean_object* v_00_u03b1_437_, lean_object* v_00_u03b2_438_, lean_object* v_inst_439_, lean_object* v_inst_440_, lean_object* v_x_441_, lean_object* v___y_442_){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_439_, v_inst_440_, v_x_441_, v___y_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___boxed(lean_object* v_00_u03b1_444_, lean_object* v_00_u03b2_445_, lean_object* v_inst_446_, lean_object* v_inst_447_, lean_object* v_x_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_Lean_ShareCommon_objectFactory___elam__1(v_00_u03b1_444_, v_00_u03b2_445_, v_inst_446_, v_inst_447_, v_x_448_, v___y_449_);
lean_dec_ref(v_x_448_);
return v_res_450_;
}
}
static lean_object* _init_l_Lean_ShareCommon_objectFactory___closed__7(void){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = ((lean_object*)(l_Lean_ShareCommon_objectFactory___closed__6));
v___x_465_ = l_ShareCommon_StateFactory_mk(v___x_464_);
return v___x_465_;
}
}
static lean_object* _init_l_Lean_ShareCommon_objectFactory(void){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = lean_obj_once(&l_Lean_ShareCommon_objectFactory___closed__7, &l_Lean_ShareCommon_objectFactory___closed__7_once, _init_l_Lean_ShareCommon_objectFactory___closed__7);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___redArg(lean_object* v_inst_467_, lean_object* v_inst_468_, lean_object* v_x_469_, lean_object* v___y_470_){
_start:
{
lean_object* v___x_471_; 
v___x_471_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_467_, v_inst_468_, v_x_469_, v___y_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__1___redArg___boxed(lean_object* v_inst_472_, lean_object* v_inst_473_, lean_object* v_x_474_, lean_object* v___y_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l_Lean_ShareCommon_objectFactory___elam__1___redArg(v_inst_472_, v_inst_473_, v_x_474_, v___y_475_);
lean_dec_ref(v_x_474_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__2___redArg(lean_object* v_inst_477_, lean_object* v_inst_478_, lean_object* v_x_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(v_inst_477_, v_inst_478_, v_x_479_, v___y_480_, v___y_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___redArg(lean_object* v_inst_483_, lean_object* v_inst_484_, lean_object* v_x_485_, lean_object* v___y_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_483_, v_inst_484_, v_x_485_, v___y_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_objectFactory___elam__4___redArg___boxed(lean_object* v_inst_488_, lean_object* v_inst_489_, lean_object* v_x_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Lean_ShareCommon_objectFactory___elam__4___redArg(v_inst_488_, v_inst_489_, v_x_490_, v___y_491_);
lean_dec_ref(v_x_490_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1(lean_object* v_00_u03b1_493_, lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v_00_u03b2_496_, lean_object* v_m_497_, lean_object* v_a_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___redArg(v_inst_494_, v_inst_495_, v_m_497_, v_a_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1___boxed(lean_object* v_00_u03b1_500_, lean_object* v_inst_501_, lean_object* v_inst_502_, lean_object* v_00_u03b2_503_, lean_object* v_m_504_, lean_object* v_a_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1(v_00_u03b1_500_, v_inst_501_, v_inst_502_, v_00_u03b2_503_, v_m_504_, v_a_505_);
lean_dec_ref(v_m_504_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3(lean_object* v_00_u03b1_507_, lean_object* v_inst_508_, lean_object* v_inst_509_, lean_object* v_00_u03b2_510_, lean_object* v_m_511_, lean_object* v_a_512_, lean_object* v_b_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3___redArg(v_inst_508_, v_inst_509_, v_m_511_, v_a_512_, v_b_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6(lean_object* v_00_u03b1_515_, lean_object* v_inst_516_, lean_object* v_inst_517_, lean_object* v_00_u03b2_518_, lean_object* v_m_519_, lean_object* v_a_520_){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___redArg(v_inst_516_, v_inst_517_, v_m_519_, v_a_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6___boxed(lean_object* v_00_u03b1_522_, lean_object* v_inst_523_, lean_object* v_inst_524_, lean_object* v_00_u03b2_525_, lean_object* v_m_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6(v_00_u03b1_522_, v_inst_523_, v_inst_524_, v_00_u03b2_525_, v_m_526_, v_a_527_);
lean_dec_ref(v_m_526_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8(lean_object* v_00_u03b1_529_, lean_object* v_inst_530_, lean_object* v_inst_531_, lean_object* v_00_u03b2_532_, lean_object* v_m_533_, lean_object* v_a_534_, lean_object* v_b_535_){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ShareCommon_objectFactory___elam__5_spec__8___redArg(v_inst_530_, v_inst_531_, v_m_533_, v_a_534_, v_b_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3(lean_object* v_00_u03b1_537_, lean_object* v_inst_538_, lean_object* v_00_u03b2_539_, lean_object* v_a_540_, lean_object* v_x_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ShareCommon_objectFactory___elam__1_spec__1_spec__3___redArg(v_inst_538_, v_a_540_, v_x_541_);
return v___x_542_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6(lean_object* v_00_u03b1_543_, lean_object* v_inst_544_, lean_object* v_00_u03b2_545_, lean_object* v_a_546_, lean_object* v_x_547_){
_start:
{
uint8_t v___x_548_; 
v___x_548_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___redArg(v_inst_544_, v_a_546_, v_x_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6___boxed(lean_object* v_00_u03b1_549_, lean_object* v_inst_550_, lean_object* v_00_u03b2_551_, lean_object* v_a_552_, lean_object* v_x_553_){
_start:
{
uint8_t v_res_554_; lean_object* v_r_555_; 
v_res_554_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__6(v_00_u03b1_549_, v_inst_550_, v_00_u03b2_551_, v_a_552_, v_x_553_);
v_r_555_ = lean_box(v_res_554_);
return v_r_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7(lean_object* v_00_u03b1_556_, lean_object* v_inst_557_, lean_object* v_00_u03b2_558_, lean_object* v_data_559_){
_start:
{
lean_object* v___x_560_; 
v___x_560_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7___redArg(v_inst_557_, v_data_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8(lean_object* v_00_u03b1_561_, lean_object* v_inst_562_, lean_object* v_00_u03b2_563_, lean_object* v_a_564_, lean_object* v_b_565_, lean_object* v_x_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__8___redArg(v_inst_562_, v_a_564_, v_b_565_, v_x_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11(lean_object* v_00_u03b1_568_, lean_object* v_inst_569_, lean_object* v_00_u03b2_570_, lean_object* v_a_571_, lean_object* v_x_572_){
_start:
{
lean_object* v___x_573_; 
v___x_573_ = l_Std_DHashMap_Internal_AssocList_getKey_x3f___at___00Std_DHashMap_Internal_Raw_u2080_getKey_x3f___at___00Lean_ShareCommon_objectFactory___elam__4_spec__6_spec__11___redArg(v_inst_569_, v_a_571_, v_x_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10(lean_object* v_00_u03b1_574_, lean_object* v_inst_575_, lean_object* v_00_u03b2_576_, lean_object* v_i_577_, lean_object* v_source_578_, lean_object* v_target_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10___redArg(v_inst_575_, v_i_577_, v_source_578_, v_target_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13(lean_object* v_00_u03b1_581_, lean_object* v_00_u03b2_582_, lean_object* v_inst_583_, lean_object* v_x_584_, lean_object* v_x_585_){
_start:
{
lean_object* v___x_586_; 
v___x_586_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ShareCommon_objectFactory___elam__2_spec__3_spec__7_spec__10_spec__13___redArg(v_inst_583_, v_x_584_, v_x_585_);
return v___x_586_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0(void){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0(lean_object* v_00_u03b1_588_, lean_object* v_00_u03b2_589_, lean_object* v_inst_590_, lean_object* v_inst_591_, lean_object* v_x_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = lean_obj_once(&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0, &l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0_once, _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___boxed(lean_object* v_00_u03b1_594_, lean_object* v_00_u03b2_595_, lean_object* v_inst_596_, lean_object* v_inst_597_, lean_object* v_x_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0(v_00_u03b1_594_, v_00_u03b2_595_, v_inst_596_, v_inst_597_, v_x_598_);
lean_dec(v_x_598_);
lean_dec_ref(v_inst_597_);
lean_dec_ref(v_inst_596_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1(lean_object* v_00_u03b1_600_, lean_object* v_00_u03b2_601_, lean_object* v_inst_602_, lean_object* v_inst_603_, lean_object* v_x_604_, lean_object* v___y_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l_Lean_PersistentHashMap_find_x3f___redArg(v_inst_602_, v_inst_603_, v_x_604_, v___y_605_);
return v___x_606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1___boxed(lean_object* v_00_u03b1_607_, lean_object* v_00_u03b2_608_, lean_object* v_inst_609_, lean_object* v_inst_610_, lean_object* v_x_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__1(v_00_u03b1_607_, v_00_u03b2_608_, v_inst_609_, v_inst_610_, v_x_611_, v___y_612_);
lean_dec_ref(v_x_611_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__2(lean_object* v_00_u03b1_614_, lean_object* v_00_u03b2_615_, lean_object* v_inst_616_, lean_object* v_inst_617_, lean_object* v_x_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_616_, v_inst_617_, v_x_618_, v___y_619_, v___y_620_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3(lean_object* v_00_u03b1_622_, lean_object* v_inst_623_, lean_object* v_inst_624_, lean_object* v_x_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = lean_obj_once(&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0, &l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0_once, _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__0___closed__0);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3___boxed(lean_object* v_00_u03b1_627_, lean_object* v_inst_628_, lean_object* v_inst_629_, lean_object* v_x_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__3(v_00_u03b1_627_, v_inst_628_, v_inst_629_, v_x_630_);
lean_dec(v_x_630_);
lean_dec_ref(v_inst_629_);
lean_dec_ref(v_inst_628_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4(lean_object* v_00_u03b1_632_, lean_object* v_inst_633_, lean_object* v_inst_634_, lean_object* v_x_635_, lean_object* v___y_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = l_Lean_PersistentHashMap_findEntry_x3f___redArg(v_inst_633_, v_inst_634_, v_x_635_, v___y_636_);
if (lean_obj_tag(v___x_637_) == 0)
{
lean_object* v___x_638_; 
v___x_638_ = lean_box(0);
return v___x_638_;
}
else
{
lean_object* v_val_639_; lean_object* v___x_641_; uint8_t v_isShared_642_; uint8_t v_isSharedCheck_647_; 
v_val_639_ = lean_ctor_get(v___x_637_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_637_);
if (v_isSharedCheck_647_ == 0)
{
v___x_641_ = v___x_637_;
v_isShared_642_ = v_isSharedCheck_647_;
goto v_resetjp_640_;
}
else
{
lean_inc(v_val_639_);
lean_dec(v___x_637_);
v___x_641_ = lean_box(0);
v_isShared_642_ = v_isSharedCheck_647_;
goto v_resetjp_640_;
}
v_resetjp_640_:
{
lean_object* v_fst_643_; lean_object* v___x_645_; 
v_fst_643_ = lean_ctor_get(v_val_639_, 0);
lean_inc(v_fst_643_);
lean_dec(v_val_639_);
if (v_isShared_642_ == 0)
{
lean_ctor_set(v___x_641_, 0, v_fst_643_);
v___x_645_ = v___x_641_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_fst_643_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4___boxed(lean_object* v_00_u03b1_648_, lean_object* v_inst_649_, lean_object* v_inst_650_, lean_object* v_x_651_, lean_object* v___y_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__4(v_00_u03b1_648_, v_inst_649_, v_inst_650_, v_x_651_, v___y_652_);
lean_dec_ref(v_x_651_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___lam__5(lean_object* v_00_u03b1_654_, lean_object* v_inst_655_, lean_object* v_inst_656_, lean_object* v_x_657_, lean_object* v___y_658_){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = lean_box(0);
v___x_660_ = l_Lean_PersistentHashMap_insert___redArg(v_inst_655_, v_inst_656_, v_x_657_, v___y_658_, v___x_659_);
return v___x_660_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7(void){
_start:
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = ((lean_object*)(l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__6));
v___x_675_ = l_ShareCommon_StateFactory_mk(v___x_674_);
return v___x_675_;
}
}
static lean_object* _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1(void){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = lean_obj_once(&l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7, &l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7_once, _init_l___private_Lean_Util_ShareCommon_0__Lean_ShareCommon_persistentObjectFactory_unsafe__1___closed__7);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(lean_object* v_inst_677_, lean_object* v_keys_678_, lean_object* v_vals_679_, lean_object* v_i_680_, lean_object* v_k_681_){
_start:
{
lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_682_ = lean_array_get_size(v_keys_678_);
v___x_683_ = lean_nat_dec_lt(v_i_680_, v___x_682_);
if (v___x_683_ == 0)
{
lean_object* v___x_684_; 
lean_dec(v_k_681_);
lean_dec(v_i_680_);
lean_dec_ref(v_inst_677_);
v___x_684_ = lean_box(0);
return v___x_684_;
}
else
{
lean_object* v_k_x27_685_; lean_object* v___x_686_; uint8_t v___x_687_; 
v_k_x27_685_ = lean_array_fget_borrowed(v_keys_678_, v_i_680_);
lean_inc_ref(v_inst_677_);
lean_inc(v_k_x27_685_);
lean_inc(v_k_681_);
v___x_686_ = lean_apply_2(v_inst_677_, v_k_681_, v_k_x27_685_);
v___x_687_ = lean_unbox(v___x_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_688_ = lean_unsigned_to_nat(1u);
v___x_689_ = lean_nat_add(v_i_680_, v___x_688_);
lean_dec(v_i_680_);
v_i_680_ = v___x_689_;
goto _start;
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; 
lean_dec(v_k_681_);
lean_dec_ref(v_inst_677_);
v___x_691_ = lean_array_fget_borrowed(v_vals_679_, v_i_680_);
lean_dec(v_i_680_);
lean_inc(v___x_691_);
v___x_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_692_, 0, v___x_691_);
return v___x_692_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg___boxed(lean_object* v_inst_693_, lean_object* v_keys_694_, lean_object* v_vals_695_, lean_object* v_i_696_, lean_object* v_k_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_693_, v_keys_694_, v_vals_695_, v_i_696_, v_k_697_);
lean_dec_ref(v_vals_695_);
lean_dec_ref(v_keys_694_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(lean_object* v_inst_699_, lean_object* v_x_700_, size_t v_x_701_, lean_object* v_x_702_){
_start:
{
if (lean_obj_tag(v_x_700_) == 0)
{
lean_object* v_es_703_; lean_object* v___x_704_; size_t v___x_705_; size_t v___x_706_; lean_object* v_j_707_; lean_object* v___x_708_; 
v_es_703_ = lean_ctor_get(v_x_700_, 0);
lean_inc_ref(v_es_703_);
lean_dec_ref_known(v_x_700_, 1);
v___x_704_ = lean_box(2);
v___x_705_ = ((size_t)31ULL);
v___x_706_ = lean_usize_land(v_x_701_, v___x_705_);
v_j_707_ = lean_usize_to_nat(v___x_706_);
v___x_708_ = lean_array_get(v___x_704_, v_es_703_, v_j_707_);
lean_dec(v_j_707_);
lean_dec_ref(v_es_703_);
switch(lean_obj_tag(v___x_708_))
{
case 0:
{
lean_object* v_key_709_; lean_object* v_val_710_; lean_object* v___x_711_; uint8_t v___x_712_; 
v_key_709_ = lean_ctor_get(v___x_708_, 0);
lean_inc(v_key_709_);
v_val_710_ = lean_ctor_get(v___x_708_, 1);
lean_inc(v_val_710_);
lean_dec_ref_known(v___x_708_, 2);
v___x_711_ = lean_apply_2(v_inst_699_, v_x_702_, v_key_709_);
v___x_712_ = lean_unbox(v___x_711_);
if (v___x_712_ == 0)
{
lean_object* v___x_713_; 
lean_dec(v_val_710_);
v___x_713_ = lean_box(0);
return v___x_713_;
}
else
{
lean_object* v___x_714_; 
v___x_714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_714_, 0, v_val_710_);
return v___x_714_;
}
}
case 1:
{
lean_object* v_node_715_; size_t v___x_716_; size_t v___x_717_; 
v_node_715_ = lean_ctor_get(v___x_708_, 0);
lean_inc(v_node_715_);
lean_dec_ref_known(v___x_708_, 1);
v___x_716_ = ((size_t)5ULL);
v___x_717_ = lean_usize_shift_right(v_x_701_, v___x_716_);
v_x_700_ = v_node_715_;
v_x_701_ = v___x_717_;
goto _start;
}
default: 
{
lean_object* v___x_719_; 
lean_dec(v_x_702_);
lean_dec_ref(v_inst_699_);
v___x_719_ = lean_box(0);
return v___x_719_;
}
}
}
else
{
lean_object* v_ks_720_; lean_object* v_vs_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v_ks_720_ = lean_ctor_get(v_x_700_, 0);
lean_inc_ref(v_ks_720_);
v_vs_721_ = lean_ctor_get(v_x_700_, 1);
lean_inc_ref(v_vs_721_);
lean_dec_ref_known(v_x_700_, 2);
v___x_722_ = lean_unsigned_to_nat(0u);
v___x_723_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_699_, v_ks_720_, v_vs_721_, v___x_722_, v_x_702_);
lean_dec_ref(v_vs_721_);
lean_dec_ref(v_ks_720_);
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg___boxed(lean_object* v_inst_724_, lean_object* v_x_725_, lean_object* v_x_726_, lean_object* v_x_727_){
_start:
{
size_t v_x_702__boxed_728_; lean_object* v_res_729_; 
v_x_702__boxed_728_ = lean_unbox_usize(v_x_726_);
lean_dec(v_x_726_);
v_res_729_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_724_, v_x_725_, v_x_702__boxed_728_, v_x_727_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(lean_object* v_inst_730_, lean_object* v_inst_731_, lean_object* v_x_732_, lean_object* v_x_733_){
_start:
{
lean_object* v___x_734_; uint64_t v___x_735_; size_t v___x_736_; lean_object* v___x_737_; 
lean_inc(v_x_733_);
v___x_734_ = lean_apply_1(v_inst_731_, v_x_733_);
v___x_735_ = lean_unbox_uint64(v___x_734_);
lean_dec_ref(v___x_734_);
v___x_736_ = lean_uint64_to_usize(v___x_735_);
lean_inc_ref(v_x_732_);
v___x_737_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_730_, v_x_732_, v___x_736_, v_x_733_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg___boxed(lean_object* v_inst_738_, lean_object* v_inst_739_, lean_object* v_x_740_, lean_object* v_x_741_){
_start:
{
lean_object* v_res_742_; 
v_res_742_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_738_, v_inst_739_, v_x_740_, v_x_741_);
lean_dec_ref(v_x_740_);
return v_res_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1(lean_object* v_00_u03b1_743_, lean_object* v_00_u03b2_744_, lean_object* v_inst_745_, lean_object* v_inst_746_, lean_object* v_x_747_, lean_object* v___y_748_){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_745_, v_inst_746_, v_x_747_, v___y_748_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___boxed(lean_object* v_00_u03b1_750_, lean_object* v_00_u03b2_751_, lean_object* v_inst_752_, lean_object* v_inst_753_, lean_object* v_x_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Lean_ShareCommon_persistentObjectFactory___elam__1(v_00_u03b1_750_, v_00_u03b2_751_, v_inst_752_, v_inst_753_, v_x_754_, v___y_755_);
lean_dec_ref(v_x_754_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(lean_object* v_inst_757_, lean_object* v_keys_758_, lean_object* v_vals_759_, lean_object* v_i_760_, lean_object* v_k_761_){
_start:
{
lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_762_ = lean_array_get_size(v_keys_758_);
v___x_763_ = lean_nat_dec_lt(v_i_760_, v___x_762_);
if (v___x_763_ == 0)
{
lean_object* v___x_764_; 
lean_dec(v_k_761_);
lean_dec(v_i_760_);
lean_dec_ref(v_inst_757_);
v___x_764_ = lean_box(0);
return v___x_764_;
}
else
{
lean_object* v_k_x27_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v_k_x27_765_ = lean_array_fget_borrowed(v_keys_758_, v_i_760_);
lean_inc_ref(v_inst_757_);
lean_inc(v_k_x27_765_);
lean_inc(v_k_761_);
v___x_766_ = lean_apply_2(v_inst_757_, v_k_761_, v_k_x27_765_);
v___x_767_ = lean_unbox(v___x_766_);
if (v___x_767_ == 0)
{
lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_768_ = lean_unsigned_to_nat(1u);
v___x_769_ = lean_nat_add(v_i_760_, v___x_768_);
lean_dec(v_i_760_);
v_i_760_ = v___x_769_;
goto _start;
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; 
lean_dec(v_k_761_);
lean_dec_ref(v_inst_757_);
v___x_771_ = lean_array_fget_borrowed(v_vals_759_, v_i_760_);
lean_dec(v_i_760_);
lean_inc(v___x_771_);
lean_inc(v_k_x27_765_);
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v_k_x27_765_);
lean_ctor_set(v___x_772_, 1, v___x_771_);
v___x_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_773_, 0, v___x_772_);
return v___x_773_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg___boxed(lean_object* v_inst_774_, lean_object* v_keys_775_, lean_object* v_vals_776_, lean_object* v_i_777_, lean_object* v_k_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_774_, v_keys_775_, v_vals_776_, v_i_777_, v_k_778_);
lean_dec_ref(v_vals_776_);
lean_dec_ref(v_keys_775_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(lean_object* v_inst_780_, lean_object* v_x_781_, size_t v_x_782_, lean_object* v_x_783_){
_start:
{
if (lean_obj_tag(v_x_781_) == 0)
{
lean_object* v_es_784_; lean_object* v___x_785_; size_t v___x_786_; size_t v___x_787_; lean_object* v_j_788_; lean_object* v___x_789_; 
v_es_784_ = lean_ctor_get(v_x_781_, 0);
lean_inc_ref(v_es_784_);
lean_dec_ref_known(v_x_781_, 1);
v___x_785_ = lean_box(2);
v___x_786_ = ((size_t)31ULL);
v___x_787_ = lean_usize_land(v_x_782_, v___x_786_);
v_j_788_ = lean_usize_to_nat(v___x_787_);
v___x_789_ = lean_array_get(v___x_785_, v_es_784_, v_j_788_);
lean_dec(v_j_788_);
lean_dec_ref(v_es_784_);
switch(lean_obj_tag(v___x_789_))
{
case 0:
{
lean_object* v_key_790_; lean_object* v_val_791_; lean_object* v___x_792_; uint8_t v___x_793_; 
v_key_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc_n(v_key_790_, 2);
v_val_791_ = lean_ctor_get(v___x_789_, 1);
lean_inc(v_val_791_);
lean_dec_ref_known(v___x_789_, 2);
v___x_792_ = lean_apply_2(v_inst_780_, v_x_783_, v_key_790_);
v___x_793_ = lean_unbox(v___x_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; 
lean_dec(v_val_791_);
lean_dec(v_key_790_);
v___x_794_ = lean_box(0);
return v___x_794_;
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_795_, 0, v_key_790_);
lean_ctor_set(v___x_795_, 1, v_val_791_);
v___x_796_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_796_, 0, v___x_795_);
return v___x_796_;
}
}
case 1:
{
lean_object* v_node_797_; size_t v___x_798_; size_t v___x_799_; 
v_node_797_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_node_797_);
lean_dec_ref_known(v___x_789_, 1);
v___x_798_ = ((size_t)5ULL);
v___x_799_ = lean_usize_shift_right(v_x_782_, v___x_798_);
v_x_781_ = v_node_797_;
v_x_782_ = v___x_799_;
goto _start;
}
default: 
{
lean_object* v___x_801_; 
lean_dec(v_x_783_);
lean_dec_ref(v_inst_780_);
v___x_801_ = lean_box(0);
return v___x_801_;
}
}
}
else
{
lean_object* v_ks_802_; lean_object* v_vs_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v_ks_802_ = lean_ctor_get(v_x_781_, 0);
lean_inc_ref(v_ks_802_);
v_vs_803_ = lean_ctor_get(v_x_781_, 1);
lean_inc_ref(v_vs_803_);
lean_dec_ref_known(v_x_781_, 2);
v___x_804_ = lean_unsigned_to_nat(0u);
v___x_805_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_780_, v_ks_802_, v_vs_803_, v___x_804_, v_x_783_);
lean_dec_ref(v_vs_803_);
lean_dec_ref(v_ks_802_);
return v___x_805_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg___boxed(lean_object* v_inst_806_, lean_object* v_x_807_, lean_object* v_x_808_, lean_object* v_x_809_){
_start:
{
size_t v_x_819__boxed_810_; lean_object* v_res_811_; 
v_x_819__boxed_810_ = lean_unbox_usize(v_x_808_);
lean_dec(v_x_808_);
v_res_811_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_806_, v_x_807_, v_x_819__boxed_810_, v_x_809_);
return v_res_811_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(lean_object* v_inst_812_, lean_object* v_inst_813_, lean_object* v_x_814_, lean_object* v_x_815_){
_start:
{
lean_object* v___x_816_; uint64_t v___x_817_; size_t v___x_818_; lean_object* v___x_819_; 
lean_inc(v_x_815_);
v___x_816_ = lean_apply_1(v_inst_813_, v_x_815_);
v___x_817_ = lean_unbox_uint64(v___x_816_);
lean_dec_ref(v___x_816_);
v___x_818_ = lean_uint64_to_usize(v___x_817_);
lean_inc_ref(v_x_814_);
v___x_819_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_812_, v_x_814_, v___x_818_, v_x_815_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg___boxed(lean_object* v_inst_820_, lean_object* v_inst_821_, lean_object* v_x_822_, lean_object* v_x_823_){
_start:
{
lean_object* v_res_824_; 
v_res_824_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_820_, v_inst_821_, v_x_822_, v_x_823_);
lean_dec_ref(v_x_822_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(lean_object* v_inst_825_, lean_object* v_inst_826_, lean_object* v_x_827_, lean_object* v___y_828_){
_start:
{
lean_object* v___x_829_; 
v___x_829_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_825_, v_inst_826_, v_x_827_, v___y_828_);
if (lean_obj_tag(v___x_829_) == 0)
{
lean_object* v___x_830_; 
v___x_830_ = lean_box(0);
return v___x_830_;
}
else
{
lean_object* v_val_831_; lean_object* v___x_833_; uint8_t v_isShared_834_; uint8_t v_isSharedCheck_839_; 
v_val_831_ = lean_ctor_get(v___x_829_, 0);
v_isSharedCheck_839_ = !lean_is_exclusive(v___x_829_);
if (v_isSharedCheck_839_ == 0)
{
v___x_833_ = v___x_829_;
v_isShared_834_ = v_isSharedCheck_839_;
goto v_resetjp_832_;
}
else
{
lean_inc(v_val_831_);
lean_dec(v___x_829_);
v___x_833_ = lean_box(0);
v_isShared_834_ = v_isSharedCheck_839_;
goto v_resetjp_832_;
}
v_resetjp_832_:
{
lean_object* v_fst_835_; lean_object* v___x_837_; 
v_fst_835_ = lean_ctor_get(v_val_831_, 0);
lean_inc(v_fst_835_);
lean_dec(v_val_831_);
if (v_isShared_834_ == 0)
{
lean_ctor_set(v___x_833_, 0, v_fst_835_);
v___x_837_ = v___x_833_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_fst_835_);
v___x_837_ = v_reuseFailAlloc_838_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
return v___x_837_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg___boxed(lean_object* v_inst_840_, lean_object* v_inst_841_, lean_object* v_x_842_, lean_object* v___y_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(v_inst_840_, v_inst_841_, v_x_842_, v___y_843_);
lean_dec_ref(v_x_842_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4(lean_object* v_00_u03b1_845_, lean_object* v_inst_846_, lean_object* v_inst_847_, lean_object* v_x_848_, lean_object* v___y_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4___redArg(v_inst_846_, v_inst_847_, v_x_848_, v___y_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__4___boxed(lean_object* v_00_u03b1_851_, lean_object* v_inst_852_, lean_object* v_inst_853_, lean_object* v_x_854_, lean_object* v___y_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l_Lean_ShareCommon_persistentObjectFactory___elam__4(v_00_u03b1_851_, v_inst_852_, v_inst_853_, v_x_854_, v___y_855_);
lean_dec_ref(v_x_854_);
return v_res_856_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_857_; 
v___x_857_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_857_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_858_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__0);
v___x_859_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg(){
_start:
{
lean_object* v___x_861_; 
v___x_861_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___closed__1);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg___boxed(lean_object* v___dummy_862_){
_start:
{
lean_object* v_res_863_; 
v_res_863_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg();
return v_res_863_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0(void){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___redArg();
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0(lean_object* v_00_u03b1_865_, lean_object* v_00_u03b2_866_, lean_object* v_inst_867_, lean_object* v_inst_868_, lean_object* v_x_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___boxed(lean_object* v_00_u03b1_871_, lean_object* v_00_u03b2_872_, lean_object* v_inst_873_, lean_object* v_inst_874_, lean_object* v_x_875_){
_start:
{
lean_object* v_res_876_; 
v_res_876_ = l_Lean_ShareCommon_persistentObjectFactory___elam__0(v_00_u03b1_871_, v_00_u03b2_872_, v_inst_873_, v_inst_874_, v_x_875_);
lean_dec(v_x_875_);
lean_dec_ref(v_inst_874_);
lean_dec_ref(v_inst_873_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3(lean_object* v_00_u03b1_877_, lean_object* v_inst_878_, lean_object* v_inst_879_, lean_object* v_x_880_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___boxed(lean_object* v_00_u03b1_882_, lean_object* v_inst_883_, lean_object* v_inst_884_, lean_object* v_x_885_){
_start:
{
lean_object* v_res_886_; 
v_res_886_ = l_Lean_ShareCommon_persistentObjectFactory___elam__3(v_00_u03b1_882_, v_inst_883_, v_inst_884_, v_x_885_);
lean_dec(v_x_885_);
lean_dec_ref(v_inst_884_);
lean_dec_ref(v_inst_883_);
return v_res_886_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(lean_object* v_inst_887_, lean_object* v_x_888_, lean_object* v_x_889_, lean_object* v_x_890_, lean_object* v_x_891_){
_start:
{
lean_object* v_ks_892_; lean_object* v_vs_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_918_; 
v_ks_892_ = lean_ctor_get(v_x_888_, 0);
v_vs_893_ = lean_ctor_get(v_x_888_, 1);
v_isSharedCheck_918_ = !lean_is_exclusive(v_x_888_);
if (v_isSharedCheck_918_ == 0)
{
v___x_895_ = v_x_888_;
v_isShared_896_ = v_isSharedCheck_918_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_vs_893_);
lean_inc(v_ks_892_);
lean_dec(v_x_888_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_918_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_897_; uint8_t v___x_898_; 
v___x_897_ = lean_array_get_size(v_ks_892_);
v___x_898_ = lean_nat_dec_lt(v_x_889_, v___x_897_);
if (v___x_898_ == 0)
{
lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_902_; 
lean_dec(v_x_889_);
lean_dec_ref(v_inst_887_);
v___x_899_ = lean_array_push(v_ks_892_, v_x_890_);
v___x_900_ = lean_array_push(v_vs_893_, v_x_891_);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 1, v___x_900_);
lean_ctor_set(v___x_895_, 0, v___x_899_);
v___x_902_ = v___x_895_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v___x_899_);
lean_ctor_set(v_reuseFailAlloc_903_, 1, v___x_900_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
else
{
lean_object* v_k_x27_904_; lean_object* v___x_905_; uint8_t v___x_906_; 
v_k_x27_904_ = lean_array_fget_borrowed(v_ks_892_, v_x_889_);
lean_inc_ref(v_inst_887_);
lean_inc(v_k_x27_904_);
lean_inc(v_x_890_);
v___x_905_ = lean_apply_2(v_inst_887_, v_x_890_, v_k_x27_904_);
v___x_906_ = lean_unbox(v___x_905_);
if (v___x_906_ == 0)
{
lean_object* v___x_908_; 
if (v_isShared_896_ == 0)
{
v___x_908_ = v___x_895_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_912_; 
v_reuseFailAlloc_912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_912_, 0, v_ks_892_);
lean_ctor_set(v_reuseFailAlloc_912_, 1, v_vs_893_);
v___x_908_ = v_reuseFailAlloc_912_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_909_ = lean_unsigned_to_nat(1u);
v___x_910_ = lean_nat_add(v_x_889_, v___x_909_);
lean_dec(v_x_889_);
v_x_888_ = v___x_908_;
v_x_889_ = v___x_910_;
goto _start;
}
}
else
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_916_; 
lean_dec_ref(v_inst_887_);
v___x_913_ = lean_array_fset(v_ks_892_, v_x_889_, v_x_890_);
v___x_914_ = lean_array_fset(v_vs_893_, v_x_889_, v_x_891_);
lean_dec(v_x_889_);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 1, v___x_914_);
lean_ctor_set(v___x_895_, 0, v___x_913_);
v___x_916_ = v___x_895_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_913_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v___x_914_);
v___x_916_ = v_reuseFailAlloc_917_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
return v___x_916_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(lean_object* v_inst_919_, lean_object* v_n_920_, lean_object* v_k_921_, lean_object* v_v_922_){
_start:
{
lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_923_ = lean_unsigned_to_nat(0u);
v___x_924_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(v_inst_919_, v_n_920_, v___x_923_, v_k_921_, v_v_922_);
return v___x_924_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_925_; 
v___x_925_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(lean_object* v_inst_926_, lean_object* v_inst_927_, lean_object* v_x_928_, size_t v_x_929_, size_t v_x_930_, lean_object* v_x_931_, lean_object* v_x_932_){
_start:
{
if (lean_obj_tag(v_x_928_) == 0)
{
lean_object* v_es_933_; size_t v___x_934_; size_t v___x_935_; lean_object* v_j_936_; lean_object* v___x_937_; uint8_t v___x_938_; 
v_es_933_ = lean_ctor_get(v_x_928_, 0);
v___x_934_ = ((size_t)31ULL);
v___x_935_ = lean_usize_land(v_x_929_, v___x_934_);
v_j_936_ = lean_usize_to_nat(v___x_935_);
v___x_937_ = lean_array_get_size(v_es_933_);
v___x_938_ = lean_nat_dec_lt(v_j_936_, v___x_937_);
if (v___x_938_ == 0)
{
lean_dec(v_j_936_);
lean_dec(v_x_932_);
lean_dec(v_x_931_);
lean_dec_ref(v_inst_927_);
lean_dec_ref(v_inst_926_);
return v_x_928_;
}
else
{
lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_978_; 
lean_inc_ref(v_es_933_);
v_isSharedCheck_978_ = !lean_is_exclusive(v_x_928_);
if (v_isSharedCheck_978_ == 0)
{
lean_object* v_unused_979_; 
v_unused_979_ = lean_ctor_get(v_x_928_, 0);
lean_dec(v_unused_979_);
v___x_940_ = v_x_928_;
v_isShared_941_ = v_isSharedCheck_978_;
goto v_resetjp_939_;
}
else
{
lean_dec(v_x_928_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_978_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v_v_942_; lean_object* v___x_943_; lean_object* v_xs_x27_944_; lean_object* v___y_946_; 
v_v_942_ = lean_array_fget(v_es_933_, v_j_936_);
v___x_943_ = lean_box(0);
v_xs_x27_944_ = lean_array_fset(v_es_933_, v_j_936_, v___x_943_);
switch(lean_obj_tag(v_v_942_))
{
case 0:
{
lean_object* v_key_951_; lean_object* v_val_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_963_; 
lean_dec_ref(v_inst_927_);
v_key_951_ = lean_ctor_get(v_v_942_, 0);
v_val_952_ = lean_ctor_get(v_v_942_, 1);
v_isSharedCheck_963_ = !lean_is_exclusive(v_v_942_);
if (v_isSharedCheck_963_ == 0)
{
v___x_954_ = v_v_942_;
v_isShared_955_ = v_isSharedCheck_963_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_val_952_);
lean_inc(v_key_951_);
lean_dec(v_v_942_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_963_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_956_; uint8_t v___x_957_; 
lean_inc(v_key_951_);
lean_inc(v_x_931_);
v___x_956_ = lean_apply_2(v_inst_926_, v_x_931_, v_key_951_);
v___x_957_ = lean_unbox(v___x_956_);
if (v___x_957_ == 0)
{
lean_object* v___x_958_; lean_object* v___x_959_; 
lean_del_object(v___x_954_);
v___x_958_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_951_, v_val_952_, v_x_931_, v_x_932_);
v___x_959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_959_, 0, v___x_958_);
v___y_946_ = v___x_959_;
goto v___jp_945_;
}
else
{
lean_object* v___x_961_; 
lean_dec(v_val_952_);
lean_dec(v_key_951_);
if (v_isShared_955_ == 0)
{
lean_ctor_set(v___x_954_, 1, v_x_932_);
lean_ctor_set(v___x_954_, 0, v_x_931_);
v___x_961_ = v___x_954_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v_x_931_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v_x_932_);
v___x_961_ = v_reuseFailAlloc_962_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
v___y_946_ = v___x_961_;
goto v___jp_945_;
}
}
}
}
case 1:
{
lean_object* v_node_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_976_; 
v_node_964_ = lean_ctor_get(v_v_942_, 0);
v_isSharedCheck_976_ = !lean_is_exclusive(v_v_942_);
if (v_isSharedCheck_976_ == 0)
{
v___x_966_ = v_v_942_;
v_isShared_967_ = v_isSharedCheck_976_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_node_964_);
lean_dec(v_v_942_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_976_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
size_t v___x_968_; size_t v___x_969_; size_t v___x_970_; size_t v___x_971_; lean_object* v___x_972_; lean_object* v___x_974_; 
v___x_968_ = ((size_t)5ULL);
v___x_969_ = lean_usize_shift_right(v_x_929_, v___x_968_);
v___x_970_ = ((size_t)1ULL);
v___x_971_ = lean_usize_add(v_x_930_, v___x_970_);
v___x_972_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_926_, v_inst_927_, v_node_964_, v___x_969_, v___x_971_, v_x_931_, v_x_932_);
if (v_isShared_967_ == 0)
{
lean_ctor_set(v___x_966_, 0, v___x_972_);
v___x_974_ = v___x_966_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v___x_972_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
v___y_946_ = v___x_974_;
goto v___jp_945_;
}
}
}
default: 
{
lean_object* v___x_977_; 
lean_dec_ref(v_inst_927_);
lean_dec_ref(v_inst_926_);
v___x_977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_977_, 0, v_x_931_);
lean_ctor_set(v___x_977_, 1, v_x_932_);
v___y_946_ = v___x_977_;
goto v___jp_945_;
}
}
v___jp_945_:
{
lean_object* v___x_947_; lean_object* v___x_949_; 
v___x_947_ = lean_array_fset(v_xs_x27_944_, v_j_936_, v___y_946_);
lean_dec(v_j_936_);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 0, v___x_947_);
v___x_949_ = v___x_940_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_947_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
return v___x_949_;
}
}
}
}
}
else
{
lean_object* v_ks_980_; lean_object* v_vs_981_; lean_object* v___x_983_; uint8_t v_isShared_984_; uint8_t v_isSharedCheck_999_; 
v_ks_980_ = lean_ctor_get(v_x_928_, 0);
v_vs_981_ = lean_ctor_get(v_x_928_, 1);
v_isSharedCheck_999_ = !lean_is_exclusive(v_x_928_);
if (v_isSharedCheck_999_ == 0)
{
v___x_983_ = v_x_928_;
v_isShared_984_ = v_isSharedCheck_999_;
goto v_resetjp_982_;
}
else
{
lean_inc(v_vs_981_);
lean_inc(v_ks_980_);
lean_dec(v_x_928_);
v___x_983_ = lean_box(0);
v_isShared_984_ = v_isSharedCheck_999_;
goto v_resetjp_982_;
}
v_resetjp_982_:
{
lean_object* v___x_986_; 
if (v_isShared_984_ == 0)
{
v___x_986_ = v___x_983_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_ks_980_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v_vs_981_);
v___x_986_ = v_reuseFailAlloc_998_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
lean_object* v_newNode_987_; size_t v___x_988_; uint8_t v___x_989_; 
lean_inc_ref(v_inst_926_);
v_newNode_987_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(v_inst_926_, v___x_986_, v_x_931_, v_x_932_);
v___x_988_ = ((size_t)7ULL);
v___x_989_ = lean_usize_dec_le(v___x_988_, v_x_930_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_990_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_987_);
v___x_991_ = lean_unsigned_to_nat(4u);
v___x_992_ = lean_nat_dec_lt(v___x_990_, v___x_991_);
lean_dec(v___x_990_);
if (v___x_992_ == 0)
{
lean_object* v_ks_993_; lean_object* v_vs_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; 
v_ks_993_ = lean_ctor_get(v_newNode_987_, 0);
lean_inc_ref(v_ks_993_);
v_vs_994_ = lean_ctor_get(v_newNode_987_, 1);
lean_inc_ref(v_vs_994_);
lean_dec_ref(v_newNode_987_);
v___x_995_ = lean_unsigned_to_nat(0u);
v___x_996_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___closed__0);
v___x_997_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_926_, v_inst_927_, v_x_930_, v_ks_993_, v_vs_994_, v___x_995_, v___x_996_);
lean_dec_ref(v_vs_994_);
lean_dec_ref(v_ks_993_);
return v___x_997_;
}
else
{
lean_dec_ref(v_inst_927_);
lean_dec_ref(v_inst_926_);
return v_newNode_987_;
}
}
else
{
lean_dec_ref(v_inst_927_);
lean_dec_ref(v_inst_926_);
return v_newNode_987_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(lean_object* v_inst_1000_, lean_object* v_inst_1001_, size_t v_depth_1002_, lean_object* v_keys_1003_, lean_object* v_vals_1004_, lean_object* v_i_1005_, lean_object* v_entries_1006_){
_start:
{
lean_object* v___x_1007_; uint8_t v___x_1008_; 
v___x_1007_ = lean_array_get_size(v_keys_1003_);
v___x_1008_ = lean_nat_dec_lt(v_i_1005_, v___x_1007_);
if (v___x_1008_ == 0)
{
lean_dec(v_i_1005_);
lean_dec_ref(v_inst_1001_);
lean_dec_ref(v_inst_1000_);
return v_entries_1006_;
}
else
{
lean_object* v_k_1009_; lean_object* v_v_1010_; lean_object* v___x_1011_; uint64_t v___x_1012_; size_t v_h_1013_; size_t v___x_1014_; lean_object* v___x_1015_; size_t v___x_1016_; size_t v___x_1017_; size_t v___x_1018_; size_t v_h_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v_k_1009_ = lean_array_fget_borrowed(v_keys_1003_, v_i_1005_);
v_v_1010_ = lean_array_fget_borrowed(v_vals_1004_, v_i_1005_);
lean_inc_ref_n(v_inst_1001_, 2);
lean_inc_n(v_k_1009_, 2);
v___x_1011_ = lean_apply_1(v_inst_1001_, v_k_1009_);
v___x_1012_ = lean_unbox_uint64(v___x_1011_);
lean_dec_ref(v___x_1011_);
v_h_1013_ = lean_uint64_to_usize(v___x_1012_);
v___x_1014_ = ((size_t)5ULL);
v___x_1015_ = lean_unsigned_to_nat(1u);
v___x_1016_ = ((size_t)1ULL);
v___x_1017_ = lean_usize_sub(v_depth_1002_, v___x_1016_);
v___x_1018_ = lean_usize_mul(v___x_1014_, v___x_1017_);
v_h_1019_ = lean_usize_shift_right(v_h_1013_, v___x_1018_);
v___x_1020_ = lean_nat_add(v_i_1005_, v___x_1015_);
lean_dec(v_i_1005_);
lean_inc(v_v_1010_);
lean_inc_ref(v_inst_1000_);
v___x_1021_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1000_, v_inst_1001_, v_entries_1006_, v_h_1019_, v_depth_1002_, v_k_1009_, v_v_1010_);
v_i_1005_ = v___x_1020_;
v_entries_1006_ = v___x_1021_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg___boxed(lean_object* v_inst_1023_, lean_object* v_inst_1024_, lean_object* v_depth_1025_, lean_object* v_keys_1026_, lean_object* v_vals_1027_, lean_object* v_i_1028_, lean_object* v_entries_1029_){
_start:
{
size_t v_depth_boxed_1030_; lean_object* v_res_1031_; 
v_depth_boxed_1030_ = lean_unbox_usize(v_depth_1025_);
lean_dec(v_depth_1025_);
v_res_1031_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_1023_, v_inst_1024_, v_depth_boxed_1030_, v_keys_1026_, v_vals_1027_, v_i_1028_, v_entries_1029_);
lean_dec_ref(v_vals_1027_);
lean_dec_ref(v_keys_1026_);
return v_res_1031_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg___boxed(lean_object* v_inst_1032_, lean_object* v_inst_1033_, lean_object* v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_, lean_object* v_x_1038_){
_start:
{
size_t v_x_1076__boxed_1039_; size_t v_x_1077__boxed_1040_; lean_object* v_res_1041_; 
v_x_1076__boxed_1039_ = lean_unbox_usize(v_x_1035_);
lean_dec(v_x_1035_);
v_x_1077__boxed_1040_ = lean_unbox_usize(v_x_1036_);
lean_dec(v_x_1036_);
v_res_1041_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1032_, v_inst_1033_, v_x_1034_, v_x_1076__boxed_1039_, v_x_1077__boxed_1040_, v_x_1037_, v_x_1038_);
return v_res_1041_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(lean_object* v_inst_1042_, lean_object* v_inst_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_){
_start:
{
lean_object* v___x_1047_; uint64_t v___x_1048_; size_t v___x_1049_; size_t v___x_1050_; lean_object* v___x_1051_; 
lean_inc_ref(v_inst_1043_);
lean_inc(v_x_1045_);
v___x_1047_ = lean_apply_1(v_inst_1043_, v_x_1045_);
v___x_1048_ = lean_unbox_uint64(v___x_1047_);
lean_dec_ref(v___x_1047_);
v___x_1049_ = lean_uint64_to_usize(v___x_1048_);
v___x_1050_ = ((size_t)1ULL);
v___x_1051_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1042_, v_inst_1043_, v_x_1044_, v___x_1049_, v___x_1050_, v_x_1045_, v_x_1046_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2(lean_object* v_00_u03b1_1052_, lean_object* v_00_u03b2_1053_, lean_object* v_inst_1054_, lean_object* v_inst_1055_, lean_object* v_x_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
lean_object* v___x_1059_; 
v___x_1059_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1054_, v_inst_1055_, v_x_1056_, v___y_1057_, v___y_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5___redArg(lean_object* v_inst_1060_, lean_object* v_inst_1061_, lean_object* v_x_1062_, lean_object* v___y_1063_){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1064_ = lean_box(0);
v___x_1065_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1060_, v_inst_1061_, v_x_1062_, v___y_1063_, v___x_1064_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__5(lean_object* v_00_u03b1_1066_, lean_object* v_inst_1067_, lean_object* v_inst_1068_, lean_object* v_x_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = l_Lean_ShareCommon_persistentObjectFactory___elam__5___redArg(v_inst_1067_, v_inst_1068_, v_x_1069_, v___y_1070_);
return v___x_1071_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory___closed__7(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = ((lean_object*)(l_Lean_ShareCommon_persistentObjectFactory___closed__6));
v___x_1086_ = l_ShareCommon_StateFactory_mk(v___x_1085_);
return v___x_1086_;
}
}
static lean_object* _init_l_Lean_ShareCommon_persistentObjectFactory(void){
_start:
{
lean_object* v___x_1087_; 
v___x_1087_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___closed__7, &l_Lean_ShareCommon_persistentObjectFactory___closed__7_once, _init_l_Lean_ShareCommon_persistentObjectFactory___closed__7);
return v___x_1087_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0(lean_object* v_00_u03b1_1088_, lean_object* v_inst_1089_, lean_object* v_inst_1090_, lean_object* v_00_u03b2_1091_){
_start:
{
lean_object* v___x_1092_; 
v___x_1092_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0___boxed(lean_object* v_00_u03b1_1093_, lean_object* v_inst_1094_, lean_object* v_inst_1095_, lean_object* v_00_u03b2_1096_){
_start:
{
lean_object* v_res_1097_; 
v_res_1097_ = l_Lean_PersistentHashMap_empty___at___00Lean_ShareCommon_persistentObjectFactory___elam__0_spec__0(v_00_u03b1_1093_, v_inst_1094_, v_inst_1095_, v_00_u03b2_1096_);
lean_dec_ref(v_inst_1095_);
lean_dec_ref(v_inst_1094_);
return v_res_1097_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg(lean_object* v_inst_1098_, lean_object* v_inst_1099_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1100_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg___boxed(lean_object* v_inst_1101_, lean_object* v_inst_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_Lean_ShareCommon_persistentObjectFactory___elam__0___redArg(v_inst_1101_, v_inst_1102_);
lean_dec_ref(v_inst_1102_);
lean_dec_ref(v_inst_1101_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg(lean_object* v_inst_1104_, lean_object* v_inst_1105_, lean_object* v_x_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v___x_1108_; 
v___x_1108_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_1104_, v_inst_1105_, v_x_1106_, v___y_1107_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg___boxed(lean_object* v_inst_1109_, lean_object* v_inst_1110_, lean_object* v_x_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v_res_1113_; 
v_res_1113_ = l_Lean_ShareCommon_persistentObjectFactory___elam__1___redArg(v_inst_1109_, v_inst_1110_, v_x_1111_, v___y_1112_);
lean_dec_ref(v_x_1111_);
return v_res_1113_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__2___redArg(lean_object* v_inst_1114_, lean_object* v_inst_1115_, lean_object* v_x_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v___x_1119_; 
v___x_1119_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1114_, v_inst_1115_, v_x_1116_, v___y_1117_, v___y_1118_);
return v___x_1119_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg(lean_object* v_inst_1120_, lean_object* v_inst_1121_){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = lean_obj_once(&l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0, &l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0_once, _init_l_Lean_ShareCommon_persistentObjectFactory___elam__0___closed__0);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg___boxed(lean_object* v_inst_1123_, lean_object* v_inst_1124_){
_start:
{
lean_object* v_res_1125_; 
v_res_1125_ = l_Lean_ShareCommon_persistentObjectFactory___elam__3___redArg(v_inst_1123_, v_inst_1124_);
lean_dec_ref(v_inst_1124_);
lean_dec_ref(v_inst_1123_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2(lean_object* v_00_u03b1_1126_, lean_object* v_inst_1127_, lean_object* v_inst_1128_, lean_object* v_00_u03b2_1129_, lean_object* v_x_1130_, lean_object* v_x_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___redArg(v_inst_1127_, v_inst_1128_, v_x_1130_, v_x_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2___boxed(lean_object* v_00_u03b1_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_00_u03b2_1136_, lean_object* v_x_1137_, lean_object* v_x_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2(v_00_u03b1_1133_, v_inst_1134_, v_inst_1135_, v_00_u03b2_1136_, v_x_1137_, v_x_1138_);
lean_dec_ref(v_x_1137_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4(lean_object* v_00_u03b1_1140_, lean_object* v_inst_1141_, lean_object* v_inst_1142_, lean_object* v_00_u03b2_1143_, lean_object* v_x_1144_, lean_object* v_x_1145_, lean_object* v_x_1146_){
_start:
{
lean_object* v___x_1147_; 
v___x_1147_ = l_Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4___redArg(v_inst_1141_, v_inst_1142_, v_x_1144_, v_x_1145_, v_x_1146_);
return v___x_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7(lean_object* v_00_u03b1_1148_, lean_object* v_inst_1149_, lean_object* v_inst_1150_, lean_object* v_00_u03b2_1151_, lean_object* v_x_1152_, lean_object* v_x_1153_){
_start:
{
lean_object* v___x_1154_; 
v___x_1154_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___redArg(v_inst_1149_, v_inst_1150_, v_x_1152_, v_x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7___boxed(lean_object* v_00_u03b1_1155_, lean_object* v_inst_1156_, lean_object* v_inst_1157_, lean_object* v_00_u03b2_1158_, lean_object* v_x_1159_, lean_object* v_x_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7(v_00_u03b1_1155_, v_inst_1156_, v_inst_1157_, v_00_u03b2_1158_, v_x_1159_, v_x_1160_);
lean_dec_ref(v_x_1159_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3(lean_object* v_00_u03b1_1162_, lean_object* v_inst_1163_, lean_object* v_00_u03b2_1164_, lean_object* v_x_1165_, size_t v_x_1166_, lean_object* v_x_1167_){
_start:
{
lean_object* v___x_1168_; 
lean_inc_ref(v_x_1165_);
v___x_1168_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___redArg(v_inst_1163_, v_x_1165_, v_x_1166_, v_x_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1169_, lean_object* v_inst_1170_, lean_object* v_00_u03b2_1171_, lean_object* v_x_1172_, lean_object* v_x_1173_, lean_object* v_x_1174_){
_start:
{
size_t v_x_1453__boxed_1175_; lean_object* v_res_1176_; 
v_x_1453__boxed_1175_ = lean_unbox_usize(v_x_1173_);
lean_dec(v_x_1173_);
v_res_1176_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3(v_00_u03b1_1169_, v_inst_1170_, v_00_u03b2_1171_, v_x_1172_, v_x_1453__boxed_1175_, v_x_1174_);
lean_dec_ref(v_x_1172_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6(lean_object* v_00_u03b1_1177_, lean_object* v_inst_1178_, lean_object* v_inst_1179_, lean_object* v_00_u03b2_1180_, lean_object* v_x_1181_, size_t v_x_1182_, size_t v_x_1183_, lean_object* v_x_1184_, lean_object* v_x_1185_){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___redArg(v_inst_1178_, v_inst_1179_, v_x_1181_, v_x_1182_, v_x_1183_, v_x_1184_, v_x_1185_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1187_, lean_object* v_inst_1188_, lean_object* v_inst_1189_, lean_object* v_00_u03b2_1190_, lean_object* v_x_1191_, lean_object* v_x_1192_, lean_object* v_x_1193_, lean_object* v_x_1194_, lean_object* v_x_1195_){
_start:
{
size_t v_x_1471__boxed_1196_; size_t v_x_1472__boxed_1197_; lean_object* v_res_1198_; 
v_x_1471__boxed_1196_ = lean_unbox_usize(v_x_1192_);
lean_dec(v_x_1192_);
v_x_1472__boxed_1197_ = lean_unbox_usize(v_x_1193_);
lean_dec(v_x_1193_);
v_res_1198_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6(v_00_u03b1_1187_, v_inst_1188_, v_inst_1189_, v_00_u03b2_1190_, v_x_1191_, v_x_1471__boxed_1196_, v_x_1472__boxed_1197_, v_x_1194_, v_x_1195_);
return v_res_1198_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10(lean_object* v_00_u03b1_1199_, lean_object* v_inst_1200_, lean_object* v_00_u03b2_1201_, lean_object* v_x_1202_, size_t v_x_1203_, lean_object* v_x_1204_){
_start:
{
lean_object* v___x_1205_; 
lean_inc_ref(v_x_1202_);
v___x_1205_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___redArg(v_inst_1200_, v_x_1202_, v_x_1203_, v_x_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10___boxed(lean_object* v_00_u03b1_1206_, lean_object* v_inst_1207_, lean_object* v_00_u03b2_1208_, lean_object* v_x_1209_, lean_object* v_x_1210_, lean_object* v_x_1211_){
_start:
{
size_t v_x_1496__boxed_1212_; lean_object* v_res_1213_; 
v_x_1496__boxed_1212_ = lean_unbox_usize(v_x_1210_);
lean_dec(v_x_1210_);
v_res_1213_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10(v_00_u03b1_1206_, v_inst_1207_, v_00_u03b2_1208_, v_x_1209_, v_x_1496__boxed_1212_, v_x_1211_);
lean_dec_ref(v_x_1209_);
return v_res_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(lean_object* v_00_u03b1_1214_, lean_object* v_inst_1215_, lean_object* v_00_u03b2_1216_, lean_object* v_keys_1217_, lean_object* v_vals_1218_, lean_object* v_heq_1219_, lean_object* v_i_1220_, lean_object* v_k_1221_){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___redArg(v_inst_1215_, v_keys_1217_, v_vals_1218_, v_i_1220_, v_k_1221_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8___boxed(lean_object* v_00_u03b1_1223_, lean_object* v_inst_1224_, lean_object* v_00_u03b2_1225_, lean_object* v_keys_1226_, lean_object* v_vals_1227_, lean_object* v_heq_1228_, lean_object* v_i_1229_, lean_object* v_k_1230_){
_start:
{
lean_object* v_res_1231_; 
v_res_1231_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__1_spec__2_spec__3_spec__8(v_00_u03b1_1223_, v_inst_1224_, v_00_u03b2_1225_, v_keys_1226_, v_vals_1227_, v_heq_1228_, v_i_1229_, v_k_1230_);
lean_dec_ref(v_vals_1227_);
lean_dec_ref(v_keys_1226_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11(lean_object* v_00_u03b1_1232_, lean_object* v_inst_1233_, lean_object* v_00_u03b2_1234_, lean_object* v_n_1235_, lean_object* v_k_1236_, lean_object* v_v_1237_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11___redArg(v_inst_1233_, v_n_1235_, v_k_1236_, v_v_1237_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(lean_object* v_00_u03b1_1239_, lean_object* v_inst_1240_, lean_object* v_inst_1241_, lean_object* v_00_u03b2_1242_, size_t v_depth_1243_, lean_object* v_keys_1244_, lean_object* v_vals_1245_, lean_object* v_heq_1246_, lean_object* v_i_1247_, lean_object* v_entries_1248_){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___redArg(v_inst_1240_, v_inst_1241_, v_depth_1243_, v_keys_1244_, v_vals_1245_, v_i_1247_, v_entries_1248_);
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12___boxed(lean_object* v_00_u03b1_1250_, lean_object* v_inst_1251_, lean_object* v_inst_1252_, lean_object* v_00_u03b2_1253_, lean_object* v_depth_1254_, lean_object* v_keys_1255_, lean_object* v_vals_1256_, lean_object* v_heq_1257_, lean_object* v_i_1258_, lean_object* v_entries_1259_){
_start:
{
size_t v_depth_boxed_1260_; lean_object* v_res_1261_; 
v_depth_boxed_1260_ = lean_unbox_usize(v_depth_1254_);
lean_dec(v_depth_1254_);
v_res_1261_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__12(v_00_u03b1_1250_, v_inst_1251_, v_inst_1252_, v_00_u03b2_1253_, v_depth_boxed_1260_, v_keys_1255_, v_vals_1256_, v_heq_1257_, v_i_1258_, v_entries_1259_);
lean_dec_ref(v_vals_1256_);
lean_dec_ref(v_keys_1255_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(lean_object* v_00_u03b1_1262_, lean_object* v_inst_1263_, lean_object* v_00_u03b2_1264_, lean_object* v_keys_1265_, lean_object* v_vals_1266_, lean_object* v_heq_1267_, lean_object* v_i_1268_, lean_object* v_k_1269_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___redArg(v_inst_1263_, v_keys_1265_, v_vals_1266_, v_i_1268_, v_k_1269_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15___boxed(lean_object* v_00_u03b1_1271_, lean_object* v_inst_1272_, lean_object* v_00_u03b2_1273_, lean_object* v_keys_1274_, lean_object* v_vals_1275_, lean_object* v_heq_1276_, lean_object* v_i_1277_, lean_object* v_k_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00Lean_ShareCommon_persistentObjectFactory___elam__4_spec__7_spec__10_spec__15(v_00_u03b1_1271_, v_inst_1272_, v_00_u03b2_1273_, v_keys_1274_, v_vals_1275_, v_heq_1276_, v_i_1277_, v_k_1278_);
lean_dec_ref(v_vals_1275_);
lean_dec_ref(v_keys_1274_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13(lean_object* v_00_u03b1_1280_, lean_object* v_inst_1281_, lean_object* v_00_u03b2_1282_, lean_object* v_x_1283_, lean_object* v_x_1284_, lean_object* v_x_1285_, lean_object* v_x_1286_){
_start:
{
lean_object* v___x_1287_; 
v___x_1287_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_ShareCommon_persistentObjectFactory___elam__2_spec__4_spec__6_spec__11_spec__13___redArg(v_inst_1281_, v_x_1283_, v_x_1284_, v_x_1285_, v_x_1286_);
return v___x_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(lean_object* v_inst_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_){
_start:
{
lean_object* v_toApplicative_1291_; lean_object* v_toPure_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v_toApplicative_1291_ = lean_ctor_get(v_inst_1288_, 0);
lean_inc_ref(v_toApplicative_1291_);
lean_dec_ref(v_inst_1288_);
v_toPure_1292_ = lean_ctor_get(v_toApplicative_1291_, 1);
lean_inc(v_toPure_1292_);
lean_dec_ref(v_toApplicative_1291_);
v___x_1293_ = l_Lean_ShareCommon_objectFactory;
v___x_1294_ = lean_state_sharecommon(v___x_1293_, v_a_1290_, v_a_1289_);
v___x_1295_ = lean_apply_2(v_toPure_1292_, lean_box(0), v___x_1294_);
return v___x_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_withShareCommon(lean_object* v_m_1296_, lean_object* v_00_u03b1_1297_, lean_object* v_inst_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(v_inst_1298_, v_a_1299_, v_a_1300_);
return v___x_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(lean_object* v_inst_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_){
_start:
{
lean_object* v_toApplicative_1305_; lean_object* v_toPure_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_toApplicative_1305_ = lean_ctor_get(v_inst_1302_, 0);
lean_inc_ref(v_toApplicative_1305_);
lean_dec_ref(v_inst_1302_);
v_toPure_1306_ = lean_ctor_get(v_toApplicative_1305_, 1);
lean_inc(v_toPure_1306_);
lean_dec_ref(v_toApplicative_1305_);
v___x_1307_ = l_Lean_ShareCommon_persistentObjectFactory;
v___x_1308_ = lean_state_sharecommon(v___x_1307_, v_a_1304_, v_a_1303_);
v___x_1309_ = lean_apply_2(v_toPure_1306_, lean_box(0), v___x_1308_);
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_withShareCommon(lean_object* v_m_1310_, lean_object* v_00_u03b1_1311_, lean_object* v_inst_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_){
_start:
{
lean_object* v___x_1315_; 
v___x_1315_ = l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(v_inst_1312_, v_a_1313_, v_a_1314_);
return v___x_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0(lean_object* v_inst_1316_, lean_object* v_00_u03b1_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
lean_object* v___x_1320_; 
v___x_1320_ = l_Lean_ShareCommon_ShareCommonT_withShareCommon___redArg(v_inst_1316_, v___y_1318_, v___y_1319_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg(lean_object* v_inst_1321_){
_start:
{
lean_object* v___f_1322_; 
v___f_1322_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1322_, 0, v_inst_1321_);
return v___f_1322_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_monadShareCommon(lean_object* v_m_1323_, lean_object* v_inst_1324_){
_start:
{
lean_object* v___f_1325_; 
v___f_1325_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_ShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1325_, 0, v_inst_1324_);
return v___f_1325_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0(lean_object* v_inst_1326_, lean_object* v_00_u03b1_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v___x_1330_; 
v___x_1330_ = l_Lean_ShareCommon_PShareCommonT_withShareCommon___redArg(v_inst_1326_, v___y_1328_, v___y_1329_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg(lean_object* v_inst_1331_){
_start:
{
lean_object* v___f_1332_; 
v___f_1332_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1332_, 0, v_inst_1331_);
return v___f_1332_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_monadShareCommon(lean_object* v_m_1333_, lean_object* v_inst_1334_){
_start:
{
lean_object* v___f_1335_; 
v___f_1335_ = lean_alloc_closure((void*)(l_Lean_ShareCommon_PShareCommonT_monadShareCommon___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1335_, 0, v_inst_1334_);
return v___f_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0(lean_object* v_x_1336_){
_start:
{
lean_object* v_fst_1337_; 
v_fst_1337_ = lean_ctor_get(v_x_1336_, 0);
lean_inc(v_fst_1337_);
return v_fst_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0___boxed(lean_object* v_x_1338_){
_start:
{
lean_object* v_res_1339_; 
v_res_1339_ = l_Lean_ShareCommon_ShareCommonT_run___redArg___lam__0(v_x_1338_);
lean_dec_ref(v_x_1338_);
return v_res_1339_;
}
}
static lean_object* _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1341_ = l_Lean_ShareCommon_objectFactory;
v___x_1342_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_1341_);
return v___x_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run___redArg(lean_object* v_inst_1343_, lean_object* v_x_1344_){
_start:
{
lean_object* v_toApplicative_1345_; lean_object* v_toFunctor_1346_; lean_object* v_map_1347_; lean_object* v___f_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; 
v_toApplicative_1345_ = lean_ctor_get(v_inst_1343_, 0);
lean_inc_ref(v_toApplicative_1345_);
lean_dec_ref(v_inst_1343_);
v_toFunctor_1346_ = lean_ctor_get(v_toApplicative_1345_, 0);
lean_inc_ref(v_toFunctor_1346_);
lean_dec_ref(v_toApplicative_1345_);
v_map_1347_ = lean_ctor_get(v_toFunctor_1346_, 0);
lean_inc(v_map_1347_);
lean_dec_ref(v_toFunctor_1346_);
v___f_1348_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1349_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1350_ = lean_apply_1(v_x_1344_, v___x_1349_);
v___x_1351_ = lean_apply_4(v_map_1347_, lean_box(0), lean_box(0), v___f_1348_, v___x_1350_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonT_run(lean_object* v_m_1352_, lean_object* v_00_u03b1_1353_, lean_object* v_inst_1354_, lean_object* v_x_1355_){
_start:
{
lean_object* v_toApplicative_1356_; lean_object* v_toFunctor_1357_; lean_object* v_map_1358_; lean_object* v___f_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v_toApplicative_1356_ = lean_ctor_get(v_inst_1354_, 0);
lean_inc_ref(v_toApplicative_1356_);
lean_dec_ref(v_inst_1354_);
v_toFunctor_1357_ = lean_ctor_get(v_toApplicative_1356_, 0);
lean_inc_ref(v_toFunctor_1357_);
lean_dec_ref(v_toApplicative_1356_);
v_map_1358_ = lean_ctor_get(v_toFunctor_1357_, 0);
lean_inc(v_map_1358_);
lean_dec_ref(v_toFunctor_1357_);
v___f_1359_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1360_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1361_ = lean_apply_1(v_x_1355_, v___x_1360_);
v___x_1362_ = lean_apply_4(v_map_1358_, lean_box(0), lean_box(0), v___f_1359_, v___x_1361_);
return v___x_1362_;
}
}
static lean_object* _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1363_ = l_Lean_ShareCommon_persistentObjectFactory;
v___x_1364_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run___redArg(lean_object* v_inst_1365_, lean_object* v_x_1366_){
_start:
{
lean_object* v_toApplicative_1367_; lean_object* v_toFunctor_1368_; lean_object* v_map_1369_; lean_object* v___f_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v_toApplicative_1367_ = lean_ctor_get(v_inst_1365_, 0);
lean_inc_ref(v_toApplicative_1367_);
lean_dec_ref(v_inst_1365_);
v_toFunctor_1368_ = lean_ctor_get(v_toApplicative_1367_, 0);
lean_inc_ref(v_toFunctor_1368_);
lean_dec_ref(v_toApplicative_1367_);
v_map_1369_ = lean_ctor_get(v_toFunctor_1368_, 0);
lean_inc(v_map_1369_);
lean_dec_ref(v_toFunctor_1368_);
v___f_1370_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1371_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1372_ = lean_apply_1(v_x_1366_, v___x_1371_);
v___x_1373_ = lean_apply_4(v_map_1369_, lean_box(0), lean_box(0), v___f_1370_, v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonT_run(lean_object* v_m_1374_, lean_object* v_00_u03b1_1375_, lean_object* v_inst_1376_, lean_object* v_x_1377_){
_start:
{
lean_object* v_toApplicative_1378_; lean_object* v_toFunctor_1379_; lean_object* v_map_1380_; lean_object* v___f_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; 
v_toApplicative_1378_ = lean_ctor_get(v_inst_1376_, 0);
lean_inc_ref(v_toApplicative_1378_);
lean_dec_ref(v_inst_1376_);
v_toFunctor_1379_ = lean_ctor_get(v_toApplicative_1378_, 0);
lean_inc_ref(v_toFunctor_1379_);
lean_dec_ref(v_toApplicative_1378_);
v_map_1380_ = lean_ctor_get(v_toFunctor_1379_, 0);
lean_inc(v_map_1380_);
lean_dec_ref(v_toFunctor_1379_);
v___f_1381_ = ((lean_object*)(l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__0));
v___x_1382_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1383_ = lean_apply_1(v_x_1377_, v___x_1382_);
v___x_1384_ = lean_apply_4(v_map_1380_, lean_box(0), lean_box(0), v___f_1381_, v___x_1383_);
return v___x_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run___redArg(lean_object* v_a_1385_){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v_fst_1388_; 
v___x_1386_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1387_ = lean_apply_1(v_a_1385_, v___x_1386_);
v_fst_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc(v_fst_1388_);
lean_dec_ref(v___x_1387_);
return v_fst_1388_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_ShareCommonM_run(lean_object* v_00_u03b1_1389_, lean_object* v_a_1390_){
_start:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v_fst_1393_; 
v___x_1391_ = lean_obj_once(&l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1, &l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1_once, _init_l_Lean_ShareCommon_ShareCommonT_run___redArg___closed__1);
v___x_1392_ = lean_apply_1(v_a_1390_, v___x_1391_);
v_fst_1393_ = lean_ctor_get(v___x_1392_, 0);
lean_inc(v_fst_1393_);
lean_dec_ref(v___x_1392_);
return v_fst_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run___redArg(lean_object* v_a_1394_){
_start:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v_fst_1397_; 
v___x_1395_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1396_ = lean_apply_1(v_a_1394_, v___x_1395_);
v_fst_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc(v_fst_1397_);
lean_dec_ref(v___x_1396_);
return v_fst_1397_;
}
}
LEAN_EXPORT lean_object* l_Lean_ShareCommon_PShareCommonM_run(lean_object* v_00_u03b1_1398_, lean_object* v_a_1399_){
_start:
{
lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v_fst_1402_; 
v___x_1400_ = lean_obj_once(&l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0, &l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0_once, _init_l_Lean_ShareCommon_PShareCommonT_run___redArg___closed__0);
v___x_1401_ = lean_apply_1(v_a_1399_, v___x_1400_);
v_fst_1402_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_fst_1402_);
lean_dec_ref(v___x_1401_);
return v_fst_1402_;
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
