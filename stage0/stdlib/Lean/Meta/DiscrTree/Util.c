// Lean compiler output
// Module: Lean.Meta.DiscrTree.Util
// Imports: public import Lean.Meta.DiscrTree.Basic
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
uint8_t l_Lean_Meta_DiscrTree_Key_lt(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_PersistentHashMap_foldlMAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed(lean_object*, lean_object*);
lean_object* l_Array_filterMapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_Key_hash___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mapM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mkNode___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mkNode(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_asNode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_asNode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeValues___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeValues(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeChildren___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeChildren(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_hasChildren(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_hasChildren___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_starChild_x3f(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__3(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isEmptyNode(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isEmptyNode___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__4_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__5_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__0_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__1_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__7_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__2_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__3_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__4_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__5_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__8_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__6_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_containsValueP(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_values___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_values___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_values___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_values___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_values___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_values___redArg___lam__1___boxed, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9_value),((lean_object*)&l_Lean_Meta_DiscrTree_values___redArg___closed__0_value)} };
static const lean_object* l_Lean_Meta_DiscrTree_values___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_values___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_toArray___redArg___closed__0_value;
static const lean_array_object l_Lean_Meta_DiscrTree_toArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_toArray___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_toArray___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_toArray___redArg___lam__1, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9_value),((lean_object*)&l_Lean_Meta_DiscrTree_toArray___redArg___closed__0_value)} };
static const lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_toArray___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_size___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_size___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_size___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_size___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size(lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_Key_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__1, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__0_value),((lean_object*)&l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__1_value)} };
static const lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mkNode___redArg(lean_object* v_vs_1_, lean_object* v_cs_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_3_ = lean_array_get_size(v_vs_1_);
v___x_4_ = lean_unsigned_to_nat(0u);
v___x_5_ = lean_nat_dec_eq(v___x_3_, v___x_4_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; 
v___x_6_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6_, 0, v_vs_1_);
lean_ctor_set(v___x_6_, 1, v_cs_2_);
return v___x_6_;
}
else
{
lean_object* v___x_7_; lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_7_ = lean_array_get_size(v_cs_2_);
v___x_8_ = lean_unsigned_to_nat(1u);
v___x_9_ = lean_nat_dec_eq(v___x_7_, v___x_8_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
v___x_10_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_10_, 0, v_vs_1_);
lean_ctor_set(v___x_10_, 1, v_cs_2_);
return v___x_10_;
}
else
{
lean_object* v___x_11_; lean_object* v_fst_12_; lean_object* v_snd_13_; lean_object* v___x_15_; uint8_t v_isShared_16_; uint8_t v_isSharedCheck_20_; 
lean_dec_ref(v_vs_1_);
v___x_11_ = lean_array_fget(v_cs_2_, v___x_4_);
lean_dec_ref(v_cs_2_);
v_fst_12_ = lean_ctor_get(v___x_11_, 0);
v_snd_13_ = lean_ctor_get(v___x_11_, 1);
v_isSharedCheck_20_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_20_ == 0)
{
v___x_15_ = v___x_11_;
v_isShared_16_ = v_isSharedCheck_20_;
goto v_resetjp_14_;
}
else
{
lean_inc(v_snd_13_);
lean_inc(v_fst_12_);
lean_dec(v___x_11_);
v___x_15_ = lean_box(0);
v_isShared_16_ = v_isSharedCheck_20_;
goto v_resetjp_14_;
}
v_resetjp_14_:
{
lean_object* v___x_18_; 
if (v_isShared_16_ == 0)
{
v___x_18_ = v___x_15_;
goto v_reusejp_17_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v_fst_12_);
lean_ctor_set(v_reuseFailAlloc_19_, 1, v_snd_13_);
v___x_18_ = v_reuseFailAlloc_19_;
goto v_reusejp_17_;
}
v_reusejp_17_:
{
return v___x_18_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mkNode(lean_object* v_00_u03b1_21_, lean_object* v_vs_22_, lean_object* v_cs_23_){
_start:
{
lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v___x_26_; 
v___x_24_ = lean_array_get_size(v_vs_22_);
v___x_25_ = lean_unsigned_to_nat(0u);
v___x_26_ = lean_nat_dec_eq(v___x_24_, v___x_25_);
if (v___x_26_ == 0)
{
lean_object* v___x_27_; 
v___x_27_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_27_, 0, v_vs_22_);
lean_ctor_set(v___x_27_, 1, v_cs_23_);
return v___x_27_;
}
else
{
lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_28_ = lean_array_get_size(v_cs_23_);
v___x_29_ = lean_unsigned_to_nat(1u);
v___x_30_ = lean_nat_dec_eq(v___x_28_, v___x_29_);
if (v___x_30_ == 0)
{
lean_object* v___x_31_; 
v___x_31_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_31_, 0, v_vs_22_);
lean_ctor_set(v___x_31_, 1, v_cs_23_);
return v___x_31_;
}
else
{
lean_object* v___x_32_; lean_object* v_fst_33_; lean_object* v_snd_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_41_; 
lean_dec_ref(v_vs_22_);
v___x_32_ = lean_array_fget(v_cs_23_, v___x_25_);
lean_dec_ref(v_cs_23_);
v_fst_33_ = lean_ctor_get(v___x_32_, 0);
v_snd_34_ = lean_ctor_get(v___x_32_, 1);
v_isSharedCheck_41_ = !lean_is_exclusive(v___x_32_);
if (v_isSharedCheck_41_ == 0)
{
v___x_36_ = v___x_32_;
v_isShared_37_ = v_isSharedCheck_41_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_snd_34_);
lean_inc(v_fst_33_);
lean_dec(v___x_32_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_41_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v___x_39_; 
if (v_isShared_37_ == 0)
{
v___x_39_ = v___x_36_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v_fst_33_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v_snd_34_);
v___x_39_ = v_reuseFailAlloc_40_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
return v___x_39_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_asNode___redArg(lean_object* v_t_44_){
_start:
{
lean_object* v_val_46_; 
switch(lean_obj_tag(v_t_44_))
{
case 2:
{
lean_object* v___x_70_; 
v___x_70_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_44_);
v_val_46_ = v___x_70_;
goto v___jp_45_;
}
case 3:
{
lean_object* v___x_71_; 
v___x_71_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_44_);
v_val_46_ = v___x_71_;
goto v___jp_45_;
}
default: 
{
v_val_46_ = v_t_44_;
goto v___jp_45_;
}
}
v___jp_45_:
{
if (lean_obj_tag(v_val_46_) == 0)
{
lean_object* v_key_47_; lean_object* v_child_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_60_; 
v_key_47_ = lean_ctor_get(v_val_46_, 0);
v_child_48_ = lean_ctor_get(v_val_46_, 1);
v_isSharedCheck_60_ = !lean_is_exclusive(v_val_46_);
if (v_isSharedCheck_60_ == 0)
{
v___x_50_ = v_val_46_;
v_isShared_51_ = v_isSharedCheck_60_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_child_48_);
lean_inc(v_key_47_);
lean_dec(v_val_46_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_60_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___x_52_; lean_object* v___x_54_; 
v___x_52_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
if (v_isShared_51_ == 0)
{
v___x_54_ = v___x_50_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_59_; 
v_reuseFailAlloc_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_59_, 0, v_key_47_);
lean_ctor_set(v_reuseFailAlloc_59_, 1, v_child_48_);
v___x_54_ = v_reuseFailAlloc_59_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_55_ = lean_unsigned_to_nat(1u);
v___x_56_ = lean_mk_empty_array_with_capacity(v___x_55_);
v___x_57_ = lean_array_push(v___x_56_, v___x_54_);
v___x_58_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_52_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
return v___x_58_;
}
}
}
else
{
lean_object* v_vs_61_; lean_object* v_children_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_69_; 
v_vs_61_ = lean_ctor_get(v_val_46_, 0);
v_children_62_ = lean_ctor_get(v_val_46_, 1);
v_isSharedCheck_69_ = !lean_is_exclusive(v_val_46_);
if (v_isSharedCheck_69_ == 0)
{
v___x_64_ = v_val_46_;
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_children_62_);
lean_inc(v_vs_61_);
lean_dec(v_val_46_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_69_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v___x_67_; 
if (v_isShared_65_ == 0)
{
lean_ctor_set_tag(v___x_64_, 0);
v___x_67_ = v___x_64_;
goto v_reusejp_66_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_vs_61_);
lean_ctor_set(v_reuseFailAlloc_68_, 1, v_children_62_);
v___x_67_ = v_reuseFailAlloc_68_;
goto v_reusejp_66_;
}
v_reusejp_66_:
{
return v___x_67_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_asNode(lean_object* v_00_u03b1_72_, lean_object* v_t_73_){
_start:
{
lean_object* v_val_75_; 
switch(lean_obj_tag(v_t_73_))
{
case 2:
{
lean_object* v___x_99_; 
v___x_99_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_73_);
v_val_75_ = v___x_99_;
goto v___jp_74_;
}
case 3:
{
lean_object* v___x_100_; 
v___x_100_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_73_);
v_val_75_ = v___x_100_;
goto v___jp_74_;
}
default: 
{
v_val_75_ = v_t_73_;
goto v___jp_74_;
}
}
v___jp_74_:
{
if (lean_obj_tag(v_val_75_) == 0)
{
lean_object* v_key_76_; lean_object* v_child_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_89_; 
v_key_76_ = lean_ctor_get(v_val_75_, 0);
v_child_77_ = lean_ctor_get(v_val_75_, 1);
v_isSharedCheck_89_ = !lean_is_exclusive(v_val_75_);
if (v_isSharedCheck_89_ == 0)
{
v___x_79_ = v_val_75_;
v_isShared_80_ = v_isSharedCheck_89_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_child_77_);
lean_inc(v_key_76_);
lean_dec(v_val_75_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_89_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___x_81_; lean_object* v___x_83_; 
v___x_81_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
if (v_isShared_80_ == 0)
{
v___x_83_ = v___x_79_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_key_76_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v_child_77_);
v___x_83_ = v_reuseFailAlloc_88_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_84_ = lean_unsigned_to_nat(1u);
v___x_85_ = lean_mk_empty_array_with_capacity(v___x_84_);
v___x_86_ = lean_array_push(v___x_85_, v___x_83_);
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_81_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
return v___x_87_;
}
}
}
else
{
lean_object* v_vs_90_; lean_object* v_children_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_98_; 
v_vs_90_ = lean_ctor_get(v_val_75_, 0);
v_children_91_ = lean_ctor_get(v_val_75_, 1);
v_isSharedCheck_98_ = !lean_is_exclusive(v_val_75_);
if (v_isSharedCheck_98_ == 0)
{
v___x_93_ = v_val_75_;
v_isShared_94_ = v_isSharedCheck_98_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_children_91_);
lean_inc(v_vs_90_);
lean_dec(v_val_75_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_98_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_96_; 
if (v_isShared_94_ == 0)
{
lean_ctor_set_tag(v___x_93_, 0);
v___x_96_ = v___x_93_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v_vs_90_);
lean_ctor_set(v_reuseFailAlloc_97_, 1, v_children_91_);
v___x_96_ = v_reuseFailAlloc_97_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
return v___x_96_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeValues___redArg(lean_object* v_t_101_){
_start:
{
lean_object* v_val_103_; 
switch(lean_obj_tag(v_t_101_))
{
case 2:
{
lean_object* v___x_106_; 
v___x_106_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_101_);
v_val_103_ = v___x_106_;
goto v___jp_102_;
}
case 3:
{
lean_object* v___x_107_; 
v___x_107_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_101_);
v_val_103_ = v___x_107_;
goto v___jp_102_;
}
default: 
{
v_val_103_ = v_t_101_;
goto v___jp_102_;
}
}
v___jp_102_:
{
if (lean_obj_tag(v_val_103_) == 0)
{
lean_object* v___x_104_; 
lean_dec_ref_known(v_val_103_, 2);
v___x_104_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
return v___x_104_;
}
else
{
lean_object* v_vs_105_; 
v_vs_105_ = lean_ctor_get(v_val_103_, 0);
lean_inc_ref(v_vs_105_);
lean_dec_ref_known(v_val_103_, 2);
return v_vs_105_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeValues(lean_object* v_00_u03b1_108_, lean_object* v_t_109_){
_start:
{
lean_object* v_val_111_; 
switch(lean_obj_tag(v_t_109_))
{
case 2:
{
lean_object* v___x_114_; 
v___x_114_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_109_);
v_val_111_ = v___x_114_;
goto v___jp_110_;
}
case 3:
{
lean_object* v___x_115_; 
v___x_115_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_109_);
v_val_111_ = v___x_115_;
goto v___jp_110_;
}
default: 
{
v_val_111_ = v_t_109_;
goto v___jp_110_;
}
}
v___jp_110_:
{
if (lean_obj_tag(v_val_111_) == 0)
{
lean_object* v___x_112_; 
lean_dec_ref_known(v_val_111_, 2);
v___x_112_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
return v___x_112_;
}
else
{
lean_object* v_vs_113_; 
v_vs_113_ = lean_ctor_get(v_val_111_, 0);
lean_inc_ref(v_vs_113_);
lean_dec_ref_known(v_val_111_, 2);
return v_vs_113_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeChildren___redArg(lean_object* v_t_116_){
_start:
{
lean_object* v_val_118_; 
switch(lean_obj_tag(v_t_116_))
{
case 2:
{
lean_object* v___x_132_; 
v___x_132_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_116_);
v_val_118_ = v___x_132_;
goto v___jp_117_;
}
case 3:
{
lean_object* v___x_133_; 
v___x_133_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_116_);
v_val_118_ = v___x_133_;
goto v___jp_117_;
}
default: 
{
v_val_118_ = v_t_116_;
goto v___jp_117_;
}
}
v___jp_117_:
{
if (lean_obj_tag(v_val_118_) == 0)
{
lean_object* v_key_119_; lean_object* v_child_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_130_; 
v_key_119_ = lean_ctor_get(v_val_118_, 0);
v_child_120_ = lean_ctor_get(v_val_118_, 1);
v_isSharedCheck_130_ = !lean_is_exclusive(v_val_118_);
if (v_isSharedCheck_130_ == 0)
{
v___x_122_ = v_val_118_;
v_isShared_123_ = v_isSharedCheck_130_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_child_120_);
lean_inc(v_key_119_);
lean_dec(v_val_118_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_130_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_125_; 
if (v_isShared_123_ == 0)
{
v___x_125_ = v___x_122_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_key_119_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_child_120_);
v___x_125_ = v_reuseFailAlloc_129_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_unsigned_to_nat(1u);
v___x_127_ = lean_mk_empty_array_with_capacity(v___x_126_);
v___x_128_ = lean_array_push(v___x_127_, v___x_125_);
return v___x_128_;
}
}
}
else
{
lean_object* v_children_131_; 
v_children_131_ = lean_ctor_get(v_val_118_, 1);
lean_inc_ref(v_children_131_);
lean_dec_ref_known(v_val_118_, 2);
return v_children_131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeChildren(lean_object* v_00_u03b1_134_, lean_object* v_t_135_){
_start:
{
lean_object* v_val_137_; 
switch(lean_obj_tag(v_t_135_))
{
case 2:
{
lean_object* v___x_151_; 
v___x_151_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_135_);
v_val_137_ = v___x_151_;
goto v___jp_136_;
}
case 3:
{
lean_object* v___x_152_; 
v___x_152_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_135_);
v_val_137_ = v___x_152_;
goto v___jp_136_;
}
default: 
{
v_val_137_ = v_t_135_;
goto v___jp_136_;
}
}
v___jp_136_:
{
if (lean_obj_tag(v_val_137_) == 0)
{
lean_object* v_key_138_; lean_object* v_child_139_; lean_object* v___x_141_; uint8_t v_isShared_142_; uint8_t v_isSharedCheck_149_; 
v_key_138_ = lean_ctor_get(v_val_137_, 0);
v_child_139_ = lean_ctor_get(v_val_137_, 1);
v_isSharedCheck_149_ = !lean_is_exclusive(v_val_137_);
if (v_isSharedCheck_149_ == 0)
{
v___x_141_ = v_val_137_;
v_isShared_142_ = v_isSharedCheck_149_;
goto v_resetjp_140_;
}
else
{
lean_inc(v_child_139_);
lean_inc(v_key_138_);
lean_dec(v_val_137_);
v___x_141_ = lean_box(0);
v_isShared_142_ = v_isSharedCheck_149_;
goto v_resetjp_140_;
}
v_resetjp_140_:
{
lean_object* v___x_144_; 
if (v_isShared_142_ == 0)
{
v___x_144_ = v___x_141_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v_key_138_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v_child_139_);
v___x_144_ = v_reuseFailAlloc_148_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_145_ = lean_unsigned_to_nat(1u);
v___x_146_ = lean_mk_empty_array_with_capacity(v___x_145_);
v___x_147_ = lean_array_push(v___x_146_, v___x_144_);
return v___x_147_;
}
}
}
else
{
lean_object* v_children_150_; 
v_children_150_ = lean_ctor_get(v_val_137_, 1);
lean_inc_ref(v_children_150_);
lean_dec_ref_known(v_val_137_, 2);
return v_children_150_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg(lean_object* v_t_153_){
_start:
{
lean_object* v_val_155_; 
switch(lean_obj_tag(v_t_153_))
{
case 2:
{
lean_object* v___x_163_; 
v___x_163_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_153_);
v_val_155_ = v___x_163_;
goto v___jp_154_;
}
case 3:
{
lean_object* v___x_164_; 
v___x_164_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_153_);
v_val_155_ = v___x_164_;
goto v___jp_154_;
}
default: 
{
v_val_155_ = v_t_153_;
goto v___jp_154_;
}
}
v___jp_154_:
{
if (lean_obj_tag(v_val_155_) == 0)
{
uint8_t v___x_156_; 
lean_dec_ref_known(v_val_155_, 2);
v___x_156_ = 1;
return v___x_156_;
}
else
{
lean_object* v_children_157_; lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v_children_157_ = lean_ctor_get(v_val_155_, 1);
lean_inc_ref(v_children_157_);
lean_dec_ref_known(v_val_155_, 2);
v___x_158_ = lean_array_get_size(v_children_157_);
lean_dec_ref(v_children_157_);
v___x_159_ = lean_unsigned_to_nat(0u);
v___x_160_ = lean_nat_dec_eq(v___x_158_, v___x_159_);
if (v___x_160_ == 0)
{
uint8_t v___x_161_; 
v___x_161_ = 1;
return v___x_161_;
}
else
{
uint8_t v___x_162_; 
v___x_162_ = 0;
return v___x_162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg___boxed(lean_object* v_t_165_){
_start:
{
uint8_t v_res_166_; lean_object* v_r_167_; 
v_res_166_ = l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg(v_t_165_);
v_r_167_ = lean_box(v_res_166_);
return v_r_167_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_hasChildren(lean_object* v_00_u03b1_168_, lean_object* v_t_169_){
_start:
{
lean_object* v_val_171_; 
switch(lean_obj_tag(v_t_169_))
{
case 2:
{
lean_object* v___x_179_; 
v___x_179_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_169_);
v_val_171_ = v___x_179_;
goto v___jp_170_;
}
case 3:
{
lean_object* v___x_180_; 
v___x_180_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_169_);
v_val_171_ = v___x_180_;
goto v___jp_170_;
}
default: 
{
v_val_171_ = v_t_169_;
goto v___jp_170_;
}
}
v___jp_170_:
{
if (lean_obj_tag(v_val_171_) == 0)
{
uint8_t v___x_172_; 
lean_dec_ref_known(v_val_171_, 2);
v___x_172_ = 1;
return v___x_172_;
}
else
{
lean_object* v_children_173_; lean_object* v___x_174_; lean_object* v___x_175_; uint8_t v___x_176_; 
v_children_173_ = lean_ctor_get(v_val_171_, 1);
lean_inc_ref(v_children_173_);
lean_dec_ref_known(v_val_171_, 2);
v___x_174_ = lean_array_get_size(v_children_173_);
lean_dec_ref(v_children_173_);
v___x_175_ = lean_unsigned_to_nat(0u);
v___x_176_ = lean_nat_dec_eq(v___x_174_, v___x_175_);
if (v___x_176_ == 0)
{
uint8_t v___x_177_; 
v___x_177_ = 1;
return v___x_177_;
}
else
{
uint8_t v___x_178_; 
v___x_178_ = 0;
return v___x_178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_hasChildren___boxed(lean_object* v_00_u03b1_181_, lean_object* v_t_182_){
_start:
{
uint8_t v_res_183_; lean_object* v_r_184_; 
v_res_183_ = l_Lean_Meta_DiscrTree_Trie_hasChildren(v_00_u03b1_181_, v_t_182_);
v_r_184_ = lean_box(v_res_183_);
return v_r_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg(lean_object* v_t_185_){
_start:
{
lean_object* v_val_187_; 
switch(lean_obj_tag(v_t_185_))
{
case 2:
{
lean_object* v___x_206_; 
v___x_206_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_185_);
v_val_187_ = v___x_206_;
goto v___jp_186_;
}
case 3:
{
lean_object* v___x_207_; 
v___x_207_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_185_);
v_val_187_ = v___x_207_;
goto v___jp_186_;
}
default: 
{
v_val_187_ = v_t_185_;
goto v___jp_186_;
}
}
v___jp_186_:
{
if (lean_obj_tag(v_val_187_) == 0)
{
lean_object* v_key_188_; lean_object* v_child_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v_key_188_ = lean_ctor_get(v_val_187_, 0);
lean_inc(v_key_188_);
v_child_189_ = lean_ctor_get(v_val_187_, 1);
lean_inc_ref(v_child_189_);
lean_dec_ref_known(v_val_187_, 2);
v___x_190_ = lean_box(0);
v___x_191_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_188_, v___x_190_);
lean_dec(v_key_188_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; 
lean_dec_ref(v_child_189_);
v___x_192_ = lean_box(0);
return v___x_192_;
}
else
{
lean_object* v___x_193_; 
v___x_193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_193_, 0, v_child_189_);
return v___x_193_;
}
}
else
{
lean_object* v_children_194_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_children_194_ = lean_ctor_get(v_val_187_, 1);
lean_inc_ref(v_children_194_);
lean_dec_ref_known(v_val_187_, 2);
v___x_195_ = lean_unsigned_to_nat(0u);
v___x_196_ = lean_array_get_size(v_children_194_);
v___x_197_ = lean_nat_dec_lt(v___x_195_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
lean_dec_ref(v_children_194_);
v___x_198_ = lean_box(0);
return v___x_198_;
}
else
{
lean_object* v___x_199_; lean_object* v_fst_200_; lean_object* v_snd_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
v___x_199_ = lean_array_fget(v_children_194_, v___x_195_);
lean_dec_ref(v_children_194_);
v_fst_200_ = lean_ctor_get(v___x_199_, 0);
lean_inc(v_fst_200_);
v_snd_201_ = lean_ctor_get(v___x_199_, 1);
lean_inc(v_snd_201_);
lean_dec(v___x_199_);
v___x_202_ = lean_box(0);
v___x_203_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_200_, v___x_202_);
lean_dec(v_fst_200_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; 
lean_dec(v_snd_201_);
v___x_204_ = lean_box(0);
return v___x_204_;
}
else
{
lean_object* v___x_205_; 
v___x_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_205_, 0, v_snd_201_);
return v___x_205_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_starChild_x3f(lean_object* v_00_u03b1_208_, lean_object* v_t_209_){
_start:
{
lean_object* v_val_211_; 
switch(lean_obj_tag(v_t_209_))
{
case 2:
{
lean_object* v___x_230_; 
v___x_230_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_209_);
v_val_211_ = v___x_230_;
goto v___jp_210_;
}
case 3:
{
lean_object* v___x_231_; 
v___x_231_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_209_);
v_val_211_ = v___x_231_;
goto v___jp_210_;
}
default: 
{
v_val_211_ = v_t_209_;
goto v___jp_210_;
}
}
v___jp_210_:
{
if (lean_obj_tag(v_val_211_) == 0)
{
lean_object* v_key_212_; lean_object* v_child_213_; lean_object* v___x_214_; uint8_t v___x_215_; 
v_key_212_ = lean_ctor_get(v_val_211_, 0);
lean_inc(v_key_212_);
v_child_213_ = lean_ctor_get(v_val_211_, 1);
lean_inc_ref(v_child_213_);
lean_dec_ref_known(v_val_211_, 2);
v___x_214_ = lean_box(0);
v___x_215_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_212_, v___x_214_);
lean_dec(v_key_212_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; 
lean_dec_ref(v_child_213_);
v___x_216_ = lean_box(0);
return v___x_216_;
}
else
{
lean_object* v___x_217_; 
v___x_217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_217_, 0, v_child_213_);
return v___x_217_;
}
}
else
{
lean_object* v_children_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v_children_218_ = lean_ctor_get(v_val_211_, 1);
lean_inc_ref(v_children_218_);
lean_dec_ref_known(v_val_211_, 2);
v___x_219_ = lean_unsigned_to_nat(0u);
v___x_220_ = lean_array_get_size(v_children_218_);
v___x_221_ = lean_nat_dec_lt(v___x_219_, v___x_220_);
if (v___x_221_ == 0)
{
lean_object* v___x_222_; 
lean_dec_ref(v_children_218_);
v___x_222_ = lean_box(0);
return v___x_222_;
}
else
{
lean_object* v___x_223_; lean_object* v_fst_224_; lean_object* v_snd_225_; lean_object* v___x_226_; uint8_t v___x_227_; 
v___x_223_ = lean_array_fget(v_children_218_, v___x_219_);
lean_dec_ref(v_children_218_);
v_fst_224_ = lean_ctor_get(v___x_223_, 0);
lean_inc(v_fst_224_);
v_snd_225_ = lean_ctor_get(v___x_223_, 1);
lean_inc(v_snd_225_);
lean_dec(v___x_223_);
v___x_226_ = lean_box(0);
v___x_227_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_224_, v___x_226_);
lean_dec(v_fst_224_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; 
lean_dec(v_snd_225_);
v___x_228_ = lean_box(0);
return v___x_228_;
}
else
{
lean_object* v___x_229_; 
v___x_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_229_, 0, v_snd_225_);
return v___x_229_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0(lean_object* v_a_232_, lean_object* v_b_233_){
_start:
{
lean_object* v_fst_234_; lean_object* v_fst_235_; uint8_t v___x_236_; 
v_fst_234_ = lean_ctor_get(v_a_232_, 0);
v_fst_235_ = lean_ctor_get(v_b_233_, 0);
v___x_236_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_234_, v_fst_235_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0___boxed(lean_object* v_a_237_, lean_object* v_b_238_){
_start:
{
uint8_t v_res_239_; lean_object* v_r_240_; 
v_res_239_ = l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0(v_a_237_, v_b_238_);
lean_dec_ref(v_b_238_);
lean_dec_ref(v_a_237_);
v_r_240_ = lean_box(v_res_239_);
return v_r_240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg(lean_object* v_t_245_, lean_object* v_k_246_){
_start:
{
lean_object* v___f_247_; lean_object* v_val_249_; 
v___f_247_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__0));
switch(lean_obj_tag(v_t_245_))
{
case 2:
{
lean_object* v___x_285_; 
v___x_285_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_245_);
v_val_249_ = v___x_285_;
goto v___jp_248_;
}
case 3:
{
lean_object* v___x_286_; 
v___x_286_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_245_);
v_val_249_ = v___x_286_;
goto v___jp_248_;
}
default: 
{
v_val_249_ = v_t_245_;
goto v___jp_248_;
}
}
v___jp_248_:
{
if (lean_obj_tag(v_val_249_) == 0)
{
lean_object* v_key_250_; lean_object* v_child_251_; uint8_t v___x_252_; 
v_key_250_ = lean_ctor_get(v_val_249_, 0);
lean_inc(v_key_250_);
v_child_251_ = lean_ctor_get(v_val_249_, 1);
lean_inc_ref(v_child_251_);
lean_dec_ref_known(v_val_249_, 2);
v___x_252_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_250_, v_k_246_);
lean_dec(v_k_246_);
lean_dec(v_key_250_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; 
lean_dec_ref(v_child_251_);
v___x_253_ = lean_box(0);
return v___x_253_;
}
else
{
lean_object* v___x_254_; 
v___x_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_254_, 0, v_child_251_);
return v___x_254_;
}
}
else
{
lean_object* v_children_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_283_; 
v_children_255_ = lean_ctor_get(v_val_249_, 1);
v_isSharedCheck_283_ = !lean_is_exclusive(v_val_249_);
if (v_isSharedCheck_283_ == 0)
{
lean_object* v_unused_284_; 
v_unused_284_ = lean_ctor_get(v_val_249_, 0);
lean_dec(v_unused_284_);
v___x_257_ = v_val_249_;
v_isShared_258_ = v_isSharedCheck_283_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_children_255_);
lean_dec(v_val_249_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_283_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_259_ = lean_unsigned_to_nat(0u);
v___x_260_ = lean_array_get_size(v_children_255_);
v___x_261_ = lean_nat_dec_lt(v___x_259_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; 
lean_del_object(v___x_257_);
lean_dec_ref(v_children_255_);
lean_dec(v_k_246_);
v___x_262_ = lean_box(0);
return v___x_262_;
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; uint8_t v___x_265_; 
v___x_263_ = lean_unsigned_to_nat(1u);
v___x_264_ = lean_nat_sub(v___x_260_, v___x_263_);
v___x_265_ = lean_nat_dec_le(v___x_259_, v___x_264_);
if (v___x_265_ == 0)
{
lean_object* v___x_266_; 
lean_dec(v___x_264_);
lean_del_object(v___x_257_);
lean_dec_ref(v_children_255_);
lean_dec(v_k_246_);
v___x_266_ = lean_box(0);
return v___x_266_;
}
else
{
lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_267_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1));
if (v_isShared_258_ == 0)
{
lean_ctor_set_tag(v___x_257_, 0);
lean_ctor_set(v___x_257_, 1, v___x_267_);
lean_ctor_set(v___x_257_, 0, v_k_246_);
v___x_269_ = v___x_257_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v_k_246_);
lean_ctor_set(v_reuseFailAlloc_282_, 1, v___x_267_);
v___x_269_ = v_reuseFailAlloc_282_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2));
v___x_271_ = l_Array_binSearchAux___redArg(v___f_247_, v___x_270_, v_children_255_, v___x_269_, v___x_259_, v___x_264_);
lean_dec_ref(v_children_255_);
if (lean_obj_tag(v___x_271_) == 0)
{
lean_object* v___x_272_; 
v___x_272_ = lean_box(0);
return v___x_272_;
}
else
{
lean_object* v_val_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_281_; 
v_val_273_ = lean_ctor_get(v___x_271_, 0);
v_isSharedCheck_281_ = !lean_is_exclusive(v___x_271_);
if (v_isSharedCheck_281_ == 0)
{
v___x_275_ = v___x_271_;
v_isShared_276_ = v_isSharedCheck_281_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_val_273_);
lean_dec(v___x_271_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_281_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v_snd_277_; lean_object* v___x_279_; 
v_snd_277_ = lean_ctor_get(v_val_273_, 1);
lean_inc(v_snd_277_);
lean_dec(v_val_273_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 0, v_snd_277_);
v___x_279_ = v___x_275_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v_snd_277_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
return v___x_279_;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f(lean_object* v_00_u03b1_287_, lean_object* v_t_288_, lean_object* v_k_289_){
_start:
{
lean_object* v___f_290_; lean_object* v_val_292_; 
v___f_290_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__0));
switch(lean_obj_tag(v_t_288_))
{
case 2:
{
lean_object* v___x_328_; 
v___x_328_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_288_);
v_val_292_ = v___x_328_;
goto v___jp_291_;
}
case 3:
{
lean_object* v___x_329_; 
v___x_329_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_288_);
v_val_292_ = v___x_329_;
goto v___jp_291_;
}
default: 
{
v_val_292_ = v_t_288_;
goto v___jp_291_;
}
}
v___jp_291_:
{
if (lean_obj_tag(v_val_292_) == 0)
{
lean_object* v_key_293_; lean_object* v_child_294_; uint8_t v___x_295_; 
v_key_293_ = lean_ctor_get(v_val_292_, 0);
lean_inc(v_key_293_);
v_child_294_ = lean_ctor_get(v_val_292_, 1);
lean_inc_ref(v_child_294_);
lean_dec_ref_known(v_val_292_, 2);
v___x_295_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_293_, v_k_289_);
lean_dec(v_k_289_);
lean_dec(v_key_293_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; 
lean_dec_ref(v_child_294_);
v___x_296_ = lean_box(0);
return v___x_296_;
}
else
{
lean_object* v___x_297_; 
v___x_297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_297_, 0, v_child_294_);
return v___x_297_;
}
}
else
{
lean_object* v_children_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_326_; 
v_children_298_ = lean_ctor_get(v_val_292_, 1);
v_isSharedCheck_326_ = !lean_is_exclusive(v_val_292_);
if (v_isSharedCheck_326_ == 0)
{
lean_object* v_unused_327_; 
v_unused_327_ = lean_ctor_get(v_val_292_, 0);
lean_dec(v_unused_327_);
v___x_300_ = v_val_292_;
v_isShared_301_ = v_isSharedCheck_326_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_children_298_);
lean_dec(v_val_292_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_326_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_array_get_size(v_children_298_);
v___x_304_ = lean_nat_dec_lt(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
lean_del_object(v___x_300_);
lean_dec_ref(v_children_298_);
lean_dec(v_k_289_);
v___x_305_ = lean_box(0);
return v___x_305_;
}
else
{
lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_306_ = lean_unsigned_to_nat(1u);
v___x_307_ = lean_nat_sub(v___x_303_, v___x_306_);
v___x_308_ = lean_nat_dec_le(v___x_302_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; 
lean_dec(v___x_307_);
lean_del_object(v___x_300_);
lean_dec_ref(v_children_298_);
lean_dec(v_k_289_);
v___x_309_ = lean_box(0);
return v___x_309_;
}
else
{
lean_object* v___x_310_; lean_object* v___x_312_; 
v___x_310_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1));
if (v_isShared_301_ == 0)
{
lean_ctor_set_tag(v___x_300_, 0);
lean_ctor_set(v___x_300_, 1, v___x_310_);
lean_ctor_set(v___x_300_, 0, v_k_289_);
v___x_312_ = v___x_300_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v_k_289_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v___x_310_);
v___x_312_ = v_reuseFailAlloc_325_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2));
v___x_314_ = l_Array_binSearchAux___redArg(v___f_290_, v___x_313_, v_children_298_, v___x_312_, v___x_302_, v___x_307_);
lean_dec_ref(v_children_298_);
if (lean_obj_tag(v___x_314_) == 0)
{
lean_object* v___x_315_; 
v___x_315_ = lean_box(0);
return v___x_315_;
}
else
{
lean_object* v_val_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_324_; 
v_val_316_ = lean_ctor_get(v___x_314_, 0);
v_isSharedCheck_324_ = !lean_is_exclusive(v___x_314_);
if (v_isSharedCheck_324_ == 0)
{
v___x_318_ = v___x_314_;
v_isShared_319_ = v_isSharedCheck_324_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_val_316_);
lean_dec(v___x_314_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_324_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v_snd_320_; lean_object* v___x_322_; 
v_snd_320_ = lean_ctor_get(v_val_316_, 1);
lean_inc(v_snd_320_);
lean_dec(v_val_316_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 0, v_snd_320_);
v___x_322_ = v___x_318_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_snd_320_);
v___x_322_ = v_reuseFailAlloc_323_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
return v___x_322_;
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg___lam__0(lean_object* v_f_330_, lean_object* v_s_331_, lean_object* v_x_332_){
_start:
{
lean_object* v_fst_333_; lean_object* v_snd_334_; lean_object* v___x_335_; 
v_fst_333_ = lean_ctor_get(v_x_332_, 0);
lean_inc(v_fst_333_);
v_snd_334_ = lean_ctor_get(v_x_332_, 1);
lean_inc(v_snd_334_);
lean_dec_ref(v_x_332_);
v___x_335_ = lean_apply_3(v_f_330_, v_s_331_, v_fst_333_, v_snd_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg(lean_object* v_inst_336_, lean_object* v_f_337_, lean_object* v_init_338_, lean_object* v_t_339_){
_start:
{
lean_object* v___f_340_; lean_object* v_val_342_; 
lean_inc(v_f_337_);
v___f_340_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_340_, 0, v_f_337_);
switch(lean_obj_tag(v_t_339_))
{
case 2:
{
lean_object* v___x_356_; 
v___x_356_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_339_);
v_val_342_ = v___x_356_;
goto v___jp_341_;
}
case 3:
{
lean_object* v___x_357_; 
v___x_357_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_339_);
v_val_342_ = v___x_357_;
goto v___jp_341_;
}
default: 
{
v_val_342_ = v_t_339_;
goto v___jp_341_;
}
}
v___jp_341_:
{
if (lean_obj_tag(v_val_342_) == 0)
{
lean_object* v_key_343_; lean_object* v_child_344_; lean_object* v___x_345_; 
lean_dec_ref(v___f_340_);
lean_dec_ref(v_inst_336_);
v_key_343_ = lean_ctor_get(v_val_342_, 0);
lean_inc(v_key_343_);
v_child_344_ = lean_ctor_get(v_val_342_, 1);
lean_inc_ref(v_child_344_);
lean_dec_ref_known(v_val_342_, 2);
v___x_345_ = lean_apply_3(v_f_337_, v_init_338_, v_key_343_, v_child_344_);
return v___x_345_;
}
else
{
lean_object* v_toApplicative_346_; lean_object* v_children_347_; lean_object* v_toPure_348_; lean_object* v___x_349_; lean_object* v___x_350_; uint8_t v___x_351_; 
lean_dec(v_f_337_);
v_toApplicative_346_ = lean_ctor_get(v_inst_336_, 0);
v_children_347_ = lean_ctor_get(v_val_342_, 1);
lean_inc_ref(v_children_347_);
lean_dec_ref_known(v_val_342_, 2);
v_toPure_348_ = lean_ctor_get(v_toApplicative_346_, 1);
v___x_349_ = lean_unsigned_to_nat(0u);
v___x_350_ = lean_array_get_size(v_children_347_);
v___x_351_ = lean_nat_dec_lt(v___x_349_, v___x_350_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; 
lean_inc(v_toPure_348_);
lean_dec_ref(v_children_347_);
lean_dec_ref(v___f_340_);
lean_dec_ref(v_inst_336_);
v___x_352_ = lean_apply_2(v_toPure_348_, lean_box(0), v_init_338_);
return v___x_352_;
}
else
{
size_t v___x_353_; size_t v___x_354_; lean_object* v___x_355_; 
v___x_353_ = ((size_t)0ULL);
v___x_354_ = lean_usize_of_nat(v___x_350_);
v___x_355_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_336_, v___f_340_, v_children_347_, v___x_353_, v___x_354_, v_init_338_);
return v___x_355_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM(lean_object* v_m_358_, lean_object* v_00_u03c3_359_, lean_object* v_00_u03b1_360_, lean_object* v_inst_361_, lean_object* v_f_362_, lean_object* v_init_363_, lean_object* v_t_364_){
_start:
{
lean_object* v___f_365_; lean_object* v_val_367_; 
lean_inc(v_f_362_);
v___f_365_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_365_, 0, v_f_362_);
switch(lean_obj_tag(v_t_364_))
{
case 2:
{
lean_object* v___x_381_; 
v___x_381_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_364_);
v_val_367_ = v___x_381_;
goto v___jp_366_;
}
case 3:
{
lean_object* v___x_382_; 
v___x_382_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_364_);
v_val_367_ = v___x_382_;
goto v___jp_366_;
}
default: 
{
v_val_367_ = v_t_364_;
goto v___jp_366_;
}
}
v___jp_366_:
{
if (lean_obj_tag(v_val_367_) == 0)
{
lean_object* v_key_368_; lean_object* v_child_369_; lean_object* v___x_370_; 
lean_dec_ref(v___f_365_);
lean_dec_ref(v_inst_361_);
v_key_368_ = lean_ctor_get(v_val_367_, 0);
lean_inc(v_key_368_);
v_child_369_ = lean_ctor_get(v_val_367_, 1);
lean_inc_ref(v_child_369_);
lean_dec_ref_known(v_val_367_, 2);
v___x_370_ = lean_apply_3(v_f_362_, v_init_363_, v_key_368_, v_child_369_);
return v___x_370_;
}
else
{
lean_object* v_toApplicative_371_; lean_object* v_children_372_; lean_object* v_toPure_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
lean_dec(v_f_362_);
v_toApplicative_371_ = lean_ctor_get(v_inst_361_, 0);
v_children_372_ = lean_ctor_get(v_val_367_, 1);
lean_inc_ref(v_children_372_);
lean_dec_ref_known(v_val_367_, 2);
v_toPure_373_ = lean_ctor_get(v_toApplicative_371_, 1);
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = lean_array_get_size(v_children_372_);
v___x_376_ = lean_nat_dec_lt(v___x_374_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; 
lean_inc(v_toPure_373_);
lean_dec_ref(v_children_372_);
lean_dec_ref(v___f_365_);
lean_dec_ref(v_inst_361_);
v___x_377_ = lean_apply_2(v_toPure_373_, lean_box(0), v_init_363_);
return v___x_377_;
}
else
{
size_t v___x_378_; size_t v___x_379_; lean_object* v___x_380_; 
v___x_378_ = ((size_t)0ULL);
v___x_379_ = lean_usize_of_nat(v___x_375_);
v___x_380_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_361_, v___f_365_, v_children_372_, v___x_378_, v___x_379_, v_init_363_);
return v___x_380_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0___boxed(lean_object* v___x_383_, lean_object* v_toPure_384_, lean_object* v_push_385_, lean_object* v_todo_386_, lean_object* v_i_387_, lean_object* v___x_388_, lean_object* v_inst_389_, lean_object* v_key_390_, lean_object* v_ks_391_, lean_object* v_____x_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0(v___x_383_, v_toPure_384_, v_push_385_, v_todo_386_, v_i_387_, v___x_388_, v_inst_389_, v_key_390_, v_ks_391_, v_____x_392_);
lean_dec(v___x_388_);
lean_dec(v_i_387_);
lean_dec(v___x_383_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(lean_object* v_inst_394_, lean_object* v_key_395_, lean_object* v_push_396_, lean_object* v_todo_397_, lean_object* v_ks_398_, lean_object* v_i_399_){
_start:
{
lean_object* v_toApplicative_400_; lean_object* v_toBind_401_; lean_object* v_toPure_402_; lean_object* v___x_403_; uint8_t v___x_404_; 
v_toApplicative_400_ = lean_ctor_get(v_inst_394_, 0);
v_toBind_401_ = lean_ctor_get(v_inst_394_, 1);
v_toPure_402_ = lean_ctor_get(v_toApplicative_400_, 1);
v___x_403_ = lean_array_get_size(v_ks_398_);
v___x_404_ = lean_nat_dec_lt(v_i_399_, v___x_403_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
lean_inc(v_toPure_402_);
lean_dec(v_i_399_);
lean_dec_ref(v_ks_398_);
lean_dec_ref(v_push_396_);
lean_dec(v_key_395_);
lean_dec_ref(v_inst_394_);
v___x_405_ = lean_array_get_size(v_todo_397_);
lean_dec_ref(v_todo_397_);
v___x_406_ = lean_unsigned_to_nat(0u);
v___x_407_ = lean_nat_dec_eq(v___x_405_, v___x_406_);
v___x_408_ = lean_box(v___x_407_);
v___x_409_ = lean_apply_2(v_toPure_402_, lean_box(0), v___x_408_);
return v___x_409_;
}
else
{
lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_410_ = lean_array_get_size(v_todo_397_);
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = lean_nat_dec_eq(v___x_410_, v___x_411_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v_e_416_; lean_object* v_todo_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_413_ = l_Lean_instInhabitedExpr;
v___x_414_ = lean_unsigned_to_nat(1u);
v___x_415_ = lean_nat_sub(v___x_410_, v___x_414_);
v_e_416_ = lean_array_get(v___x_413_, v_todo_397_, v___x_415_);
lean_dec(v___x_415_);
v_todo_417_ = lean_array_pop(v_todo_397_);
v___x_418_ = lean_array_fget_borrowed(v_ks_398_, v_i_399_);
v___x_419_ = lean_box(0);
v___x_420_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_418_, v___x_419_);
if (v___x_420_ == 0)
{
lean_object* v___f_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
lean_inc(v___x_418_);
lean_inc(v_toPure_402_);
lean_inc(v_toBind_401_);
lean_inc(v_key_395_);
v___f_421_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0___boxed), 10, 9);
lean_closure_set(v___f_421_, 0, v___x_418_);
lean_closure_set(v___f_421_, 1, v_toPure_402_);
lean_closure_set(v___f_421_, 2, v_push_396_);
lean_closure_set(v___f_421_, 3, v_todo_417_);
lean_closure_set(v___f_421_, 4, v_i_399_);
lean_closure_set(v___f_421_, 5, v___x_414_);
lean_closure_set(v___f_421_, 6, v_inst_394_);
lean_closure_set(v___f_421_, 7, v_key_395_);
lean_closure_set(v___f_421_, 8, v_ks_398_);
v___x_422_ = lean_apply_1(v_key_395_, v_e_416_);
v___x_423_ = lean_apply_4(v_toBind_401_, lean_box(0), lean_box(0), v___x_422_, v___f_421_);
return v___x_423_;
}
else
{
lean_object* v___x_424_; 
lean_dec(v_e_416_);
v___x_424_ = lean_nat_add(v_i_399_, v___x_414_);
lean_dec(v_i_399_);
v_todo_397_ = v_todo_417_;
v_i_399_ = v___x_424_;
goto _start;
}
}
else
{
uint8_t v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
lean_inc(v_toPure_402_);
lean_dec(v_i_399_);
lean_dec_ref(v_ks_398_);
lean_dec_ref(v_todo_397_);
lean_dec_ref(v_push_396_);
lean_dec(v_key_395_);
lean_dec_ref(v_inst_394_);
v___x_426_ = 0;
v___x_427_ = lean_box(v___x_426_);
v___x_428_ = lean_apply_2(v_toPure_402_, lean_box(0), v___x_427_);
return v___x_428_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0(lean_object* v___x_429_, lean_object* v_toPure_430_, lean_object* v_push_431_, lean_object* v_todo_432_, lean_object* v_i_433_, lean_object* v___x_434_, lean_object* v_inst_435_, lean_object* v_key_436_, lean_object* v_ks_437_, lean_object* v_____x_438_){
_start:
{
lean_object* v_fst_439_; lean_object* v_snd_440_; uint8_t v___x_441_; 
v_fst_439_ = lean_ctor_get(v_____x_438_, 0);
lean_inc(v_fst_439_);
v_snd_440_ = lean_ctor_get(v_____x_438_, 1);
lean_inc(v_snd_440_);
lean_dec_ref(v_____x_438_);
v___x_441_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_429_, v_fst_439_);
lean_dec(v_fst_439_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; lean_object* v___x_443_; 
lean_dec(v_snd_440_);
lean_dec_ref(v_ks_437_);
lean_dec(v_key_436_);
lean_dec_ref(v_inst_435_);
lean_dec_ref(v_todo_432_);
lean_dec_ref(v_push_431_);
v___x_442_ = lean_box(v___x_441_);
v___x_443_ = lean_apply_2(v_toPure_430_, lean_box(0), v___x_442_);
return v___x_443_;
}
else
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
lean_dec(v_toPure_430_);
lean_inc_ref(v_push_431_);
v___x_444_ = lean_apply_2(v_push_431_, v_todo_432_, v_snd_440_);
v___x_445_ = lean_nat_add(v_i_433_, v___x_434_);
v___x_446_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(v_inst_435_, v_key_436_, v_push_431_, v___x_444_, v_ks_437_, v___x_445_);
return v___x_446_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix(lean_object* v_m_447_, lean_object* v_00_u03b2_448_, lean_object* v_inst_449_, lean_object* v_key_450_, lean_object* v_push_451_, lean_object* v_todo_452_, lean_object* v_ks_453_, lean_object* v_i_454_){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(v_inst_449_, v_key_450_, v_push_451_, v_todo_452_, v_ks_453_, v_i_454_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0(lean_object* v_toPure_456_, lean_object* v_result_457_, lean_object* v_v_458_, uint8_t v_____do__lift_459_){
_start:
{
if (v_____do__lift_459_ == 0)
{
lean_object* v___x_460_; 
lean_dec(v_v_458_);
v___x_460_ = lean_apply_2(v_toPure_456_, lean_box(0), v_result_457_);
return v___x_460_;
}
else
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = lean_array_push(v_result_457_, v_v_458_);
v___x_462_ = lean_apply_2(v_toPure_456_, lean_box(0), v___x_461_);
return v___x_462_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0___boxed(lean_object* v_toPure_463_, lean_object* v_result_464_, lean_object* v_v_465_, lean_object* v_____do__lift_466_){
_start:
{
uint8_t v_____do__lift_1142__boxed_467_; lean_object* v_res_468_; 
v_____do__lift_1142__boxed_467_ = lean_unbox(v_____do__lift_466_);
v_res_468_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0(v_toPure_463_, v_result_464_, v_v_465_, v_____do__lift_1142__boxed_467_);
return v_res_468_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1(lean_object* v_a_469_, lean_object* v_b_470_){
_start:
{
lean_object* v_fst_471_; lean_object* v_fst_472_; uint8_t v___x_473_; 
v_fst_471_ = lean_ctor_get(v_a_469_, 0);
v_fst_472_ = lean_ctor_get(v_b_470_, 0);
v___x_473_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_471_, v_fst_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1___boxed(lean_object* v_a_474_, lean_object* v_b_475_){
_start:
{
uint8_t v_res_476_; lean_object* v_r_477_; 
v_res_476_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1(v_a_474_, v_b_475_);
lean_dec_ref(v_b_475_);
lean_dec_ref(v_a_474_);
v_r_477_ = lean_box(v_res_476_);
return v_r_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__3(lean_object* v___f_478_, lean_object* v_result_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = lean_apply_1(v___f_478_, v_result_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(lean_object* v_inst_482_, lean_object* v_key_483_, lean_object* v_push_484_, lean_object* v_todo_485_, lean_object* v_c_486_, lean_object* v_result_487_){
_start:
{
lean_object* v_toApplicative_488_; lean_object* v_toBind_489_; lean_object* v_toPure_490_; lean_object* v___y_492_; 
v_toApplicative_488_ = lean_ctor_get(v_inst_482_, 0);
v_toBind_489_ = lean_ctor_get(v_inst_482_, 1);
lean_inc(v_toBind_489_);
v_toPure_490_ = lean_ctor_get(v_toApplicative_488_, 1);
if (lean_obj_tag(v_c_486_) == 3)
{
lean_object* v_keys_495_; lean_object* v_i_496_; lean_object* v_v_497_; lean_object* v___f_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v_keys_495_ = lean_ctor_get(v_c_486_, 0);
lean_inc_ref(v_keys_495_);
v_i_496_ = lean_ctor_get(v_c_486_, 1);
lean_inc(v_i_496_);
v_v_497_ = lean_ctor_get(v_c_486_, 2);
lean_inc(v_v_497_);
lean_dec_ref_known(v_c_486_, 3);
lean_inc(v_toPure_490_);
v___f_498_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_498_, 0, v_toPure_490_);
lean_closure_set(v___f_498_, 1, v_result_487_);
lean_closure_set(v___f_498_, 2, v_v_497_);
v___x_499_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(v_inst_482_, v_key_483_, v_push_484_, v_todo_485_, v_keys_495_, v_i_496_);
v___x_500_ = lean_apply_4(v_toBind_489_, lean_box(0), lean_box(0), v___x_499_, v___f_498_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v_val_504_; uint8_t v___x_507_; 
lean_inc(v_toPure_490_);
v___x_501_ = lean_array_get_size(v_todo_485_);
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_507_ = lean_nat_dec_eq(v___x_501_, v___x_502_);
if (v___x_507_ == 0)
{
lean_object* v___f_508_; lean_object* v___x_509_; lean_object* v_val_519_; 
v___f_508_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___closed__0));
v___x_509_ = l_Lean_instInhabitedExpr;
switch(lean_obj_tag(v_c_486_))
{
case 2:
{
lean_object* v___x_524_; 
lean_inc_ref(v_c_486_);
v___x_524_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_486_);
v_val_519_ = v___x_524_;
goto v___jp_518_;
}
case 3:
{
lean_object* v___x_525_; 
lean_inc_ref(v_c_486_);
v___x_525_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_486_);
v_val_519_ = v___x_525_;
goto v___jp_518_;
}
default: 
{
lean_inc_ref(v_c_486_);
v_val_519_ = v_c_486_;
goto v___jp_518_;
}
}
v___jp_510_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v_e_513_; lean_object* v_todo_514_; lean_object* v___f_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_511_ = lean_unsigned_to_nat(1u);
v___x_512_ = lean_nat_sub(v___x_501_, v___x_511_);
v_e_513_ = lean_array_get(v___x_509_, v_todo_485_, v___x_512_);
lean_dec(v___x_512_);
v_todo_514_ = lean_array_pop(v_todo_485_);
lean_inc(v_toBind_489_);
lean_inc(v_key_483_);
v___f_515_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__5), 11, 10);
lean_closure_set(v___f_515_, 0, v_push_484_);
lean_closure_set(v___f_515_, 1, v_todo_514_);
lean_closure_set(v___f_515_, 2, v_inst_482_);
lean_closure_set(v___f_515_, 3, v_key_483_);
lean_closure_set(v___f_515_, 4, v_toPure_490_);
lean_closure_set(v___f_515_, 5, v___x_511_);
lean_closure_set(v___f_515_, 6, v___f_508_);
lean_closure_set(v___f_515_, 7, v_c_486_);
lean_closure_set(v___f_515_, 8, v_result_487_);
lean_closure_set(v___f_515_, 9, v_toBind_489_);
v___x_516_ = lean_apply_1(v_key_483_, v_e_513_);
v___x_517_ = lean_apply_4(v_toBind_489_, lean_box(0), lean_box(0), v___x_516_, v___f_515_);
return v___x_517_;
}
v___jp_518_:
{
if (lean_obj_tag(v_val_519_) == 0)
{
lean_dec_ref_known(v_val_519_, 2);
goto v___jp_510_;
}
else
{
lean_object* v_children_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v_children_520_ = lean_ctor_get(v_val_519_, 1);
lean_inc_ref(v_children_520_);
lean_dec_ref_known(v_val_519_, 2);
v___x_521_ = lean_array_get_size(v_children_520_);
lean_dec_ref(v_children_520_);
v___x_522_ = lean_nat_dec_eq(v___x_521_, v___x_502_);
if (v___x_522_ == 0)
{
goto v___jp_510_;
}
else
{
lean_object* v___x_523_; 
lean_dec(v_toBind_489_);
lean_dec_ref(v_c_486_);
lean_dec_ref(v_todo_485_);
lean_dec_ref(v_push_484_);
lean_dec(v_key_483_);
lean_dec_ref(v_inst_482_);
v___x_523_ = lean_apply_2(v_toPure_490_, lean_box(0), v_result_487_);
return v___x_523_;
}
}
}
}
else
{
lean_dec(v_toBind_489_);
lean_dec_ref(v_todo_485_);
lean_dec_ref(v_push_484_);
lean_dec(v_key_483_);
lean_dec_ref(v_inst_482_);
switch(lean_obj_tag(v_c_486_))
{
case 2:
{
lean_object* v___x_526_; 
v___x_526_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_486_);
v_val_504_ = v___x_526_;
goto v___jp_503_;
}
case 3:
{
lean_object* v___x_527_; 
v___x_527_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_486_);
v_val_504_ = v___x_527_;
goto v___jp_503_;
}
default: 
{
v_val_504_ = v_c_486_;
goto v___jp_503_;
}
}
}
v___jp_503_:
{
if (lean_obj_tag(v_val_504_) == 0)
{
lean_object* v___x_505_; 
lean_dec_ref_known(v_val_504_, 2);
v___x_505_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_492_ = v___x_505_;
goto v___jp_491_;
}
else
{
lean_object* v_vs_506_; 
v_vs_506_ = lean_ctor_get(v_val_504_, 0);
lean_inc_ref(v_vs_506_);
lean_dec_ref_known(v_val_504_, 2);
v___y_492_ = v_vs_506_;
goto v___jp_491_;
}
}
}
v___jp_491_:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = l_Array_append___redArg(v_result_487_, v___y_492_);
lean_dec_ref(v___y_492_);
v___x_494_ = lean_apply_2(v_toPure_490_, lean_box(0), v___x_493_);
return v___x_494_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2(lean_object* v_fst_528_, lean_object* v_push_529_, lean_object* v_todo_530_, lean_object* v_snd_531_, lean_object* v_inst_532_, lean_object* v_key_533_, lean_object* v_toPure_534_, lean_object* v___x_535_, lean_object* v___f_536_, lean_object* v_c_537_, lean_object* v_result_538_){
_start:
{
lean_object* v_val_540_; lean_object* v_val_544_; lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_571_ = lean_box(0);
v___x_572_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_528_, v___x_571_);
if (v___x_572_ == 0)
{
switch(lean_obj_tag(v_c_537_))
{
case 2:
{
lean_object* v___x_573_; 
v___x_573_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_537_);
v_val_544_ = v___x_573_;
goto v___jp_543_;
}
case 3:
{
lean_object* v___x_574_; 
v___x_574_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_537_);
v_val_544_ = v___x_574_;
goto v___jp_543_;
}
default: 
{
v_val_544_ = v_c_537_;
goto v___jp_543_;
}
}
}
else
{
lean_object* v___x_575_; 
lean_dec_ref(v_c_537_);
lean_dec_ref(v___f_536_);
lean_dec(v_key_533_);
lean_dec_ref(v_inst_532_);
lean_dec(v_snd_531_);
lean_dec_ref(v_todo_530_);
lean_dec_ref(v_push_529_);
lean_dec(v_fst_528_);
v___x_575_ = lean_apply_2(v_toPure_534_, lean_box(0), v_result_538_);
return v___x_575_;
}
v___jp_539_:
{
lean_object* v___x_541_; lean_object* v___x_542_; 
lean_inc_ref(v_push_529_);
v___x_541_ = lean_apply_2(v_push_529_, v_todo_530_, v_snd_531_);
v___x_542_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(v_inst_532_, v_key_533_, v_push_529_, v___x_541_, v_val_540_, v_result_538_);
return v___x_542_;
}
v___jp_543_:
{
if (lean_obj_tag(v_val_544_) == 0)
{
lean_object* v_key_545_; lean_object* v_child_546_; uint8_t v___x_547_; 
lean_dec_ref(v___f_536_);
v_key_545_ = lean_ctor_get(v_val_544_, 0);
lean_inc(v_key_545_);
v_child_546_ = lean_ctor_get(v_val_544_, 1);
lean_inc_ref(v_child_546_);
lean_dec_ref_known(v_val_544_, 2);
v___x_547_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_545_, v_fst_528_);
lean_dec(v_fst_528_);
lean_dec(v_key_545_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; 
lean_dec_ref(v_child_546_);
lean_dec(v_key_533_);
lean_dec_ref(v_inst_532_);
lean_dec(v_snd_531_);
lean_dec_ref(v_todo_530_);
lean_dec_ref(v_push_529_);
v___x_548_ = lean_apply_2(v_toPure_534_, lean_box(0), v_result_538_);
return v___x_548_;
}
else
{
lean_dec(v_toPure_534_);
v_val_540_ = v_child_546_;
goto v___jp_539_;
}
}
else
{
lean_object* v_children_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_569_; 
v_children_549_ = lean_ctor_get(v_val_544_, 1);
v_isSharedCheck_569_ = !lean_is_exclusive(v_val_544_);
if (v_isSharedCheck_569_ == 0)
{
lean_object* v_unused_570_; 
v_unused_570_ = lean_ctor_get(v_val_544_, 0);
lean_dec(v_unused_570_);
v___x_551_ = v_val_544_;
v_isShared_552_ = v_isSharedCheck_569_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_children_549_);
lean_dec(v_val_544_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_569_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_553_ = lean_unsigned_to_nat(0u);
v___x_554_ = lean_array_get_size(v_children_549_);
v___x_555_ = lean_nat_dec_lt(v___x_553_, v___x_554_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; 
lean_del_object(v___x_551_);
lean_dec_ref(v_children_549_);
lean_dec_ref(v___f_536_);
lean_dec(v_key_533_);
lean_dec_ref(v_inst_532_);
lean_dec(v_snd_531_);
lean_dec_ref(v_todo_530_);
lean_dec_ref(v_push_529_);
lean_dec(v_fst_528_);
v___x_556_ = lean_apply_2(v_toPure_534_, lean_box(0), v_result_538_);
return v___x_556_;
}
else
{
lean_object* v___x_557_; uint8_t v___x_558_; 
v___x_557_ = lean_nat_sub(v___x_554_, v___x_535_);
v___x_558_ = lean_nat_dec_le(v___x_553_, v___x_557_);
if (v___x_558_ == 0)
{
lean_object* v___x_559_; 
lean_dec(v___x_557_);
lean_del_object(v___x_551_);
lean_dec_ref(v_children_549_);
lean_dec_ref(v___f_536_);
lean_dec(v_key_533_);
lean_dec_ref(v_inst_532_);
lean_dec(v_snd_531_);
lean_dec_ref(v_todo_530_);
lean_dec_ref(v_push_529_);
lean_dec(v_fst_528_);
v___x_559_ = lean_apply_2(v_toPure_534_, lean_box(0), v_result_538_);
return v___x_559_;
}
else
{
lean_object* v___x_560_; lean_object* v___x_562_; 
v___x_560_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1));
if (v_isShared_552_ == 0)
{
lean_ctor_set_tag(v___x_551_, 0);
lean_ctor_set(v___x_551_, 1, v___x_560_);
lean_ctor_set(v___x_551_, 0, v_fst_528_);
v___x_562_ = v___x_551_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_fst_528_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v___x_560_);
v___x_562_ = v_reuseFailAlloc_568_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2));
v___x_564_ = l_Array_binSearchAux___redArg(v___f_536_, v___x_563_, v_children_549_, v___x_562_, v___x_553_, v___x_557_);
lean_dec_ref(v_children_549_);
if (lean_obj_tag(v___x_564_) == 0)
{
lean_object* v___x_565_; 
lean_dec(v_key_533_);
lean_dec_ref(v_inst_532_);
lean_dec(v_snd_531_);
lean_dec_ref(v_todo_530_);
lean_dec_ref(v_push_529_);
v___x_565_ = lean_apply_2(v_toPure_534_, lean_box(0), v_result_538_);
return v___x_565_;
}
else
{
lean_object* v_val_566_; lean_object* v_snd_567_; 
lean_dec(v_toPure_534_);
v_val_566_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_val_566_);
lean_dec_ref_known(v___x_564_, 1);
v_snd_567_ = lean_ctor_get(v_val_566_, 1);
lean_inc(v_snd_567_);
lean_dec(v_val_566_);
v_val_540_ = v_snd_567_;
goto v___jp_539_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2___boxed(lean_object* v_fst_576_, lean_object* v_push_577_, lean_object* v_todo_578_, lean_object* v_snd_579_, lean_object* v_inst_580_, lean_object* v_key_581_, lean_object* v_toPure_582_, lean_object* v___x_583_, lean_object* v___f_584_, lean_object* v_c_585_, lean_object* v_result_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2(v_fst_576_, v_push_577_, v_todo_578_, v_snd_579_, v_inst_580_, v_key_581_, v_toPure_582_, v___x_583_, v___f_584_, v_c_585_, v_result_586_);
lean_dec(v___x_583_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__5(lean_object* v_push_588_, lean_object* v_todo_589_, lean_object* v_inst_590_, lean_object* v_key_591_, lean_object* v_toPure_592_, lean_object* v___x_593_, lean_object* v___f_594_, lean_object* v_c_595_, lean_object* v_result_596_, lean_object* v_toBind_597_, lean_object* v_____x_598_){
_start:
{
lean_object* v_fst_599_; lean_object* v_snd_600_; lean_object* v___f_601_; lean_object* v___f_602_; lean_object* v_val_607_; lean_object* v_val_611_; 
v_fst_599_ = lean_ctor_get(v_____x_598_, 0);
lean_inc(v_fst_599_);
v_snd_600_ = lean_ctor_get(v_____x_598_, 1);
lean_inc(v_snd_600_);
lean_dec_ref(v_____x_598_);
lean_inc_ref(v_c_595_);
lean_inc(v_toPure_592_);
lean_inc(v_key_591_);
lean_inc_ref(v_inst_590_);
lean_inc_ref(v_todo_589_);
lean_inc_ref(v_push_588_);
v___f_601_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2___boxed), 11, 10);
lean_closure_set(v___f_601_, 0, v_fst_599_);
lean_closure_set(v___f_601_, 1, v_push_588_);
lean_closure_set(v___f_601_, 2, v_todo_589_);
lean_closure_set(v___f_601_, 3, v_snd_600_);
lean_closure_set(v___f_601_, 4, v_inst_590_);
lean_closure_set(v___f_601_, 5, v_key_591_);
lean_closure_set(v___f_601_, 6, v_toPure_592_);
lean_closure_set(v___f_601_, 7, v___x_593_);
lean_closure_set(v___f_601_, 8, v___f_594_);
lean_closure_set(v___f_601_, 9, v_c_595_);
v___f_602_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__3), 2, 1);
lean_closure_set(v___f_602_, 0, v___f_601_);
switch(lean_obj_tag(v_c_595_))
{
case 2:
{
lean_object* v___x_625_; 
v___x_625_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_595_);
v_val_611_ = v___x_625_;
goto v___jp_610_;
}
case 3:
{
lean_object* v___x_626_; 
v___x_626_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_595_);
v_val_611_ = v___x_626_;
goto v___jp_610_;
}
default: 
{
v_val_611_ = v_c_595_;
goto v___jp_610_;
}
}
v___jp_603_:
{
lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_604_ = lean_apply_2(v_toPure_592_, lean_box(0), v_result_596_);
v___x_605_ = lean_apply_4(v_toBind_597_, lean_box(0), lean_box(0), v___x_604_, v___f_602_);
return v___x_605_;
}
v___jp_606_:
{
lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_608_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(v_inst_590_, v_key_591_, v_push_588_, v_todo_589_, v_val_607_, v_result_596_);
v___x_609_ = lean_apply_4(v_toBind_597_, lean_box(0), lean_box(0), v___x_608_, v___f_602_);
return v___x_609_;
}
v___jp_610_:
{
if (lean_obj_tag(v_val_611_) == 0)
{
lean_object* v_key_612_; lean_object* v_child_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v_key_612_ = lean_ctor_get(v_val_611_, 0);
lean_inc(v_key_612_);
v_child_613_ = lean_ctor_get(v_val_611_, 1);
lean_inc_ref(v_child_613_);
lean_dec_ref_known(v_val_611_, 2);
v___x_614_ = lean_box(0);
v___x_615_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_612_, v___x_614_);
lean_dec(v_key_612_);
if (v___x_615_ == 0)
{
lean_dec_ref(v_child_613_);
lean_dec(v_key_591_);
lean_dec_ref(v_inst_590_);
lean_dec_ref(v_todo_589_);
lean_dec_ref(v_push_588_);
goto v___jp_603_;
}
else
{
lean_dec(v_toPure_592_);
v_val_607_ = v_child_613_;
goto v___jp_606_;
}
}
else
{
lean_object* v_children_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v___x_619_; 
v_children_616_ = lean_ctor_get(v_val_611_, 1);
lean_inc_ref(v_children_616_);
lean_dec_ref_known(v_val_611_, 2);
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_array_get_size(v_children_616_);
v___x_619_ = lean_nat_dec_lt(v___x_617_, v___x_618_);
if (v___x_619_ == 0)
{
lean_dec_ref(v_children_616_);
lean_dec(v_key_591_);
lean_dec_ref(v_inst_590_);
lean_dec_ref(v_todo_589_);
lean_dec_ref(v_push_588_);
goto v___jp_603_;
}
else
{
lean_object* v___x_620_; lean_object* v_fst_621_; lean_object* v_snd_622_; lean_object* v___x_623_; uint8_t v___x_624_; 
v___x_620_ = lean_array_fget(v_children_616_, v___x_617_);
lean_dec_ref(v_children_616_);
v_fst_621_ = lean_ctor_get(v___x_620_, 0);
lean_inc(v_fst_621_);
v_snd_622_ = lean_ctor_get(v___x_620_, 1);
lean_inc(v_snd_622_);
lean_dec(v___x_620_);
v___x_623_ = lean_box(0);
v___x_624_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_621_, v___x_623_);
lean_dec(v_fst_621_);
if (v___x_624_ == 0)
{
lean_dec(v_snd_622_);
lean_dec(v_key_591_);
lean_dec_ref(v_inst_590_);
lean_dec_ref(v_todo_589_);
lean_dec_ref(v_push_588_);
goto v___jp_603_;
}
else
{
lean_dec(v_toPure_592_);
v_val_607_ = v_snd_622_;
goto v___jp_606_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop(lean_object* v_m_627_, lean_object* v_00_u03b2_628_, lean_object* v_00_u03b1_629_, lean_object* v_inst_630_, lean_object* v_key_631_, lean_object* v_push_632_, lean_object* v_todo_633_, lean_object* v_c_634_, lean_object* v_result_635_){
_start:
{
lean_object* v___x_636_; 
v___x_636_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(v_inst_630_, v_key_631_, v_push_632_, v_todo_633_, v_c_634_, v_result_635_);
return v___x_636_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg(lean_object* v_t_637_){
_start:
{
lean_object* v_val_639_; 
switch(lean_obj_tag(v_t_637_))
{
case 2:
{
lean_object* v___x_648_; 
v___x_648_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_637_);
v_val_639_ = v___x_648_;
goto v___jp_638_;
}
case 3:
{
lean_object* v___x_649_; 
v___x_649_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_637_);
v_val_639_ = v___x_649_;
goto v___jp_638_;
}
default: 
{
v_val_639_ = v_t_637_;
goto v___jp_638_;
}
}
v___jp_638_:
{
if (lean_obj_tag(v_val_639_) == 0)
{
uint8_t v___x_640_; 
lean_dec_ref_known(v_val_639_, 2);
v___x_640_ = 0;
return v___x_640_;
}
else
{
lean_object* v_vs_641_; lean_object* v_children_642_; lean_object* v___x_643_; lean_object* v___x_644_; uint8_t v___x_645_; 
v_vs_641_ = lean_ctor_get(v_val_639_, 0);
lean_inc_ref(v_vs_641_);
v_children_642_ = lean_ctor_get(v_val_639_, 1);
lean_inc_ref(v_children_642_);
lean_dec_ref_known(v_val_639_, 2);
v___x_643_ = lean_array_get_size(v_vs_641_);
lean_dec_ref(v_vs_641_);
v___x_644_ = lean_unsigned_to_nat(0u);
v___x_645_ = lean_nat_dec_eq(v___x_643_, v___x_644_);
if (v___x_645_ == 0)
{
lean_dec_ref(v_children_642_);
return v___x_645_;
}
else
{
lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_646_ = lean_array_get_size(v_children_642_);
lean_dec_ref(v_children_642_);
v___x_647_ = lean_nat_dec_eq(v___x_646_, v___x_644_);
return v___x_647_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg___boxed(lean_object* v_t_650_){
_start:
{
uint8_t v_res_651_; lean_object* v_r_652_; 
v_res_651_ = l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg(v_t_650_);
v_r_652_ = lean_box(v_res_651_);
return v_r_652_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isEmptyNode(lean_object* v_00_u03b1_653_, lean_object* v_t_654_){
_start:
{
lean_object* v_val_656_; 
switch(lean_obj_tag(v_t_654_))
{
case 2:
{
lean_object* v___x_665_; 
v___x_665_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_654_);
v_val_656_ = v___x_665_;
goto v___jp_655_;
}
case 3:
{
lean_object* v___x_666_; 
v___x_666_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_654_);
v_val_656_ = v___x_666_;
goto v___jp_655_;
}
default: 
{
v_val_656_ = v_t_654_;
goto v___jp_655_;
}
}
v___jp_655_:
{
if (lean_obj_tag(v_val_656_) == 0)
{
uint8_t v___x_657_; 
lean_dec_ref_known(v_val_656_, 2);
v___x_657_ = 0;
return v___x_657_;
}
else
{
lean_object* v_vs_658_; lean_object* v_children_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v_vs_658_ = lean_ctor_get(v_val_656_, 0);
lean_inc_ref(v_vs_658_);
v_children_659_ = lean_ctor_get(v_val_656_, 1);
lean_inc_ref(v_children_659_);
lean_dec_ref_known(v_val_656_, 2);
v___x_660_ = lean_array_get_size(v_vs_658_);
lean_dec_ref(v_vs_658_);
v___x_661_ = lean_unsigned_to_nat(0u);
v___x_662_ = lean_nat_dec_eq(v___x_660_, v___x_661_);
if (v___x_662_ == 0)
{
lean_dec_ref(v_children_659_);
return v___x_662_;
}
else
{
lean_object* v___x_663_; uint8_t v___x_664_; 
v___x_663_ = lean_array_get_size(v_children_659_);
lean_dec_ref(v_children_659_);
v___x_664_ = lean_nat_dec_eq(v___x_663_, v___x_661_);
return v___x_664_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isEmptyNode___boxed(lean_object* v_00_u03b1_667_, lean_object* v_t_668_){
_start:
{
uint8_t v_res_669_; lean_object* v_r_670_; 
v_res_669_ = l_Lean_Meta_DiscrTree_Trie_isEmptyNode(v_00_u03b1_667_, v_t_668_);
v_r_670_ = lean_box(v_res_669_);
return v_r_670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__3(lean_object* v_f_671_, lean_object* v_initialKeys_672_, lean_object* v_s_673_, lean_object* v_v_674_){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = lean_apply_3(v_f_671_, v_s_673_, v_initialKeys_672_, v_v_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__1(lean_object* v___f_676_, lean_object* v_s_677_, lean_object* v_x_678_){
_start:
{
lean_object* v_fst_679_; lean_object* v_snd_680_; lean_object* v___x_681_; 
v_fst_679_ = lean_ctor_get(v_x_678_, 0);
lean_inc(v_fst_679_);
v_snd_680_ = lean_ctor_get(v_x_678_, 1);
lean_inc(v_snd_680_);
lean_dec_ref(v_x_678_);
v___x_681_ = lean_apply_3(v___f_676_, v_s_677_, v_fst_679_, v_snd_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__2(lean_object* v___f_682_, lean_object* v_toApplicative_683_, lean_object* v_inst_684_, lean_object* v___f_685_, lean_object* v_t_686_, lean_object* v_s_687_){
_start:
{
lean_object* v_val_689_; 
switch(lean_obj_tag(v_t_686_))
{
case 2:
{
lean_object* v___x_702_; 
v___x_702_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_686_);
v_val_689_ = v___x_702_;
goto v___jp_688_;
}
case 3:
{
lean_object* v___x_703_; 
v___x_703_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_686_);
v_val_689_ = v___x_703_;
goto v___jp_688_;
}
default: 
{
v_val_689_ = v_t_686_;
goto v___jp_688_;
}
}
v___jp_688_:
{
if (lean_obj_tag(v_val_689_) == 0)
{
lean_object* v_key_690_; lean_object* v_child_691_; lean_object* v___x_692_; 
lean_dec(v___f_685_);
lean_dec_ref(v_inst_684_);
lean_dec_ref(v_toApplicative_683_);
v_key_690_ = lean_ctor_get(v_val_689_, 0);
lean_inc(v_key_690_);
v_child_691_ = lean_ctor_get(v_val_689_, 1);
lean_inc_ref(v_child_691_);
lean_dec_ref_known(v_val_689_, 2);
v___x_692_ = lean_apply_3(v___f_682_, v_s_687_, v_key_690_, v_child_691_);
return v___x_692_;
}
else
{
lean_object* v_children_693_; lean_object* v_toPure_694_; lean_object* v___x_695_; lean_object* v___x_696_; uint8_t v___x_697_; 
lean_dec(v___f_682_);
v_children_693_ = lean_ctor_get(v_val_689_, 1);
lean_inc_ref(v_children_693_);
lean_dec_ref_known(v_val_689_, 2);
v_toPure_694_ = lean_ctor_get(v_toApplicative_683_, 1);
lean_inc(v_toPure_694_);
lean_dec_ref(v_toApplicative_683_);
v___x_695_ = lean_unsigned_to_nat(0u);
v___x_696_ = lean_array_get_size(v_children_693_);
v___x_697_ = lean_nat_dec_lt(v___x_695_, v___x_696_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; 
lean_dec_ref(v_children_693_);
lean_dec(v___f_685_);
lean_dec_ref(v_inst_684_);
v___x_698_ = lean_apply_2(v_toPure_694_, lean_box(0), v_s_687_);
return v___x_698_;
}
else
{
size_t v___x_699_; size_t v___x_700_; lean_object* v___x_701_; 
lean_dec(v_toPure_694_);
v___x_699_ = ((size_t)0ULL);
v___x_700_ = lean_usize_of_nat(v___x_696_);
v___x_701_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_684_, v___f_685_, v_children_693_, v___x_699_, v___x_700_, v_s_687_);
return v___x_701_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg(lean_object* v_inst_704_, lean_object* v_initialKeys_705_, lean_object* v_f_706_, lean_object* v_init_707_, lean_object* v_t_708_){
_start:
{
if (lean_obj_tag(v_t_708_) == 3)
{
lean_object* v_keys_709_; lean_object* v_i_710_; lean_object* v_v_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
lean_dec_ref(v_inst_704_);
v_keys_709_ = lean_ctor_get(v_t_708_, 0);
lean_inc_ref(v_keys_709_);
v_i_710_ = lean_ctor_get(v_t_708_, 1);
lean_inc(v_i_710_);
v_v_711_ = lean_ctor_get(v_t_708_, 2);
lean_inc(v_v_711_);
lean_dec_ref_known(v_t_708_, 3);
v___x_712_ = lean_array_get_size(v_keys_709_);
v___x_713_ = l_Array_extract___redArg(v_keys_709_, v_i_710_, v___x_712_);
lean_dec_ref(v_keys_709_);
v___x_714_ = l_Array_append___redArg(v_initialKeys_705_, v___x_713_);
lean_dec_ref(v___x_713_);
v___x_715_ = lean_apply_3(v_f_706_, v_init_707_, v___x_714_, v_v_711_);
return v___x_715_;
}
else
{
lean_object* v_toApplicative_716_; lean_object* v_toBind_717_; lean_object* v___f_718_; lean_object* v___f_719_; lean_object* v___f_720_; lean_object* v___f_721_; lean_object* v___y_723_; lean_object* v_val_735_; 
v_toApplicative_716_ = lean_ctor_get(v_inst_704_, 0);
v_toBind_717_ = lean_ctor_get(v_inst_704_, 1);
lean_inc(v_toBind_717_);
lean_inc(v_f_706_);
lean_inc_ref_n(v_inst_704_, 2);
lean_inc_ref(v_initialKeys_705_);
v___f_718_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__0), 6, 3);
lean_closure_set(v___f_718_, 0, v_initialKeys_705_);
lean_closure_set(v___f_718_, 1, v_inst_704_);
lean_closure_set(v___f_718_, 2, v_f_706_);
lean_inc_ref(v___f_718_);
v___f_719_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__1), 3, 1);
lean_closure_set(v___f_719_, 0, v___f_718_);
lean_inc_ref(v_t_708_);
lean_inc_ref(v_toApplicative_716_);
v___f_720_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__2), 6, 5);
lean_closure_set(v___f_720_, 0, v___f_718_);
lean_closure_set(v___f_720_, 1, v_toApplicative_716_);
lean_closure_set(v___f_720_, 2, v_inst_704_);
lean_closure_set(v___f_720_, 3, v___f_719_);
lean_closure_set(v___f_720_, 4, v_t_708_);
v___f_721_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__3), 4, 2);
lean_closure_set(v___f_721_, 0, v_f_706_);
lean_closure_set(v___f_721_, 1, v_initialKeys_705_);
switch(lean_obj_tag(v_t_708_))
{
case 2:
{
lean_object* v___x_738_; 
v___x_738_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_708_);
v_val_735_ = v___x_738_;
goto v___jp_734_;
}
case 3:
{
lean_object* v___x_739_; 
v___x_739_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_708_);
v_val_735_ = v___x_739_;
goto v___jp_734_;
}
default: 
{
v_val_735_ = v_t_708_;
goto v___jp_734_;
}
}
v___jp_722_:
{
lean_object* v_toPure_724_; lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v_toPure_724_ = lean_ctor_get(v_toApplicative_716_, 1);
v___x_725_ = lean_unsigned_to_nat(0u);
v___x_726_ = lean_array_get_size(v___y_723_);
v___x_727_ = lean_nat_dec_lt(v___x_725_, v___x_726_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; lean_object* v___x_729_; 
lean_inc(v_toPure_724_);
lean_dec_ref(v___y_723_);
lean_dec_ref(v___f_721_);
lean_dec_ref(v_inst_704_);
v___x_728_ = lean_apply_2(v_toPure_724_, lean_box(0), v_init_707_);
v___x_729_ = lean_apply_4(v_toBind_717_, lean_box(0), lean_box(0), v___x_728_, v___f_720_);
return v___x_729_;
}
else
{
size_t v___x_730_; size_t v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_730_ = ((size_t)0ULL);
v___x_731_ = lean_usize_of_nat(v___x_726_);
v___x_732_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_704_, v___f_721_, v___y_723_, v___x_730_, v___x_731_, v_init_707_);
v___x_733_ = lean_apply_4(v_toBind_717_, lean_box(0), lean_box(0), v___x_732_, v___f_720_);
return v___x_733_;
}
}
v___jp_734_:
{
if (lean_obj_tag(v_val_735_) == 0)
{
lean_object* v___x_736_; 
lean_dec_ref_known(v_val_735_, 2);
v___x_736_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_723_ = v___x_736_;
goto v___jp_722_;
}
else
{
lean_object* v_vs_737_; 
v_vs_737_ = lean_ctor_get(v_val_735_, 0);
lean_inc_ref(v_vs_737_);
lean_dec_ref_known(v_val_735_, 2);
v___y_723_ = v_vs_737_;
goto v___jp_722_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__0(lean_object* v_initialKeys_740_, lean_object* v_inst_741_, lean_object* v_f_742_, lean_object* v_s_743_, lean_object* v_k_744_, lean_object* v_c_745_){
_start:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = lean_array_push(v_initialKeys_740_, v_k_744_);
v___x_747_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v_inst_741_, v___x_746_, v_f_742_, v_s_743_, v_c_745_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM(lean_object* v_m_748_, lean_object* v_00_u03c3_749_, lean_object* v_00_u03b1_750_, lean_object* v_inst_751_, lean_object* v_initialKeys_752_, lean_object* v_f_753_, lean_object* v_init_754_, lean_object* v_t_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v_inst_751_, v_initialKeys_752_, v_f_753_, v_init_754_, v_t_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___lam__0(lean_object* v_f_757_, lean_object* v_s_758_, lean_object* v_k_759_, lean_object* v_a_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = lean_apply_3(v_f_757_, v_s_758_, v_k_759_, v_a_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg(lean_object* v_initialKeys_781_, lean_object* v_f_782_, lean_object* v_init_783_, lean_object* v_t_784_){
_start:
{
lean_object* v___f_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___f_785_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_785_, 0, v_f_782_);
v___x_786_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_787_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_786_, v_initialKeys_781_, v___f_785_, v_init_783_, v_t_784_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold(lean_object* v_00_u03c3_788_, lean_object* v_00_u03b1_789_, lean_object* v_initialKeys_790_, lean_object* v_f_791_, lean_object* v_init_792_, lean_object* v_t_793_){
_start:
{
lean_object* v___f_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___f_794_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_794_, 0, v_f_791_);
v___x_795_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_796_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_795_, v_initialKeys_790_, v___f_794_, v_init_792_, v_t_793_);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1(lean_object* v_inst_797_, lean_object* v_f_798_, lean_object* v_toApplicative_799_, lean_object* v___f_800_, lean_object* v_t_801_, lean_object* v_s_802_){
_start:
{
lean_object* v_val_804_; 
switch(lean_obj_tag(v_t_801_))
{
case 2:
{
lean_object* v___x_816_; 
v___x_816_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_801_);
v_val_804_ = v___x_816_;
goto v___jp_803_;
}
case 3:
{
lean_object* v___x_817_; 
v___x_817_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_801_);
v_val_804_ = v___x_817_;
goto v___jp_803_;
}
default: 
{
v_val_804_ = v_t_801_;
goto v___jp_803_;
}
}
v___jp_803_:
{
if (lean_obj_tag(v_val_804_) == 0)
{
lean_object* v_child_805_; lean_object* v___x_806_; 
lean_dec(v___f_800_);
lean_dec_ref(v_toApplicative_799_);
v_child_805_ = lean_ctor_get(v_val_804_, 1);
lean_inc_ref(v_child_805_);
lean_dec_ref_known(v_val_804_, 2);
v___x_806_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_797_, v_f_798_, v_s_802_, v_child_805_);
return v___x_806_;
}
else
{
lean_object* v_children_807_; lean_object* v_toPure_808_; lean_object* v___x_809_; lean_object* v___x_810_; uint8_t v___x_811_; 
lean_dec(v_f_798_);
v_children_807_ = lean_ctor_get(v_val_804_, 1);
lean_inc_ref(v_children_807_);
lean_dec_ref_known(v_val_804_, 2);
v_toPure_808_ = lean_ctor_get(v_toApplicative_799_, 1);
lean_inc(v_toPure_808_);
lean_dec_ref(v_toApplicative_799_);
v___x_809_ = lean_unsigned_to_nat(0u);
v___x_810_ = lean_array_get_size(v_children_807_);
v___x_811_ = lean_nat_dec_lt(v___x_809_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; 
lean_dec_ref(v_children_807_);
lean_dec(v___f_800_);
lean_dec_ref(v_inst_797_);
v___x_812_ = lean_apply_2(v_toPure_808_, lean_box(0), v_s_802_);
return v___x_812_;
}
else
{
size_t v___x_813_; size_t v___x_814_; lean_object* v___x_815_; 
lean_dec(v_toPure_808_);
v___x_813_ = ((size_t)0ULL);
v___x_814_ = lean_usize_of_nat(v___x_810_);
v___x_815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_797_, v___f_800_, v_children_807_, v___x_813_, v___x_814_, v_s_802_);
return v___x_815_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(lean_object* v_inst_818_, lean_object* v_f_819_, lean_object* v_init_820_, lean_object* v_t_821_){
_start:
{
if (lean_obj_tag(v_t_821_) == 3)
{
lean_object* v_v_822_; lean_object* v___x_823_; 
lean_dec_ref(v_inst_818_);
v_v_822_ = lean_ctor_get(v_t_821_, 2);
lean_inc(v_v_822_);
lean_dec_ref_known(v_t_821_, 3);
v___x_823_ = lean_apply_2(v_f_819_, v_init_820_, v_v_822_);
return v___x_823_;
}
else
{
lean_object* v_toApplicative_824_; lean_object* v_toBind_825_; lean_object* v___f_826_; lean_object* v___f_827_; lean_object* v___y_829_; lean_object* v_val_841_; 
v_toApplicative_824_ = lean_ctor_get(v_inst_818_, 0);
v_toBind_825_ = lean_ctor_get(v_inst_818_, 1);
lean_inc(v_toBind_825_);
lean_inc_n(v_f_819_, 2);
lean_inc_ref_n(v_inst_818_, 2);
v___f_826_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_826_, 0, v_inst_818_);
lean_closure_set(v___f_826_, 1, v_f_819_);
lean_inc_ref(v_t_821_);
lean_inc_ref(v_toApplicative_824_);
v___f_827_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1), 6, 5);
lean_closure_set(v___f_827_, 0, v_inst_818_);
lean_closure_set(v___f_827_, 1, v_f_819_);
lean_closure_set(v___f_827_, 2, v_toApplicative_824_);
lean_closure_set(v___f_827_, 3, v___f_826_);
lean_closure_set(v___f_827_, 4, v_t_821_);
switch(lean_obj_tag(v_t_821_))
{
case 2:
{
lean_object* v___x_844_; 
v___x_844_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_821_);
v_val_841_ = v___x_844_;
goto v___jp_840_;
}
case 3:
{
lean_object* v___x_845_; 
v___x_845_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_821_);
v_val_841_ = v___x_845_;
goto v___jp_840_;
}
default: 
{
v_val_841_ = v_t_821_;
goto v___jp_840_;
}
}
v___jp_828_:
{
lean_object* v_toPure_830_; lean_object* v___x_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v_toPure_830_ = lean_ctor_get(v_toApplicative_824_, 1);
v___x_831_ = lean_unsigned_to_nat(0u);
v___x_832_ = lean_array_get_size(v___y_829_);
v___x_833_ = lean_nat_dec_lt(v___x_831_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; lean_object* v___x_835_; 
lean_inc(v_toPure_830_);
lean_dec_ref(v___y_829_);
lean_dec(v_f_819_);
lean_dec_ref(v_inst_818_);
v___x_834_ = lean_apply_2(v_toPure_830_, lean_box(0), v_init_820_);
v___x_835_ = lean_apply_4(v_toBind_825_, lean_box(0), lean_box(0), v___x_834_, v___f_827_);
return v___x_835_;
}
else
{
size_t v___x_836_; size_t v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v___x_836_ = ((size_t)0ULL);
v___x_837_ = lean_usize_of_nat(v___x_832_);
v___x_838_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_818_, v_f_819_, v___y_829_, v___x_836_, v___x_837_, v_init_820_);
v___x_839_ = lean_apply_4(v_toBind_825_, lean_box(0), lean_box(0), v___x_838_, v___f_827_);
return v___x_839_;
}
}
v___jp_840_:
{
if (lean_obj_tag(v_val_841_) == 0)
{
lean_object* v___x_842_; 
lean_dec_ref_known(v_val_841_, 2);
v___x_842_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_829_ = v___x_842_;
goto v___jp_828_;
}
else
{
lean_object* v_vs_843_; 
v_vs_843_ = lean_ctor_get(v_val_841_, 0);
lean_inc_ref(v_vs_843_);
lean_dec_ref_known(v_val_841_, 2);
v___y_829_ = v_vs_843_;
goto v___jp_828_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__0(lean_object* v_inst_846_, lean_object* v_f_847_, lean_object* v_s_848_, lean_object* v_x_849_){
_start:
{
lean_object* v_snd_850_; lean_object* v___x_851_; 
v_snd_850_ = lean_ctor_get(v_x_849_, 1);
lean_inc(v_snd_850_);
lean_dec_ref(v_x_849_);
v___x_851_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_846_, v_f_847_, v_s_848_, v_snd_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM(lean_object* v_m_852_, lean_object* v_00_u03c3_853_, lean_object* v_00_u03b1_854_, lean_object* v_inst_855_, lean_object* v_f_856_, lean_object* v_init_857_, lean_object* v_t_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_855_, v_f_856_, v_init_857_, v_t_858_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0(lean_object* v_f_860_, lean_object* v_x1_861_, lean_object* v_x2_862_){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = lean_apply_2(v_f_860_, v_x1_861_, v_x2_862_);
return v___x_863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg(lean_object* v_f_864_, lean_object* v_init_865_, lean_object* v_t_866_){
_start:
{
lean_object* v___f_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v___f_867_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_867_, 0, v_f_864_);
v___x_868_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_869_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_868_, v___f_867_, v_init_865_, v_t_866_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues(lean_object* v_00_u03c3_870_, lean_object* v_00_u03b1_871_, lean_object* v_f_872_, lean_object* v_init_873_, lean_object* v_t_874_){
_start:
{
lean_object* v___f_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v___f_875_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_875_, 0, v_f_872_);
v___x_876_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_877_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_876_, v___f_875_, v_init_873_, v_t_874_);
return v___x_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size___redArg(lean_object* v_t_878_){
_start:
{
lean_object* v___y_880_; lean_object* v_val_881_; lean_object* v___y_893_; lean_object* v_val_898_; 
if (lean_obj_tag(v_t_878_) == 3)
{
lean_object* v___x_901_; 
lean_dec_ref_known(v_t_878_, 3);
v___x_901_ = lean_unsigned_to_nat(1u);
return v___x_901_;
}
else
{
switch(lean_obj_tag(v_t_878_))
{
case 2:
{
lean_object* v___x_902_; 
lean_inc_ref(v_t_878_);
v___x_902_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_878_);
v_val_898_ = v___x_902_;
goto v___jp_897_;
}
case 3:
{
lean_object* v___x_903_; 
lean_inc_ref(v_t_878_);
v___x_903_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_878_);
v_val_898_ = v___x_903_;
goto v___jp_897_;
}
default: 
{
lean_inc_ref(v_t_878_);
v_val_898_ = v_t_878_;
goto v___jp_897_;
}
}
}
v___jp_879_:
{
if (lean_obj_tag(v_val_881_) == 0)
{
lean_object* v_child_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v_child_882_ = lean_ctor_get(v_val_881_, 1);
lean_inc_ref(v_child_882_);
lean_dec_ref_known(v_val_881_, 2);
v___x_883_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_child_882_);
v___x_884_ = lean_nat_add(v___y_880_, v___x_883_);
lean_dec(v___x_883_);
lean_dec(v___y_880_);
return v___x_884_;
}
else
{
lean_object* v_children_885_; lean_object* v___x_886_; lean_object* v___x_887_; uint8_t v___x_888_; 
v_children_885_ = lean_ctor_get(v_val_881_, 1);
lean_inc_ref(v_children_885_);
lean_dec_ref_known(v_val_881_, 2);
v___x_886_ = lean_unsigned_to_nat(0u);
v___x_887_ = lean_array_get_size(v_children_885_);
v___x_888_ = lean_nat_dec_lt(v___x_886_, v___x_887_);
if (v___x_888_ == 0)
{
lean_dec_ref(v_children_885_);
return v___y_880_;
}
else
{
size_t v___x_889_; size_t v___x_890_; lean_object* v___x_891_; 
v___x_889_ = ((size_t)0ULL);
v___x_890_ = lean_usize_of_nat(v___x_887_);
v___x_891_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(v_children_885_, v___x_889_, v___x_890_, v___y_880_);
lean_dec(v___y_880_);
lean_dec_ref(v_children_885_);
return v___x_891_;
}
}
}
v___jp_892_:
{
lean_object* v___x_894_; 
v___x_894_ = lean_array_get_size(v___y_893_);
lean_dec_ref(v___y_893_);
switch(lean_obj_tag(v_t_878_))
{
case 2:
{
lean_object* v___x_895_; 
v___x_895_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_878_);
v___y_880_ = v___x_894_;
v_val_881_ = v___x_895_;
goto v___jp_879_;
}
case 3:
{
lean_object* v___x_896_; 
v___x_896_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_878_);
v___y_880_ = v___x_894_;
v_val_881_ = v___x_896_;
goto v___jp_879_;
}
default: 
{
v___y_880_ = v___x_894_;
v_val_881_ = v_t_878_;
goto v___jp_879_;
}
}
}
v___jp_897_:
{
if (lean_obj_tag(v_val_898_) == 0)
{
lean_object* v___x_899_; 
lean_dec_ref_known(v_val_898_, 2);
v___x_899_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_893_ = v___x_899_;
goto v___jp_892_;
}
else
{
lean_object* v_vs_900_; 
v_vs_900_ = lean_ctor_get(v_val_898_, 0);
lean_inc_ref(v_vs_900_);
lean_dec_ref_known(v_val_898_, 2);
v___y_893_ = v_vs_900_;
goto v___jp_892_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(lean_object* v_as_904_, size_t v_i_905_, size_t v_stop_906_, lean_object* v_b_907_){
_start:
{
uint8_t v___x_908_; 
v___x_908_ = lean_usize_dec_eq(v_i_905_, v_stop_906_);
if (v___x_908_ == 0)
{
lean_object* v___x_909_; lean_object* v_snd_910_; lean_object* v___x_911_; lean_object* v___x_912_; size_t v___x_913_; size_t v___x_914_; 
v___x_909_ = lean_array_uget_borrowed(v_as_904_, v_i_905_);
v_snd_910_ = lean_ctor_get(v___x_909_, 1);
lean_inc(v_snd_910_);
v___x_911_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_snd_910_);
v___x_912_ = lean_nat_add(v_b_907_, v___x_911_);
lean_dec(v___x_911_);
lean_dec(v_b_907_);
v___x_913_ = ((size_t)1ULL);
v___x_914_ = lean_usize_add(v_i_905_, v___x_913_);
v_i_905_ = v___x_914_;
v_b_907_ = v___x_912_;
goto _start;
}
else
{
return v_b_907_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(lean_object* v_as_916_, size_t v_i_917_, size_t v_stop_918_, lean_object* v_b_919_){
_start:
{
uint8_t v___x_920_; 
v___x_920_ = lean_usize_dec_eq(v_i_917_, v_stop_918_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; lean_object* v_snd_922_; lean_object* v___x_923_; lean_object* v___x_924_; size_t v___x_925_; size_t v___x_926_; lean_object* v___x_927_; 
v___x_921_ = lean_array_uget_borrowed(v_as_916_, v_i_917_);
v_snd_922_ = lean_ctor_get(v___x_921_, 1);
lean_inc(v_snd_922_);
v___x_923_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_snd_922_);
v___x_924_ = lean_nat_add(v_b_919_, v___x_923_);
lean_dec(v___x_923_);
v___x_925_ = ((size_t)1ULL);
v___x_926_ = lean_usize_add(v_i_917_, v___x_925_);
v___x_927_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(v_as_916_, v___x_926_, v_stop_918_, v___x_924_);
return v___x_927_;
}
else
{
lean_inc(v_b_919_);
return v_b_919_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg___boxed(lean_object* v_as_928_, lean_object* v_i_929_, lean_object* v_stop_930_, lean_object* v_b_931_){
_start:
{
size_t v_i_boxed_932_; size_t v_stop_boxed_933_; lean_object* v_res_934_; 
v_i_boxed_932_ = lean_unbox_usize(v_i_929_);
lean_dec(v_i_929_);
v_stop_boxed_933_ = lean_unbox_usize(v_stop_930_);
lean_dec(v_stop_930_);
v_res_934_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(v_as_928_, v_i_boxed_932_, v_stop_boxed_933_, v_b_931_);
lean_dec(v_b_931_);
lean_dec_ref(v_as_928_);
return v_res_934_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg___boxed(lean_object* v_as_935_, lean_object* v_i_936_, lean_object* v_stop_937_, lean_object* v_b_938_){
_start:
{
size_t v_i_boxed_939_; size_t v_stop_boxed_940_; lean_object* v_res_941_; 
v_i_boxed_939_ = lean_unbox_usize(v_i_936_);
lean_dec(v_i_936_);
v_stop_boxed_940_ = lean_unbox_usize(v_stop_937_);
lean_dec(v_stop_937_);
v_res_941_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(v_as_935_, v_i_boxed_939_, v_stop_boxed_940_, v_b_938_);
lean_dec_ref(v_as_935_);
return v_res_941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size(lean_object* v_00_u03b1_942_, lean_object* v_t_943_){
_start:
{
lean_object* v___x_944_; 
v___x_944_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_t_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0(lean_object* v_00_u03b1_945_, lean_object* v_as_946_, size_t v_i_947_, size_t v_stop_948_, lean_object* v_b_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(v_as_946_, v_i_947_, v_stop_948_, v_b_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___boxed(lean_object* v_00_u03b1_951_, lean_object* v_as_952_, lean_object* v_i_953_, lean_object* v_stop_954_, lean_object* v_b_955_){
_start:
{
size_t v_i_boxed_956_; size_t v_stop_boxed_957_; lean_object* v_res_958_; 
v_i_boxed_956_ = lean_unbox_usize(v_i_953_);
lean_dec(v_i_953_);
v_stop_boxed_957_ = lean_unbox_usize(v_stop_954_);
lean_dec(v_stop_954_);
v_res_958_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0(v_00_u03b1_951_, v_as_952_, v_i_boxed_956_, v_stop_boxed_957_, v_b_955_);
lean_dec(v_b_955_);
lean_dec_ref(v_as_952_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0(lean_object* v_00_u03b1_959_, lean_object* v_as_960_, size_t v_i_961_, size_t v_stop_962_, lean_object* v_b_963_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(v_as_960_, v_i_961_, v_stop_962_, v_b_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_965_, lean_object* v_as_966_, lean_object* v_i_967_, lean_object* v_stop_968_, lean_object* v_b_969_){
_start:
{
size_t v_i_boxed_970_; size_t v_stop_boxed_971_; lean_object* v_res_972_; 
v_i_boxed_970_ = lean_unbox_usize(v_i_967_);
lean_dec(v_i_967_);
v_stop_boxed_971_ = lean_unbox_usize(v_stop_968_);
lean_dec(v_stop_968_);
v_res_972_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0(v_00_u03b1_965_, v_as_966_, v_i_boxed_970_, v_stop_boxed_971_, v_b_969_);
lean_dec_ref(v_as_966_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM___redArg___lam__0(lean_object* v_inst_973_, lean_object* v_f_974_, lean_object* v_s_975_, lean_object* v_k_976_, lean_object* v_t_977_){
_start:
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = lean_mk_empty_array_with_capacity(v___x_978_);
v___x_980_ = lean_array_push(v___x_979_, v_k_976_);
v___x_981_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v_inst_973_, v___x_980_, v_f_974_, v_s_975_, v_t_977_);
return v___x_981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM___redArg(lean_object* v_inst_982_, lean_object* v_f_983_, lean_object* v_init_984_, lean_object* v_t_985_){
_start:
{
lean_object* v___f_986_; lean_object* v___x_987_; 
lean_inc_ref(v_inst_982_);
v___f_986_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_986_, 0, v_inst_982_);
lean_closure_set(v___f_986_, 1, v_f_983_);
v___x_987_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_982_, v___f_986_, v_t_985_, v_init_984_);
return v___x_987_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM(lean_object* v_m_988_, lean_object* v_00_u03c3_989_, lean_object* v_00_u03b1_990_, lean_object* v_inst_991_, lean_object* v_f_992_, lean_object* v_init_993_, lean_object* v_t_994_){
_start:
{
lean_object* v___f_995_; lean_object* v___x_996_; 
lean_inc_ref(v_inst_991_);
v___f_995_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_995_, 0, v_inst_991_);
lean_closure_set(v___f_995_, 1, v_f_992_);
v___x_996_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_991_, v___f_995_, v_t_994_, v_init_993_);
return v___x_996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg___lam__0(lean_object* v_f_997_, lean_object* v_s_998_, lean_object* v_keys_999_, lean_object* v_a_1000_){
_start:
{
lean_object* v___x_1001_; 
v___x_1001_ = lean_apply_3(v_f_997_, v_s_998_, v_keys_999_, v_a_1000_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg___lam__1(lean_object* v___x_1002_, lean_object* v___f_1003_, lean_object* v_s_1004_, lean_object* v_k_1005_, lean_object* v_t_1006_){
_start:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1007_ = lean_unsigned_to_nat(1u);
v___x_1008_ = lean_mk_empty_array_with_capacity(v___x_1007_);
v___x_1009_ = lean_array_push(v___x_1008_, v_k_1005_);
v___x_1010_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_1002_, v___x_1009_, v___f_1003_, v_s_1004_, v_t_1006_);
return v___x_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg(lean_object* v_f_1011_, lean_object* v_init_1012_, lean_object* v_t_1013_){
_start:
{
lean_object* v___f_1014_; lean_object* v___x_1015_; lean_object* v___f_1016_; lean_object* v___x_1017_; 
v___f_1014_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1014_, 0, v_f_1011_);
v___x_1015_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1016_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1016_, 0, v___x_1015_);
lean_closure_set(v___f_1016_, 1, v___f_1014_);
v___x_1017_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1015_, v___f_1016_, v_t_1013_, v_init_1012_);
return v___x_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold(lean_object* v_00_u03c3_1018_, lean_object* v_00_u03b1_1019_, lean_object* v_f_1020_, lean_object* v_init_1021_, lean_object* v_t_1022_){
_start:
{
lean_object* v___f_1023_; lean_object* v___x_1024_; lean_object* v___f_1025_; lean_object* v___x_1026_; 
v___f_1023_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1023_, 0, v_f_1020_);
v___x_1024_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1025_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1025_, 0, v___x_1024_);
lean_closure_set(v___f_1025_, 1, v___f_1023_);
v___x_1026_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1024_, v___f_1025_, v_t_1022_, v_init_1021_);
return v___x_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0(lean_object* v_inst_1027_, lean_object* v_f_1028_, lean_object* v_s_1029_, lean_object* v_x_1030_, lean_object* v_t_1031_){
_start:
{
lean_object* v___x_1032_; 
v___x_1032_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_1027_, v_f_1028_, v_s_1029_, v_t_1031_);
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0___boxed(lean_object* v_inst_1033_, lean_object* v_f_1034_, lean_object* v_s_1035_, lean_object* v_x_1036_, lean_object* v_t_1037_){
_start:
{
lean_object* v_res_1038_; 
v_res_1038_ = l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0(v_inst_1033_, v_f_1034_, v_s_1035_, v_x_1036_, v_t_1037_);
lean_dec(v_x_1036_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg(lean_object* v_inst_1039_, lean_object* v_f_1040_, lean_object* v_init_1041_, lean_object* v_t_1042_){
_start:
{
lean_object* v___f_1043_; lean_object* v___x_1044_; 
lean_inc_ref(v_inst_1039_);
v___f_1043_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1043_, 0, v_inst_1039_);
lean_closure_set(v___f_1043_, 1, v_f_1040_);
v___x_1044_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1039_, v___f_1043_, v_t_1042_, v_init_1041_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM(lean_object* v_m_1045_, lean_object* v_00_u03c3_1046_, lean_object* v_00_u03b1_1047_, lean_object* v_inst_1048_, lean_object* v_f_1049_, lean_object* v_init_1050_, lean_object* v_t_1051_){
_start:
{
lean_object* v___f_1052_; lean_object* v___x_1053_; 
lean_inc_ref(v_inst_1048_);
v___f_1052_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1052_, 0, v_inst_1048_);
lean_closure_set(v___f_1052_, 1, v_f_1049_);
v___x_1053_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1048_, v___f_1052_, v_t_1051_, v_init_1050_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1(lean_object* v___x_1054_, lean_object* v___f_1055_, lean_object* v_s_1056_, lean_object* v_x_1057_, lean_object* v_t_1058_){
_start:
{
lean_object* v___x_1059_; 
v___x_1059_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_1054_, v___f_1055_, v_s_1056_, v_t_1058_);
return v___x_1059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1___boxed(lean_object* v___x_1060_, lean_object* v___f_1061_, lean_object* v_s_1062_, lean_object* v_x_1063_, lean_object* v_t_1064_){
_start:
{
lean_object* v_res_1065_; 
v_res_1065_ = l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1(v___x_1060_, v___f_1061_, v_s_1062_, v_x_1063_, v_t_1064_);
lean_dec(v_x_1063_);
return v_res_1065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg(lean_object* v_f_1066_, lean_object* v_init_1067_, lean_object* v_t_1068_){
_start:
{
lean_object* v___f_1069_; lean_object* v___x_1070_; lean_object* v___f_1071_; lean_object* v___x_1072_; 
v___f_1069_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1069_, 0, v_f_1066_);
v___x_1070_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1071_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1071_, 0, v___x_1070_);
lean_closure_set(v___f_1071_, 1, v___f_1069_);
v___x_1072_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1070_, v___f_1071_, v_t_1068_, v_init_1067_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues(lean_object* v_00_u03c3_1073_, lean_object* v_00_u03b1_1074_, lean_object* v_f_1075_, lean_object* v_init_1076_, lean_object* v_t_1077_){
_start:
{
lean_object* v___f_1078_; lean_object* v___x_1079_; lean_object* v___f_1080_; lean_object* v___x_1081_; 
v___f_1078_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1078_, 0, v_f_1075_);
v___x_1079_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1080_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1080_, 0, v___x_1079_);
lean_closure_set(v___f_1080_, 1, v___f_1078_);
v___x_1081_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1079_, v___f_1080_, v_t_1077_, v_init_1076_);
return v___x_1081_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0(lean_object* v_f_1082_, uint8_t v_x1_1083_, lean_object* v_x2_1084_){
_start:
{
if (v_x1_1083_ == 0)
{
lean_object* v___x_1085_; uint8_t v___x_1086_; 
v___x_1085_ = lean_apply_1(v_f_1082_, v_x2_1084_);
v___x_1086_ = lean_unbox(v___x_1085_);
return v___x_1086_;
}
else
{
lean_dec(v_x2_1084_);
lean_dec_ref(v_f_1082_);
return v_x1_1083_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0___boxed(lean_object* v_f_1087_, lean_object* v_x1_1088_, lean_object* v_x2_1089_){
_start:
{
uint8_t v_x1_83__boxed_1090_; uint8_t v_res_1091_; lean_object* v_r_1092_; 
v_x1_83__boxed_1090_ = lean_unbox(v_x1_1088_);
v_res_1091_ = l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0(v_f_1087_, v_x1_83__boxed_1090_, v_x2_1089_);
v_r_1092_ = lean_box(v_res_1091_);
return v_r_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1(lean_object* v___x_1093_, lean_object* v___f_1094_, uint8_t v_s_1095_, lean_object* v_x_1096_, lean_object* v_t_1097_){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = lean_box(v_s_1095_);
v___x_1099_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_1093_, v___f_1094_, v___x_1098_, v_t_1097_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1___boxed(lean_object* v___x_1100_, lean_object* v___f_1101_, lean_object* v_s_1102_, lean_object* v_x_1103_, lean_object* v_t_1104_){
_start:
{
uint8_t v_s_boxed_1105_; lean_object* v_res_1106_; 
v_s_boxed_1105_ = lean_unbox(v_s_1102_);
v_res_1106_ = l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1(v___x_1100_, v___f_1101_, v_s_boxed_1105_, v_x_1103_, v_t_1104_);
lean_dec(v_x_1103_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg(lean_object* v_t_1107_, lean_object* v_f_1108_){
_start:
{
lean_object* v___f_1109_; uint8_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___f_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; 
v___f_1109_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1109_, 0, v_f_1108_);
v___x_1110_ = 0;
v___x_1111_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1112_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1112_, 0, v___x_1111_);
lean_closure_set(v___f_1112_, 1, v___f_1109_);
v___x_1113_ = lean_box(v___x_1110_);
v___x_1114_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1111_, v___f_1112_, v_t_1107_, v___x_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_containsValueP(lean_object* v_00_u03b1_1115_, lean_object* v_t_1116_, lean_object* v_f_1117_){
_start:
{
lean_object* v___f_1118_; uint8_t v___x_1119_; lean_object* v___x_1120_; lean_object* v___f_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; 
v___f_1118_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1118_, 0, v_f_1117_);
v___x_1119_ = 0;
v___x_1120_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1121_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1121_, 0, v___x_1120_);
lean_closure_set(v___f_1121_, 1, v___f_1118_);
v___x_1122_ = lean_box(v___x_1119_);
v___x_1123_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1120_, v___f_1121_, v_t_1116_, v___x_1122_);
v___x_1124_ = lean_unbox(v___x_1123_);
lean_dec(v___x_1123_);
return v___x_1124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___boxed(lean_object* v_00_u03b1_1125_, lean_object* v_t_1126_, lean_object* v_f_1127_){
_start:
{
uint8_t v_res_1128_; lean_object* v_r_1129_; 
v_res_1128_ = l_Lean_Meta_DiscrTree_containsValueP(v_00_u03b1_1125_, v_t_1126_, v_f_1127_);
v_r_1129_ = lean_box(v_res_1128_);
return v_r_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__0(lean_object* v_x1_1130_, lean_object* v_x2_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = lean_array_push(v_x1_1130_, v_x2_1131_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__1(lean_object* v___x_1133_, lean_object* v___f_1134_, lean_object* v_s_1135_, lean_object* v_x_1136_, lean_object* v_t_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_1133_, v___f_1134_, v_s_1135_, v_t_1137_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__1___boxed(lean_object* v___x_1139_, lean_object* v___f_1140_, lean_object* v_s_1141_, lean_object* v_x_1142_, lean_object* v_t_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l_Lean_Meta_DiscrTree_values___redArg___lam__1(v___x_1139_, v___f_1140_, v_s_1141_, v_x_1142_, v_t_1143_);
lean_dec(v_x_1142_);
return v_res_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg(lean_object* v_t_1149_){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___f_1152_; lean_object* v___x_1153_; 
v___x_1150_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___x_1151_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1152_ = ((lean_object*)(l_Lean_Meta_DiscrTree_values___redArg___closed__1));
v___x_1153_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1151_, v___f_1152_, v_t_1149_, v___x_1150_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values(lean_object* v_00_u03b1_1154_, lean_object* v_t_1155_){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___f_1158_; lean_object* v___x_1159_; 
v___x_1156_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___x_1157_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1158_ = ((lean_object*)(l_Lean_Meta_DiscrTree_values___redArg___closed__1));
v___x_1159_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1157_, v___f_1158_, v_t_1155_, v___x_1156_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___lam__0(lean_object* v_s_1160_, lean_object* v_keys_1161_, lean_object* v_a_1162_){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1163_, 0, v_keys_1161_);
lean_ctor_set(v___x_1163_, 1, v_a_1162_);
v___x_1164_ = lean_array_push(v_s_1160_, v___x_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___lam__1(lean_object* v___x_1165_, lean_object* v___f_1166_, lean_object* v_s_1167_, lean_object* v_k_1168_, lean_object* v_t_1169_){
_start:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1170_ = lean_unsigned_to_nat(1u);
v___x_1171_ = lean_mk_empty_array_with_capacity(v___x_1170_);
v___x_1172_ = lean_array_push(v___x_1171_, v_k_1168_);
v___x_1173_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_1165_, v___x_1172_, v___f_1166_, v_s_1167_, v_t_1169_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg(lean_object* v_t_1180_){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___f_1183_; lean_object* v___x_1184_; 
v___x_1181_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__1));
v___x_1182_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1183_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__2));
v___x_1184_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1182_, v___f_1183_, v_t_1180_, v___x_1181_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray(lean_object* v_00_u03b1_1185_, lean_object* v_t_1186_){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___f_1189_; lean_object* v___x_1190_; 
v___x_1187_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__1));
v___x_1188_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1189_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__2));
v___x_1190_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1188_, v___f_1189_, v_t_1186_, v___x_1187_);
return v___x_1190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg___lam__0(lean_object* v_n_1191_, lean_object* v_x_1192_, lean_object* v_t_1193_){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_t_1193_);
v___x_1195_ = lean_nat_add(v_n_1191_, v___x_1194_);
lean_dec(v___x_1194_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg___lam__0___boxed(lean_object* v_n_1196_, lean_object* v_x_1197_, lean_object* v_t_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_Lean_Meta_DiscrTree_size___redArg___lam__0(v_n_1196_, v_x_1197_, v_t_1198_);
lean_dec(v_x_1197_);
lean_dec(v_n_1196_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg(lean_object* v_t_1201_){
_start:
{
lean_object* v___f_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___f_1202_ = ((lean_object*)(l_Lean_Meta_DiscrTree_size___redArg___closed__0));
v___x_1203_ = lean_unsigned_to_nat(0u);
v___x_1204_ = l_Lean_PersistentHashMap_foldl___redArg(v_t_1201_, v___f_1202_, v___x_1203_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size(lean_object* v_00_u03b1_1205_, lean_object* v_t_1206_){
_start:
{
lean_object* v___f_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___f_1207_ = ((lean_object*)(l_Lean_Meta_DiscrTree_size___redArg___closed__0));
v___x_1208_ = lean_unsigned_to_nat(0u);
v___x_1209_ = l_Lean_PersistentHashMap_foldl___redArg(v_t_1206_, v___f_1207_, v___x_1208_);
return v___x_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0(lean_object* v_vs_1212_, lean_object* v_toPure_1213_, lean_object* v_key_1214_, lean_object* v_c_1215_){
_start:
{
lean_object* v___y_1217_; lean_object* v_val_1245_; 
switch(lean_obj_tag(v_c_1215_))
{
case 2:
{
lean_object* v___x_1254_; 
lean_inc_ref(v_c_1215_);
v___x_1254_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1215_);
v_val_1245_ = v___x_1254_;
goto v___jp_1244_;
}
case 3:
{
lean_object* v___x_1255_; 
lean_inc_ref(v_c_1215_);
v___x_1255_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1215_);
v_val_1245_ = v___x_1255_;
goto v___jp_1244_;
}
default: 
{
lean_inc_ref(v_c_1215_);
v_val_1245_ = v_c_1215_;
goto v___jp_1244_;
}
}
v___jp_1216_:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v___x_1218_ = lean_array_get_size(v_vs_1212_);
v___x_1219_ = lean_unsigned_to_nat(0u);
v___x_1220_ = lean_nat_dec_eq(v___x_1218_, v___x_1219_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1221_, 0, v_vs_1212_);
lean_ctor_set(v___x_1221_, 1, v___y_1217_);
v___x_1222_ = lean_apply_2(v_toPure_1213_, lean_box(0), v___x_1221_);
return v___x_1222_;
}
else
{
lean_object* v___x_1223_; lean_object* v___x_1224_; uint8_t v___x_1225_; 
v___x_1223_ = lean_array_get_size(v___y_1217_);
v___x_1224_ = lean_unsigned_to_nat(1u);
v___x_1225_ = lean_nat_dec_eq(v___x_1223_, v___x_1224_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1226_, 0, v_vs_1212_);
lean_ctor_set(v___x_1226_, 1, v___y_1217_);
v___x_1227_ = lean_apply_2(v_toPure_1213_, lean_box(0), v___x_1226_);
return v___x_1227_;
}
else
{
lean_object* v___x_1228_; lean_object* v_fst_1229_; lean_object* v_snd_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1238_; 
lean_dec_ref(v_vs_1212_);
v___x_1228_ = lean_array_fget(v___y_1217_, v___x_1219_);
lean_dec_ref(v___y_1217_);
v_fst_1229_ = lean_ctor_get(v___x_1228_, 0);
v_snd_1230_ = lean_ctor_get(v___x_1228_, 1);
v_isSharedCheck_1238_ = !lean_is_exclusive(v___x_1228_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1232_ = v___x_1228_;
v_isShared_1233_ = v_isSharedCheck_1238_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_snd_1230_);
lean_inc(v_fst_1229_);
lean_dec(v___x_1228_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1238_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___x_1235_; 
if (v_isShared_1233_ == 0)
{
v___x_1235_ = v___x_1232_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_fst_1229_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_snd_1230_);
v___x_1235_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
lean_object* v___x_1236_; 
v___x_1236_ = lean_apply_2(v_toPure_1213_, lean_box(0), v___x_1235_);
return v___x_1236_;
}
}
}
}
}
v___jp_1239_:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1240_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1240_, 0, v_key_1214_);
lean_ctor_set(v___x_1240_, 1, v_c_1215_);
v___x_1241_ = lean_unsigned_to_nat(1u);
v___x_1242_ = lean_mk_empty_array_with_capacity(v___x_1241_);
v___x_1243_ = lean_array_push(v___x_1242_, v___x_1240_);
v___y_1217_ = v___x_1243_;
goto v___jp_1216_;
}
v___jp_1244_:
{
if (lean_obj_tag(v_val_1245_) == 0)
{
lean_dec_ref_known(v_val_1245_, 2);
goto v___jp_1239_;
}
else
{
lean_object* v_vs_1246_; lean_object* v_children_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v_vs_1246_ = lean_ctor_get(v_val_1245_, 0);
lean_inc_ref(v_vs_1246_);
v_children_1247_ = lean_ctor_get(v_val_1245_, 1);
lean_inc_ref(v_children_1247_);
lean_dec_ref_known(v_val_1245_, 2);
v___x_1248_ = lean_array_get_size(v_vs_1246_);
lean_dec_ref(v_vs_1246_);
v___x_1249_ = lean_unsigned_to_nat(0u);
v___x_1250_ = lean_nat_dec_eq(v___x_1248_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_dec_ref(v_children_1247_);
goto v___jp_1239_;
}
else
{
lean_object* v___x_1251_; uint8_t v___x_1252_; 
v___x_1251_ = lean_array_get_size(v_children_1247_);
lean_dec_ref(v_children_1247_);
v___x_1252_ = lean_nat_dec_eq(v___x_1251_, v___x_1249_);
if (v___x_1252_ == 0)
{
goto v___jp_1239_;
}
else
{
lean_object* v___x_1253_; 
lean_dec_ref(v_c_1215_);
lean_dec(v_key_1214_);
v___x_1253_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0___closed__0));
v___y_1217_ = v___x_1253_;
goto v___jp_1216_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__4(lean_object* v_vs_1256_, lean_object* v_toPure_1257_, lean_object* v_children_1258_){
_start:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
v___x_1259_ = lean_array_get_size(v_vs_1256_);
v___x_1260_ = lean_unsigned_to_nat(0u);
v___x_1261_ = lean_nat_dec_eq(v___x_1259_, v___x_1260_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1262_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1262_, 0, v_vs_1256_);
lean_ctor_set(v___x_1262_, 1, v_children_1258_);
v___x_1263_ = lean_apply_2(v_toPure_1257_, lean_box(0), v___x_1262_);
return v___x_1263_;
}
else
{
lean_object* v___x_1264_; lean_object* v___x_1265_; uint8_t v___x_1266_; 
v___x_1264_ = lean_array_get_size(v_children_1258_);
v___x_1265_ = lean_unsigned_to_nat(1u);
v___x_1266_ = lean_nat_dec_eq(v___x_1264_, v___x_1265_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1267_, 0, v_vs_1256_);
lean_ctor_set(v___x_1267_, 1, v_children_1258_);
v___x_1268_ = lean_apply_2(v_toPure_1257_, lean_box(0), v___x_1267_);
return v___x_1268_;
}
else
{
lean_object* v___x_1269_; lean_object* v_fst_1270_; lean_object* v_snd_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1279_; 
lean_dec_ref(v_vs_1256_);
v___x_1269_ = lean_array_fget(v_children_1258_, v___x_1260_);
lean_dec_ref(v_children_1258_);
v_fst_1270_ = lean_ctor_get(v___x_1269_, 0);
v_snd_1271_ = lean_ctor_get(v___x_1269_, 1);
v_isSharedCheck_1279_ = !lean_is_exclusive(v___x_1269_);
if (v_isSharedCheck_1279_ == 0)
{
v___x_1273_ = v___x_1269_;
v_isShared_1274_ = v_isSharedCheck_1279_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_snd_1271_);
lean_inc(v_fst_1270_);
lean_dec(v___x_1269_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1279_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v___x_1276_; 
if (v_isShared_1274_ == 0)
{
v___x_1276_ = v___x_1273_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1278_; 
v_reuseFailAlloc_1278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1278_, 0, v_fst_1270_);
lean_ctor_set(v_reuseFailAlloc_1278_, 1, v_snd_1271_);
v___x_1276_ = v_reuseFailAlloc_1278_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
lean_object* v___x_1277_; 
v___x_1277_ = lean_apply_2(v_toPure_1257_, lean_box(0), v___x_1276_);
return v___x_1277_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__5(lean_object* v_toPure_1280_, lean_object* v_children_1281_, lean_object* v_inst_1282_, lean_object* v___f_1283_, lean_object* v_toBind_1284_, lean_object* v_vs_1285_){
_start:
{
lean_object* v___f_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___f_1286_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__4), 3, 2);
lean_closure_set(v___f_1286_, 0, v_vs_1285_);
lean_closure_set(v___f_1286_, 1, v_toPure_1280_);
v___x_1287_ = lean_unsigned_to_nat(0u);
v___x_1288_ = lean_array_get_size(v_children_1281_);
v___x_1289_ = l_Array_filterMapM___redArg(v_inst_1282_, v___f_1283_, v_children_1281_, v___x_1287_, v___x_1288_);
v___x_1290_ = lean_apply_4(v_toBind_1284_, lean_box(0), lean_box(0), v___x_1289_, v___f_1286_);
return v___x_1290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__2(lean_object* v_fst_1291_, lean_object* v_toPure_1292_, lean_object* v_child_1293_){
_start:
{
lean_object* v_val_1299_; 
switch(lean_obj_tag(v_child_1293_))
{
case 2:
{
lean_object* v___x_1309_; 
lean_inc_ref(v_child_1293_);
v___x_1309_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_child_1293_);
v_val_1299_ = v___x_1309_;
goto v___jp_1298_;
}
case 3:
{
lean_object* v___x_1310_; 
lean_inc_ref(v_child_1293_);
v___x_1310_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_child_1293_);
v_val_1299_ = v___x_1310_;
goto v___jp_1298_;
}
default: 
{
lean_inc_ref(v_child_1293_);
v_val_1299_ = v_child_1293_;
goto v___jp_1298_;
}
}
v___jp_1294_:
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1295_, 0, v_fst_1291_);
lean_ctor_set(v___x_1295_, 1, v_child_1293_);
v___x_1296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1295_);
v___x_1297_ = lean_apply_2(v_toPure_1292_, lean_box(0), v___x_1296_);
return v___x_1297_;
}
v___jp_1298_:
{
if (lean_obj_tag(v_val_1299_) == 0)
{
lean_dec_ref_known(v_val_1299_, 2);
goto v___jp_1294_;
}
else
{
lean_object* v_vs_1300_; lean_object* v_children_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; uint8_t v___x_1304_; 
v_vs_1300_ = lean_ctor_get(v_val_1299_, 0);
lean_inc_ref(v_vs_1300_);
v_children_1301_ = lean_ctor_get(v_val_1299_, 1);
lean_inc_ref(v_children_1301_);
lean_dec_ref_known(v_val_1299_, 2);
v___x_1302_ = lean_array_get_size(v_vs_1300_);
lean_dec_ref(v_vs_1300_);
v___x_1303_ = lean_unsigned_to_nat(0u);
v___x_1304_ = lean_nat_dec_eq(v___x_1302_, v___x_1303_);
if (v___x_1304_ == 0)
{
lean_dec_ref(v_children_1301_);
goto v___jp_1294_;
}
else
{
lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1305_ = lean_array_get_size(v_children_1301_);
lean_dec_ref(v_children_1301_);
v___x_1306_ = lean_nat_dec_eq(v___x_1305_, v___x_1303_);
if (v___x_1306_ == 0)
{
goto v___jp_1294_;
}
else
{
lean_object* v___x_1307_; lean_object* v___x_1308_; 
lean_dec_ref(v_child_1293_);
lean_dec(v_fst_1291_);
v___x_1307_ = lean_box(0);
v___x_1308_ = lean_apply_2(v_toPure_1292_, lean_box(0), v___x_1307_);
return v___x_1308_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__3(lean_object* v_toPure_1311_, lean_object* v_inst_1312_, lean_object* v_f_1313_, lean_object* v_toBind_1314_, lean_object* v_x_1315_){
_start:
{
lean_object* v_fst_1316_; lean_object* v_snd_1317_; lean_object* v___f_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v_fst_1316_ = lean_ctor_get(v_x_1315_, 0);
lean_inc(v_fst_1316_);
v_snd_1317_ = lean_ctor_get(v_x_1315_, 1);
lean_inc(v_snd_1317_);
lean_dec_ref(v_x_1315_);
v___f_1318_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1318_, 0, v_fst_1316_);
lean_closure_set(v___f_1318_, 1, v_toPure_1311_);
v___x_1319_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1312_, v_snd_1317_, v_f_1313_);
v___x_1320_ = lean_apply_4(v_toBind_1314_, lean_box(0), lean_box(0), v___x_1319_, v___f_1318_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(lean_object* v_inst_1321_, lean_object* v_t_1322_, lean_object* v_f_1323_){
_start:
{
switch(lean_obj_tag(v_t_1322_))
{
case 0:
{
lean_object* v_toApplicative_1324_; lean_object* v_toBind_1325_; lean_object* v_toPure_1326_; lean_object* v_key_1327_; lean_object* v_child_1328_; lean_object* v___f_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v_toApplicative_1324_ = lean_ctor_get(v_inst_1321_, 0);
v_toBind_1325_ = lean_ctor_get(v_inst_1321_, 1);
lean_inc_n(v_toBind_1325_, 2);
v_toPure_1326_ = lean_ctor_get(v_toApplicative_1324_, 1);
lean_inc(v_toPure_1326_);
v_key_1327_ = lean_ctor_get(v_t_1322_, 0);
lean_inc(v_key_1327_);
v_child_1328_ = lean_ctor_get(v_t_1322_, 1);
lean_inc_ref(v_child_1328_);
lean_dec_ref_known(v_t_1322_, 2);
lean_inc(v_f_1323_);
v___f_1329_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__1), 7, 6);
lean_closure_set(v___f_1329_, 0, v_toPure_1326_);
lean_closure_set(v___f_1329_, 1, v_key_1327_);
lean_closure_set(v___f_1329_, 2, v_inst_1321_);
lean_closure_set(v___f_1329_, 3, v_child_1328_);
lean_closure_set(v___f_1329_, 4, v_f_1323_);
lean_closure_set(v___f_1329_, 5, v_toBind_1325_);
v___x_1330_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___x_1331_ = lean_apply_1(v_f_1323_, v___x_1330_);
v___x_1332_ = lean_apply_4(v_toBind_1325_, lean_box(0), lean_box(0), v___x_1331_, v___f_1329_);
return v___x_1332_;
}
case 1:
{
lean_object* v_toApplicative_1333_; lean_object* v_toBind_1334_; lean_object* v_toPure_1335_; lean_object* v_vs_1336_; lean_object* v_children_1337_; lean_object* v___f_1338_; lean_object* v___f_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v_toApplicative_1333_ = lean_ctor_get(v_inst_1321_, 0);
v_toBind_1334_ = lean_ctor_get(v_inst_1321_, 1);
lean_inc_n(v_toBind_1334_, 3);
v_toPure_1335_ = lean_ctor_get(v_toApplicative_1333_, 1);
lean_inc_n(v_toPure_1335_, 2);
v_vs_1336_ = lean_ctor_get(v_t_1322_, 0);
lean_inc_ref(v_vs_1336_);
v_children_1337_ = lean_ctor_get(v_t_1322_, 1);
lean_inc_ref(v_children_1337_);
lean_dec_ref_known(v_t_1322_, 2);
lean_inc(v_f_1323_);
lean_inc_ref(v_inst_1321_);
v___f_1338_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1338_, 0, v_toPure_1335_);
lean_closure_set(v___f_1338_, 1, v_inst_1321_);
lean_closure_set(v___f_1338_, 2, v_f_1323_);
lean_closure_set(v___f_1338_, 3, v_toBind_1334_);
v___f_1339_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__5), 6, 5);
lean_closure_set(v___f_1339_, 0, v_toPure_1335_);
lean_closure_set(v___f_1339_, 1, v_children_1337_);
lean_closure_set(v___f_1339_, 2, v_inst_1321_);
lean_closure_set(v___f_1339_, 3, v___f_1338_);
lean_closure_set(v___f_1339_, 4, v_toBind_1334_);
v___x_1340_ = lean_apply_1(v_f_1323_, v_vs_1336_);
v___x_1341_ = lean_apply_4(v_toBind_1334_, lean_box(0), lean_box(0), v___x_1340_, v___f_1339_);
return v___x_1341_;
}
default: 
{
lean_object* v___x_1342_; 
v___x_1342_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1322_);
v_t_1322_ = v___x_1342_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__1(lean_object* v_toPure_1344_, lean_object* v_key_1345_, lean_object* v_inst_1346_, lean_object* v_child_1347_, lean_object* v_f_1348_, lean_object* v_toBind_1349_, lean_object* v_vs_1350_){
_start:
{
lean_object* v___f_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___f_1351_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1351_, 0, v_vs_1350_);
lean_closure_set(v___f_1351_, 1, v_toPure_1344_);
lean_closure_set(v___f_1351_, 2, v_key_1345_);
v___x_1352_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1346_, v_child_1347_, v_f_1348_);
v___x_1353_ = lean_apply_4(v_toBind_1349_, lean_box(0), lean_box(0), v___x_1352_, v___f_1351_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM(lean_object* v_m_1354_, lean_object* v_inst_1355_, lean_object* v_00_u03b1_1356_, lean_object* v_00_u03b2_1357_, lean_object* v_t_1358_, lean_object* v_f_1359_){
_start:
{
lean_object* v___x_1360_; 
v___x_1360_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1355_, v_t_1358_, v_f_1359_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__0(lean_object* v_inst_1361_, lean_object* v_f_1362_, lean_object* v_t_1363_){
_start:
{
lean_object* v___x_1364_; 
v___x_1364_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1361_, v_t_1363_, v_f_1362_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__1(lean_object* v___x_1365_, lean_object* v___x_1366_, lean_object* v_acc_1367_, lean_object* v_k_1368_, lean_object* v_t_1369_){
_start:
{
lean_object* v_val_1371_; 
switch(lean_obj_tag(v_t_1369_))
{
case 2:
{
lean_object* v___x_1380_; 
v___x_1380_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1369_);
v_val_1371_ = v___x_1380_;
goto v___jp_1370_;
}
case 3:
{
lean_object* v___x_1381_; 
v___x_1381_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1369_);
v_val_1371_ = v___x_1381_;
goto v___jp_1370_;
}
default: 
{
v_val_1371_ = v_t_1369_;
goto v___jp_1370_;
}
}
v___jp_1370_:
{
if (lean_obj_tag(v_val_1371_) == 0)
{
lean_dec_ref_known(v_val_1371_, 2);
lean_dec(v_k_1368_);
lean_dec_ref(v___x_1366_);
lean_dec_ref(v___x_1365_);
return v_acc_1367_;
}
else
{
lean_object* v_vs_1372_; lean_object* v_children_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; uint8_t v___x_1376_; 
v_vs_1372_ = lean_ctor_get(v_val_1371_, 0);
lean_inc_ref(v_vs_1372_);
v_children_1373_ = lean_ctor_get(v_val_1371_, 1);
lean_inc_ref(v_children_1373_);
lean_dec_ref_known(v_val_1371_, 2);
v___x_1374_ = lean_array_get_size(v_vs_1372_);
lean_dec_ref(v_vs_1372_);
v___x_1375_ = lean_unsigned_to_nat(0u);
v___x_1376_ = lean_nat_dec_eq(v___x_1374_, v___x_1375_);
if (v___x_1376_ == 0)
{
lean_dec_ref(v_children_1373_);
lean_dec(v_k_1368_);
lean_dec_ref(v___x_1366_);
lean_dec_ref(v___x_1365_);
return v_acc_1367_;
}
else
{
lean_object* v___x_1377_; uint8_t v___x_1378_; 
v___x_1377_ = lean_array_get_size(v_children_1373_);
lean_dec_ref(v_children_1373_);
v___x_1378_ = lean_nat_dec_eq(v___x_1377_, v___x_1375_);
if (v___x_1378_ == 0)
{
lean_dec(v_k_1368_);
lean_dec_ref(v___x_1366_);
lean_dec_ref(v___x_1365_);
return v_acc_1367_;
}
else
{
lean_object* v___x_1379_; 
v___x_1379_ = l_Lean_PersistentHashMap_erase___redArg(v___x_1365_, v___x_1366_, v_acc_1367_, v_k_1368_);
return v___x_1379_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__2(lean_object* v___f_1382_, lean_object* v_toPure_1383_, lean_object* v_root_1384_){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
lean_inc_ref(v_root_1384_);
v___x_1385_ = l_Lean_PersistentHashMap_foldl___redArg(v_root_1384_, v___f_1382_, v_root_1384_);
v___x_1386_ = lean_apply_2(v_toPure_1383_, lean_box(0), v___x_1385_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg(lean_object* v_inst_1392_, lean_object* v_d_1393_, lean_object* v_f_1394_){
_start:
{
lean_object* v_toApplicative_1395_; lean_object* v_toBind_1396_; lean_object* v_toPure_1397_; lean_object* v___f_1398_; lean_object* v___f_1399_; lean_object* v___f_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; 
v_toApplicative_1395_ = lean_ctor_get(v_inst_1392_, 0);
v_toBind_1396_ = lean_ctor_get(v_inst_1392_, 1);
lean_inc(v_toBind_1396_);
v_toPure_1397_ = lean_ctor_get(v_toApplicative_1395_, 1);
lean_inc_ref(v_inst_1392_);
v___f_1398_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1398_, 0, v_inst_1392_);
lean_closure_set(v___f_1398_, 1, v_f_1394_);
v___f_1399_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
lean_inc(v_toPure_1397_);
v___f_1400_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1400_, 0, v___f_1399_);
lean_closure_set(v___f_1400_, 1, v_toPure_1397_);
v___x_1401_ = l_Lean_PersistentHashMap_mapM___redArg(v_inst_1392_, v_d_1393_, v___f_1398_);
v___x_1402_ = lean_apply_4(v_toBind_1396_, lean_box(0), lean_box(0), v___x_1401_, v___f_1400_);
return v___x_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM(lean_object* v_m_1403_, lean_object* v_inst_1404_, lean_object* v_00_u03b1_1405_, lean_object* v_00_u03b2_1406_, lean_object* v_d_1407_, lean_object* v_f_1408_){
_start:
{
lean_object* v_toApplicative_1409_; lean_object* v_toBind_1410_; lean_object* v_toPure_1411_; lean_object* v___f_1412_; lean_object* v___f_1413_; lean_object* v___f_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
v_toApplicative_1409_ = lean_ctor_get(v_inst_1404_, 0);
v_toBind_1410_ = lean_ctor_get(v_inst_1404_, 1);
lean_inc(v_toBind_1410_);
v_toPure_1411_ = lean_ctor_get(v_toApplicative_1409_, 1);
lean_inc_ref(v_inst_1404_);
v___f_1412_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1412_, 0, v_inst_1404_);
lean_closure_set(v___f_1412_, 1, v_f_1408_);
v___f_1413_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
lean_inc(v_toPure_1411_);
v___f_1414_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1414_, 0, v___f_1413_);
lean_closure_set(v___f_1414_, 1, v_toPure_1411_);
v___x_1415_ = l_Lean_PersistentHashMap_mapM___redArg(v_inst_1404_, v_d_1407_, v___f_1412_);
v___x_1416_ = lean_apply_4(v_toBind_1410_, lean_box(0), lean_box(0), v___x_1415_, v___f_1414_);
return v___x_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__0(lean_object* v_f_1417_, lean_object* v_A_1418_){
_start:
{
lean_object* v___x_1419_; 
v___x_1419_ = lean_apply_1(v_f_1417_, v_A_1418_);
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__1(lean_object* v___x_1420_, lean_object* v___f_1421_, lean_object* v_t_1422_){
_start:
{
lean_object* v___x_1423_; 
v___x_1423_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v___x_1420_, v_t_1422_, v___f_1421_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg(lean_object* v_d_1424_, lean_object* v_f_1425_){
_start:
{
lean_object* v___f_1426_; lean_object* v___x_1427_; lean_object* v___f_1428_; lean_object* v___f_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___f_1426_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1426_, 0, v_f_1425_);
v___x_1427_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1428_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1428_, 0, v___x_1427_);
lean_closure_set(v___f_1428_, 1, v___f_1426_);
v___f_1429_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
v___x_1430_ = l_Lean_PersistentHashMap_mapM___redArg(v___x_1427_, v_d_1424_, v___f_1428_);
lean_inc(v___x_1430_);
v___x_1431_ = l_Lean_PersistentHashMap_foldl___redArg(v___x_1430_, v___f_1429_, v___x_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays(lean_object* v_00_u03b1_1432_, lean_object* v_00_u03b2_1433_, lean_object* v_d_1434_, lean_object* v_f_1435_){
_start:
{
lean_object* v___f_1436_; lean_object* v___x_1437_; lean_object* v___f_1438_; lean_object* v___f_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___f_1436_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1436_, 0, v_f_1435_);
v___x_1437_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1438_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1438_, 0, v___x_1437_);
lean_closure_set(v___f_1438_, 1, v___f_1436_);
v___f_1439_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
v___x_1440_ = l_Lean_PersistentHashMap_mapM___redArg(v___x_1437_, v_d_1434_, v___f_1438_);
lean_inc(v___x_1440_);
v___x_1441_ = l_Lean_PersistentHashMap_foldl___redArg(v___x_1440_, v___f_1439_, v___x_1440_);
return v___x_1441_;
}
}
lean_object* runtime_initialize_Lean_Meta_DiscrTree_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_DiscrTree_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_DiscrTree_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_DiscrTree_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_DiscrTree_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_DiscrTree_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_DiscrTree_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DiscrTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_DiscrTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_DiscrTree_Util(builtin);
}
#ifdef __cplusplus
}
#endif
