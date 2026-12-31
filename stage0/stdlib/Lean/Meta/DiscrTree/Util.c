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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
static lean_once_cell_t l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0;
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
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
switch(lean_ptr_tag(v_t_44_))
{
case 2:
{
lean_object* v___x_80_; 
v___x_80_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_44_);
v_val_46_ = v___x_80_;
goto v___jp_45_;
}
case 3:
{
lean_object* v___x_81_; 
v___x_81_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_44_);
v_val_46_ = v___x_81_;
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
switch(lean_ptr_tag(v_val_46_))
{
case 0:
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
case 1:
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
case 4:
{
lean_object* v_vs_70_; lean_object* v_children_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_79_; 
v_vs_70_ = lean_ctor_get(v_val_46_, 0);
v_children_71_ = lean_ctor_get(v_val_46_, 1);
v_isSharedCheck_79_ = !lean_is_exclusive(v_val_46_);
if (v_isSharedCheck_79_ == 0)
{
v___x_73_ = v_val_46_;
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_children_71_);
lean_inc(v_vs_70_);
lean_dec(v_val_46_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_79_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_75_; lean_object* v___x_77_; 
v___x_75_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_children_71_);
lean_dec_ref(v_children_71_);
if (v_isShared_74_ == 0)
{
lean_ctor_set_tag(v___x_73_, 0);
lean_ctor_set(v___x_73_, 1, v___x_75_);
v___x_77_ = v___x_73_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v_vs_70_);
lean_ctor_set(v_reuseFailAlloc_78_, 1, v___x_75_);
v___x_77_ = v_reuseFailAlloc_78_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
return v___x_77_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_asNode(lean_object* v_00_u03b1_82_, lean_object* v_t_83_){
_start:
{
lean_object* v_val_85_; 
switch(lean_ptr_tag(v_t_83_))
{
case 2:
{
lean_object* v___x_119_; 
v___x_119_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_83_);
v_val_85_ = v___x_119_;
goto v___jp_84_;
}
case 3:
{
lean_object* v___x_120_; 
v___x_120_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_83_);
v_val_85_ = v___x_120_;
goto v___jp_84_;
}
default: 
{
v_val_85_ = v_t_83_;
goto v___jp_84_;
}
}
v___jp_84_:
{
switch(lean_ptr_tag(v_val_85_))
{
case 0:
{
lean_object* v_key_86_; lean_object* v_child_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_99_; 
v_key_86_ = lean_ctor_get(v_val_85_, 0);
v_child_87_ = lean_ctor_get(v_val_85_, 1);
v_isSharedCheck_99_ = !lean_is_exclusive(v_val_85_);
if (v_isSharedCheck_99_ == 0)
{
v___x_89_ = v_val_85_;
v_isShared_90_ = v_isSharedCheck_99_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_child_87_);
lean_inc(v_key_86_);
lean_dec(v_val_85_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_99_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___x_91_; lean_object* v___x_93_; 
v___x_91_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
if (v_isShared_90_ == 0)
{
v___x_93_ = v___x_89_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v_key_86_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v_child_87_);
v___x_93_ = v_reuseFailAlloc_98_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_94_ = lean_unsigned_to_nat(1u);
v___x_95_ = lean_mk_empty_array_with_capacity(v___x_94_);
v___x_96_ = lean_array_push(v___x_95_, v___x_93_);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_91_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
return v___x_97_;
}
}
}
case 1:
{
lean_object* v_vs_100_; lean_object* v_children_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_108_; 
v_vs_100_ = lean_ctor_get(v_val_85_, 0);
v_children_101_ = lean_ctor_get(v_val_85_, 1);
v_isSharedCheck_108_ = !lean_is_exclusive(v_val_85_);
if (v_isSharedCheck_108_ == 0)
{
v___x_103_ = v_val_85_;
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_children_101_);
lean_inc(v_vs_100_);
lean_dec(v_val_85_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_108_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_106_; 
if (v_isShared_104_ == 0)
{
lean_ctor_set_tag(v___x_103_, 0);
v___x_106_ = v___x_103_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v_vs_100_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_children_101_);
v___x_106_ = v_reuseFailAlloc_107_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
return v___x_106_;
}
}
}
case 4:
{
lean_object* v_vs_109_; lean_object* v_children_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_118_; 
v_vs_109_ = lean_ctor_get(v_val_85_, 0);
v_children_110_ = lean_ctor_get(v_val_85_, 1);
v_isSharedCheck_118_ = !lean_is_exclusive(v_val_85_);
if (v_isSharedCheck_118_ == 0)
{
v___x_112_ = v_val_85_;
v_isShared_113_ = v_isSharedCheck_118_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_children_110_);
lean_inc(v_vs_109_);
lean_dec(v_val_85_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_118_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_114_; lean_object* v___x_116_; 
v___x_114_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_children_110_);
lean_dec_ref(v_children_110_);
if (v_isShared_113_ == 0)
{
lean_ctor_set_tag(v___x_112_, 0);
lean_ctor_set(v___x_112_, 1, v___x_114_);
v___x_116_ = v___x_112_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_vs_109_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v___x_114_);
v___x_116_ = v_reuseFailAlloc_117_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
return v___x_116_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeValues___redArg(lean_object* v_t_121_){
_start:
{
lean_object* v_val_123_; 
switch(lean_ptr_tag(v_t_121_))
{
case 2:
{
lean_object* v___x_126_; 
v___x_126_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_121_);
v_val_123_ = v___x_126_;
goto v___jp_122_;
}
case 3:
{
lean_object* v___x_127_; 
v___x_127_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_121_);
v_val_123_ = v___x_127_;
goto v___jp_122_;
}
default: 
{
v_val_123_ = v_t_121_;
goto v___jp_122_;
}
}
v___jp_122_:
{
if (lean_ptr_tag(v_val_123_) == 0)
{
lean_object* v___x_124_; 
lean_dec_ref_known(v_val_123_, 2);
v___x_124_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
return v___x_124_;
}
else
{
lean_object* v_vs_125_; 
v_vs_125_ = lean_ctor_get(v_val_123_, 0);
lean_inc_ref(v_vs_125_);
lean_dec_ref(v_val_123_);
return v_vs_125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeValues(lean_object* v_00_u03b1_128_, lean_object* v_t_129_){
_start:
{
lean_object* v_val_131_; 
switch(lean_ptr_tag(v_t_129_))
{
case 2:
{
lean_object* v___x_134_; 
v___x_134_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_129_);
v_val_131_ = v___x_134_;
goto v___jp_130_;
}
case 3:
{
lean_object* v___x_135_; 
v___x_135_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_129_);
v_val_131_ = v___x_135_;
goto v___jp_130_;
}
default: 
{
v_val_131_ = v_t_129_;
goto v___jp_130_;
}
}
v___jp_130_:
{
if (lean_ptr_tag(v_val_131_) == 0)
{
lean_object* v___x_132_; 
lean_dec_ref_known(v_val_131_, 2);
v___x_132_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
return v___x_132_;
}
else
{
lean_object* v_vs_133_; 
v_vs_133_ = lean_ctor_get(v_val_131_, 0);
lean_inc_ref(v_vs_133_);
lean_dec_ref(v_val_131_);
return v_vs_133_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeChildren___redArg(lean_object* v_t_136_){
_start:
{
lean_object* v_val_138_; 
switch(lean_ptr_tag(v_t_136_))
{
case 2:
{
lean_object* v___x_154_; 
v___x_154_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_136_);
v_val_138_ = v___x_154_;
goto v___jp_137_;
}
case 3:
{
lean_object* v___x_155_; 
v___x_155_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_136_);
v_val_138_ = v___x_155_;
goto v___jp_137_;
}
default: 
{
v_val_138_ = v_t_136_;
goto v___jp_137_;
}
}
v___jp_137_:
{
switch(lean_ptr_tag(v_val_138_))
{
case 0:
{
lean_object* v_key_139_; lean_object* v_child_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_150_; 
v_key_139_ = lean_ctor_get(v_val_138_, 0);
v_child_140_ = lean_ctor_get(v_val_138_, 1);
v_isSharedCheck_150_ = !lean_is_exclusive(v_val_138_);
if (v_isSharedCheck_150_ == 0)
{
v___x_142_ = v_val_138_;
v_isShared_143_ = v_isSharedCheck_150_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_child_140_);
lean_inc(v_key_139_);
lean_dec(v_val_138_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_150_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_145_; 
if (v_isShared_143_ == 0)
{
v___x_145_ = v___x_142_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_key_139_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_child_140_);
v___x_145_ = v_reuseFailAlloc_149_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = lean_unsigned_to_nat(1u);
v___x_147_ = lean_mk_empty_array_with_capacity(v___x_146_);
v___x_148_ = lean_array_push(v___x_147_, v___x_145_);
return v___x_148_;
}
}
}
case 1:
{
lean_object* v_children_151_; 
v_children_151_ = lean_ctor_get(v_val_138_, 1);
lean_inc_ref(v_children_151_);
lean_dec_ref_known(v_val_138_, 2);
return v_children_151_;
}
case 4:
{
lean_object* v_children_152_; lean_object* v___x_153_; 
v_children_152_ = lean_ctor_get(v_val_138_, 1);
lean_inc_ref(v_children_152_);
lean_dec_ref_known(v_val_138_, 2);
v___x_153_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_children_152_);
lean_dec_ref(v_children_152_);
return v___x_153_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_nodeChildren(lean_object* v_00_u03b1_156_, lean_object* v_t_157_){
_start:
{
lean_object* v_val_159_; 
switch(lean_ptr_tag(v_t_157_))
{
case 2:
{
lean_object* v___x_175_; 
v___x_175_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_157_);
v_val_159_ = v___x_175_;
goto v___jp_158_;
}
case 3:
{
lean_object* v___x_176_; 
v___x_176_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_157_);
v_val_159_ = v___x_176_;
goto v___jp_158_;
}
default: 
{
v_val_159_ = v_t_157_;
goto v___jp_158_;
}
}
v___jp_158_:
{
switch(lean_ptr_tag(v_val_159_))
{
case 0:
{
lean_object* v_key_160_; lean_object* v_child_161_; lean_object* v___x_163_; uint8_t v_isShared_164_; uint8_t v_isSharedCheck_171_; 
v_key_160_ = lean_ctor_get(v_val_159_, 0);
v_child_161_ = lean_ctor_get(v_val_159_, 1);
v_isSharedCheck_171_ = !lean_is_exclusive(v_val_159_);
if (v_isSharedCheck_171_ == 0)
{
v___x_163_ = v_val_159_;
v_isShared_164_ = v_isSharedCheck_171_;
goto v_resetjp_162_;
}
else
{
lean_inc(v_child_161_);
lean_inc(v_key_160_);
lean_dec(v_val_159_);
v___x_163_ = lean_box(0);
v_isShared_164_ = v_isSharedCheck_171_;
goto v_resetjp_162_;
}
v_resetjp_162_:
{
lean_object* v___x_166_; 
if (v_isShared_164_ == 0)
{
v___x_166_ = v___x_163_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_key_160_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_child_161_);
v___x_166_ = v_reuseFailAlloc_170_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_167_ = lean_unsigned_to_nat(1u);
v___x_168_ = lean_mk_empty_array_with_capacity(v___x_167_);
v___x_169_ = lean_array_push(v___x_168_, v___x_166_);
return v___x_169_;
}
}
}
case 1:
{
lean_object* v_children_172_; 
v_children_172_ = lean_ctor_get(v_val_159_, 1);
lean_inc_ref(v_children_172_);
lean_dec_ref_known(v_val_159_, 2);
return v_children_172_;
}
case 4:
{
lean_object* v_children_173_; lean_object* v___x_174_; 
v_children_173_ = lean_ctor_get(v_val_159_, 1);
lean_inc_ref(v_children_173_);
lean_dec_ref_known(v_val_159_, 2);
v___x_174_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_children_173_);
lean_dec_ref(v_children_173_);
return v___x_174_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg(lean_object* v_t_177_){
_start:
{
lean_object* v_val_179_; 
switch(lean_ptr_tag(v_t_177_))
{
case 2:
{
lean_object* v___x_195_; 
v___x_195_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_177_);
v_val_179_ = v___x_195_;
goto v___jp_178_;
}
case 3:
{
lean_object* v___x_196_; 
v___x_196_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_177_);
v_val_179_ = v___x_196_;
goto v___jp_178_;
}
default: 
{
v_val_179_ = v_t_177_;
goto v___jp_178_;
}
}
v___jp_178_:
{
switch(lean_ptr_tag(v_val_179_))
{
case 0:
{
uint8_t v___x_180_; 
lean_dec_ref_known(v_val_179_, 2);
v___x_180_ = 1;
return v___x_180_;
}
case 1:
{
lean_object* v_children_181_; lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v_children_181_ = lean_ctor_get(v_val_179_, 1);
lean_inc_ref(v_children_181_);
lean_dec_ref_known(v_val_179_, 2);
v___x_182_ = lean_array_get_size(v_children_181_);
lean_dec_ref(v_children_181_);
v___x_183_ = lean_unsigned_to_nat(0u);
v___x_184_ = lean_nat_dec_eq(v___x_182_, v___x_183_);
if (v___x_184_ == 0)
{
uint8_t v___x_185_; 
v___x_185_ = 1;
return v___x_185_;
}
else
{
uint8_t v___x_186_; 
v___x_186_ = 0;
return v___x_186_;
}
}
case 4:
{
lean_object* v_children_187_; lean_object* v_base_188_; lean_object* v_updates_189_; lean_object* v___x_190_; lean_object* v___x_191_; uint8_t v___x_192_; 
v_children_187_ = lean_ctor_get(v_val_179_, 1);
lean_inc_ref(v_children_187_);
lean_dec_ref_known(v_val_179_, 2);
v_base_188_ = lean_ctor_get(v_children_187_, 0);
lean_inc_ref(v_base_188_);
v_updates_189_ = lean_ctor_get(v_children_187_, 1);
lean_inc(v_updates_189_);
lean_dec_ref(v_children_187_);
v___x_190_ = lean_array_get_size(v_base_188_);
lean_dec_ref(v_base_188_);
v___x_191_ = lean_unsigned_to_nat(0u);
v___x_192_ = lean_nat_dec_eq(v___x_190_, v___x_191_);
if (v___x_192_ == 0)
{
uint8_t v___x_193_; 
lean_dec(v_updates_189_);
v___x_193_ = 1;
return v___x_193_;
}
else
{
if (!lean_is_scalar(v_updates_189_))
{
lean_dec_ref_known(v_updates_189_, 5);
return v___x_192_;
}
else
{
uint8_t v___x_194_; 
v___x_194_ = 0;
return v___x_194_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg___boxed(lean_object* v_t_197_){
_start:
{
uint8_t v_res_198_; lean_object* v_r_199_; 
v_res_198_ = l_Lean_Meta_DiscrTree_Trie_hasChildren___redArg(v_t_197_);
v_r_199_ = lean_box(v_res_198_);
return v_r_199_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_hasChildren(lean_object* v_00_u03b1_200_, lean_object* v_t_201_){
_start:
{
lean_object* v_val_203_; 
switch(lean_ptr_tag(v_t_201_))
{
case 2:
{
lean_object* v___x_219_; 
v___x_219_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_201_);
v_val_203_ = v___x_219_;
goto v___jp_202_;
}
case 3:
{
lean_object* v___x_220_; 
v___x_220_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_201_);
v_val_203_ = v___x_220_;
goto v___jp_202_;
}
default: 
{
v_val_203_ = v_t_201_;
goto v___jp_202_;
}
}
v___jp_202_:
{
switch(lean_ptr_tag(v_val_203_))
{
case 0:
{
uint8_t v___x_204_; 
lean_dec_ref_known(v_val_203_, 2);
v___x_204_ = 1;
return v___x_204_;
}
case 1:
{
lean_object* v_children_205_; lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v_children_205_ = lean_ctor_get(v_val_203_, 1);
lean_inc_ref(v_children_205_);
lean_dec_ref_known(v_val_203_, 2);
v___x_206_ = lean_array_get_size(v_children_205_);
lean_dec_ref(v_children_205_);
v___x_207_ = lean_unsigned_to_nat(0u);
v___x_208_ = lean_nat_dec_eq(v___x_206_, v___x_207_);
if (v___x_208_ == 0)
{
uint8_t v___x_209_; 
v___x_209_ = 1;
return v___x_209_;
}
else
{
uint8_t v___x_210_; 
v___x_210_ = 0;
return v___x_210_;
}
}
case 4:
{
lean_object* v_children_211_; lean_object* v_base_212_; lean_object* v_updates_213_; lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; 
v_children_211_ = lean_ctor_get(v_val_203_, 1);
lean_inc_ref(v_children_211_);
lean_dec_ref_known(v_val_203_, 2);
v_base_212_ = lean_ctor_get(v_children_211_, 0);
lean_inc_ref(v_base_212_);
v_updates_213_ = lean_ctor_get(v_children_211_, 1);
lean_inc(v_updates_213_);
lean_dec_ref(v_children_211_);
v___x_214_ = lean_array_get_size(v_base_212_);
lean_dec_ref(v_base_212_);
v___x_215_ = lean_unsigned_to_nat(0u);
v___x_216_ = lean_nat_dec_eq(v___x_214_, v___x_215_);
if (v___x_216_ == 0)
{
uint8_t v___x_217_; 
lean_dec(v_updates_213_);
v___x_217_ = 1;
return v___x_217_;
}
else
{
if (!lean_is_scalar(v_updates_213_))
{
lean_dec_ref_known(v_updates_213_, 5);
return v___x_216_;
}
else
{
uint8_t v___x_218_; 
v___x_218_ = 0;
return v___x_218_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_hasChildren___boxed(lean_object* v_00_u03b1_221_, lean_object* v_t_222_){
_start:
{
uint8_t v_res_223_; lean_object* v_r_224_; 
v_res_223_ = l_Lean_Meta_DiscrTree_Trie_hasChildren(v_00_u03b1_221_, v_t_222_);
v_r_224_ = lean_box(v_res_223_);
return v_r_224_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_225_; 
v___x_225_ = l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg(lean_object* v_t_226_){
_start:
{
lean_object* v___x_227_; lean_object* v_val_229_; 
v___x_227_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0, &l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0);
switch(lean_ptr_tag(v_t_226_))
{
case 2:
{
lean_object* v___x_251_; 
v___x_251_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_226_);
v_val_229_ = v___x_251_;
goto v___jp_228_;
}
case 3:
{
lean_object* v___x_252_; 
v___x_252_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_226_);
v_val_229_ = v___x_252_;
goto v___jp_228_;
}
default: 
{
v_val_229_ = v_t_226_;
goto v___jp_228_;
}
}
v___jp_228_:
{
switch(lean_ptr_tag(v_val_229_))
{
case 0:
{
lean_object* v_key_230_; lean_object* v_child_231_; lean_object* v___x_232_; uint8_t v___x_233_; 
v_key_230_ = lean_ctor_get(v_val_229_, 0);
lean_inc(v_key_230_);
v_child_231_ = lean_ctor_get(v_val_229_, 1);
lean_inc_ref(v_child_231_);
lean_dec_ref_known(v_val_229_, 2);
v___x_232_ = lean_box(0);
v___x_233_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_230_, v___x_232_);
lean_dec(v_key_230_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; 
lean_dec_ref(v_child_231_);
v___x_234_ = lean_box(0);
return v___x_234_;
}
else
{
lean_object* v___x_235_; 
v___x_235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_235_, 0, v_child_231_);
return v___x_235_;
}
}
case 1:
{
lean_object* v_children_236_; lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v_children_236_ = lean_ctor_get(v_val_229_, 1);
lean_inc_ref(v_children_236_);
lean_dec_ref_known(v_val_229_, 2);
v___x_237_ = lean_unsigned_to_nat(0u);
v___x_238_ = lean_array_get_size(v_children_236_);
v___x_239_ = lean_nat_dec_lt(v___x_237_, v___x_238_);
if (v___x_239_ == 0)
{
lean_object* v___x_240_; 
lean_dec_ref(v_children_236_);
v___x_240_ = lean_box(0);
return v___x_240_;
}
else
{
lean_object* v___x_241_; lean_object* v_fst_242_; lean_object* v_snd_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_241_ = lean_array_fget(v_children_236_, v___x_237_);
lean_dec_ref(v_children_236_);
v_fst_242_ = lean_ctor_get(v___x_241_, 0);
lean_inc(v_fst_242_);
v_snd_243_ = lean_ctor_get(v___x_241_, 1);
lean_inc(v_snd_243_);
lean_dec(v___x_241_);
v___x_244_ = lean_box(0);
v___x_245_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_242_, v___x_244_);
lean_dec(v_fst_242_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; 
lean_dec(v_snd_243_);
v___x_246_ = lean_box(0);
return v___x_246_;
}
else
{
lean_object* v___x_247_; 
v___x_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_247_, 0, v_snd_243_);
return v___x_247_;
}
}
}
case 4:
{
lean_object* v_children_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v_children_248_ = lean_ctor_get(v_val_229_, 1);
lean_inc_ref(v_children_248_);
lean_dec_ref_known(v_val_229_, 2);
v___x_249_ = lean_box(0);
v___x_250_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___x_227_, v_children_248_, v___x_249_);
return v___x_250_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_starChild_x3f(lean_object* v_00_u03b1_253_, lean_object* v_t_254_){
_start:
{
lean_object* v___x_255_; lean_object* v_val_257_; 
v___x_255_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0, &l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0);
switch(lean_ptr_tag(v_t_254_))
{
case 2:
{
lean_object* v___x_279_; 
v___x_279_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_254_);
v_val_257_ = v___x_279_;
goto v___jp_256_;
}
case 3:
{
lean_object* v___x_280_; 
v___x_280_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_254_);
v_val_257_ = v___x_280_;
goto v___jp_256_;
}
default: 
{
v_val_257_ = v_t_254_;
goto v___jp_256_;
}
}
v___jp_256_:
{
switch(lean_ptr_tag(v_val_257_))
{
case 0:
{
lean_object* v_key_258_; lean_object* v_child_259_; lean_object* v___x_260_; uint8_t v___x_261_; 
v_key_258_ = lean_ctor_get(v_val_257_, 0);
lean_inc(v_key_258_);
v_child_259_ = lean_ctor_get(v_val_257_, 1);
lean_inc_ref(v_child_259_);
lean_dec_ref_known(v_val_257_, 2);
v___x_260_ = lean_box(0);
v___x_261_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_258_, v___x_260_);
lean_dec(v_key_258_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; 
lean_dec_ref(v_child_259_);
v___x_262_ = lean_box(0);
return v___x_262_;
}
else
{
lean_object* v___x_263_; 
v___x_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_263_, 0, v_child_259_);
return v___x_263_;
}
}
case 1:
{
lean_object* v_children_264_; lean_object* v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; 
v_children_264_ = lean_ctor_get(v_val_257_, 1);
lean_inc_ref(v_children_264_);
lean_dec_ref_known(v_val_257_, 2);
v___x_265_ = lean_unsigned_to_nat(0u);
v___x_266_ = lean_array_get_size(v_children_264_);
v___x_267_ = lean_nat_dec_lt(v___x_265_, v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; 
lean_dec_ref(v_children_264_);
v___x_268_ = lean_box(0);
return v___x_268_;
}
else
{
lean_object* v___x_269_; lean_object* v_fst_270_; lean_object* v_snd_271_; lean_object* v___x_272_; uint8_t v___x_273_; 
v___x_269_ = lean_array_fget(v_children_264_, v___x_265_);
lean_dec_ref(v_children_264_);
v_fst_270_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_fst_270_);
v_snd_271_ = lean_ctor_get(v___x_269_, 1);
lean_inc(v_snd_271_);
lean_dec(v___x_269_);
v___x_272_ = lean_box(0);
v___x_273_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_270_, v___x_272_);
lean_dec(v_fst_270_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; 
lean_dec(v_snd_271_);
v___x_274_ = lean_box(0);
return v___x_274_;
}
else
{
lean_object* v___x_275_; 
v___x_275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_275_, 0, v_snd_271_);
return v___x_275_;
}
}
}
case 4:
{
lean_object* v_children_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v_children_276_ = lean_ctor_get(v_val_257_, 1);
lean_inc_ref(v_children_276_);
lean_dec_ref_known(v_val_257_, 2);
v___x_277_ = lean_box(0);
v___x_278_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___x_255_, v_children_276_, v___x_277_);
return v___x_278_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0(lean_object* v_a_281_, lean_object* v_b_282_){
_start:
{
lean_object* v_fst_283_; lean_object* v_fst_284_; uint8_t v___x_285_; 
v_fst_283_ = lean_ctor_get(v_a_281_, 0);
v_fst_284_ = lean_ctor_get(v_b_282_, 0);
v___x_285_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_283_, v_fst_284_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0___boxed(lean_object* v_a_286_, lean_object* v_b_287_){
_start:
{
uint8_t v_res_288_; lean_object* v_r_289_; 
v_res_288_ = l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___lam__0(v_a_286_, v_b_287_);
lean_dec_ref(v_b_287_);
lean_dec_ref(v_a_286_);
v_r_289_ = lean_box(v_res_288_);
return v_r_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg(lean_object* v_t_294_, lean_object* v_k_295_){
_start:
{
lean_object* v___f_296_; lean_object* v___x_297_; lean_object* v_val_299_; 
v___f_296_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__0));
v___x_297_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0, &l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0);
switch(lean_ptr_tag(v_t_294_))
{
case 2:
{
lean_object* v___x_337_; 
v___x_337_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_294_);
v_val_299_ = v___x_337_;
goto v___jp_298_;
}
case 3:
{
lean_object* v___x_338_; 
v___x_338_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_294_);
v_val_299_ = v___x_338_;
goto v___jp_298_;
}
default: 
{
v_val_299_ = v_t_294_;
goto v___jp_298_;
}
}
v___jp_298_:
{
switch(lean_ptr_tag(v_val_299_))
{
case 0:
{
lean_object* v_key_300_; lean_object* v_child_301_; uint8_t v___x_302_; 
v_key_300_ = lean_ctor_get(v_val_299_, 0);
lean_inc(v_key_300_);
v_child_301_ = lean_ctor_get(v_val_299_, 1);
lean_inc_ref(v_child_301_);
lean_dec_ref_known(v_val_299_, 2);
v___x_302_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_300_, v_k_295_);
lean_dec(v_k_295_);
lean_dec(v_key_300_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; 
lean_dec_ref(v_child_301_);
v___x_303_ = lean_box(0);
return v___x_303_;
}
else
{
lean_object* v___x_304_; 
v___x_304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_304_, 0, v_child_301_);
return v___x_304_;
}
}
case 1:
{
lean_object* v_children_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_333_; 
v_children_305_ = lean_ctor_get(v_val_299_, 1);
v_isSharedCheck_333_ = !lean_is_exclusive(v_val_299_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; 
v_unused_334_ = lean_ctor_get(v_val_299_, 0);
lean_dec(v_unused_334_);
v___x_307_ = v_val_299_;
v_isShared_308_ = v_isSharedCheck_333_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_children_305_);
lean_dec(v_val_299_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_333_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_309_ = lean_unsigned_to_nat(0u);
v___x_310_ = lean_array_get_size(v_children_305_);
v___x_311_ = lean_nat_dec_lt(v___x_309_, v___x_310_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; 
lean_del_object(v___x_307_);
lean_dec_ref(v_children_305_);
lean_dec(v_k_295_);
v___x_312_ = lean_box(0);
return v___x_312_;
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_313_ = lean_unsigned_to_nat(1u);
v___x_314_ = lean_nat_sub(v___x_310_, v___x_313_);
v___x_315_ = lean_nat_dec_le(v___x_309_, v___x_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; 
lean_dec(v___x_314_);
lean_del_object(v___x_307_);
lean_dec_ref(v_children_305_);
lean_dec(v_k_295_);
v___x_316_ = lean_box(0);
return v___x_316_;
}
else
{
lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_317_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1));
if (v_isShared_308_ == 0)
{
lean_ctor_set_tag(v___x_307_, 0);
lean_ctor_set(v___x_307_, 1, v___x_317_);
lean_ctor_set(v___x_307_, 0, v_k_295_);
v___x_319_ = v___x_307_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_k_295_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v___x_317_);
v___x_319_ = v_reuseFailAlloc_332_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_320_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2));
v___x_321_ = l_Array_binSearchAux___redArg(v___f_296_, v___x_320_, v_children_305_, v___x_319_, v___x_309_, v___x_314_);
lean_dec_ref(v_children_305_);
if (!lean_is_scalar(v___x_321_))
{
lean_object* v_val_323_; lean_object* v___x_325_; uint8_t v_isShared_326_; uint8_t v_isSharedCheck_331_; 
v_val_323_ = lean_ctor_get(v___x_321_, 0);
v_isSharedCheck_331_ = !lean_is_exclusive(v___x_321_);
if (v_isSharedCheck_331_ == 0)
{
v___x_325_ = v___x_321_;
v_isShared_326_ = v_isSharedCheck_331_;
goto v_resetjp_324_;
}
else
{
lean_inc(v_val_323_);
lean_dec(v___x_321_);
v___x_325_ = lean_box(0);
v_isShared_326_ = v_isSharedCheck_331_;
goto v_resetjp_324_;
}
v_resetjp_324_:
{
lean_object* v_snd_327_; lean_object* v___x_329_; 
v_snd_327_ = lean_ctor_get(v_val_323_, 1);
lean_inc(v_snd_327_);
lean_dec(v_val_323_);
if (v_isShared_326_ == 0)
{
lean_ctor_set(v___x_325_, 0, v_snd_327_);
v___x_329_ = v___x_325_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_snd_327_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
else
{
lean_object* v___x_322_; 
v___x_322_ = lean_box(0);
return v___x_322_;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_335_; lean_object* v___x_336_; 
v_children_335_ = lean_ctor_get(v_val_299_, 1);
lean_inc_ref(v_children_335_);
lean_dec_ref_known(v_val_299_, 2);
v___x_336_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___x_297_, v_children_335_, v_k_295_);
return v___x_336_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_findChild_x3f(lean_object* v_00_u03b1_339_, lean_object* v_t_340_, lean_object* v_k_341_){
_start:
{
lean_object* v___f_342_; lean_object* v___x_343_; lean_object* v_val_345_; 
v___f_342_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__0));
v___x_343_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0, &l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0);
switch(lean_ptr_tag(v_t_340_))
{
case 2:
{
lean_object* v___x_383_; 
v___x_383_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_340_);
v_val_345_ = v___x_383_;
goto v___jp_344_;
}
case 3:
{
lean_object* v___x_384_; 
v___x_384_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_340_);
v_val_345_ = v___x_384_;
goto v___jp_344_;
}
default: 
{
v_val_345_ = v_t_340_;
goto v___jp_344_;
}
}
v___jp_344_:
{
switch(lean_ptr_tag(v_val_345_))
{
case 0:
{
lean_object* v_key_346_; lean_object* v_child_347_; uint8_t v___x_348_; 
v_key_346_ = lean_ctor_get(v_val_345_, 0);
lean_inc(v_key_346_);
v_child_347_ = lean_ctor_get(v_val_345_, 1);
lean_inc_ref(v_child_347_);
lean_dec_ref_known(v_val_345_, 2);
v___x_348_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_346_, v_k_341_);
lean_dec(v_k_341_);
lean_dec(v_key_346_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; 
lean_dec_ref(v_child_347_);
v___x_349_ = lean_box(0);
return v___x_349_;
}
else
{
lean_object* v___x_350_; 
v___x_350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_350_, 0, v_child_347_);
return v___x_350_;
}
}
case 1:
{
lean_object* v_children_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_379_; 
v_children_351_ = lean_ctor_get(v_val_345_, 1);
v_isSharedCheck_379_ = !lean_is_exclusive(v_val_345_);
if (v_isSharedCheck_379_ == 0)
{
lean_object* v_unused_380_; 
v_unused_380_ = lean_ctor_get(v_val_345_, 0);
lean_dec(v_unused_380_);
v___x_353_ = v_val_345_;
v_isShared_354_ = v_isSharedCheck_379_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_children_351_);
lean_dec(v_val_345_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_379_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_355_ = lean_unsigned_to_nat(0u);
v___x_356_ = lean_array_get_size(v_children_351_);
v___x_357_ = lean_nat_dec_lt(v___x_355_, v___x_356_);
if (v___x_357_ == 0)
{
lean_object* v___x_358_; 
lean_del_object(v___x_353_);
lean_dec_ref(v_children_351_);
lean_dec(v_k_341_);
v___x_358_ = lean_box(0);
return v___x_358_;
}
else
{
lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = lean_nat_sub(v___x_356_, v___x_359_);
v___x_361_ = lean_nat_dec_le(v___x_355_, v___x_360_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; 
lean_dec(v___x_360_);
lean_del_object(v___x_353_);
lean_dec_ref(v_children_351_);
lean_dec(v_k_341_);
v___x_362_ = lean_box(0);
return v___x_362_;
}
else
{
lean_object* v___x_363_; lean_object* v___x_365_; 
v___x_363_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1));
if (v_isShared_354_ == 0)
{
lean_ctor_set_tag(v___x_353_, 0);
lean_ctor_set(v___x_353_, 1, v___x_363_);
lean_ctor_set(v___x_353_, 0, v_k_341_);
v___x_365_ = v___x_353_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_k_341_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v___x_363_);
v___x_365_ = v_reuseFailAlloc_378_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2));
v___x_367_ = l_Array_binSearchAux___redArg(v___f_342_, v___x_366_, v_children_351_, v___x_365_, v___x_355_, v___x_360_);
lean_dec_ref(v_children_351_);
if (!lean_is_scalar(v___x_367_))
{
lean_object* v_val_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_377_; 
v_val_369_ = lean_ctor_get(v___x_367_, 0);
v_isSharedCheck_377_ = !lean_is_exclusive(v___x_367_);
if (v_isSharedCheck_377_ == 0)
{
v___x_371_ = v___x_367_;
v_isShared_372_ = v_isSharedCheck_377_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_val_369_);
lean_dec(v___x_367_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_377_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v_snd_373_; lean_object* v___x_375_; 
v_snd_373_ = lean_ctor_get(v_val_369_, 1);
lean_inc(v_snd_373_);
lean_dec(v_val_369_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 0, v_snd_373_);
v___x_375_ = v___x_371_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_376_; 
v_reuseFailAlloc_376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_376_, 0, v_snd_373_);
v___x_375_ = v_reuseFailAlloc_376_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
return v___x_375_;
}
}
}
else
{
lean_object* v___x_368_; 
v___x_368_ = lean_box(0);
return v___x_368_;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_381_; lean_object* v___x_382_; 
v_children_381_ = lean_ctor_get(v_val_345_, 1);
lean_inc_ref(v_children_381_);
lean_dec_ref_known(v_val_345_, 2);
v___x_382_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___x_343_, v_children_381_, v_k_341_);
return v___x_382_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg___lam__0(lean_object* v_f_385_, lean_object* v_s_386_, lean_object* v_x_387_){
_start:
{
lean_object* v_fst_388_; lean_object* v_snd_389_; lean_object* v___x_390_; 
v_fst_388_ = lean_ctor_get(v_x_387_, 0);
lean_inc(v_fst_388_);
v_snd_389_ = lean_ctor_get(v_x_387_, 1);
lean_inc(v_snd_389_);
lean_dec_ref(v_x_387_);
v___x_390_ = lean_apply_3(v_f_385_, v_s_386_, v_fst_388_, v_snd_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg(lean_object* v_inst_391_, lean_object* v_f_392_, lean_object* v_init_393_, lean_object* v_t_394_){
_start:
{
lean_object* v___f_395_; lean_object* v_val_397_; 
lean_inc(v_f_392_);
v___f_395_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_395_, 0, v_f_392_);
switch(lean_ptr_tag(v_t_394_))
{
case 2:
{
lean_object* v___x_413_; 
v___x_413_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_394_);
v_val_397_ = v___x_413_;
goto v___jp_396_;
}
case 3:
{
lean_object* v___x_414_; 
v___x_414_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_394_);
v_val_397_ = v___x_414_;
goto v___jp_396_;
}
default: 
{
v_val_397_ = v_t_394_;
goto v___jp_396_;
}
}
v___jp_396_:
{
switch(lean_ptr_tag(v_val_397_))
{
case 0:
{
lean_object* v_key_398_; lean_object* v_child_399_; lean_object* v___x_400_; 
lean_dec_ref(v___f_395_);
lean_dec_ref(v_inst_391_);
v_key_398_ = lean_ctor_get(v_val_397_, 0);
lean_inc(v_key_398_);
v_child_399_ = lean_ctor_get(v_val_397_, 1);
lean_inc_ref(v_child_399_);
lean_dec_ref_known(v_val_397_, 2);
v___x_400_ = lean_apply_3(v_f_392_, v_init_393_, v_key_398_, v_child_399_);
return v___x_400_;
}
case 1:
{
lean_object* v_toApplicative_401_; lean_object* v_children_402_; lean_object* v_toPure_403_; lean_object* v___x_404_; lean_object* v___x_405_; uint8_t v___x_406_; 
lean_dec(v_f_392_);
v_toApplicative_401_ = lean_ctor_get(v_inst_391_, 0);
v_children_402_ = lean_ctor_get(v_val_397_, 1);
lean_inc_ref(v_children_402_);
lean_dec_ref_known(v_val_397_, 2);
v_toPure_403_ = lean_ctor_get(v_toApplicative_401_, 1);
v___x_404_ = lean_unsigned_to_nat(0u);
v___x_405_ = lean_array_get_size(v_children_402_);
v___x_406_ = lean_nat_dec_lt(v___x_404_, v___x_405_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; 
lean_inc(v_toPure_403_);
lean_dec_ref(v_children_402_);
lean_dec_ref(v___f_395_);
lean_dec_ref(v_inst_391_);
v___x_407_ = lean_apply_2(v_toPure_403_, lean_box(0), v_init_393_);
return v___x_407_;
}
else
{
size_t v___x_408_; size_t v___x_409_; lean_object* v___x_410_; 
v___x_408_ = ((size_t)0ULL);
v___x_409_ = lean_usize_of_nat(v___x_405_);
v___x_410_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_391_, v___f_395_, v_children_402_, v___x_408_, v___x_409_, v_init_393_);
return v___x_410_;
}
}
case 4:
{
lean_object* v_children_411_; lean_object* v___x_412_; 
lean_dec_ref(v___f_395_);
v_children_411_ = lean_ctor_get(v_val_397_, 1);
lean_inc_ref(v_children_411_);
lean_dec_ref_known(v_val_397_, 2);
v___x_412_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(v_inst_391_, v_f_392_, v_init_393_, v_children_411_);
return v___x_412_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldChildrenM(lean_object* v_m_415_, lean_object* v_00_u03c3_416_, lean_object* v_00_u03b1_417_, lean_object* v_inst_418_, lean_object* v_f_419_, lean_object* v_init_420_, lean_object* v_t_421_){
_start:
{
lean_object* v___f_422_; lean_object* v_val_424_; 
lean_inc(v_f_419_);
v___f_422_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldChildrenM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_422_, 0, v_f_419_);
switch(lean_ptr_tag(v_t_421_))
{
case 2:
{
lean_object* v___x_440_; 
v___x_440_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_421_);
v_val_424_ = v___x_440_;
goto v___jp_423_;
}
case 3:
{
lean_object* v___x_441_; 
v___x_441_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_421_);
v_val_424_ = v___x_441_;
goto v___jp_423_;
}
default: 
{
v_val_424_ = v_t_421_;
goto v___jp_423_;
}
}
v___jp_423_:
{
switch(lean_ptr_tag(v_val_424_))
{
case 0:
{
lean_object* v_key_425_; lean_object* v_child_426_; lean_object* v___x_427_; 
lean_dec_ref(v___f_422_);
lean_dec_ref(v_inst_418_);
v_key_425_ = lean_ctor_get(v_val_424_, 0);
lean_inc(v_key_425_);
v_child_426_ = lean_ctor_get(v_val_424_, 1);
lean_inc_ref(v_child_426_);
lean_dec_ref_known(v_val_424_, 2);
v___x_427_ = lean_apply_3(v_f_419_, v_init_420_, v_key_425_, v_child_426_);
return v___x_427_;
}
case 1:
{
lean_object* v_toApplicative_428_; lean_object* v_children_429_; lean_object* v_toPure_430_; lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v___x_433_; 
lean_dec(v_f_419_);
v_toApplicative_428_ = lean_ctor_get(v_inst_418_, 0);
v_children_429_ = lean_ctor_get(v_val_424_, 1);
lean_inc_ref(v_children_429_);
lean_dec_ref_known(v_val_424_, 2);
v_toPure_430_ = lean_ctor_get(v_toApplicative_428_, 1);
v___x_431_ = lean_unsigned_to_nat(0u);
v___x_432_ = lean_array_get_size(v_children_429_);
v___x_433_ = lean_nat_dec_lt(v___x_431_, v___x_432_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; 
lean_inc(v_toPure_430_);
lean_dec_ref(v_children_429_);
lean_dec_ref(v___f_422_);
lean_dec_ref(v_inst_418_);
v___x_434_ = lean_apply_2(v_toPure_430_, lean_box(0), v_init_420_);
return v___x_434_;
}
else
{
size_t v___x_435_; size_t v___x_436_; lean_object* v___x_437_; 
v___x_435_ = ((size_t)0ULL);
v___x_436_ = lean_usize_of_nat(v___x_432_);
v___x_437_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_418_, v___f_422_, v_children_429_, v___x_435_, v___x_436_, v_init_420_);
return v___x_437_;
}
}
case 4:
{
lean_object* v_children_438_; lean_object* v___x_439_; 
lean_dec_ref(v___f_422_);
v_children_438_ = lean_ctor_get(v_val_424_, 1);
lean_inc_ref(v_children_438_);
lean_dec_ref_known(v_val_424_, 2);
v___x_439_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(v_inst_418_, v_f_419_, v_init_420_, v_children_438_);
return v___x_439_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0___boxed(lean_object* v___x_442_, lean_object* v_toPure_443_, lean_object* v_push_444_, lean_object* v_todo_445_, lean_object* v_i_446_, lean_object* v___x_447_, lean_object* v_inst_448_, lean_object* v_key_449_, lean_object* v_ks_450_, lean_object* v_____x_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0(v___x_442_, v_toPure_443_, v_push_444_, v_todo_445_, v_i_446_, v___x_447_, v_inst_448_, v_key_449_, v_ks_450_, v_____x_451_);
lean_dec(v___x_447_);
lean_dec(v_i_446_);
lean_dec(v___x_442_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(lean_object* v_inst_453_, lean_object* v_key_454_, lean_object* v_push_455_, lean_object* v_todo_456_, lean_object* v_ks_457_, lean_object* v_i_458_){
_start:
{
lean_object* v_toApplicative_459_; lean_object* v_toBind_460_; lean_object* v_toPure_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v_toApplicative_459_ = lean_ctor_get(v_inst_453_, 0);
v_toBind_460_ = lean_ctor_get(v_inst_453_, 1);
v_toPure_461_ = lean_ctor_get(v_toApplicative_459_, 1);
v___x_462_ = lean_array_get_size(v_ks_457_);
v___x_463_ = lean_nat_dec_lt(v_i_458_, v___x_462_);
if (v___x_463_ == 0)
{
lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
lean_inc(v_toPure_461_);
lean_dec(v_i_458_);
lean_dec_ref(v_ks_457_);
lean_dec_ref(v_push_455_);
lean_dec(v_key_454_);
lean_dec_ref(v_inst_453_);
v___x_464_ = lean_array_get_size(v_todo_456_);
lean_dec_ref(v_todo_456_);
v___x_465_ = lean_unsigned_to_nat(0u);
v___x_466_ = lean_nat_dec_eq(v___x_464_, v___x_465_);
v___x_467_ = lean_box(v___x_466_);
v___x_468_ = lean_apply_2(v_toPure_461_, lean_box(0), v___x_467_);
return v___x_468_;
}
else
{
lean_object* v___x_469_; lean_object* v___x_470_; uint8_t v___x_471_; 
v___x_469_ = lean_array_get_size(v_todo_456_);
v___x_470_ = lean_unsigned_to_nat(0u);
v___x_471_ = lean_nat_dec_eq(v___x_469_, v___x_470_);
if (v___x_471_ == 0)
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v_e_475_; lean_object* v_todo_476_; lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_472_ = l_Lean_instInhabitedExpr;
v___x_473_ = lean_unsigned_to_nat(1u);
v___x_474_ = lean_nat_sub(v___x_469_, v___x_473_);
v_e_475_ = lean_array_get(v___x_472_, v_todo_456_, v___x_474_);
lean_dec(v___x_474_);
v_todo_476_ = lean_array_pop(v_todo_456_);
v___x_477_ = lean_array_fget_borrowed(v_ks_457_, v_i_458_);
v___x_478_ = lean_box(0);
v___x_479_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_477_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___f_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
lean_inc(v___x_477_);
lean_inc(v_toPure_461_);
lean_inc(v_toBind_460_);
lean_inc(v_key_454_);
v___f_480_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0___boxed), 10, 9);
lean_closure_set(v___f_480_, 0, v___x_477_);
lean_closure_set(v___f_480_, 1, v_toPure_461_);
lean_closure_set(v___f_480_, 2, v_push_455_);
lean_closure_set(v___f_480_, 3, v_todo_476_);
lean_closure_set(v___f_480_, 4, v_i_458_);
lean_closure_set(v___f_480_, 5, v___x_473_);
lean_closure_set(v___f_480_, 6, v_inst_453_);
lean_closure_set(v___f_480_, 7, v_key_454_);
lean_closure_set(v___f_480_, 8, v_ks_457_);
v___x_481_ = lean_apply_1(v_key_454_, v_e_475_);
v___x_482_ = lean_apply_4(v_toBind_460_, lean_box(0), lean_box(0), v___x_481_, v___f_480_);
return v___x_482_;
}
else
{
lean_object* v___x_483_; 
lean_dec(v_e_475_);
v___x_483_ = lean_nat_add(v_i_458_, v___x_473_);
lean_dec(v_i_458_);
v_todo_456_ = v_todo_476_;
v_i_458_ = v___x_483_;
goto _start;
}
}
else
{
uint8_t v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
lean_inc(v_toPure_461_);
lean_dec(v_i_458_);
lean_dec_ref(v_ks_457_);
lean_dec_ref(v_todo_456_);
lean_dec_ref(v_push_455_);
lean_dec(v_key_454_);
lean_dec_ref(v_inst_453_);
v___x_485_ = 0;
v___x_486_ = lean_box(v___x_485_);
v___x_487_ = lean_apply_2(v_toPure_461_, lean_box(0), v___x_486_);
return v___x_487_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg___lam__0(lean_object* v___x_488_, lean_object* v_toPure_489_, lean_object* v_push_490_, lean_object* v_todo_491_, lean_object* v_i_492_, lean_object* v___x_493_, lean_object* v_inst_494_, lean_object* v_key_495_, lean_object* v_ks_496_, lean_object* v_____x_497_){
_start:
{
lean_object* v_fst_498_; lean_object* v_snd_499_; uint8_t v___x_500_; 
v_fst_498_ = lean_ctor_get(v_____x_497_, 0);
lean_inc(v_fst_498_);
v_snd_499_ = lean_ctor_get(v_____x_497_, 1);
lean_inc(v_snd_499_);
lean_dec_ref(v_____x_497_);
v___x_500_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_488_, v_fst_498_);
lean_dec(v_fst_498_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; lean_object* v___x_502_; 
lean_dec(v_snd_499_);
lean_dec_ref(v_ks_496_);
lean_dec(v_key_495_);
lean_dec_ref(v_inst_494_);
lean_dec_ref(v_todo_491_);
lean_dec_ref(v_push_490_);
v___x_501_ = lean_box(v___x_500_);
v___x_502_ = lean_apply_2(v_toPure_489_, lean_box(0), v___x_501_);
return v___x_502_;
}
else
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
lean_dec(v_toPure_489_);
lean_inc_ref(v_push_490_);
v___x_503_ = lean_apply_2(v_push_490_, v_todo_491_, v_snd_499_);
v___x_504_ = lean_nat_add(v_i_492_, v___x_493_);
v___x_505_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(v_inst_494_, v_key_495_, v_push_490_, v___x_503_, v_ks_496_, v___x_504_);
return v___x_505_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix(lean_object* v_m_506_, lean_object* v_00_u03b2_507_, lean_object* v_inst_508_, lean_object* v_key_509_, lean_object* v_push_510_, lean_object* v_todo_511_, lean_object* v_ks_512_, lean_object* v_i_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(v_inst_508_, v_key_509_, v_push_510_, v_todo_511_, v_ks_512_, v_i_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0(lean_object* v_toPure_515_, lean_object* v_result_516_, lean_object* v_v_517_, uint8_t v_____do__lift_518_){
_start:
{
if (v_____do__lift_518_ == 0)
{
lean_object* v___x_519_; 
lean_dec(v_v_517_);
v___x_519_ = lean_apply_2(v_toPure_515_, lean_box(0), v_result_516_);
return v___x_519_;
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; 
v___x_520_ = lean_array_push(v_result_516_, v_v_517_);
v___x_521_ = lean_apply_2(v_toPure_515_, lean_box(0), v___x_520_);
return v___x_521_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0___boxed(lean_object* v_toPure_522_, lean_object* v_result_523_, lean_object* v_v_524_, lean_object* v_____do__lift_525_){
_start:
{
uint8_t v_____do__lift_1262__boxed_526_; lean_object* v_res_527_; 
v_____do__lift_1262__boxed_526_ = lean_unbox(v_____do__lift_525_);
v_res_527_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0(v_toPure_522_, v_result_523_, v_v_524_, v_____do__lift_1262__boxed_526_);
return v_res_527_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1(lean_object* v_a_528_, lean_object* v_b_529_){
_start:
{
lean_object* v_fst_530_; lean_object* v_fst_531_; uint8_t v___x_532_; 
v_fst_530_ = lean_ctor_get(v_a_528_, 0);
v_fst_531_ = lean_ctor_get(v_b_529_, 0);
v___x_532_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_530_, v_fst_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1___boxed(lean_object* v_a_533_, lean_object* v_b_534_){
_start:
{
uint8_t v_res_535_; lean_object* v_r_536_; 
v_res_535_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__1(v_a_533_, v_b_534_);
lean_dec_ref(v_b_534_);
lean_dec_ref(v_a_533_);
v_r_536_ = lean_box(v_res_535_);
return v_r_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__3(lean_object* v___f_537_, lean_object* v_result_538_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = lean_apply_1(v___f_537_, v_result_538_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(lean_object* v_inst_541_, lean_object* v_key_542_, lean_object* v_push_543_, lean_object* v_todo_544_, lean_object* v_c_545_, lean_object* v_result_546_){
_start:
{
lean_object* v_toApplicative_547_; lean_object* v_toBind_548_; lean_object* v_toPure_549_; lean_object* v___y_551_; 
v_toApplicative_547_ = lean_ctor_get(v_inst_541_, 0);
v_toBind_548_ = lean_ctor_get(v_inst_541_, 1);
lean_inc(v_toBind_548_);
v_toPure_549_ = lean_ctor_get(v_toApplicative_547_, 1);
if (lean_ptr_tag(v_c_545_) == 3)
{
lean_object* v_keys_554_; lean_object* v_i_555_; lean_object* v_v_556_; lean_object* v___f_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v_keys_554_ = lean_ctor_get(v_c_545_, 0);
lean_inc_ref(v_keys_554_);
v_i_555_ = lean_ctor_get(v_c_545_, 1);
lean_inc(v_i_555_);
v_v_556_ = lean_ctor_get(v_c_545_, 2);
lean_inc(v_v_556_);
lean_dec_ref_known(v_c_545_, 3);
lean_inc(v_toPure_549_);
v___f_557_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_557_, 0, v_toPure_549_);
lean_closure_set(v___f_557_, 1, v_result_546_);
lean_closure_set(v___f_557_, 2, v_v_556_);
v___x_558_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___redArg(v_inst_541_, v_key_542_, v_push_543_, v_todo_544_, v_keys_554_, v_i_555_);
v___x_559_ = lean_apply_4(v_toBind_548_, lean_box(0), lean_box(0), v___x_558_, v___f_557_);
return v___x_559_;
}
else
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v_val_563_; uint8_t v___x_566_; 
lean_inc(v_toPure_549_);
v___x_560_ = lean_array_get_size(v_todo_544_);
v___x_561_ = lean_unsigned_to_nat(0u);
v___x_566_ = lean_nat_dec_eq(v___x_560_, v___x_561_);
if (v___x_566_ == 0)
{
lean_object* v___f_567_; lean_object* v___x_568_; lean_object* v_val_578_; 
v___f_567_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___closed__0));
v___x_568_ = l_Lean_instInhabitedExpr;
switch(lean_ptr_tag(v_c_545_))
{
case 2:
{
lean_object* v___x_589_; 
lean_inc_ref(v_c_545_);
v___x_589_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_545_);
v_val_578_ = v___x_589_;
goto v___jp_577_;
}
case 3:
{
lean_object* v___x_590_; 
lean_inc_ref(v_c_545_);
v___x_590_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_545_);
v_val_578_ = v___x_590_;
goto v___jp_577_;
}
default: 
{
lean_inc_ref(v_c_545_);
v_val_578_ = v_c_545_;
goto v___jp_577_;
}
}
v___jp_569_:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v_e_572_; lean_object* v_todo_573_; lean_object* v___f_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_570_ = lean_unsigned_to_nat(1u);
v___x_571_ = lean_nat_sub(v___x_560_, v___x_570_);
v_e_572_ = lean_array_get(v___x_568_, v_todo_544_, v___x_571_);
lean_dec(v___x_571_);
v_todo_573_ = lean_array_pop(v_todo_544_);
lean_inc(v_toBind_548_);
lean_inc(v_key_542_);
v___f_574_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__5), 11, 10);
lean_closure_set(v___f_574_, 0, v_push_543_);
lean_closure_set(v___f_574_, 1, v_todo_573_);
lean_closure_set(v___f_574_, 2, v_inst_541_);
lean_closure_set(v___f_574_, 3, v_key_542_);
lean_closure_set(v___f_574_, 4, v_toPure_549_);
lean_closure_set(v___f_574_, 5, v___x_570_);
lean_closure_set(v___f_574_, 6, v___f_567_);
lean_closure_set(v___f_574_, 7, v_c_545_);
lean_closure_set(v___f_574_, 8, v_result_546_);
lean_closure_set(v___f_574_, 9, v_toBind_548_);
v___x_575_ = lean_apply_1(v_key_542_, v_e_572_);
v___x_576_ = lean_apply_4(v_toBind_548_, lean_box(0), lean_box(0), v___x_575_, v___f_574_);
return v___x_576_;
}
v___jp_577_:
{
switch(lean_ptr_tag(v_val_578_))
{
case 0:
{
lean_dec_ref_known(v_val_578_, 2);
goto v___jp_569_;
}
case 1:
{
lean_object* v_children_579_; lean_object* v___x_580_; uint8_t v___x_581_; 
v_children_579_ = lean_ctor_get(v_val_578_, 1);
lean_inc_ref(v_children_579_);
lean_dec_ref_known(v_val_578_, 2);
v___x_580_ = lean_array_get_size(v_children_579_);
lean_dec_ref(v_children_579_);
v___x_581_ = lean_nat_dec_eq(v___x_580_, v___x_561_);
if (v___x_581_ == 0)
{
goto v___jp_569_;
}
else
{
lean_object* v___x_582_; 
lean_dec(v_toBind_548_);
lean_dec_ref(v_c_545_);
lean_dec_ref(v_todo_544_);
lean_dec_ref(v_push_543_);
lean_dec(v_key_542_);
lean_dec_ref(v_inst_541_);
v___x_582_ = lean_apply_2(v_toPure_549_, lean_box(0), v_result_546_);
return v___x_582_;
}
}
case 4:
{
lean_object* v_children_583_; lean_object* v_base_584_; lean_object* v_updates_585_; lean_object* v___x_586_; uint8_t v___x_587_; 
v_children_583_ = lean_ctor_get(v_val_578_, 1);
lean_inc_ref(v_children_583_);
lean_dec_ref_known(v_val_578_, 2);
v_base_584_ = lean_ctor_get(v_children_583_, 0);
lean_inc_ref(v_base_584_);
v_updates_585_ = lean_ctor_get(v_children_583_, 1);
lean_inc(v_updates_585_);
lean_dec_ref(v_children_583_);
v___x_586_ = lean_array_get_size(v_base_584_);
lean_dec_ref(v_base_584_);
v___x_587_ = lean_nat_dec_eq(v___x_586_, v___x_561_);
if (v___x_587_ == 0)
{
lean_dec(v_updates_585_);
goto v___jp_569_;
}
else
{
if (!lean_is_scalar(v_updates_585_))
{
lean_dec_ref_known(v_updates_585_, 5);
goto v___jp_569_;
}
else
{
lean_object* v___x_588_; 
lean_dec(v_toBind_548_);
lean_dec_ref(v_c_545_);
lean_dec_ref(v_todo_544_);
lean_dec_ref(v_push_543_);
lean_dec(v_key_542_);
lean_dec_ref(v_inst_541_);
v___x_588_ = lean_apply_2(v_toPure_549_, lean_box(0), v_result_546_);
return v___x_588_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_toBind_548_);
lean_dec_ref(v_todo_544_);
lean_dec_ref(v_push_543_);
lean_dec(v_key_542_);
lean_dec_ref(v_inst_541_);
switch(lean_ptr_tag(v_c_545_))
{
case 2:
{
lean_object* v___x_591_; 
v___x_591_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_545_);
v_val_563_ = v___x_591_;
goto v___jp_562_;
}
case 3:
{
lean_object* v___x_592_; 
v___x_592_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_545_);
v_val_563_ = v___x_592_;
goto v___jp_562_;
}
default: 
{
v_val_563_ = v_c_545_;
goto v___jp_562_;
}
}
}
v___jp_562_:
{
if (lean_ptr_tag(v_val_563_) == 0)
{
lean_object* v___x_564_; 
lean_dec_ref_known(v_val_563_, 2);
v___x_564_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_551_ = v___x_564_;
goto v___jp_550_;
}
else
{
lean_object* v_vs_565_; 
v_vs_565_ = lean_ctor_get(v_val_563_, 0);
lean_inc_ref(v_vs_565_);
lean_dec_ref(v_val_563_);
v___y_551_ = v_vs_565_;
goto v___jp_550_;
}
}
}
v___jp_550_:
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = l_Array_append___redArg(v_result_546_, v___y_551_);
lean_dec_ref(v___y_551_);
v___x_553_ = lean_apply_2(v_toPure_549_, lean_box(0), v___x_552_);
return v___x_553_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2(lean_object* v_fst_593_, lean_object* v_push_594_, lean_object* v_todo_595_, lean_object* v_snd_596_, lean_object* v_inst_597_, lean_object* v_key_598_, lean_object* v_toPure_599_, lean_object* v___x_600_, lean_object* v___f_601_, lean_object* v_c_602_, lean_object* v_result_603_){
_start:
{
lean_object* v_val_605_; lean_object* v___x_608_; uint8_t v___x_609_; 
v___x_608_ = lean_box(0);
v___x_609_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_593_, v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v___x_610_; lean_object* v_val_612_; 
v___x_610_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0, &l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0);
switch(lean_ptr_tag(v_c_602_))
{
case 2:
{
lean_object* v___x_643_; 
v___x_643_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_602_);
v_val_612_ = v___x_643_;
goto v___jp_611_;
}
case 3:
{
lean_object* v___x_644_; 
v___x_644_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_602_);
v_val_612_ = v___x_644_;
goto v___jp_611_;
}
default: 
{
v_val_612_ = v_c_602_;
goto v___jp_611_;
}
}
v___jp_611_:
{
switch(lean_ptr_tag(v_val_612_))
{
case 0:
{
lean_object* v_key_613_; lean_object* v_child_614_; uint8_t v___x_615_; 
lean_dec_ref(v___f_601_);
v_key_613_ = lean_ctor_get(v_val_612_, 0);
lean_inc(v_key_613_);
v_child_614_ = lean_ctor_get(v_val_612_, 1);
lean_inc_ref(v_child_614_);
lean_dec_ref_known(v_val_612_, 2);
v___x_615_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_613_, v_fst_593_);
lean_dec(v_fst_593_);
lean_dec(v_key_613_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; 
lean_dec_ref(v_child_614_);
lean_dec(v_key_598_);
lean_dec_ref(v_inst_597_);
lean_dec(v_snd_596_);
lean_dec_ref(v_todo_595_);
lean_dec_ref(v_push_594_);
v___x_616_ = lean_apply_2(v_toPure_599_, lean_box(0), v_result_603_);
return v___x_616_;
}
else
{
lean_dec(v_toPure_599_);
v_val_605_ = v_child_614_;
goto v___jp_604_;
}
}
case 1:
{
lean_object* v_children_617_; lean_object* v___x_619_; uint8_t v_isShared_620_; uint8_t v_isSharedCheck_637_; 
v_children_617_ = lean_ctor_get(v_val_612_, 1);
v_isSharedCheck_637_ = !lean_is_exclusive(v_val_612_);
if (v_isSharedCheck_637_ == 0)
{
lean_object* v_unused_638_; 
v_unused_638_ = lean_ctor_get(v_val_612_, 0);
lean_dec(v_unused_638_);
v___x_619_ = v_val_612_;
v_isShared_620_ = v_isSharedCheck_637_;
goto v_resetjp_618_;
}
else
{
lean_inc(v_children_617_);
lean_dec(v_val_612_);
v___x_619_ = lean_box(0);
v_isShared_620_ = v_isSharedCheck_637_;
goto v_resetjp_618_;
}
v_resetjp_618_:
{
lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_621_ = lean_unsigned_to_nat(0u);
v___x_622_ = lean_array_get_size(v_children_617_);
v___x_623_ = lean_nat_dec_lt(v___x_621_, v___x_622_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; 
lean_del_object(v___x_619_);
lean_dec_ref(v_children_617_);
lean_dec_ref(v___f_601_);
lean_dec(v_key_598_);
lean_dec_ref(v_inst_597_);
lean_dec(v_snd_596_);
lean_dec_ref(v_todo_595_);
lean_dec_ref(v_push_594_);
lean_dec(v_fst_593_);
v___x_624_ = lean_apply_2(v_toPure_599_, lean_box(0), v_result_603_);
return v___x_624_;
}
else
{
lean_object* v___x_625_; uint8_t v___x_626_; 
v___x_625_ = lean_nat_sub(v___x_622_, v___x_600_);
v___x_626_ = lean_nat_dec_le(v___x_621_, v___x_625_);
if (v___x_626_ == 0)
{
lean_object* v___x_627_; 
lean_dec(v___x_625_);
lean_del_object(v___x_619_);
lean_dec_ref(v_children_617_);
lean_dec_ref(v___f_601_);
lean_dec(v_key_598_);
lean_dec_ref(v_inst_597_);
lean_dec(v_snd_596_);
lean_dec_ref(v_todo_595_);
lean_dec_ref(v_push_594_);
lean_dec(v_fst_593_);
v___x_627_ = lean_apply_2(v_toPure_599_, lean_box(0), v_result_603_);
return v___x_627_;
}
else
{
lean_object* v___x_628_; lean_object* v___x_630_; 
v___x_628_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__1));
if (v_isShared_620_ == 0)
{
lean_ctor_set_tag(v___x_619_, 0);
lean_ctor_set(v___x_619_, 1, v___x_628_);
lean_ctor_set(v___x_619_, 0, v_fst_593_);
v___x_630_ = v___x_619_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_636_; 
v_reuseFailAlloc_636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_636_, 0, v_fst_593_);
lean_ctor_set(v_reuseFailAlloc_636_, 1, v___x_628_);
v___x_630_ = v_reuseFailAlloc_636_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_631_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_findChild_x3f___redArg___closed__2));
v___x_632_ = l_Array_binSearchAux___redArg(v___f_601_, v___x_631_, v_children_617_, v___x_630_, v___x_621_, v___x_625_);
lean_dec_ref(v_children_617_);
if (!lean_is_scalar(v___x_632_))
{
lean_object* v_val_634_; lean_object* v_snd_635_; 
lean_dec(v_toPure_599_);
v_val_634_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_val_634_);
lean_dec_ref_known(v___x_632_, 1);
v_snd_635_ = lean_ctor_get(v_val_634_, 1);
lean_inc(v_snd_635_);
lean_dec(v_val_634_);
v_val_605_ = v_snd_635_;
goto v___jp_604_;
}
else
{
lean_object* v___x_633_; 
lean_dec(v_key_598_);
lean_dec_ref(v_inst_597_);
lean_dec(v_snd_596_);
lean_dec_ref(v_todo_595_);
lean_dec_ref(v_push_594_);
v___x_633_ = lean_apply_2(v_toPure_599_, lean_box(0), v_result_603_);
return v___x_633_;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_639_; lean_object* v___x_640_; 
lean_dec_ref(v___f_601_);
v_children_639_ = lean_ctor_get(v_val_612_, 1);
lean_inc_ref(v_children_639_);
lean_dec_ref_known(v_val_612_, 2);
v___x_640_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___x_610_, v_children_639_, v_fst_593_);
if (!lean_is_scalar(v___x_640_))
{
lean_object* v_val_642_; 
lean_dec(v_toPure_599_);
v_val_642_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_val_642_);
lean_dec_ref_known(v___x_640_, 1);
v_val_605_ = v_val_642_;
goto v___jp_604_;
}
else
{
lean_object* v___x_641_; 
lean_dec(v_key_598_);
lean_dec_ref(v_inst_597_);
lean_dec(v_snd_596_);
lean_dec_ref(v_todo_595_);
lean_dec_ref(v_push_594_);
v___x_641_ = lean_apply_2(v_toPure_599_, lean_box(0), v_result_603_);
return v___x_641_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_645_; 
lean_dec_ref(v_c_602_);
lean_dec_ref(v___f_601_);
lean_dec(v_key_598_);
lean_dec_ref(v_inst_597_);
lean_dec(v_snd_596_);
lean_dec_ref(v_todo_595_);
lean_dec_ref(v_push_594_);
lean_dec(v_fst_593_);
v___x_645_ = lean_apply_2(v_toPure_599_, lean_box(0), v_result_603_);
return v___x_645_;
}
v___jp_604_:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
lean_inc_ref(v_push_594_);
v___x_606_ = lean_apply_2(v_push_594_, v_todo_595_, v_snd_596_);
v___x_607_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(v_inst_597_, v_key_598_, v_push_594_, v___x_606_, v_val_605_, v_result_603_);
return v___x_607_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2___boxed(lean_object* v_fst_646_, lean_object* v_push_647_, lean_object* v_todo_648_, lean_object* v_snd_649_, lean_object* v_inst_650_, lean_object* v_key_651_, lean_object* v_toPure_652_, lean_object* v___x_653_, lean_object* v___f_654_, lean_object* v_c_655_, lean_object* v_result_656_){
_start:
{
lean_object* v_res_657_; 
v_res_657_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2(v_fst_646_, v_push_647_, v_todo_648_, v_snd_649_, v_inst_650_, v_key_651_, v_toPure_652_, v___x_653_, v___f_654_, v_c_655_, v_result_656_);
lean_dec(v___x_653_);
return v_res_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__5(lean_object* v_push_658_, lean_object* v_todo_659_, lean_object* v_inst_660_, lean_object* v_key_661_, lean_object* v_toPure_662_, lean_object* v___x_663_, lean_object* v___f_664_, lean_object* v_c_665_, lean_object* v_result_666_, lean_object* v_toBind_667_, lean_object* v_____x_668_){
_start:
{
lean_object* v_fst_669_; lean_object* v_snd_670_; lean_object* v___f_671_; lean_object* v___f_672_; lean_object* v_val_674_; lean_object* v___x_680_; lean_object* v_val_682_; 
v_fst_669_ = lean_ctor_get(v_____x_668_, 0);
lean_inc(v_fst_669_);
v_snd_670_ = lean_ctor_get(v_____x_668_, 1);
lean_inc(v_snd_670_);
lean_dec_ref(v_____x_668_);
lean_inc_ref(v_c_665_);
lean_inc(v_toPure_662_);
lean_inc(v_key_661_);
lean_inc_ref(v_inst_660_);
lean_inc_ref(v_todo_659_);
lean_inc_ref(v_push_658_);
v___f_671_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__2___boxed), 11, 10);
lean_closure_set(v___f_671_, 0, v_fst_669_);
lean_closure_set(v___f_671_, 1, v_push_658_);
lean_closure_set(v___f_671_, 2, v_todo_659_);
lean_closure_set(v___f_671_, 3, v_snd_670_);
lean_closure_set(v___f_671_, 4, v_inst_660_);
lean_closure_set(v___f_671_, 5, v_key_661_);
lean_closure_set(v___f_671_, 6, v_toPure_662_);
lean_closure_set(v___f_671_, 7, v___x_663_);
lean_closure_set(v___f_671_, 8, v___f_664_);
lean_closure_set(v___f_671_, 9, v_c_665_);
v___f_672_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg___lam__3), 2, 1);
lean_closure_set(v___f_672_, 0, v___f_671_);
v___x_680_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0, &l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_Trie_starChild_x3f___redArg___closed__0);
switch(lean_ptr_tag(v_c_665_))
{
case 2:
{
lean_object* v___x_700_; 
v___x_700_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_665_);
v_val_682_ = v___x_700_;
goto v___jp_681_;
}
case 3:
{
lean_object* v___x_701_; 
v___x_701_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_665_);
v_val_682_ = v___x_701_;
goto v___jp_681_;
}
default: 
{
v_val_682_ = v_c_665_;
goto v___jp_681_;
}
}
v___jp_673_:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(v_inst_660_, v_key_661_, v_push_658_, v_todo_659_, v_val_674_, v_result_666_);
v___x_676_ = lean_apply_4(v_toBind_667_, lean_box(0), lean_box(0), v___x_675_, v___f_672_);
return v___x_676_;
}
v___jp_677_:
{
lean_object* v___x_678_; lean_object* v___x_679_; 
v___x_678_ = lean_apply_2(v_toPure_662_, lean_box(0), v_result_666_);
v___x_679_ = lean_apply_4(v_toBind_667_, lean_box(0), lean_box(0), v___x_678_, v___f_672_);
return v___x_679_;
}
v___jp_681_:
{
switch(lean_ptr_tag(v_val_682_))
{
case 0:
{
lean_object* v_key_683_; lean_object* v_child_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v_key_683_ = lean_ctor_get(v_val_682_, 0);
lean_inc(v_key_683_);
v_child_684_ = lean_ctor_get(v_val_682_, 1);
lean_inc_ref(v_child_684_);
lean_dec_ref_known(v_val_682_, 2);
v___x_685_ = lean_box(0);
v___x_686_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_683_, v___x_685_);
lean_dec(v_key_683_);
if (v___x_686_ == 0)
{
lean_dec_ref(v_child_684_);
lean_dec(v_key_661_);
lean_dec_ref(v_inst_660_);
lean_dec_ref(v_todo_659_);
lean_dec_ref(v_push_658_);
goto v___jp_677_;
}
else
{
lean_dec(v_toPure_662_);
v_val_674_ = v_child_684_;
goto v___jp_673_;
}
}
case 1:
{
lean_object* v_children_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v_children_687_ = lean_ctor_get(v_val_682_, 1);
lean_inc_ref(v_children_687_);
lean_dec_ref_known(v_val_682_, 2);
v___x_688_ = lean_unsigned_to_nat(0u);
v___x_689_ = lean_array_get_size(v_children_687_);
v___x_690_ = lean_nat_dec_lt(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
lean_dec_ref(v_children_687_);
lean_dec(v_key_661_);
lean_dec_ref(v_inst_660_);
lean_dec_ref(v_todo_659_);
lean_dec_ref(v_push_658_);
goto v___jp_677_;
}
else
{
lean_object* v___x_691_; lean_object* v_fst_692_; lean_object* v_snd_693_; lean_object* v___x_694_; uint8_t v___x_695_; 
v___x_691_ = lean_array_fget(v_children_687_, v___x_688_);
lean_dec_ref(v_children_687_);
v_fst_692_ = lean_ctor_get(v___x_691_, 0);
lean_inc(v_fst_692_);
v_snd_693_ = lean_ctor_get(v___x_691_, 1);
lean_inc(v_snd_693_);
lean_dec(v___x_691_);
v___x_694_ = lean_box(0);
v___x_695_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_692_, v___x_694_);
lean_dec(v_fst_692_);
if (v___x_695_ == 0)
{
lean_dec(v_snd_693_);
lean_dec(v_key_661_);
lean_dec_ref(v_inst_660_);
lean_dec_ref(v_todo_659_);
lean_dec_ref(v_push_658_);
goto v___jp_677_;
}
else
{
lean_dec(v_toPure_662_);
v_val_674_ = v_snd_693_;
goto v___jp_673_;
}
}
}
case 4:
{
lean_object* v_children_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v_children_696_ = lean_ctor_get(v_val_682_, 1);
lean_inc_ref(v_children_696_);
lean_dec_ref_known(v_val_682_, 2);
v___x_697_ = lean_box(0);
v___x_698_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___x_680_, v_children_696_, v___x_697_);
if (!lean_is_scalar(v___x_698_))
{
lean_object* v_val_699_; 
lean_dec(v_toPure_662_);
v_val_699_ = lean_ctor_get(v___x_698_, 0);
lean_inc(v_val_699_);
lean_dec_ref_known(v___x_698_, 1);
v_val_674_ = v_val_699_;
goto v___jp_673_;
}
else
{
lean_dec(v_key_661_);
lean_dec_ref(v_inst_660_);
lean_dec_ref(v_todo_659_);
lean_dec_ref(v_push_658_);
goto v___jp_677_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop(lean_object* v_m_702_, lean_object* v_00_u03b2_703_, lean_object* v_00_u03b1_704_, lean_object* v_inst_705_, lean_object* v_key_706_, lean_object* v_push_707_, lean_object* v_todo_708_, lean_object* v_c_709_, lean_object* v_result_710_){
_start:
{
lean_object* v___x_711_; 
v___x_711_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___redArg(v_inst_705_, v_key_706_, v_push_707_, v_todo_708_, v_c_709_, v_result_710_);
return v___x_711_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg(lean_object* v_t_712_){
_start:
{
lean_object* v_val_714_; 
switch(lean_ptr_tag(v_t_712_))
{
case 2:
{
lean_object* v___x_733_; 
v___x_733_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_712_);
v_val_714_ = v___x_733_;
goto v___jp_713_;
}
case 3:
{
lean_object* v___x_734_; 
v___x_734_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_712_);
v_val_714_ = v___x_734_;
goto v___jp_713_;
}
default: 
{
v_val_714_ = v_t_712_;
goto v___jp_713_;
}
}
v___jp_713_:
{
switch(lean_ptr_tag(v_val_714_))
{
case 0:
{
uint8_t v___x_715_; 
lean_dec_ref_known(v_val_714_, 2);
v___x_715_ = 0;
return v___x_715_;
}
case 1:
{
lean_object* v_vs_716_; lean_object* v_children_717_; lean_object* v___x_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
v_vs_716_ = lean_ctor_get(v_val_714_, 0);
lean_inc_ref(v_vs_716_);
v_children_717_ = lean_ctor_get(v_val_714_, 1);
lean_inc_ref(v_children_717_);
lean_dec_ref_known(v_val_714_, 2);
v___x_718_ = lean_array_get_size(v_vs_716_);
lean_dec_ref(v_vs_716_);
v___x_719_ = lean_unsigned_to_nat(0u);
v___x_720_ = lean_nat_dec_eq(v___x_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_dec_ref(v_children_717_);
return v___x_720_;
}
else
{
lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_721_ = lean_array_get_size(v_children_717_);
lean_dec_ref(v_children_717_);
v___x_722_ = lean_nat_dec_eq(v___x_721_, v___x_719_);
return v___x_722_;
}
}
case 4:
{
lean_object* v_vs_723_; lean_object* v_children_724_; lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v_vs_723_ = lean_ctor_get(v_val_714_, 0);
lean_inc_ref(v_vs_723_);
v_children_724_ = lean_ctor_get(v_val_714_, 1);
lean_inc_ref(v_children_724_);
lean_dec_ref_known(v_val_714_, 2);
v___x_725_ = lean_array_get_size(v_vs_723_);
lean_dec_ref(v_vs_723_);
v___x_726_ = lean_unsigned_to_nat(0u);
v___x_727_ = lean_nat_dec_eq(v___x_725_, v___x_726_);
if (v___x_727_ == 0)
{
lean_dec_ref(v_children_724_);
return v___x_727_;
}
else
{
lean_object* v_base_728_; lean_object* v_updates_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v_base_728_ = lean_ctor_get(v_children_724_, 0);
lean_inc_ref(v_base_728_);
v_updates_729_ = lean_ctor_get(v_children_724_, 1);
lean_inc(v_updates_729_);
lean_dec_ref(v_children_724_);
v___x_730_ = lean_array_get_size(v_base_728_);
lean_dec_ref(v_base_728_);
v___x_731_ = lean_nat_dec_eq(v___x_730_, v___x_726_);
if (v___x_731_ == 0)
{
lean_dec(v_updates_729_);
return v___x_731_;
}
else
{
if (!lean_is_scalar(v_updates_729_))
{
uint8_t v___x_732_; 
lean_dec_ref_known(v_updates_729_, 5);
v___x_732_ = 0;
return v___x_732_;
}
else
{
return v___x_731_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg___boxed(lean_object* v_t_735_){
_start:
{
uint8_t v_res_736_; lean_object* v_r_737_; 
v_res_736_ = l_Lean_Meta_DiscrTree_Trie_isEmptyNode___redArg(v_t_735_);
v_r_737_ = lean_box(v_res_736_);
return v_r_737_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isEmptyNode(lean_object* v_00_u03b1_738_, lean_object* v_t_739_){
_start:
{
lean_object* v_val_741_; 
switch(lean_ptr_tag(v_t_739_))
{
case 2:
{
lean_object* v___x_760_; 
v___x_760_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_739_);
v_val_741_ = v___x_760_;
goto v___jp_740_;
}
case 3:
{
lean_object* v___x_761_; 
v___x_761_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_739_);
v_val_741_ = v___x_761_;
goto v___jp_740_;
}
default: 
{
v_val_741_ = v_t_739_;
goto v___jp_740_;
}
}
v___jp_740_:
{
switch(lean_ptr_tag(v_val_741_))
{
case 0:
{
uint8_t v___x_742_; 
lean_dec_ref_known(v_val_741_, 2);
v___x_742_ = 0;
return v___x_742_;
}
case 1:
{
lean_object* v_vs_743_; lean_object* v_children_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_vs_743_ = lean_ctor_get(v_val_741_, 0);
lean_inc_ref(v_vs_743_);
v_children_744_ = lean_ctor_get(v_val_741_, 1);
lean_inc_ref(v_children_744_);
lean_dec_ref_known(v_val_741_, 2);
v___x_745_ = lean_array_get_size(v_vs_743_);
lean_dec_ref(v_vs_743_);
v___x_746_ = lean_unsigned_to_nat(0u);
v___x_747_ = lean_nat_dec_eq(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_dec_ref(v_children_744_);
return v___x_747_;
}
else
{
lean_object* v___x_748_; uint8_t v___x_749_; 
v___x_748_ = lean_array_get_size(v_children_744_);
lean_dec_ref(v_children_744_);
v___x_749_ = lean_nat_dec_eq(v___x_748_, v___x_746_);
return v___x_749_;
}
}
case 4:
{
lean_object* v_vs_750_; lean_object* v_children_751_; lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v_vs_750_ = lean_ctor_get(v_val_741_, 0);
lean_inc_ref(v_vs_750_);
v_children_751_ = lean_ctor_get(v_val_741_, 1);
lean_inc_ref(v_children_751_);
lean_dec_ref_known(v_val_741_, 2);
v___x_752_ = lean_array_get_size(v_vs_750_);
lean_dec_ref(v_vs_750_);
v___x_753_ = lean_unsigned_to_nat(0u);
v___x_754_ = lean_nat_dec_eq(v___x_752_, v___x_753_);
if (v___x_754_ == 0)
{
lean_dec_ref(v_children_751_);
return v___x_754_;
}
else
{
lean_object* v_base_755_; lean_object* v_updates_756_; lean_object* v___x_757_; uint8_t v___x_758_; 
v_base_755_ = lean_ctor_get(v_children_751_, 0);
lean_inc_ref(v_base_755_);
v_updates_756_ = lean_ctor_get(v_children_751_, 1);
lean_inc(v_updates_756_);
lean_dec_ref(v_children_751_);
v___x_757_ = lean_array_get_size(v_base_755_);
lean_dec_ref(v_base_755_);
v___x_758_ = lean_nat_dec_eq(v___x_757_, v___x_753_);
if (v___x_758_ == 0)
{
lean_dec(v_updates_756_);
return v___x_758_;
}
else
{
if (!lean_is_scalar(v_updates_756_))
{
uint8_t v___x_759_; 
lean_dec_ref_known(v_updates_756_, 5);
v___x_759_ = 0;
return v___x_759_;
}
else
{
return v___x_758_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isEmptyNode___boxed(lean_object* v_00_u03b1_762_, lean_object* v_t_763_){
_start:
{
uint8_t v_res_764_; lean_object* v_r_765_; 
v_res_764_ = l_Lean_Meta_DiscrTree_Trie_isEmptyNode(v_00_u03b1_762_, v_t_763_);
v_r_765_ = lean_box(v_res_764_);
return v_r_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__3(lean_object* v_f_766_, lean_object* v_initialKeys_767_, lean_object* v_s_768_, lean_object* v_v_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = lean_apply_3(v_f_766_, v_s_768_, v_initialKeys_767_, v_v_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__1(lean_object* v___f_771_, lean_object* v_s_772_, lean_object* v_x_773_){
_start:
{
lean_object* v_fst_774_; lean_object* v_snd_775_; lean_object* v___x_776_; 
v_fst_774_ = lean_ctor_get(v_x_773_, 0);
lean_inc(v_fst_774_);
v_snd_775_ = lean_ctor_get(v_x_773_, 1);
lean_inc(v_snd_775_);
lean_dec_ref(v_x_773_);
v___x_776_ = lean_apply_3(v___f_771_, v_s_772_, v_fst_774_, v_snd_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__2(lean_object* v___f_777_, lean_object* v_toApplicative_778_, lean_object* v_inst_779_, lean_object* v___f_780_, lean_object* v_t_781_, lean_object* v_s_782_){
_start:
{
lean_object* v_val_784_; 
switch(lean_ptr_tag(v_t_781_))
{
case 2:
{
lean_object* v___x_799_; 
v___x_799_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_781_);
v_val_784_ = v___x_799_;
goto v___jp_783_;
}
case 3:
{
lean_object* v___x_800_; 
v___x_800_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_781_);
v_val_784_ = v___x_800_;
goto v___jp_783_;
}
default: 
{
v_val_784_ = v_t_781_;
goto v___jp_783_;
}
}
v___jp_783_:
{
switch(lean_ptr_tag(v_val_784_))
{
case 0:
{
lean_object* v_key_785_; lean_object* v_child_786_; lean_object* v___x_787_; 
lean_dec(v___f_780_);
lean_dec_ref(v_inst_779_);
lean_dec_ref(v_toApplicative_778_);
v_key_785_ = lean_ctor_get(v_val_784_, 0);
lean_inc(v_key_785_);
v_child_786_ = lean_ctor_get(v_val_784_, 1);
lean_inc_ref(v_child_786_);
lean_dec_ref_known(v_val_784_, 2);
v___x_787_ = lean_apply_3(v___f_777_, v_s_782_, v_key_785_, v_child_786_);
return v___x_787_;
}
case 1:
{
lean_object* v_children_788_; lean_object* v_toPure_789_; lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; 
lean_dec(v___f_777_);
v_children_788_ = lean_ctor_get(v_val_784_, 1);
lean_inc_ref(v_children_788_);
lean_dec_ref_known(v_val_784_, 2);
v_toPure_789_ = lean_ctor_get(v_toApplicative_778_, 1);
lean_inc(v_toPure_789_);
lean_dec_ref(v_toApplicative_778_);
v___x_790_ = lean_unsigned_to_nat(0u);
v___x_791_ = lean_array_get_size(v_children_788_);
v___x_792_ = lean_nat_dec_lt(v___x_790_, v___x_791_);
if (v___x_792_ == 0)
{
lean_object* v___x_793_; 
lean_dec_ref(v_children_788_);
lean_dec(v___f_780_);
lean_dec_ref(v_inst_779_);
v___x_793_ = lean_apply_2(v_toPure_789_, lean_box(0), v_s_782_);
return v___x_793_;
}
else
{
size_t v___x_794_; size_t v___x_795_; lean_object* v___x_796_; 
lean_dec(v_toPure_789_);
v___x_794_ = ((size_t)0ULL);
v___x_795_ = lean_usize_of_nat(v___x_791_);
v___x_796_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_779_, v___f_780_, v_children_788_, v___x_794_, v___x_795_, v_s_782_);
return v___x_796_;
}
}
case 4:
{
lean_object* v_children_797_; lean_object* v___x_798_; 
lean_dec(v___f_780_);
lean_dec_ref(v_toApplicative_778_);
v_children_797_ = lean_ctor_get(v_val_784_, 1);
lean_inc_ref(v_children_797_);
lean_dec_ref_known(v_val_784_, 2);
v___x_798_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(v_inst_779_, v___f_777_, v_s_782_, v_children_797_);
return v___x_798_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg(lean_object* v_inst_801_, lean_object* v_initialKeys_802_, lean_object* v_f_803_, lean_object* v_init_804_, lean_object* v_t_805_){
_start:
{
if (lean_ptr_tag(v_t_805_) == 3)
{
lean_object* v_keys_806_; lean_object* v_i_807_; lean_object* v_v_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
lean_dec_ref(v_inst_801_);
v_keys_806_ = lean_ctor_get(v_t_805_, 0);
lean_inc_ref(v_keys_806_);
v_i_807_ = lean_ctor_get(v_t_805_, 1);
lean_inc(v_i_807_);
v_v_808_ = lean_ctor_get(v_t_805_, 2);
lean_inc(v_v_808_);
lean_dec_ref_known(v_t_805_, 3);
v___x_809_ = lean_array_get_size(v_keys_806_);
v___x_810_ = l_Array_extract___redArg(v_keys_806_, v_i_807_, v___x_809_);
lean_dec_ref(v_keys_806_);
v___x_811_ = l_Array_append___redArg(v_initialKeys_802_, v___x_810_);
lean_dec_ref(v___x_810_);
v___x_812_ = lean_apply_3(v_f_803_, v_init_804_, v___x_811_, v_v_808_);
return v___x_812_;
}
else
{
lean_object* v_toApplicative_813_; lean_object* v_toBind_814_; lean_object* v___f_815_; lean_object* v___f_816_; lean_object* v___f_817_; lean_object* v___f_818_; lean_object* v___y_820_; lean_object* v_val_832_; 
v_toApplicative_813_ = lean_ctor_get(v_inst_801_, 0);
v_toBind_814_ = lean_ctor_get(v_inst_801_, 1);
lean_inc(v_toBind_814_);
lean_inc(v_f_803_);
lean_inc_ref_n(v_inst_801_, 2);
lean_inc_ref(v_initialKeys_802_);
v___f_815_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__0), 6, 3);
lean_closure_set(v___f_815_, 0, v_initialKeys_802_);
lean_closure_set(v___f_815_, 1, v_inst_801_);
lean_closure_set(v___f_815_, 2, v_f_803_);
lean_inc_ref(v___f_815_);
v___f_816_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__1), 3, 1);
lean_closure_set(v___f_816_, 0, v___f_815_);
lean_inc_ref(v_t_805_);
lean_inc_ref(v_toApplicative_813_);
v___f_817_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__2), 6, 5);
lean_closure_set(v___f_817_, 0, v___f_815_);
lean_closure_set(v___f_817_, 1, v_toApplicative_813_);
lean_closure_set(v___f_817_, 2, v_inst_801_);
lean_closure_set(v___f_817_, 3, v___f_816_);
lean_closure_set(v___f_817_, 4, v_t_805_);
v___f_818_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__3), 4, 2);
lean_closure_set(v___f_818_, 0, v_f_803_);
lean_closure_set(v___f_818_, 1, v_initialKeys_802_);
switch(lean_ptr_tag(v_t_805_))
{
case 2:
{
lean_object* v___x_835_; 
v___x_835_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_805_);
v_val_832_ = v___x_835_;
goto v___jp_831_;
}
case 3:
{
lean_object* v___x_836_; 
v___x_836_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_805_);
v_val_832_ = v___x_836_;
goto v___jp_831_;
}
default: 
{
v_val_832_ = v_t_805_;
goto v___jp_831_;
}
}
v___jp_819_:
{
lean_object* v_toPure_821_; lean_object* v___x_822_; lean_object* v___x_823_; uint8_t v___x_824_; 
v_toPure_821_ = lean_ctor_get(v_toApplicative_813_, 1);
v___x_822_ = lean_unsigned_to_nat(0u);
v___x_823_ = lean_array_get_size(v___y_820_);
v___x_824_ = lean_nat_dec_lt(v___x_822_, v___x_823_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; lean_object* v___x_826_; 
lean_inc(v_toPure_821_);
lean_dec_ref(v___y_820_);
lean_dec_ref(v___f_818_);
lean_dec_ref(v_inst_801_);
v___x_825_ = lean_apply_2(v_toPure_821_, lean_box(0), v_init_804_);
v___x_826_ = lean_apply_4(v_toBind_814_, lean_box(0), lean_box(0), v___x_825_, v___f_817_);
return v___x_826_;
}
else
{
size_t v___x_827_; size_t v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_827_ = ((size_t)0ULL);
v___x_828_ = lean_usize_of_nat(v___x_823_);
v___x_829_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_801_, v___f_818_, v___y_820_, v___x_827_, v___x_828_, v_init_804_);
v___x_830_ = lean_apply_4(v_toBind_814_, lean_box(0), lean_box(0), v___x_829_, v___f_817_);
return v___x_830_;
}
}
v___jp_831_:
{
if (lean_ptr_tag(v_val_832_) == 0)
{
lean_object* v___x_833_; 
lean_dec_ref_known(v_val_832_, 2);
v___x_833_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_820_ = v___x_833_;
goto v___jp_819_;
}
else
{
lean_object* v_vs_834_; 
v_vs_834_ = lean_ctor_get(v_val_832_, 0);
lean_inc_ref(v_vs_834_);
lean_dec_ref(v_val_832_);
v___y_820_ = v_vs_834_;
goto v___jp_819_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM___redArg___lam__0(lean_object* v_initialKeys_837_, lean_object* v_inst_838_, lean_object* v_f_839_, lean_object* v_s_840_, lean_object* v_k_841_, lean_object* v_c_842_){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = lean_array_push(v_initialKeys_837_, v_k_841_);
v___x_844_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v_inst_838_, v___x_843_, v_f_839_, v_s_840_, v_c_842_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldM(lean_object* v_m_845_, lean_object* v_00_u03c3_846_, lean_object* v_00_u03b1_847_, lean_object* v_inst_848_, lean_object* v_initialKeys_849_, lean_object* v_f_850_, lean_object* v_init_851_, lean_object* v_t_852_){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v_inst_848_, v_initialKeys_849_, v_f_850_, v_init_851_, v_t_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg___lam__0(lean_object* v_f_854_, lean_object* v_s_855_, lean_object* v_k_856_, lean_object* v_a_857_){
_start:
{
lean_object* v___x_858_; 
v___x_858_ = lean_apply_3(v_f_854_, v_s_855_, v_k_856_, v_a_857_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold___redArg(lean_object* v_initialKeys_878_, lean_object* v_f_879_, lean_object* v_init_880_, lean_object* v_t_881_){
_start:
{
lean_object* v___f_882_; lean_object* v___x_883_; lean_object* v___x_884_; 
v___f_882_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_882_, 0, v_f_879_);
v___x_883_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_884_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_883_, v_initialKeys_878_, v___f_882_, v_init_880_, v_t_881_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_fold(lean_object* v_00_u03c3_885_, lean_object* v_00_u03b1_886_, lean_object* v_initialKeys_887_, lean_object* v_f_888_, lean_object* v_init_889_, lean_object* v_t_890_){
_start:
{
lean_object* v___f_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v___f_891_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_891_, 0, v_f_888_);
v___x_892_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_893_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_892_, v_initialKeys_887_, v___f_891_, v_init_889_, v_t_890_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__0(lean_object* v_inst_894_, lean_object* v_f_895_, lean_object* v_s_896_, lean_object* v_x_897_){
_start:
{
lean_object* v_snd_898_; lean_object* v___x_899_; 
v_snd_898_ = lean_ctor_get(v_x_897_, 1);
lean_inc(v_snd_898_);
lean_dec_ref(v_x_897_);
v___x_899_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_894_, v_f_895_, v_s_896_, v_snd_898_);
return v___x_899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1___boxed(lean_object* v_inst_900_, lean_object* v_f_901_, lean_object* v_s_902_, lean_object* v_x_903_, lean_object* v_c_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1(v_inst_900_, v_f_901_, v_s_902_, v_x_903_, v_c_904_);
lean_dec(v_x_903_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__2(lean_object* v_inst_906_, lean_object* v_f_907_, lean_object* v_toApplicative_908_, lean_object* v___f_909_, lean_object* v___f_910_, lean_object* v_t_911_, lean_object* v_s_912_){
_start:
{
lean_object* v_val_914_; 
switch(lean_ptr_tag(v_t_911_))
{
case 2:
{
lean_object* v___x_928_; 
v___x_928_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_911_);
v_val_914_ = v___x_928_;
goto v___jp_913_;
}
case 3:
{
lean_object* v___x_929_; 
v___x_929_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_911_);
v_val_914_ = v___x_929_;
goto v___jp_913_;
}
default: 
{
v_val_914_ = v_t_911_;
goto v___jp_913_;
}
}
v___jp_913_:
{
switch(lean_ptr_tag(v_val_914_))
{
case 0:
{
lean_object* v_child_915_; lean_object* v___x_916_; 
lean_dec(v___f_910_);
lean_dec(v___f_909_);
lean_dec_ref(v_toApplicative_908_);
v_child_915_ = lean_ctor_get(v_val_914_, 1);
lean_inc_ref(v_child_915_);
lean_dec_ref_known(v_val_914_, 2);
v___x_916_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_906_, v_f_907_, v_s_912_, v_child_915_);
return v___x_916_;
}
case 1:
{
lean_object* v_children_917_; lean_object* v_toPure_918_; lean_object* v___x_919_; lean_object* v___x_920_; uint8_t v___x_921_; 
lean_dec(v___f_910_);
lean_dec(v_f_907_);
v_children_917_ = lean_ctor_get(v_val_914_, 1);
lean_inc_ref(v_children_917_);
lean_dec_ref_known(v_val_914_, 2);
v_toPure_918_ = lean_ctor_get(v_toApplicative_908_, 1);
lean_inc(v_toPure_918_);
lean_dec_ref(v_toApplicative_908_);
v___x_919_ = lean_unsigned_to_nat(0u);
v___x_920_ = lean_array_get_size(v_children_917_);
v___x_921_ = lean_nat_dec_lt(v___x_919_, v___x_920_);
if (v___x_921_ == 0)
{
lean_object* v___x_922_; 
lean_dec_ref(v_children_917_);
lean_dec(v___f_909_);
lean_dec_ref(v_inst_906_);
v___x_922_ = lean_apply_2(v_toPure_918_, lean_box(0), v_s_912_);
return v___x_922_;
}
else
{
size_t v___x_923_; size_t v___x_924_; lean_object* v___x_925_; 
lean_dec(v_toPure_918_);
v___x_923_ = ((size_t)0ULL);
v___x_924_ = lean_usize_of_nat(v___x_920_);
v___x_925_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_906_, v___f_909_, v_children_917_, v___x_923_, v___x_924_, v_s_912_);
return v___x_925_;
}
}
case 4:
{
lean_object* v_children_926_; lean_object* v___x_927_; 
lean_dec(v___f_909_);
lean_dec_ref(v_toApplicative_908_);
lean_dec(v_f_907_);
v_children_926_ = lean_ctor_get(v_val_914_, 1);
lean_inc_ref(v_children_926_);
lean_dec_ref_known(v_val_914_, 2);
v___x_927_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(v_inst_906_, v___f_910_, v_s_912_, v_children_926_);
return v___x_927_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(lean_object* v_inst_930_, lean_object* v_f_931_, lean_object* v_init_932_, lean_object* v_t_933_){
_start:
{
if (lean_ptr_tag(v_t_933_) == 3)
{
lean_object* v_v_934_; lean_object* v___x_935_; 
lean_dec_ref(v_inst_930_);
v_v_934_ = lean_ctor_get(v_t_933_, 2);
lean_inc(v_v_934_);
lean_dec_ref_known(v_t_933_, 3);
v___x_935_ = lean_apply_2(v_f_931_, v_init_932_, v_v_934_);
return v___x_935_;
}
else
{
lean_object* v_toApplicative_936_; lean_object* v_toBind_937_; lean_object* v___f_938_; lean_object* v___f_939_; lean_object* v___f_940_; lean_object* v___y_942_; lean_object* v_val_954_; 
v_toApplicative_936_ = lean_ctor_get(v_inst_930_, 0);
v_toBind_937_ = lean_ctor_get(v_inst_930_, 1);
lean_inc(v_toBind_937_);
lean_inc_n(v_f_931_, 3);
lean_inc_ref_n(v_inst_930_, 3);
v___f_938_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_938_, 0, v_inst_930_);
lean_closure_set(v___f_938_, 1, v_f_931_);
v___f_939_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_939_, 0, v_inst_930_);
lean_closure_set(v___f_939_, 1, v_f_931_);
lean_inc_ref(v_t_933_);
lean_inc_ref(v_toApplicative_936_);
v___f_940_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__2), 7, 6);
lean_closure_set(v___f_940_, 0, v_inst_930_);
lean_closure_set(v___f_940_, 1, v_f_931_);
lean_closure_set(v___f_940_, 2, v_toApplicative_936_);
lean_closure_set(v___f_940_, 3, v___f_938_);
lean_closure_set(v___f_940_, 4, v___f_939_);
lean_closure_set(v___f_940_, 5, v_t_933_);
switch(lean_ptr_tag(v_t_933_))
{
case 2:
{
lean_object* v___x_957_; 
v___x_957_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_933_);
v_val_954_ = v___x_957_;
goto v___jp_953_;
}
case 3:
{
lean_object* v___x_958_; 
v___x_958_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_933_);
v_val_954_ = v___x_958_;
goto v___jp_953_;
}
default: 
{
v_val_954_ = v_t_933_;
goto v___jp_953_;
}
}
v___jp_941_:
{
lean_object* v_toPure_943_; lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v_toPure_943_ = lean_ctor_get(v_toApplicative_936_, 1);
v___x_944_ = lean_unsigned_to_nat(0u);
v___x_945_ = lean_array_get_size(v___y_942_);
v___x_946_ = lean_nat_dec_lt(v___x_944_, v___x_945_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; 
lean_inc(v_toPure_943_);
lean_dec_ref(v___y_942_);
lean_dec(v_f_931_);
lean_dec_ref(v_inst_930_);
v___x_947_ = lean_apply_2(v_toPure_943_, lean_box(0), v_init_932_);
v___x_948_ = lean_apply_4(v_toBind_937_, lean_box(0), lean_box(0), v___x_947_, v___f_940_);
return v___x_948_;
}
else
{
size_t v___x_949_; size_t v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_949_ = ((size_t)0ULL);
v___x_950_ = lean_usize_of_nat(v___x_945_);
v___x_951_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_930_, v_f_931_, v___y_942_, v___x_949_, v___x_950_, v_init_932_);
v___x_952_ = lean_apply_4(v_toBind_937_, lean_box(0), lean_box(0), v___x_951_, v___f_940_);
return v___x_952_;
}
}
v___jp_953_:
{
if (lean_ptr_tag(v_val_954_) == 0)
{
lean_object* v___x_955_; 
lean_dec_ref_known(v_val_954_, 2);
v___x_955_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_942_ = v___x_955_;
goto v___jp_941_;
}
else
{
lean_object* v_vs_956_; 
v_vs_956_ = lean_ctor_get(v_val_954_, 0);
lean_inc_ref(v_vs_956_);
lean_dec_ref(v_val_954_);
v___y_942_ = v_vs_956_;
goto v___jp_941_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg___lam__1(lean_object* v_inst_959_, lean_object* v_f_960_, lean_object* v_s_961_, lean_object* v_x_962_, lean_object* v_c_963_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_959_, v_f_960_, v_s_961_, v_c_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValuesM(lean_object* v_m_965_, lean_object* v_00_u03c3_966_, lean_object* v_00_u03b1_967_, lean_object* v_inst_968_, lean_object* v_f_969_, lean_object* v_init_970_, lean_object* v_t_971_){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_968_, v_f_969_, v_init_970_, v_t_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0(lean_object* v_f_973_, lean_object* v_x1_974_, lean_object* v_x2_975_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = lean_apply_2(v_f_973_, v_x1_974_, v_x2_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues___redArg(lean_object* v_f_977_, lean_object* v_init_978_, lean_object* v_t_979_){
_start:
{
lean_object* v___f_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___f_980_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_980_, 0, v_f_977_);
v___x_981_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_982_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_981_, v___f_980_, v_init_978_, v_t_979_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_foldValues(lean_object* v_00_u03c3_983_, lean_object* v_00_u03b1_984_, lean_object* v_f_985_, lean_object* v_init_986_, lean_object* v_t_987_){
_start:
{
lean_object* v___f_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___f_988_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_988_, 0, v_f_985_);
v___x_989_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___x_990_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_989_, v___f_988_, v_init_986_, v_t_987_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___redArg(lean_object* v___x_991_, lean_object* v_k_992_, lean_object* v_range_993_, lean_object* v_b_994_, lean_object* v_i_995_){
_start:
{
lean_object* v_stop_996_; lean_object* v_step_997_; uint8_t v___x_998_; 
v_stop_996_ = lean_ctor_get(v_range_993_, 1);
v_step_997_ = lean_ctor_get(v_range_993_, 2);
v___x_998_ = lean_nat_dec_lt(v_i_995_, v_stop_996_);
if (v___x_998_ == 0)
{
lean_dec(v_i_995_);
return v_b_994_;
}
else
{
lean_object* v___x_999_; lean_object* v_fst_1000_; lean_object* v_snd_1001_; lean_object* v_fst_1002_; lean_object* v_snd_1003_; lean_object* v___x_1005_; uint8_t v_isShared_1006_; uint8_t v_isSharedCheck_1024_; 
v___x_999_ = lean_array_fget_borrowed(v___x_991_, v_i_995_);
v_fst_1000_ = lean_ctor_get(v___x_999_, 0);
v_snd_1001_ = lean_ctor_get(v___x_999_, 1);
v_fst_1002_ = lean_ctor_get(v_b_994_, 0);
v_snd_1003_ = lean_ctor_get(v_b_994_, 1);
v_isSharedCheck_1024_ = !lean_is_exclusive(v_b_994_);
if (v_isSharedCheck_1024_ == 0)
{
v___x_1005_ = v_b_994_;
v_isShared_1006_ = v_isSharedCheck_1024_;
goto v_resetjp_1004_;
}
else
{
lean_inc(v_snd_1003_);
lean_inc(v_fst_1002_);
lean_dec(v_b_994_);
v___x_1005_ = lean_box(0);
v_isShared_1006_ = v_isSharedCheck_1024_;
goto v_resetjp_1004_;
}
v_resetjp_1004_:
{
uint8_t v___x_1007_; 
v___x_1007_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_992_, v_fst_1000_);
if (v___x_1007_ == 0)
{
lean_object* v___x_1008_; lean_object* v_i_1009_; uint8_t v___x_1010_; 
lean_dec(v_fst_1002_);
v___x_1008_ = lean_unsigned_to_nat(1u);
v_i_1009_ = lean_nat_add(v_i_995_, v___x_1008_);
v___x_1010_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_992_, v_fst_1000_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1014_; 
lean_inc(v_snd_1001_);
v___x_1011_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_snd_1001_);
v___x_1012_ = lean_nat_add(v_snd_1003_, v___x_1011_);
lean_dec(v___x_1011_);
lean_dec(v_snd_1003_);
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 1, v___x_1012_);
lean_ctor_set(v___x_1005_, 0, v_i_1009_);
v___x_1014_ = v___x_1005_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_i_1009_);
lean_ctor_set(v_reuseFailAlloc_1017_, 1, v___x_1012_);
v___x_1014_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
lean_object* v___x_1015_; 
v___x_1015_ = lean_nat_add(v_i_995_, v_step_997_);
lean_dec(v_i_995_);
v_b_994_ = v___x_1014_;
v_i_995_ = v___x_1015_;
goto _start;
}
}
else
{
lean_object* v___x_1019_; 
lean_dec(v_i_995_);
if (v_isShared_1006_ == 0)
{
lean_ctor_set(v___x_1005_, 0, v_i_1009_);
v___x_1019_ = v___x_1005_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v_i_1009_);
lean_ctor_set(v_reuseFailAlloc_1020_, 1, v_snd_1003_);
v___x_1019_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
return v___x_1019_;
}
}
}
else
{
lean_object* v___x_1022_; 
lean_dec(v_i_995_);
if (v_isShared_1006_ == 0)
{
v___x_1022_ = v___x_1005_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_fst_1002_);
lean_ctor_set(v_reuseFailAlloc_1023_, 1, v_snd_1003_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg(lean_object* v___x_1025_, lean_object* v_k_1026_, lean_object* v_range_1027_, lean_object* v_b_1028_, lean_object* v_i_1029_){
_start:
{
lean_object* v_stop_1030_; lean_object* v_step_1031_; uint8_t v___x_1032_; 
v_stop_1030_ = lean_ctor_get(v_range_1027_, 1);
v_step_1031_ = lean_ctor_get(v_range_1027_, 2);
v___x_1032_ = lean_nat_dec_lt(v_i_1029_, v_stop_1030_);
if (v___x_1032_ == 0)
{
return v_b_1028_;
}
else
{
lean_object* v___x_1033_; lean_object* v_fst_1034_; lean_object* v_snd_1035_; lean_object* v_fst_1036_; lean_object* v_snd_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1058_; 
v___x_1033_ = lean_array_fget_borrowed(v___x_1025_, v_i_1029_);
v_fst_1034_ = lean_ctor_get(v___x_1033_, 0);
v_snd_1035_ = lean_ctor_get(v___x_1033_, 1);
v_fst_1036_ = lean_ctor_get(v_b_1028_, 0);
v_snd_1037_ = lean_ctor_get(v_b_1028_, 1);
v_isSharedCheck_1058_ = !lean_is_exclusive(v_b_1028_);
if (v_isSharedCheck_1058_ == 0)
{
v___x_1039_ = v_b_1028_;
v_isShared_1040_ = v_isSharedCheck_1058_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_snd_1037_);
lean_inc(v_fst_1036_);
lean_dec(v_b_1028_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1058_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
uint8_t v___x_1041_; 
v___x_1041_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_1026_, v_fst_1034_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; lean_object* v_i_1043_; uint8_t v___x_1044_; 
lean_dec(v_fst_1036_);
v___x_1042_ = lean_unsigned_to_nat(1u);
v_i_1043_ = lean_nat_add(v_i_1029_, v___x_1042_);
v___x_1044_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_1026_, v_fst_1034_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1048_; 
lean_inc(v_snd_1035_);
v___x_1045_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_snd_1035_);
v___x_1046_ = lean_nat_add(v_snd_1037_, v___x_1045_);
lean_dec(v___x_1045_);
lean_dec(v_snd_1037_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 1, v___x_1046_);
lean_ctor_set(v___x_1039_, 0, v_i_1043_);
v___x_1048_ = v___x_1039_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1051_; 
v_reuseFailAlloc_1051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1051_, 0, v_i_1043_);
lean_ctor_set(v_reuseFailAlloc_1051_, 1, v___x_1046_);
v___x_1048_ = v_reuseFailAlloc_1051_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1049_ = lean_nat_add(v_i_1029_, v_step_1031_);
v___x_1050_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___redArg(v___x_1025_, v_k_1026_, v_range_1027_, v___x_1048_, v___x_1049_);
return v___x_1050_;
}
}
else
{
lean_object* v___x_1053_; 
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 0, v_i_1043_);
v___x_1053_ = v___x_1039_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_i_1043_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_snd_1037_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
return v___x_1053_;
}
}
}
else
{
lean_object* v___x_1056_; 
if (v_isShared_1040_ == 0)
{
v___x_1056_ = v___x_1039_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_fst_1036_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v_snd_1037_);
v___x_1056_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
return v___x_1056_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg(lean_object* v_cs_1059_, lean_object* v_init_1060_, lean_object* v_x_1061_){
_start:
{
if (!lean_is_scalar(v_x_1061_))
{
lean_object* v_k_1062_; lean_object* v_v_1063_; lean_object* v_l_1064_; lean_object* v_r_1065_; lean_object* v___x_1066_; lean_object* v_fst_1067_; lean_object* v_base_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v_fst_1073_; lean_object* v_snd_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1084_; 
v_k_1062_ = lean_ctor_get(v_x_1061_, 1);
lean_inc(v_k_1062_);
v_v_1063_ = lean_ctor_get(v_x_1061_, 2);
lean_inc(v_v_1063_);
v_l_1064_ = lean_ctor_get(v_x_1061_, 3);
lean_inc(v_l_1064_);
v_r_1065_ = lean_ctor_get(v_x_1061_, 4);
lean_inc(v_r_1065_);
lean_dec_ref_known(v_x_1061_, 5);
v___x_1066_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg(v_cs_1059_, v_init_1060_, v_l_1064_);
v_fst_1067_ = lean_ctor_get(v___x_1066_, 0);
lean_inc_n(v_fst_1067_, 2);
v_base_1068_ = lean_ctor_get(v_cs_1059_, 0);
v___x_1069_ = lean_array_get_size(v_base_1068_);
v___x_1070_ = lean_unsigned_to_nat(1u);
v___x_1071_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1071_, 0, v_fst_1067_);
lean_ctor_set(v___x_1071_, 1, v___x_1069_);
lean_ctor_set(v___x_1071_, 2, v___x_1070_);
v___x_1072_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg(v_base_1068_, v_k_1062_, v___x_1071_, v___x_1066_, v_fst_1067_);
lean_dec(v_fst_1067_);
lean_dec_ref_known(v___x_1071_, 3);
lean_dec(v_k_1062_);
v_fst_1073_ = lean_ctor_get(v___x_1072_, 0);
v_snd_1074_ = lean_ctor_get(v___x_1072_, 1);
v_isSharedCheck_1084_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1076_ = v___x_1072_;
v_isShared_1077_ = v_isSharedCheck_1084_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_snd_1074_);
lean_inc(v_fst_1073_);
lean_dec(v___x_1072_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1084_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1081_; 
v___x_1078_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_v_1063_);
v___x_1079_ = lean_nat_add(v_snd_1074_, v___x_1078_);
lean_dec(v___x_1078_);
lean_dec(v_snd_1074_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 1, v___x_1079_);
v___x_1081_ = v___x_1076_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v_fst_1073_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v___x_1079_);
v___x_1081_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
v_init_1060_ = v___x_1081_;
v_x_1061_ = v_r_1065_;
goto _start;
}
}
}
else
{
return v_init_1060_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___redArg(lean_object* v_cs_1085_, lean_object* v_init_1086_, lean_object* v_x_1087_){
_start:
{
if (!lean_is_scalar(v_x_1087_))
{
lean_object* v_k_1088_; lean_object* v_v_1089_; lean_object* v_l_1090_; lean_object* v_r_1091_; lean_object* v___x_1092_; lean_object* v_fst_1093_; lean_object* v_base_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v_fst_1099_; lean_object* v_snd_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1110_; 
v_k_1088_ = lean_ctor_get(v_x_1087_, 1);
lean_inc(v_k_1088_);
v_v_1089_ = lean_ctor_get(v_x_1087_, 2);
lean_inc(v_v_1089_);
v_l_1090_ = lean_ctor_get(v_x_1087_, 3);
lean_inc(v_l_1090_);
v_r_1091_ = lean_ctor_get(v_x_1087_, 4);
lean_inc(v_r_1091_);
lean_dec_ref_known(v_x_1087_, 5);
v___x_1092_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg(v_cs_1085_, v_init_1086_, v_l_1090_);
v_fst_1093_ = lean_ctor_get(v___x_1092_, 0);
lean_inc_n(v_fst_1093_, 2);
v_base_1094_ = lean_ctor_get(v_cs_1085_, 0);
v___x_1095_ = lean_array_get_size(v_base_1094_);
v___x_1096_ = lean_unsigned_to_nat(1u);
v___x_1097_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1097_, 0, v_fst_1093_);
lean_ctor_set(v___x_1097_, 1, v___x_1095_);
lean_ctor_set(v___x_1097_, 2, v___x_1096_);
v___x_1098_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg(v_base_1094_, v_k_1088_, v___x_1097_, v___x_1092_, v_fst_1093_);
lean_dec(v_fst_1093_);
lean_dec_ref_known(v___x_1097_, 3);
lean_dec(v_k_1088_);
v_fst_1099_ = lean_ctor_get(v___x_1098_, 0);
v_snd_1100_ = lean_ctor_get(v___x_1098_, 1);
v_isSharedCheck_1110_ = !lean_is_exclusive(v___x_1098_);
if (v_isSharedCheck_1110_ == 0)
{
v___x_1102_ = v___x_1098_;
v_isShared_1103_ = v_isSharedCheck_1110_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_snd_1100_);
lean_inc(v_fst_1099_);
lean_dec(v___x_1098_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1110_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1107_; 
v___x_1104_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_v_1089_);
v___x_1105_ = lean_nat_add(v_snd_1100_, v___x_1104_);
lean_dec(v___x_1104_);
lean_dec(v_snd_1100_);
if (v_isShared_1103_ == 0)
{
lean_ctor_set(v___x_1102_, 1, v___x_1105_);
v___x_1107_ = v___x_1102_;
goto v_reusejp_1106_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v_fst_1099_);
lean_ctor_set(v_reuseFailAlloc_1109_, 1, v___x_1105_);
v___x_1107_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1106_;
}
v_reusejp_1106_:
{
lean_object* v___x_1108_; 
v___x_1108_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg(v_cs_1085_, v___x_1107_, v_r_1091_);
return v___x_1108_;
}
}
}
else
{
return v_init_1086_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1___redArg(lean_object* v_init_1111_, lean_object* v_cs_1112_){
_start:
{
lean_object* v_base_1113_; lean_object* v_updates_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v_fst_1118_; lean_object* v_snd_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v_base_1113_ = lean_ctor_get(v_cs_1112_, 0);
lean_inc_ref(v_base_1113_);
v_updates_1114_ = lean_ctor_get(v_cs_1112_, 1);
lean_inc(v_updates_1114_);
v___x_1115_ = lean_unsigned_to_nat(0u);
v___x_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1116_, 0, v___x_1115_);
lean_ctor_set(v___x_1116_, 1, v_init_1111_);
v___x_1117_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___redArg(v_cs_1112_, v___x_1116_, v_updates_1114_);
lean_dec_ref(v_cs_1112_);
v_fst_1118_ = lean_ctor_get(v___x_1117_, 0);
lean_inc(v_fst_1118_);
v_snd_1119_ = lean_ctor_get(v___x_1117_, 1);
lean_inc(v_snd_1119_);
lean_dec_ref(v___x_1117_);
v___x_1120_ = lean_array_get_size(v_base_1113_);
v___x_1121_ = lean_nat_dec_lt(v_fst_1118_, v___x_1120_);
if (v___x_1121_ == 0)
{
lean_dec(v_fst_1118_);
lean_dec_ref(v_base_1113_);
return v_snd_1119_;
}
else
{
size_t v___x_1122_; size_t v___x_1123_; lean_object* v___x_1124_; 
v___x_1122_ = lean_usize_of_nat(v_fst_1118_);
lean_dec(v_fst_1118_);
v___x_1123_ = lean_usize_of_nat(v___x_1120_);
v___x_1124_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(v_base_1113_, v___x_1122_, v___x_1123_, v_snd_1119_);
lean_dec(v_snd_1119_);
lean_dec_ref(v_base_1113_);
return v___x_1124_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size___redArg(lean_object* v_t_1125_){
_start:
{
lean_object* v___y_1127_; lean_object* v_val_1128_; lean_object* v___y_1142_; lean_object* v_val_1147_; 
if (lean_ptr_tag(v_t_1125_) == 3)
{
lean_object* v___x_1150_; 
lean_dec_ref_known(v_t_1125_, 3);
v___x_1150_ = lean_unsigned_to_nat(1u);
return v___x_1150_;
}
else
{
switch(lean_ptr_tag(v_t_1125_))
{
case 2:
{
lean_object* v___x_1151_; 
lean_inc_ref(v_t_1125_);
v___x_1151_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1125_);
v_val_1147_ = v___x_1151_;
goto v___jp_1146_;
}
case 3:
{
lean_object* v___x_1152_; 
lean_inc_ref(v_t_1125_);
v___x_1152_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1125_);
v_val_1147_ = v___x_1152_;
goto v___jp_1146_;
}
default: 
{
lean_inc_ref(v_t_1125_);
v_val_1147_ = v_t_1125_;
goto v___jp_1146_;
}
}
}
v___jp_1126_:
{
switch(lean_ptr_tag(v_val_1128_))
{
case 0:
{
lean_object* v_child_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v_child_1129_ = lean_ctor_get(v_val_1128_, 1);
lean_inc_ref(v_child_1129_);
lean_dec_ref_known(v_val_1128_, 2);
v___x_1130_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_child_1129_);
v___x_1131_ = lean_nat_add(v___y_1127_, v___x_1130_);
lean_dec(v___x_1130_);
lean_dec(v___y_1127_);
return v___x_1131_;
}
case 1:
{
lean_object* v_children_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v_children_1132_ = lean_ctor_get(v_val_1128_, 1);
lean_inc_ref(v_children_1132_);
lean_dec_ref_known(v_val_1128_, 2);
v___x_1133_ = lean_unsigned_to_nat(0u);
v___x_1134_ = lean_array_get_size(v_children_1132_);
v___x_1135_ = lean_nat_dec_lt(v___x_1133_, v___x_1134_);
if (v___x_1135_ == 0)
{
lean_dec_ref(v_children_1132_);
return v___y_1127_;
}
else
{
size_t v___x_1136_; size_t v___x_1137_; lean_object* v___x_1138_; 
v___x_1136_ = ((size_t)0ULL);
v___x_1137_ = lean_usize_of_nat(v___x_1134_);
v___x_1138_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(v_children_1132_, v___x_1136_, v___x_1137_, v___y_1127_);
lean_dec(v___y_1127_);
lean_dec_ref(v_children_1132_);
return v___x_1138_;
}
}
case 4:
{
lean_object* v_children_1139_; lean_object* v___x_1140_; 
v_children_1139_ = lean_ctor_get(v_val_1128_, 1);
lean_inc_ref(v_children_1139_);
lean_dec_ref_known(v_val_1128_, 2);
v___x_1140_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1___redArg(v___y_1127_, v_children_1139_);
return v___x_1140_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_1141_:
{
lean_object* v___x_1143_; 
v___x_1143_ = lean_array_get_size(v___y_1142_);
lean_dec_ref(v___y_1142_);
switch(lean_ptr_tag(v_t_1125_))
{
case 2:
{
lean_object* v___x_1144_; 
v___x_1144_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1125_);
v___y_1127_ = v___x_1143_;
v_val_1128_ = v___x_1144_;
goto v___jp_1126_;
}
case 3:
{
lean_object* v___x_1145_; 
v___x_1145_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1125_);
v___y_1127_ = v___x_1143_;
v_val_1128_ = v___x_1145_;
goto v___jp_1126_;
}
default: 
{
v___y_1127_ = v___x_1143_;
v_val_1128_ = v_t_1125_;
goto v___jp_1126_;
}
}
}
v___jp_1146_:
{
if (lean_ptr_tag(v_val_1147_) == 0)
{
lean_object* v___x_1148_; 
lean_dec_ref_known(v_val_1147_, 2);
v___x_1148_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___y_1142_ = v___x_1148_;
goto v___jp_1141_;
}
else
{
lean_object* v_vs_1149_; 
v_vs_1149_ = lean_ctor_get(v_val_1147_, 0);
lean_inc_ref(v_vs_1149_);
lean_dec_ref(v_val_1147_);
v___y_1142_ = v_vs_1149_;
goto v___jp_1141_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(lean_object* v_as_1153_, size_t v_i_1154_, size_t v_stop_1155_, lean_object* v_b_1156_){
_start:
{
uint8_t v___x_1157_; 
v___x_1157_ = lean_usize_dec_eq(v_i_1154_, v_stop_1155_);
if (v___x_1157_ == 0)
{
lean_object* v___x_1158_; lean_object* v_snd_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; size_t v___x_1162_; size_t v___x_1163_; 
v___x_1158_ = lean_array_uget_borrowed(v_as_1153_, v_i_1154_);
v_snd_1159_ = lean_ctor_get(v___x_1158_, 1);
lean_inc(v_snd_1159_);
v___x_1160_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_snd_1159_);
v___x_1161_ = lean_nat_add(v_b_1156_, v___x_1160_);
lean_dec(v___x_1160_);
lean_dec(v_b_1156_);
v___x_1162_ = ((size_t)1ULL);
v___x_1163_ = lean_usize_add(v_i_1154_, v___x_1162_);
v_i_1154_ = v___x_1163_;
v_b_1156_ = v___x_1161_;
goto _start;
}
else
{
return v_b_1156_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(lean_object* v_as_1165_, size_t v_i_1166_, size_t v_stop_1167_, lean_object* v_b_1168_){
_start:
{
uint8_t v___x_1169_; 
v___x_1169_ = lean_usize_dec_eq(v_i_1166_, v_stop_1167_);
if (v___x_1169_ == 0)
{
lean_object* v___x_1170_; lean_object* v_snd_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; size_t v___x_1174_; size_t v___x_1175_; lean_object* v___x_1176_; 
v___x_1170_ = lean_array_uget_borrowed(v_as_1165_, v_i_1166_);
v_snd_1171_ = lean_ctor_get(v___x_1170_, 1);
lean_inc(v_snd_1171_);
v___x_1172_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_snd_1171_);
v___x_1173_ = lean_nat_add(v_b_1168_, v___x_1172_);
lean_dec(v___x_1172_);
v___x_1174_ = ((size_t)1ULL);
v___x_1175_ = lean_usize_add(v_i_1166_, v___x_1174_);
v___x_1176_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(v_as_1165_, v___x_1175_, v_stop_1167_, v___x_1173_);
return v___x_1176_;
}
else
{
lean_inc(v_b_1168_);
return v_b_1168_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg___boxed(lean_object* v_as_1177_, lean_object* v_i_1178_, lean_object* v_stop_1179_, lean_object* v_b_1180_){
_start:
{
size_t v_i_boxed_1181_; size_t v_stop_boxed_1182_; lean_object* v_res_1183_; 
v_i_boxed_1181_ = lean_unbox_usize(v_i_1178_);
lean_dec(v_i_1178_);
v_stop_boxed_1182_ = lean_unbox_usize(v_stop_1179_);
lean_dec(v_stop_1179_);
v_res_1183_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(v_as_1177_, v_i_boxed_1181_, v_stop_boxed_1182_, v_b_1180_);
lean_dec(v_b_1180_);
lean_dec_ref(v_as_1177_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg___boxed(lean_object* v_as_1184_, lean_object* v_i_1185_, lean_object* v_stop_1186_, lean_object* v_b_1187_){
_start:
{
size_t v_i_boxed_1188_; size_t v_stop_boxed_1189_; lean_object* v_res_1190_; 
v_i_boxed_1188_ = lean_unbox_usize(v_i_1185_);
lean_dec(v_i_1185_);
v_stop_boxed_1189_ = lean_unbox_usize(v_stop_1186_);
lean_dec(v_stop_1186_);
v_res_1190_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(v_as_1184_, v_i_boxed_1188_, v_stop_boxed_1189_, v_b_1187_);
lean_dec_ref(v_as_1184_);
return v_res_1190_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___redArg___boxed(lean_object* v_cs_1191_, lean_object* v_init_1192_, lean_object* v_x_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___redArg(v_cs_1191_, v_init_1192_, v_x_1193_);
lean_dec_ref(v_cs_1191_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_cs_1195_, lean_object* v_init_1196_, lean_object* v_x_1197_){
_start:
{
lean_object* v_res_1198_; 
v_res_1198_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg(v_cs_1195_, v_init_1196_, v_x_1197_);
lean_dec_ref(v_cs_1195_);
return v_res_1198_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg___boxed(lean_object* v___x_1199_, lean_object* v_k_1200_, lean_object* v_range_1201_, lean_object* v_b_1202_, lean_object* v_i_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg(v___x_1199_, v_k_1200_, v_range_1201_, v_b_1202_, v_i_1203_);
lean_dec(v_i_1203_);
lean_dec_ref(v_range_1201_);
lean_dec(v_k_1200_);
lean_dec_ref(v___x_1199_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v___x_1205_, lean_object* v_k_1206_, lean_object* v_range_1207_, lean_object* v_b_1208_, lean_object* v_i_1209_){
_start:
{
lean_object* v_res_1210_; 
v_res_1210_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___redArg(v___x_1205_, v_k_1206_, v_range_1207_, v_b_1208_, v_i_1209_);
lean_dec_ref(v_range_1207_);
lean_dec(v_k_1206_);
lean_dec_ref(v___x_1205_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_size(lean_object* v_00_u03b1_1211_, lean_object* v_t_1212_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_t_1212_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0(lean_object* v_00_u03b1_1214_, lean_object* v_as_1215_, size_t v_i_1216_, size_t v_stop_1217_, lean_object* v_b_1218_){
_start:
{
lean_object* v___x_1219_; 
v___x_1219_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___redArg(v_as_1215_, v_i_1216_, v_stop_1217_, v_b_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0___boxed(lean_object* v_00_u03b1_1220_, lean_object* v_as_1221_, lean_object* v_i_1222_, lean_object* v_stop_1223_, lean_object* v_b_1224_){
_start:
{
size_t v_i_boxed_1225_; size_t v_stop_boxed_1226_; lean_object* v_res_1227_; 
v_i_boxed_1225_ = lean_unbox_usize(v_i_1222_);
lean_dec(v_i_1222_);
v_stop_boxed_1226_ = lean_unbox_usize(v_stop_1223_);
lean_dec(v_stop_1223_);
v_res_1227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0(v_00_u03b1_1220_, v_as_1221_, v_i_boxed_1225_, v_stop_boxed_1226_, v_b_1224_);
lean_dec(v_b_1224_);
lean_dec_ref(v_as_1221_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1(lean_object* v_00_u03b1_1228_, lean_object* v_init_1229_, lean_object* v_cs_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1___redArg(v_init_1229_, v_cs_1230_);
return v___x_1231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0(lean_object* v_00_u03b1_1232_, lean_object* v_as_1233_, size_t v_i_1234_, size_t v_stop_1235_, lean_object* v_b_1236_){
_start:
{
lean_object* v___x_1237_; 
v___x_1237_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___redArg(v_as_1233_, v_i_1234_, v_stop_1235_, v_b_1236_);
return v___x_1237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1238_, lean_object* v_as_1239_, lean_object* v_i_1240_, lean_object* v_stop_1241_, lean_object* v_b_1242_){
_start:
{
size_t v_i_boxed_1243_; size_t v_stop_boxed_1244_; lean_object* v_res_1245_; 
v_i_boxed_1243_ = lean_unbox_usize(v_i_1240_);
lean_dec(v_i_1240_);
v_stop_boxed_1244_ = lean_unbox_usize(v_stop_1241_);
lean_dec(v_stop_1241_);
v_res_1245_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_Trie_size_spec__0_spec__0(v_00_u03b1_1238_, v_as_1239_, v_i_boxed_1243_, v_stop_boxed_1244_, v_b_1242_);
lean_dec_ref(v_as_1239_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2(lean_object* v_00_u03b1_1246_, lean_object* v___x_1247_, lean_object* v_k_1248_, lean_object* v_range_1249_, lean_object* v_b_1250_, lean_object* v_i_1251_, lean_object* v_hs_1252_, lean_object* v_hl_1253_){
_start:
{
lean_object* v___x_1254_; 
v___x_1254_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___redArg(v___x_1247_, v_k_1248_, v_range_1249_, v_b_1250_, v_i_1251_);
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1255_, lean_object* v___x_1256_, lean_object* v_k_1257_, lean_object* v_range_1258_, lean_object* v_b_1259_, lean_object* v_i_1260_, lean_object* v_hs_1261_, lean_object* v_hl_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2(v_00_u03b1_1255_, v___x_1256_, v_k_1257_, v_range_1258_, v_b_1259_, v_i_1260_, v_hs_1261_, v_hl_1262_);
lean_dec(v_i_1260_);
lean_dec_ref(v_range_1258_);
lean_dec(v_k_1257_);
lean_dec_ref(v___x_1256_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3(lean_object* v_00_u03b1_1264_, lean_object* v_cs_1265_, lean_object* v_init_1266_, lean_object* v_x_1267_){
_start:
{
lean_object* v___x_1268_; 
v___x_1268_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___redArg(v_cs_1265_, v_init_1266_, v_x_1267_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3___boxed(lean_object* v_00_u03b1_1269_, lean_object* v_cs_1270_, lean_object* v_init_1271_, lean_object* v_x_1272_){
_start:
{
lean_object* v_res_1273_; 
v_res_1273_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3(v_00_u03b1_1269_, v_cs_1270_, v_init_1271_, v_x_1272_);
lean_dec_ref(v_cs_1270_);
return v_res_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_1274_, lean_object* v___x_1275_, lean_object* v_k_1276_, lean_object* v_range_1277_, lean_object* v_b_1278_, lean_object* v_i_1279_, lean_object* v_hs_1280_, lean_object* v_hl_1281_){
_start:
{
lean_object* v___x_1282_; 
v___x_1282_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___redArg(v___x_1275_, v_k_1276_, v_range_1277_, v_b_1278_, v_i_1279_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1283_, lean_object* v___x_1284_, lean_object* v_k_1285_, lean_object* v_range_1286_, lean_object* v_b_1287_, lean_object* v_i_1288_, lean_object* v_hs_1289_, lean_object* v_hl_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__2_spec__3(v_00_u03b1_1283_, v___x_1284_, v_k_1285_, v_range_1286_, v_b_1287_, v_i_1288_, v_hs_1289_, v_hl_1290_);
lean_dec_ref(v_range_1286_);
lean_dec(v_k_1285_);
lean_dec_ref(v___x_1284_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_1292_, lean_object* v_cs_1293_, lean_object* v_init_1294_, lean_object* v_x_1295_){
_start:
{
lean_object* v___x_1296_; 
v___x_1296_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___redArg(v_cs_1293_, v_init_1294_, v_x_1295_);
return v___x_1296_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1297_, lean_object* v_cs_1298_, lean_object* v_init_1299_, lean_object* v_x_1300_){
_start:
{
lean_object* v_res_1301_; 
v_res_1301_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_Trie_size_spec__1_spec__3_spec__5(v_00_u03b1_1297_, v_cs_1298_, v_init_1299_, v_x_1300_);
lean_dec_ref(v_cs_1298_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM___redArg___lam__0(lean_object* v_inst_1302_, lean_object* v_f_1303_, lean_object* v_s_1304_, lean_object* v_k_1305_, lean_object* v_t_1306_){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1307_ = lean_unsigned_to_nat(1u);
v___x_1308_ = lean_mk_empty_array_with_capacity(v___x_1307_);
v___x_1309_ = lean_array_push(v___x_1308_, v_k_1305_);
v___x_1310_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v_inst_1302_, v___x_1309_, v_f_1303_, v_s_1304_, v_t_1306_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM___redArg(lean_object* v_inst_1311_, lean_object* v_f_1312_, lean_object* v_init_1313_, lean_object* v_t_1314_){
_start:
{
lean_object* v___f_1315_; lean_object* v___x_1316_; 
lean_inc_ref(v_inst_1311_);
v___f_1315_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_1315_, 0, v_inst_1311_);
lean_closure_set(v___f_1315_, 1, v_f_1312_);
v___x_1316_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1311_, v___f_1315_, v_t_1314_, v_init_1313_);
return v___x_1316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldM(lean_object* v_m_1317_, lean_object* v_00_u03c3_1318_, lean_object* v_00_u03b1_1319_, lean_object* v_inst_1320_, lean_object* v_f_1321_, lean_object* v_init_1322_, lean_object* v_t_1323_){
_start:
{
lean_object* v___f_1324_; lean_object* v___x_1325_; 
lean_inc_ref(v_inst_1320_);
v___f_1324_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_1324_, 0, v_inst_1320_);
lean_closure_set(v___f_1324_, 1, v_f_1321_);
v___x_1325_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1320_, v___f_1324_, v_t_1323_, v_init_1322_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg___lam__0(lean_object* v_f_1326_, lean_object* v_s_1327_, lean_object* v_keys_1328_, lean_object* v_a_1329_){
_start:
{
lean_object* v___x_1330_; 
v___x_1330_ = lean_apply_3(v_f_1326_, v_s_1327_, v_keys_1328_, v_a_1329_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg___lam__1(lean_object* v___x_1331_, lean_object* v___f_1332_, lean_object* v_s_1333_, lean_object* v_k_1334_, lean_object* v_t_1335_){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1336_ = lean_unsigned_to_nat(1u);
v___x_1337_ = lean_mk_empty_array_with_capacity(v___x_1336_);
v___x_1338_ = lean_array_push(v___x_1337_, v_k_1334_);
v___x_1339_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_1331_, v___x_1338_, v___f_1332_, v_s_1333_, v_t_1335_);
return v___x_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold___redArg(lean_object* v_f_1340_, lean_object* v_init_1341_, lean_object* v_t_1342_){
_start:
{
lean_object* v___f_1343_; lean_object* v___x_1344_; lean_object* v___f_1345_; lean_object* v___x_1346_; 
v___f_1343_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1343_, 0, v_f_1340_);
v___x_1344_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1345_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1345_, 0, v___x_1344_);
lean_closure_set(v___f_1345_, 1, v___f_1343_);
v___x_1346_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1344_, v___f_1345_, v_t_1342_, v_init_1341_);
return v___x_1346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_fold(lean_object* v_00_u03c3_1347_, lean_object* v_00_u03b1_1348_, lean_object* v_f_1349_, lean_object* v_init_1350_, lean_object* v_t_1351_){
_start:
{
lean_object* v___f_1352_; lean_object* v___x_1353_; lean_object* v___f_1354_; lean_object* v___x_1355_; 
v___f_1352_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1352_, 0, v_f_1349_);
v___x_1353_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1354_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_fold___redArg___lam__1), 5, 2);
lean_closure_set(v___f_1354_, 0, v___x_1353_);
lean_closure_set(v___f_1354_, 1, v___f_1352_);
v___x_1355_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1353_, v___f_1354_, v_t_1351_, v_init_1350_);
return v___x_1355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0(lean_object* v_inst_1356_, lean_object* v_f_1357_, lean_object* v_s_1358_, lean_object* v_x_1359_, lean_object* v_t_1360_){
_start:
{
lean_object* v___x_1361_; 
v___x_1361_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v_inst_1356_, v_f_1357_, v_s_1358_, v_t_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0___boxed(lean_object* v_inst_1362_, lean_object* v_f_1363_, lean_object* v_s_1364_, lean_object* v_x_1365_, lean_object* v_t_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0(v_inst_1362_, v_f_1363_, v_s_1364_, v_x_1365_, v_t_1366_);
lean_dec(v_x_1365_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM___redArg(lean_object* v_inst_1368_, lean_object* v_f_1369_, lean_object* v_init_1370_, lean_object* v_t_1371_){
_start:
{
lean_object* v___f_1372_; lean_object* v___x_1373_; 
lean_inc_ref(v_inst_1368_);
v___f_1372_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1372_, 0, v_inst_1368_);
lean_closure_set(v___f_1372_, 1, v_f_1369_);
v___x_1373_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1368_, v___f_1372_, v_t_1371_, v_init_1370_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValuesM(lean_object* v_m_1374_, lean_object* v_00_u03c3_1375_, lean_object* v_00_u03b1_1376_, lean_object* v_inst_1377_, lean_object* v_f_1378_, lean_object* v_init_1379_, lean_object* v_t_1380_){
_start:
{
lean_object* v___f_1381_; lean_object* v___x_1382_; 
lean_inc_ref(v_inst_1377_);
v___f_1381_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValuesM___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1381_, 0, v_inst_1377_);
lean_closure_set(v___f_1381_, 1, v_f_1378_);
v___x_1382_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v_inst_1377_, v___f_1381_, v_t_1380_, v_init_1379_);
return v___x_1382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1(lean_object* v___x_1383_, lean_object* v___f_1384_, lean_object* v_s_1385_, lean_object* v_x_1386_, lean_object* v_t_1387_){
_start:
{
lean_object* v___x_1388_; 
v___x_1388_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_1383_, v___f_1384_, v_s_1385_, v_t_1387_);
return v___x_1388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1___boxed(lean_object* v___x_1389_, lean_object* v___f_1390_, lean_object* v_s_1391_, lean_object* v_x_1392_, lean_object* v_t_1393_){
_start:
{
lean_object* v_res_1394_; 
v_res_1394_ = l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1(v___x_1389_, v___f_1390_, v_s_1391_, v_x_1392_, v_t_1393_);
lean_dec(v_x_1392_);
return v_res_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues___redArg(lean_object* v_f_1395_, lean_object* v_init_1396_, lean_object* v_t_1397_){
_start:
{
lean_object* v___f_1398_; lean_object* v___x_1399_; lean_object* v___f_1400_; lean_object* v___x_1401_; 
v___f_1398_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1398_, 0, v_f_1395_);
v___x_1399_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1400_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1400_, 0, v___x_1399_);
lean_closure_set(v___f_1400_, 1, v___f_1398_);
v___x_1401_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1399_, v___f_1400_, v_t_1397_, v_init_1396_);
return v___x_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_foldValues(lean_object* v_00_u03c3_1402_, lean_object* v_00_u03b1_1403_, lean_object* v_f_1404_, lean_object* v_init_1405_, lean_object* v_t_1406_){
_start:
{
lean_object* v___f_1407_; lean_object* v___x_1408_; lean_object* v___f_1409_; lean_object* v___x_1410_; 
v___f_1407_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_foldValues___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1407_, 0, v_f_1404_);
v___x_1408_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1409_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_foldValues___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1409_, 0, v___x_1408_);
lean_closure_set(v___f_1409_, 1, v___f_1407_);
v___x_1410_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1408_, v___f_1409_, v_t_1406_, v_init_1405_);
return v___x_1410_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0(lean_object* v_f_1411_, uint8_t v_x1_1412_, lean_object* v_x2_1413_){
_start:
{
if (v_x1_1412_ == 0)
{
lean_object* v___x_1414_; uint8_t v___x_1415_; 
v___x_1414_ = lean_apply_1(v_f_1411_, v_x2_1413_);
v___x_1415_ = lean_unbox(v___x_1414_);
return v___x_1415_;
}
else
{
lean_dec(v_x2_1413_);
lean_dec_ref(v_f_1411_);
return v_x1_1412_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0___boxed(lean_object* v_f_1416_, lean_object* v_x1_1417_, lean_object* v_x2_1418_){
_start:
{
uint8_t v_x1_83__boxed_1419_; uint8_t v_res_1420_; lean_object* v_r_1421_; 
v_x1_83__boxed_1419_ = lean_unbox(v_x1_1417_);
v_res_1420_ = l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0(v_f_1416_, v_x1_83__boxed_1419_, v_x2_1418_);
v_r_1421_ = lean_box(v_res_1420_);
return v_r_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1(lean_object* v___x_1422_, lean_object* v___f_1423_, uint8_t v_s_1424_, lean_object* v_x_1425_, lean_object* v_t_1426_){
_start:
{
lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1427_ = lean_box(v_s_1424_);
v___x_1428_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_1422_, v___f_1423_, v___x_1427_, v_t_1426_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1___boxed(lean_object* v___x_1429_, lean_object* v___f_1430_, lean_object* v_s_1431_, lean_object* v_x_1432_, lean_object* v_t_1433_){
_start:
{
uint8_t v_s_boxed_1434_; lean_object* v_res_1435_; 
v_s_boxed_1434_ = lean_unbox(v_s_1431_);
v_res_1435_ = l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1(v___x_1429_, v___f_1430_, v_s_boxed_1434_, v_x_1432_, v_t_1433_);
lean_dec(v_x_1432_);
return v_res_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___redArg(lean_object* v_t_1436_, lean_object* v_f_1437_){
_start:
{
lean_object* v___f_1438_; uint8_t v___x_1439_; lean_object* v___x_1440_; lean_object* v___f_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___f_1438_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1438_, 0, v_f_1437_);
v___x_1439_ = 0;
v___x_1440_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1441_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1441_, 0, v___x_1440_);
lean_closure_set(v___f_1441_, 1, v___f_1438_);
v___x_1442_ = lean_box(v___x_1439_);
v___x_1443_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1440_, v___f_1441_, v_t_1436_, v___x_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_containsValueP(lean_object* v_00_u03b1_1444_, lean_object* v_t_1445_, lean_object* v_f_1446_){
_start:
{
lean_object* v___f_1447_; uint8_t v___x_1448_; lean_object* v___x_1449_; lean_object* v___f_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; uint8_t v___x_1453_; 
v___f_1447_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1447_, 0, v_f_1446_);
v___x_1448_ = 0;
v___x_1449_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1450_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_containsValueP___redArg___lam__1___boxed), 5, 2);
lean_closure_set(v___f_1450_, 0, v___x_1449_);
lean_closure_set(v___f_1450_, 1, v___f_1447_);
v___x_1451_ = lean_box(v___x_1448_);
v___x_1452_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1449_, v___f_1450_, v_t_1445_, v___x_1451_);
v___x_1453_ = lean_unbox(v___x_1452_);
lean_dec(v___x_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_containsValueP___boxed(lean_object* v_00_u03b1_1454_, lean_object* v_t_1455_, lean_object* v_f_1456_){
_start:
{
uint8_t v_res_1457_; lean_object* v_r_1458_; 
v_res_1457_ = l_Lean_Meta_DiscrTree_containsValueP(v_00_u03b1_1454_, v_t_1455_, v_f_1456_);
v_r_1458_ = lean_box(v_res_1457_);
return v_r_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__0(lean_object* v_x1_1459_, lean_object* v_x2_1460_){
_start:
{
lean_object* v___x_1461_; 
v___x_1461_ = lean_array_push(v_x1_1459_, v_x2_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__1(lean_object* v___x_1462_, lean_object* v___f_1463_, lean_object* v_s_1464_, lean_object* v_x_1465_, lean_object* v_t_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l_Lean_Meta_DiscrTree_Trie_foldValuesM___redArg(v___x_1462_, v___f_1463_, v_s_1464_, v_t_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg___lam__1___boxed(lean_object* v___x_1468_, lean_object* v___f_1469_, lean_object* v_s_1470_, lean_object* v_x_1471_, lean_object* v_t_1472_){
_start:
{
lean_object* v_res_1473_; 
v_res_1473_ = l_Lean_Meta_DiscrTree_values___redArg___lam__1(v___x_1468_, v___f_1469_, v_s_1470_, v_x_1471_, v_t_1472_);
lean_dec(v_x_1471_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values___redArg(lean_object* v_t_1478_){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___f_1481_; lean_object* v___x_1482_; 
v___x_1479_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___x_1480_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1481_ = ((lean_object*)(l_Lean_Meta_DiscrTree_values___redArg___closed__1));
v___x_1482_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1480_, v___f_1481_, v_t_1478_, v___x_1479_);
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_values(lean_object* v_00_u03b1_1483_, lean_object* v_t_1484_){
_start:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___f_1487_; lean_object* v___x_1488_; 
v___x_1485_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___x_1486_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1487_ = ((lean_object*)(l_Lean_Meta_DiscrTree_values___redArg___closed__1));
v___x_1488_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1486_, v___f_1487_, v_t_1484_, v___x_1485_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___lam__0(lean_object* v_s_1489_, lean_object* v_keys_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1492_, 0, v_keys_1490_);
lean_ctor_set(v___x_1492_, 1, v_a_1491_);
v___x_1493_ = lean_array_push(v_s_1489_, v___x_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg___lam__1(lean_object* v___x_1494_, lean_object* v___f_1495_, lean_object* v_s_1496_, lean_object* v_k_1497_, lean_object* v_t_1498_){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1499_ = lean_unsigned_to_nat(1u);
v___x_1500_ = lean_mk_empty_array_with_capacity(v___x_1499_);
v___x_1501_ = lean_array_push(v___x_1500_, v_k_1497_);
v___x_1502_ = l_Lean_Meta_DiscrTree_Trie_foldM___redArg(v___x_1494_, v___x_1501_, v___f_1495_, v_s_1496_, v_t_1498_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray___redArg(lean_object* v_t_1509_){
_start:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___f_1512_; lean_object* v___x_1513_; 
v___x_1510_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__1));
v___x_1511_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1512_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__2));
v___x_1513_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1511_, v___f_1512_, v_t_1509_, v___x_1510_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_toArray(lean_object* v_00_u03b1_1514_, lean_object* v_t_1515_){
_start:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___f_1518_; lean_object* v___x_1519_; 
v___x_1516_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__1));
v___x_1517_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1518_ = ((lean_object*)(l_Lean_Meta_DiscrTree_toArray___redArg___closed__2));
v___x_1519_ = l_Lean_PersistentHashMap_foldlMAux___redArg(v___x_1517_, v___f_1518_, v_t_1515_, v___x_1516_);
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg___lam__0(lean_object* v_n_1520_, lean_object* v_x_1521_, lean_object* v_t_1522_){
_start:
{
lean_object* v___x_1523_; lean_object* v___x_1524_; 
v___x_1523_ = l_Lean_Meta_DiscrTree_Trie_size___redArg(v_t_1522_);
v___x_1524_ = lean_nat_add(v_n_1520_, v___x_1523_);
lean_dec(v___x_1523_);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg___lam__0___boxed(lean_object* v_n_1525_, lean_object* v_x_1526_, lean_object* v_t_1527_){
_start:
{
lean_object* v_res_1528_; 
v_res_1528_ = l_Lean_Meta_DiscrTree_size___redArg___lam__0(v_n_1525_, v_x_1526_, v_t_1527_);
lean_dec(v_x_1526_);
lean_dec(v_n_1525_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size___redArg(lean_object* v_t_1530_){
_start:
{
lean_object* v___f_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
v___f_1531_ = ((lean_object*)(l_Lean_Meta_DiscrTree_size___redArg___closed__0));
v___x_1532_ = lean_unsigned_to_nat(0u);
v___x_1533_ = l_Lean_PersistentHashMap_foldl___redArg(v_t_1530_, v___f_1531_, v___x_1532_);
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_size(lean_object* v_00_u03b1_1534_, lean_object* v_t_1535_){
_start:
{
lean_object* v___f_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___f_1536_ = ((lean_object*)(l_Lean_Meta_DiscrTree_size___redArg___closed__0));
v___x_1537_ = lean_unsigned_to_nat(0u);
v___x_1538_ = l_Lean_PersistentHashMap_foldl___redArg(v_t_1535_, v___f_1536_, v___x_1537_);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0(lean_object* v_vs_1541_, lean_object* v_toPure_1542_, lean_object* v_key_1543_, lean_object* v_c_1544_){
_start:
{
lean_object* v___y_1546_; lean_object* v_val_1576_; 
switch(lean_ptr_tag(v_c_1544_))
{
case 2:
{
lean_object* v___x_1593_; 
lean_inc_ref(v_c_1544_);
v___x_1593_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1544_);
v_val_1576_ = v___x_1593_;
goto v___jp_1575_;
}
case 3:
{
lean_object* v___x_1594_; 
lean_inc_ref(v_c_1544_);
v___x_1594_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_1544_);
v_val_1576_ = v___x_1594_;
goto v___jp_1575_;
}
default: 
{
lean_inc_ref(v_c_1544_);
v_val_1576_ = v_c_1544_;
goto v___jp_1575_;
}
}
v___jp_1545_:
{
lean_object* v___x_1547_; lean_object* v___x_1548_; uint8_t v___x_1549_; 
v___x_1547_ = lean_array_get_size(v_vs_1541_);
v___x_1548_ = lean_unsigned_to_nat(0u);
v___x_1549_ = lean_nat_dec_eq(v___x_1547_, v___x_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; lean_object* v___x_1551_; 
v___x_1550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1550_, 0, v_vs_1541_);
lean_ctor_set(v___x_1550_, 1, v___y_1546_);
v___x_1551_ = lean_apply_2(v_toPure_1542_, lean_box(0), v___x_1550_);
return v___x_1551_;
}
else
{
lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; 
v___x_1552_ = lean_array_get_size(v___y_1546_);
v___x_1553_ = lean_unsigned_to_nat(1u);
v___x_1554_ = lean_nat_dec_eq(v___x_1552_, v___x_1553_);
if (v___x_1554_ == 0)
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1555_, 0, v_vs_1541_);
lean_ctor_set(v___x_1555_, 1, v___y_1546_);
v___x_1556_ = lean_apply_2(v_toPure_1542_, lean_box(0), v___x_1555_);
return v___x_1556_;
}
else
{
lean_object* v___x_1557_; lean_object* v_fst_1558_; lean_object* v_snd_1559_; lean_object* v___x_1561_; uint8_t v_isShared_1562_; uint8_t v_isSharedCheck_1567_; 
lean_dec_ref(v_vs_1541_);
v___x_1557_ = lean_array_fget(v___y_1546_, v___x_1548_);
lean_dec_ref(v___y_1546_);
v_fst_1558_ = lean_ctor_get(v___x_1557_, 0);
v_snd_1559_ = lean_ctor_get(v___x_1557_, 1);
v_isSharedCheck_1567_ = !lean_is_exclusive(v___x_1557_);
if (v_isSharedCheck_1567_ == 0)
{
v___x_1561_ = v___x_1557_;
v_isShared_1562_ = v_isSharedCheck_1567_;
goto v_resetjp_1560_;
}
else
{
lean_inc(v_snd_1559_);
lean_inc(v_fst_1558_);
lean_dec(v___x_1557_);
v___x_1561_ = lean_box(0);
v_isShared_1562_ = v_isSharedCheck_1567_;
goto v_resetjp_1560_;
}
v_resetjp_1560_:
{
lean_object* v___x_1564_; 
if (v_isShared_1562_ == 0)
{
v___x_1564_ = v___x_1561_;
goto v_reusejp_1563_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_fst_1558_);
lean_ctor_set(v_reuseFailAlloc_1566_, 1, v_snd_1559_);
v___x_1564_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1563_;
}
v_reusejp_1563_:
{
lean_object* v___x_1565_; 
v___x_1565_ = lean_apply_2(v_toPure_1542_, lean_box(0), v___x_1564_);
return v___x_1565_;
}
}
}
}
}
v___jp_1568_:
{
lean_object* v___x_1569_; 
v___x_1569_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0___closed__0));
v___y_1546_ = v___x_1569_;
goto v___jp_1545_;
}
v___jp_1570_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1571_, 0, v_key_1543_);
lean_ctor_set(v___x_1571_, 1, v_c_1544_);
v___x_1572_ = lean_unsigned_to_nat(1u);
v___x_1573_ = lean_mk_empty_array_with_capacity(v___x_1572_);
v___x_1574_ = lean_array_push(v___x_1573_, v___x_1571_);
v___y_1546_ = v___x_1574_;
goto v___jp_1545_;
}
v___jp_1575_:
{
switch(lean_ptr_tag(v_val_1576_))
{
case 0:
{
lean_dec_ref_known(v_val_1576_, 2);
goto v___jp_1570_;
}
case 1:
{
lean_object* v_vs_1577_; lean_object* v_children_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
v_vs_1577_ = lean_ctor_get(v_val_1576_, 0);
lean_inc_ref(v_vs_1577_);
v_children_1578_ = lean_ctor_get(v_val_1576_, 1);
lean_inc_ref(v_children_1578_);
lean_dec_ref_known(v_val_1576_, 2);
v___x_1579_ = lean_array_get_size(v_vs_1577_);
lean_dec_ref(v_vs_1577_);
v___x_1580_ = lean_unsigned_to_nat(0u);
v___x_1581_ = lean_nat_dec_eq(v___x_1579_, v___x_1580_);
if (v___x_1581_ == 0)
{
lean_dec_ref(v_children_1578_);
goto v___jp_1570_;
}
else
{
lean_object* v___x_1582_; uint8_t v___x_1583_; 
v___x_1582_ = lean_array_get_size(v_children_1578_);
lean_dec_ref(v_children_1578_);
v___x_1583_ = lean_nat_dec_eq(v___x_1582_, v___x_1580_);
if (v___x_1583_ == 0)
{
goto v___jp_1570_;
}
else
{
lean_dec_ref(v_c_1544_);
lean_dec(v_key_1543_);
goto v___jp_1568_;
}
}
}
case 4:
{
lean_object* v_vs_1584_; lean_object* v_children_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
v_vs_1584_ = lean_ctor_get(v_val_1576_, 0);
lean_inc_ref(v_vs_1584_);
v_children_1585_ = lean_ctor_get(v_val_1576_, 1);
lean_inc_ref(v_children_1585_);
lean_dec_ref_known(v_val_1576_, 2);
v___x_1586_ = lean_array_get_size(v_vs_1584_);
lean_dec_ref(v_vs_1584_);
v___x_1587_ = lean_unsigned_to_nat(0u);
v___x_1588_ = lean_nat_dec_eq(v___x_1586_, v___x_1587_);
if (v___x_1588_ == 0)
{
lean_dec_ref(v_children_1585_);
goto v___jp_1570_;
}
else
{
lean_object* v_base_1589_; lean_object* v_updates_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
v_base_1589_ = lean_ctor_get(v_children_1585_, 0);
lean_inc_ref(v_base_1589_);
v_updates_1590_ = lean_ctor_get(v_children_1585_, 1);
lean_inc(v_updates_1590_);
lean_dec_ref(v_children_1585_);
v___x_1591_ = lean_array_get_size(v_base_1589_);
lean_dec_ref(v_base_1589_);
v___x_1592_ = lean_nat_dec_eq(v___x_1591_, v___x_1587_);
if (v___x_1592_ == 0)
{
lean_dec(v_updates_1590_);
goto v___jp_1570_;
}
else
{
if (!lean_is_scalar(v_updates_1590_))
{
lean_dec_ref_known(v_updates_1590_, 5);
goto v___jp_1570_;
}
else
{
lean_dec_ref(v_c_1544_);
lean_dec(v_key_1543_);
goto v___jp_1568_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__4(lean_object* v_vs_1595_, lean_object* v_toPure_1596_, lean_object* v_children_1597_){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; 
v___x_1598_ = lean_array_get_size(v_vs_1595_);
v___x_1599_ = lean_unsigned_to_nat(0u);
v___x_1600_ = lean_nat_dec_eq(v___x_1598_, v___x_1599_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1601_, 0, v_vs_1595_);
lean_ctor_set(v___x_1601_, 1, v_children_1597_);
v___x_1602_ = lean_apply_2(v_toPure_1596_, lean_box(0), v___x_1601_);
return v___x_1602_;
}
else
{
lean_object* v___x_1603_; lean_object* v___x_1604_; uint8_t v___x_1605_; 
v___x_1603_ = lean_array_get_size(v_children_1597_);
v___x_1604_ = lean_unsigned_to_nat(1u);
v___x_1605_ = lean_nat_dec_eq(v___x_1603_, v___x_1604_);
if (v___x_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1606_, 0, v_vs_1595_);
lean_ctor_set(v___x_1606_, 1, v_children_1597_);
v___x_1607_ = lean_apply_2(v_toPure_1596_, lean_box(0), v___x_1606_);
return v___x_1607_;
}
else
{
lean_object* v___x_1608_; lean_object* v_fst_1609_; lean_object* v_snd_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1618_; 
lean_dec_ref(v_vs_1595_);
v___x_1608_ = lean_array_fget(v_children_1597_, v___x_1599_);
lean_dec_ref(v_children_1597_);
v_fst_1609_ = lean_ctor_get(v___x_1608_, 0);
v_snd_1610_ = lean_ctor_get(v___x_1608_, 1);
v_isSharedCheck_1618_ = !lean_is_exclusive(v___x_1608_);
if (v_isSharedCheck_1618_ == 0)
{
v___x_1612_ = v___x_1608_;
v_isShared_1613_ = v_isSharedCheck_1618_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_snd_1610_);
lean_inc(v_fst_1609_);
lean_dec(v___x_1608_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1618_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1613_ == 0)
{
v___x_1615_ = v___x_1612_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1617_; 
v_reuseFailAlloc_1617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1617_, 0, v_fst_1609_);
lean_ctor_set(v_reuseFailAlloc_1617_, 1, v_snd_1610_);
v___x_1615_ = v_reuseFailAlloc_1617_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
lean_object* v___x_1616_; 
v___x_1616_ = lean_apply_2(v_toPure_1596_, lean_box(0), v___x_1615_);
return v___x_1616_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__5(lean_object* v_toPure_1619_, lean_object* v_children_1620_, lean_object* v_inst_1621_, lean_object* v___f_1622_, lean_object* v_toBind_1623_, lean_object* v_vs_1624_){
_start:
{
lean_object* v___f_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___f_1625_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__4), 3, 2);
lean_closure_set(v___f_1625_, 0, v_vs_1624_);
lean_closure_set(v___f_1625_, 1, v_toPure_1619_);
v___x_1626_ = lean_unsigned_to_nat(0u);
v___x_1627_ = lean_array_get_size(v_children_1620_);
v___x_1628_ = l_Array_filterMapM___redArg(v_inst_1621_, v___f_1622_, v_children_1620_, v___x_1626_, v___x_1627_);
v___x_1629_ = lean_apply_4(v_toBind_1623_, lean_box(0), lean_box(0), v___x_1628_, v___f_1625_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__2(lean_object* v_toPure_1630_, lean_object* v_fst_1631_, lean_object* v_child_1632_){
_start:
{
lean_object* v_val_1641_; 
switch(lean_ptr_tag(v_child_1632_))
{
case 2:
{
lean_object* v___x_1658_; 
lean_inc_ref(v_child_1632_);
v___x_1658_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_child_1632_);
v_val_1641_ = v___x_1658_;
goto v___jp_1640_;
}
case 3:
{
lean_object* v___x_1659_; 
lean_inc_ref(v_child_1632_);
v___x_1659_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_child_1632_);
v_val_1641_ = v___x_1659_;
goto v___jp_1640_;
}
default: 
{
lean_inc_ref(v_child_1632_);
v_val_1641_ = v_child_1632_;
goto v___jp_1640_;
}
}
v___jp_1633_:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1634_ = lean_box(0);
v___x_1635_ = lean_apply_2(v_toPure_1630_, lean_box(0), v___x_1634_);
return v___x_1635_;
}
v___jp_1636_:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___x_1637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1637_, 0, v_fst_1631_);
lean_ctor_set(v___x_1637_, 1, v_child_1632_);
v___x_1638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
v___x_1639_ = lean_apply_2(v_toPure_1630_, lean_box(0), v___x_1638_);
return v___x_1639_;
}
v___jp_1640_:
{
switch(lean_ptr_tag(v_val_1641_))
{
case 0:
{
lean_dec_ref_known(v_val_1641_, 2);
goto v___jp_1636_;
}
case 1:
{
lean_object* v_vs_1642_; lean_object* v_children_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; uint8_t v___x_1646_; 
v_vs_1642_ = lean_ctor_get(v_val_1641_, 0);
lean_inc_ref(v_vs_1642_);
v_children_1643_ = lean_ctor_get(v_val_1641_, 1);
lean_inc_ref(v_children_1643_);
lean_dec_ref_known(v_val_1641_, 2);
v___x_1644_ = lean_array_get_size(v_vs_1642_);
lean_dec_ref(v_vs_1642_);
v___x_1645_ = lean_unsigned_to_nat(0u);
v___x_1646_ = lean_nat_dec_eq(v___x_1644_, v___x_1645_);
if (v___x_1646_ == 0)
{
lean_dec_ref(v_children_1643_);
goto v___jp_1636_;
}
else
{
lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = lean_array_get_size(v_children_1643_);
lean_dec_ref(v_children_1643_);
v___x_1648_ = lean_nat_dec_eq(v___x_1647_, v___x_1645_);
if (v___x_1648_ == 0)
{
goto v___jp_1636_;
}
else
{
lean_dec_ref(v_child_1632_);
lean_dec(v_fst_1631_);
goto v___jp_1633_;
}
}
}
case 4:
{
lean_object* v_vs_1649_; lean_object* v_children_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; 
v_vs_1649_ = lean_ctor_get(v_val_1641_, 0);
lean_inc_ref(v_vs_1649_);
v_children_1650_ = lean_ctor_get(v_val_1641_, 1);
lean_inc_ref(v_children_1650_);
lean_dec_ref_known(v_val_1641_, 2);
v___x_1651_ = lean_array_get_size(v_vs_1649_);
lean_dec_ref(v_vs_1649_);
v___x_1652_ = lean_unsigned_to_nat(0u);
v___x_1653_ = lean_nat_dec_eq(v___x_1651_, v___x_1652_);
if (v___x_1653_ == 0)
{
lean_dec_ref(v_children_1650_);
goto v___jp_1636_;
}
else
{
lean_object* v_base_1654_; lean_object* v_updates_1655_; lean_object* v___x_1656_; uint8_t v___x_1657_; 
v_base_1654_ = lean_ctor_get(v_children_1650_, 0);
lean_inc_ref(v_base_1654_);
v_updates_1655_ = lean_ctor_get(v_children_1650_, 1);
lean_inc(v_updates_1655_);
lean_dec_ref(v_children_1650_);
v___x_1656_ = lean_array_get_size(v_base_1654_);
lean_dec_ref(v_base_1654_);
v___x_1657_ = lean_nat_dec_eq(v___x_1656_, v___x_1652_);
if (v___x_1657_ == 0)
{
lean_dec(v_updates_1655_);
goto v___jp_1636_;
}
else
{
if (!lean_is_scalar(v_updates_1655_))
{
lean_dec_ref_known(v_updates_1655_, 5);
goto v___jp_1636_;
}
else
{
lean_dec_ref(v_child_1632_);
lean_dec(v_fst_1631_);
goto v___jp_1633_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__3(lean_object* v_toPure_1660_, lean_object* v_inst_1661_, lean_object* v_f_1662_, lean_object* v_toBind_1663_, lean_object* v_x_1664_){
_start:
{
lean_object* v_fst_1665_; lean_object* v_snd_1666_; lean_object* v___f_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; 
v_fst_1665_ = lean_ctor_get(v_x_1664_, 0);
lean_inc(v_fst_1665_);
v_snd_1666_ = lean_ctor_get(v_x_1664_, 1);
lean_inc(v_snd_1666_);
lean_dec_ref(v_x_1664_);
v___f_1667_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1667_, 0, v_toPure_1660_);
lean_closure_set(v___f_1667_, 1, v_fst_1665_);
v___x_1668_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1661_, v_snd_1666_, v_f_1662_);
v___x_1669_ = lean_apply_4(v_toBind_1663_, lean_box(0), lean_box(0), v___x_1668_, v___f_1667_);
return v___x_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(lean_object* v_inst_1670_, lean_object* v_t_1671_, lean_object* v_f_1672_){
_start:
{
switch(lean_ptr_tag(v_t_1671_))
{
case 0:
{
lean_object* v_toApplicative_1673_; lean_object* v_toBind_1674_; lean_object* v_toPure_1675_; lean_object* v_key_1676_; lean_object* v_child_1677_; lean_object* v___f_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; 
v_toApplicative_1673_ = lean_ctor_get(v_inst_1670_, 0);
v_toBind_1674_ = lean_ctor_get(v_inst_1670_, 1);
lean_inc_n(v_toBind_1674_, 2);
v_toPure_1675_ = lean_ctor_get(v_toApplicative_1673_, 1);
lean_inc(v_toPure_1675_);
v_key_1676_ = lean_ctor_get(v_t_1671_, 0);
lean_inc(v_key_1676_);
v_child_1677_ = lean_ctor_get(v_t_1671_, 1);
lean_inc_ref(v_child_1677_);
lean_dec_ref_known(v_t_1671_, 2);
lean_inc(v_f_1672_);
v___f_1678_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__1), 7, 6);
lean_closure_set(v___f_1678_, 0, v_toPure_1675_);
lean_closure_set(v___f_1678_, 1, v_key_1676_);
lean_closure_set(v___f_1678_, 2, v_inst_1670_);
lean_closure_set(v___f_1678_, 3, v_child_1677_);
lean_closure_set(v___f_1678_, 4, v_f_1672_);
lean_closure_set(v___f_1678_, 5, v_toBind_1674_);
v___x_1679_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_asNode___redArg___closed__0));
v___x_1680_ = lean_apply_1(v_f_1672_, v___x_1679_);
v___x_1681_ = lean_apply_4(v_toBind_1674_, lean_box(0), lean_box(0), v___x_1680_, v___f_1678_);
return v___x_1681_;
}
case 1:
{
lean_object* v_toApplicative_1682_; lean_object* v_toBind_1683_; lean_object* v_toPure_1684_; lean_object* v_vs_1685_; lean_object* v_children_1686_; lean_object* v___f_1687_; lean_object* v___f_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; 
v_toApplicative_1682_ = lean_ctor_get(v_inst_1670_, 0);
v_toBind_1683_ = lean_ctor_get(v_inst_1670_, 1);
lean_inc_n(v_toBind_1683_, 3);
v_toPure_1684_ = lean_ctor_get(v_toApplicative_1682_, 1);
lean_inc_n(v_toPure_1684_, 2);
v_vs_1685_ = lean_ctor_get(v_t_1671_, 0);
lean_inc_ref(v_vs_1685_);
v_children_1686_ = lean_ctor_get(v_t_1671_, 1);
lean_inc_ref(v_children_1686_);
lean_dec_ref_known(v_t_1671_, 2);
lean_inc(v_f_1672_);
lean_inc_ref(v_inst_1670_);
v___f_1687_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__3), 5, 4);
lean_closure_set(v___f_1687_, 0, v_toPure_1684_);
lean_closure_set(v___f_1687_, 1, v_inst_1670_);
lean_closure_set(v___f_1687_, 2, v_f_1672_);
lean_closure_set(v___f_1687_, 3, v_toBind_1683_);
v___f_1688_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__5), 6, 5);
lean_closure_set(v___f_1688_, 0, v_toPure_1684_);
lean_closure_set(v___f_1688_, 1, v_children_1686_);
lean_closure_set(v___f_1688_, 2, v_inst_1670_);
lean_closure_set(v___f_1688_, 3, v___f_1687_);
lean_closure_set(v___f_1688_, 4, v_toBind_1683_);
v___x_1689_ = lean_apply_1(v_f_1672_, v_vs_1685_);
v___x_1690_ = lean_apply_4(v_toBind_1683_, lean_box(0), lean_box(0), v___x_1689_, v___f_1688_);
return v___x_1690_;
}
case 4:
{
lean_object* v_vs_1691_; lean_object* v_children_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1701_; 
v_vs_1691_ = lean_ctor_get(v_t_1671_, 0);
v_children_1692_ = lean_ctor_get(v_t_1671_, 1);
v_isSharedCheck_1701_ = !lean_is_exclusive(v_t_1671_);
if (v_isSharedCheck_1701_ == 0)
{
v___x_1694_ = v_t_1671_;
v_isShared_1695_ = v_isSharedCheck_1701_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_children_1692_);
lean_inc(v_vs_1691_);
lean_dec(v_t_1671_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1701_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v___x_1696_; lean_object* v___x_1698_; 
v___x_1696_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_children_1692_);
lean_dec_ref(v_children_1692_);
if (v_isShared_1695_ == 0)
{
lean_ctor_set_tag(v___x_1694_, 1);
lean_ctor_set(v___x_1694_, 1, v___x_1696_);
v___x_1698_ = v___x_1694_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v_vs_1691_);
lean_ctor_set(v_reuseFailAlloc_1700_, 1, v___x_1696_);
v___x_1698_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
v_t_1671_ = v___x_1698_;
goto _start;
}
}
}
default: 
{
lean_object* v___x_1702_; 
v___x_1702_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1671_);
v_t_1671_ = v___x_1702_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__1(lean_object* v_toPure_1704_, lean_object* v_key_1705_, lean_object* v_inst_1706_, lean_object* v_child_1707_, lean_object* v_f_1708_, lean_object* v_toBind_1709_, lean_object* v_vs_1710_){
_start:
{
lean_object* v___f_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___f_1711_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1711_, 0, v_vs_1710_);
lean_closure_set(v___f_1711_, 1, v_toPure_1704_);
lean_closure_set(v___f_1711_, 2, v_key_1705_);
v___x_1712_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1706_, v_child_1707_, v_f_1708_);
v___x_1713_ = lean_apply_4(v_toBind_1709_, lean_box(0), lean_box(0), v___x_1712_, v___f_1711_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_mapArraysM(lean_object* v_m_1714_, lean_object* v_inst_1715_, lean_object* v_00_u03b1_1716_, lean_object* v_00_u03b2_1717_, lean_object* v_t_1718_, lean_object* v_f_1719_){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1715_, v_t_1718_, v_f_1719_);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__0(lean_object* v_inst_1721_, lean_object* v_f_1722_, lean_object* v_t_1723_){
_start:
{
lean_object* v___x_1724_; 
v___x_1724_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v_inst_1721_, v_t_1723_, v_f_1722_);
return v___x_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__1(lean_object* v___x_1725_, lean_object* v___x_1726_, lean_object* v_acc_1727_, lean_object* v_k_1728_, lean_object* v_t_1729_){
_start:
{
lean_object* v_val_1731_; 
switch(lean_ptr_tag(v_t_1729_))
{
case 2:
{
lean_object* v___x_1750_; 
v___x_1750_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1729_);
v_val_1731_ = v___x_1750_;
goto v___jp_1730_;
}
case 3:
{
lean_object* v___x_1751_; 
v___x_1751_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_t_1729_);
v_val_1731_ = v___x_1751_;
goto v___jp_1730_;
}
default: 
{
v_val_1731_ = v_t_1729_;
goto v___jp_1730_;
}
}
v___jp_1730_:
{
switch(lean_ptr_tag(v_val_1731_))
{
case 0:
{
lean_dec_ref_known(v_val_1731_, 2);
lean_dec(v_k_1728_);
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___x_1725_);
return v_acc_1727_;
}
case 1:
{
lean_object* v_vs_1732_; lean_object* v_children_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; uint8_t v___x_1736_; 
v_vs_1732_ = lean_ctor_get(v_val_1731_, 0);
lean_inc_ref(v_vs_1732_);
v_children_1733_ = lean_ctor_get(v_val_1731_, 1);
lean_inc_ref(v_children_1733_);
lean_dec_ref_known(v_val_1731_, 2);
v___x_1734_ = lean_array_get_size(v_vs_1732_);
lean_dec_ref(v_vs_1732_);
v___x_1735_ = lean_unsigned_to_nat(0u);
v___x_1736_ = lean_nat_dec_eq(v___x_1734_, v___x_1735_);
if (v___x_1736_ == 0)
{
lean_dec_ref(v_children_1733_);
lean_dec(v_k_1728_);
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___x_1725_);
return v_acc_1727_;
}
else
{
lean_object* v___x_1737_; uint8_t v___x_1738_; 
v___x_1737_ = lean_array_get_size(v_children_1733_);
lean_dec_ref(v_children_1733_);
v___x_1738_ = lean_nat_dec_eq(v___x_1737_, v___x_1735_);
if (v___x_1738_ == 0)
{
lean_dec(v_k_1728_);
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___x_1725_);
return v_acc_1727_;
}
else
{
lean_object* v___x_1739_; 
v___x_1739_ = l_Lean_PersistentHashMap_erase___redArg(v___x_1725_, v___x_1726_, v_acc_1727_, v_k_1728_);
return v___x_1739_;
}
}
}
case 4:
{
lean_object* v_vs_1740_; lean_object* v_children_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; uint8_t v___x_1744_; 
v_vs_1740_ = lean_ctor_get(v_val_1731_, 0);
lean_inc_ref(v_vs_1740_);
v_children_1741_ = lean_ctor_get(v_val_1731_, 1);
lean_inc_ref(v_children_1741_);
lean_dec_ref_known(v_val_1731_, 2);
v___x_1742_ = lean_array_get_size(v_vs_1740_);
lean_dec_ref(v_vs_1740_);
v___x_1743_ = lean_unsigned_to_nat(0u);
v___x_1744_ = lean_nat_dec_eq(v___x_1742_, v___x_1743_);
if (v___x_1744_ == 0)
{
lean_dec_ref(v_children_1741_);
lean_dec(v_k_1728_);
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___x_1725_);
return v_acc_1727_;
}
else
{
lean_object* v_base_1745_; lean_object* v_updates_1746_; lean_object* v___x_1747_; uint8_t v___x_1748_; 
v_base_1745_ = lean_ctor_get(v_children_1741_, 0);
lean_inc_ref(v_base_1745_);
v_updates_1746_ = lean_ctor_get(v_children_1741_, 1);
lean_inc(v_updates_1746_);
lean_dec_ref(v_children_1741_);
v___x_1747_ = lean_array_get_size(v_base_1745_);
lean_dec_ref(v_base_1745_);
v___x_1748_ = lean_nat_dec_eq(v___x_1747_, v___x_1743_);
if (v___x_1748_ == 0)
{
lean_dec(v_updates_1746_);
lean_dec(v_k_1728_);
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___x_1725_);
return v_acc_1727_;
}
else
{
if (!lean_is_scalar(v_updates_1746_))
{
lean_dec_ref_known(v_updates_1746_, 5);
lean_dec(v_k_1728_);
lean_dec_ref(v___x_1726_);
lean_dec_ref(v___x_1725_);
return v_acc_1727_;
}
else
{
lean_object* v___x_1749_; 
v___x_1749_ = l_Lean_PersistentHashMap_erase___redArg(v___x_1725_, v___x_1726_, v_acc_1727_, v_k_1728_);
return v___x_1749_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__2(lean_object* v___f_1752_, lean_object* v_toPure_1753_, lean_object* v_root_1754_){
_start:
{
lean_object* v___x_1755_; lean_object* v___x_1756_; 
lean_inc_ref(v_root_1754_);
v___x_1755_ = l_Lean_PersistentHashMap_foldl___redArg(v_root_1754_, v___f_1752_, v_root_1754_);
v___x_1756_ = lean_apply_2(v_toPure_1753_, lean_box(0), v___x_1755_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM___redArg(lean_object* v_inst_1762_, lean_object* v_d_1763_, lean_object* v_f_1764_){
_start:
{
lean_object* v_toApplicative_1765_; lean_object* v_toBind_1766_; lean_object* v_toPure_1767_; lean_object* v___f_1768_; lean_object* v___f_1769_; lean_object* v___f_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v_toApplicative_1765_ = lean_ctor_get(v_inst_1762_, 0);
v_toBind_1766_ = lean_ctor_get(v_inst_1762_, 1);
lean_inc(v_toBind_1766_);
v_toPure_1767_ = lean_ctor_get(v_toApplicative_1765_, 1);
lean_inc_ref(v_inst_1762_);
v___f_1768_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1768_, 0, v_inst_1762_);
lean_closure_set(v___f_1768_, 1, v_f_1764_);
v___f_1769_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
lean_inc(v_toPure_1767_);
v___f_1770_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1770_, 0, v___f_1769_);
lean_closure_set(v___f_1770_, 1, v_toPure_1767_);
v___x_1771_ = l_Lean_PersistentHashMap_mapM___redArg(v_inst_1762_, v_d_1763_, v___f_1768_);
v___x_1772_ = lean_apply_4(v_toBind_1766_, lean_box(0), lean_box(0), v___x_1771_, v___f_1770_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArraysM(lean_object* v_m_1773_, lean_object* v_inst_1774_, lean_object* v_00_u03b1_1775_, lean_object* v_00_u03b2_1776_, lean_object* v_d_1777_, lean_object* v_f_1778_){
_start:
{
lean_object* v_toApplicative_1779_; lean_object* v_toBind_1780_; lean_object* v_toPure_1781_; lean_object* v___f_1782_; lean_object* v___f_1783_; lean_object* v___f_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; 
v_toApplicative_1779_ = lean_ctor_get(v_inst_1774_, 0);
v_toBind_1780_ = lean_ctor_get(v_inst_1774_, 1);
lean_inc(v_toBind_1780_);
v_toPure_1781_ = lean_ctor_get(v_toApplicative_1779_, 1);
lean_inc_ref(v_inst_1774_);
v___f_1782_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1782_, 0, v_inst_1774_);
lean_closure_set(v___f_1782_, 1, v_f_1778_);
v___f_1783_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
lean_inc(v_toPure_1781_);
v___f_1784_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1784_, 0, v___f_1783_);
lean_closure_set(v___f_1784_, 1, v_toPure_1781_);
v___x_1785_ = l_Lean_PersistentHashMap_mapM___redArg(v_inst_1774_, v_d_1777_, v___f_1782_);
v___x_1786_ = lean_apply_4(v_toBind_1780_, lean_box(0), lean_box(0), v___x_1785_, v___f_1784_);
return v___x_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__0(lean_object* v_f_1787_, lean_object* v_A_1788_){
_start:
{
lean_object* v___x_1789_; 
v___x_1789_ = lean_apply_1(v_f_1787_, v_A_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__1(lean_object* v___x_1790_, lean_object* v___f_1791_, lean_object* v_t_1792_){
_start:
{
lean_object* v___x_1793_; 
v___x_1793_ = l_Lean_Meta_DiscrTree_Trie_mapArraysM___redArg(v___x_1790_, v_t_1792_, v___f_1791_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays___redArg(lean_object* v_d_1794_, lean_object* v_f_1795_){
_start:
{
lean_object* v___f_1796_; lean_object* v___x_1797_; lean_object* v___f_1798_; lean_object* v___f_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___f_1796_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1796_, 0, v_f_1795_);
v___x_1797_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1798_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1798_, 0, v___x_1797_);
lean_closure_set(v___f_1798_, 1, v___f_1796_);
v___f_1799_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
v___x_1800_ = l_Lean_PersistentHashMap_mapM___redArg(v___x_1797_, v_d_1794_, v___f_1798_);
lean_inc(v___x_1800_);
v___x_1801_ = l_Lean_PersistentHashMap_foldl___redArg(v___x_1800_, v___f_1799_, v___x_1800_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mapArrays(lean_object* v_00_u03b1_1802_, lean_object* v_00_u03b2_1803_, lean_object* v_d_1804_, lean_object* v_f_1805_){
_start:
{
lean_object* v___f_1806_; lean_object* v___x_1807_; lean_object* v___f_1808_; lean_object* v___f_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
v___f_1806_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1806_, 0, v_f_1805_);
v___x_1807_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_fold___redArg___closed__9));
v___f_1808_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_mapArrays___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1808_, 0, v___x_1807_);
lean_closure_set(v___f_1808_, 1, v___f_1806_);
v___f_1809_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mapArraysM___redArg___closed__2));
v___x_1810_ = l_Lean_PersistentHashMap_mapM___redArg(v___x_1807_, v_d_1804_, v___f_1808_);
lean_inc(v___x_1810_);
v___x_1811_ = l_Lean_PersistentHashMap_foldl___redArg(v___x_1810_, v___f_1809_, v___x_1810_);
return v___x_1811_;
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
