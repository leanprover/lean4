// Lean compiler output
// Module: Lean.Meta.Sym.Simp.DiscrTree
// Imports: public import Lean.Meta.Sym.Pattern public import Lean.Meta.DiscrTree.Util import Lean.Meta.Sym.Offset import Lean.Meta.Sym.Eta import Init.Omega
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn_x27(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs_x27(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_Key_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_Meta_Sym_etaReduce(lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint64_t l_Lean_Meta_DiscrTree_Key_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint8_t l_Lean_Meta_DiscrTree_hasNoindexAnnotation(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
uint8_t l_Lean_Meta_Sym_isOffset_x27(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Sym_isQuasiOffset(lean_object*);
lean_object* l_Lean_Meta_DiscrTree_insertKeyValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_ignoreArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_ignoreArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushAllArgs(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_mkPathAux(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_mkPathAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Pattern_mkDiscrTreeKeys(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_insertPattern___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_insertPattern(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey___boxed(lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsTodo(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0_value),((lean_object*)&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_ignoreArg(lean_object* v_infos_1_, lean_object* v_i_2_){
_start:
{
lean_object* v___x_3_; uint8_t v___x_4_; 
v___x_3_ = lean_array_get_size(v_infos_1_);
v___x_4_ = lean_nat_dec_lt(v_i_2_, v___x_3_);
if (v___x_4_ == 0)
{
return v___x_4_;
}
else
{
lean_object* v_info_5_; uint8_t v_isInstance_6_; 
v_info_5_ = lean_array_fget_borrowed(v_infos_1_, v_i_2_);
v_isInstance_6_ = lean_ctor_get_uint8(v_info_5_, 1);
if (v_isInstance_6_ == 0)
{
uint8_t v_isProof_7_; 
v_isProof_7_ = lean_ctor_get_uint8(v_info_5_, 0);
return v_isProof_7_;
}
else
{
return v___x_4_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_ignoreArg___boxed(lean_object* v_infos_8_, lean_object* v_i_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_ignoreArg(v_infos_8_, v_i_9_);
lean_dec(v_i_9_);
lean_dec_ref(v_infos_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushAllArgs(lean_object* v_e_12_, lean_object* v_todo_13_){
_start:
{
if (lean_ptr_tag(v_e_12_) == 5)
{
lean_object* v_fn_14_; lean_object* v_arg_15_; lean_object* v___x_16_; 
v_fn_14_ = lean_ctor_get(v_e_12_, 0);
lean_inc_ref(v_fn_14_);
v_arg_15_ = lean_ctor_get(v_e_12_, 1);
lean_inc_ref(v_arg_15_);
lean_dec_ref_known(v_e_12_, 2);
v___x_16_ = lean_array_push(v_todo_13_, v_arg_15_);
v_e_12_ = v_fn_14_;
v_todo_13_ = v___x_16_;
goto _start;
}
else
{
lean_dec_ref(v_e_12_);
return v_todo_13_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___closed__0(void){
_start:
{
lean_object* v___x_18_; lean_object* v_dummyBVar_19_; 
v___x_18_ = lean_unsigned_to_nat(1000000u);
v_dummyBVar_19_ = l_Lean_Expr_bvar___override(v___x_18_);
return v_dummyBVar_19_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo(lean_object* v_infos_20_, lean_object* v_i_21_, lean_object* v_e_22_, lean_object* v_todo_23_){
_start:
{
if (lean_ptr_tag(v_e_22_) == 5)
{
lean_object* v_fn_24_; lean_object* v_arg_25_; uint8_t v___x_26_; 
v_fn_24_ = lean_ctor_get(v_e_22_, 0);
lean_inc_ref(v_fn_24_);
v_arg_25_ = lean_ctor_get(v_e_22_, 1);
lean_inc_ref(v_arg_25_);
lean_dec_ref_known(v_e_22_, 2);
v___x_26_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_ignoreArg(v_infos_20_, v_i_21_);
if (v___x_26_ == 0)
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_unsigned_to_nat(1u);
v___x_28_ = lean_nat_sub(v_i_21_, v___x_27_);
lean_dec(v_i_21_);
v___x_29_ = lean_array_push(v_todo_23_, v_arg_25_);
v_i_21_ = v___x_28_;
v_e_22_ = v_fn_24_;
v_todo_23_ = v___x_29_;
goto _start;
}
else
{
lean_object* v_dummyBVar_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
lean_dec_ref(v_arg_25_);
v_dummyBVar_31_ = lean_obj_once(&l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___closed__0, &l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___closed__0_once, _init_l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___closed__0);
v___x_32_ = lean_unsigned_to_nat(1u);
v___x_33_ = lean_nat_sub(v_i_21_, v___x_32_);
lean_dec(v_i_21_);
v___x_34_ = lean_array_push(v_todo_23_, v_dummyBVar_31_);
v_i_21_ = v___x_33_;
v_e_22_ = v_fn_24_;
v_todo_23_ = v___x_34_;
goto _start;
}
}
else
{
lean_dec_ref(v_e_22_);
lean_dec(v_i_21_);
return v_todo_23_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo___boxed(lean_object* v_infos_36_, lean_object* v_i_37_, lean_object* v_e_38_, lean_object* v_todo_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo(v_infos_36_, v_i_37_, v_e_38_, v_todo_39_);
lean_dec_ref(v_infos_36_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___redArg(lean_object* v_a_41_, lean_object* v_x_42_){
_start:
{
if (!lean_is_scalar(v_x_42_))
{
lean_object* v_key_44_; lean_object* v_value_45_; lean_object* v_tail_46_; uint8_t v___x_47_; 
v_key_44_ = lean_ctor_get(v_x_42_, 0);
v_value_45_ = lean_ctor_get(v_x_42_, 1);
v_tail_46_ = lean_ctor_get(v_x_42_, 2);
v___x_47_ = lean_name_eq(v_key_44_, v_a_41_);
if (v___x_47_ == 0)
{
v_x_42_ = v_tail_46_;
goto _start;
}
else
{
lean_object* v___x_49_; 
lean_inc(v_value_45_);
v___x_49_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_49_, 0, v_value_45_);
return v___x_49_;
}
}
else
{
lean_object* v___x_43_; 
v___x_43_ = lean_box(0);
return v___x_43_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___redArg___boxed(lean_object* v_a_50_, lean_object* v_x_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___redArg(v_a_50_, v_x_51_);
lean_dec(v_x_51_);
lean_dec(v_a_50_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs(uint8_t v_root_53_, lean_object* v_fnInfos_54_, lean_object* v_todo_55_, lean_object* v_e_56_){
_start:
{
uint8_t v___x_60_; 
v___x_60_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_56_);
if (v___x_60_ == 0)
{
lean_object* v_fn_61_; 
v_fn_61_ = l_Lean_Expr_getAppFn(v_e_56_);
switch(lean_ptr_tag(v_fn_61_))
{
case 9:
{
lean_object* v_a_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
lean_dec_ref(v_e_56_);
v_a_62_ = lean_ctor_get(v_fn_61_, 0);
lean_inc_ref(v_a_62_);
lean_dec_ref_known(v_fn_61_, 1);
v___x_63_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_63_, 0, v_a_62_);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v_todo_55_);
return v___x_64_;
}
case 0:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
lean_dec_ref_known(v_fn_61_, 1);
lean_dec_ref(v_e_56_);
v___x_65_ = lean_box(0);
v___x_66_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_65_);
lean_ctor_set(v___x_66_, 1, v_todo_55_);
return v___x_66_;
}
case 7:
{
lean_object* v_binderType_67_; lean_object* v_body_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
lean_dec_ref(v_e_56_);
v_binderType_67_ = lean_ctor_get(v_fn_61_, 1);
lean_inc_ref(v_binderType_67_);
v_body_68_ = lean_ctor_get(v_fn_61_, 2);
lean_inc_ref(v_body_68_);
lean_dec_ref_known(v_fn_61_, 3);
v___x_69_ = lean_box(5);
v___x_70_ = lean_array_push(v_todo_55_, v_body_68_);
v___x_71_ = lean_array_push(v___x_70_, v_binderType_67_);
v___x_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_69_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
return v___x_72_;
}
case 4:
{
lean_object* v_declName_73_; lean_object* v___y_75_; lean_object* v___y_76_; 
v_declName_73_ = lean_ctor_get(v_fn_61_, 0);
lean_inc(v_declName_73_);
lean_dec_ref_known(v_fn_61_, 2);
if (v_root_53_ == 0)
{
uint8_t v___x_87_; 
v___x_87_ = l_Lean_Meta_Sym_isOffset_x27(v_declName_73_, v_e_56_);
if (v___x_87_ == 0)
{
uint8_t v___x_88_; 
v___x_88_ = l_Lean_Meta_Sym_isQuasiOffset(v_e_56_);
if (v___x_88_ == 0)
{
goto v___jp_79_;
}
else
{
lean_dec(v_declName_73_);
lean_dec_ref(v_e_56_);
goto v___jp_57_;
}
}
else
{
lean_dec(v_declName_73_);
lean_dec_ref(v_e_56_);
goto v___jp_57_;
}
}
else
{
goto v___jp_79_;
}
v___jp_74_:
{
lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_77_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_77_, 0, v_declName_73_);
lean_ctor_set(v___x_77_, 1, v___y_75_);
v___x_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
lean_ctor_set(v___x_78_, 1, v___y_76_);
return v___x_78_;
}
v___jp_79_:
{
lean_object* v_numArgs_80_; lean_object* v___x_81_; 
v_numArgs_80_ = l_Lean_Expr_getAppNumArgs(v_e_56_);
v___x_81_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___redArg(v_declName_73_, v_fnInfos_54_);
if (lean_obj_tag(v___x_81_) == 1)
{
lean_object* v_val_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v_val_82_ = lean_ctor_get(v___x_81_, 0);
lean_inc(v_val_82_);
lean_dec_ref_known(v___x_81_, 1);
v___x_83_ = lean_unsigned_to_nat(1u);
v___x_84_ = lean_nat_sub(v_numArgs_80_, v___x_83_);
v___x_85_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsUsingInfo(v_val_82_, v___x_84_, v_e_56_, v_todo_55_);
lean_dec(v_val_82_);
v___y_75_ = v_numArgs_80_;
v___y_76_ = v___x_85_;
goto v___jp_74_;
}
else
{
lean_object* v___x_86_; 
lean_dec(v___x_81_);
v___x_86_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushAllArgs(v_e_56_, v_todo_55_);
v___y_75_ = v_numArgs_80_;
v___y_76_ = v___x_86_;
goto v___jp_74_;
}
}
}
case 1:
{
lean_object* v_fvarId_89_; lean_object* v_numArgs_90_; lean_object* v_todo_91_; lean_object* v___x_92_; lean_object* v___x_93_; 
v_fvarId_89_ = lean_ctor_get(v_fn_61_, 0);
lean_inc(v_fvarId_89_);
lean_dec_ref_known(v_fn_61_, 1);
v_numArgs_90_ = l_Lean_Expr_getAppNumArgs(v_e_56_);
v_todo_91_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushAllArgs(v_e_56_, v_todo_55_);
v___x_92_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_92_, 0, v_fvarId_89_);
lean_ctor_set(v___x_92_, 1, v_numArgs_90_);
v___x_93_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set(v___x_93_, 1, v_todo_91_);
return v___x_93_;
}
default: 
{
lean_object* v___x_94_; lean_object* v___x_95_; 
lean_dec_ref(v_fn_61_);
lean_dec_ref(v_e_56_);
v___x_94_ = lean_box(1);
v___x_95_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
lean_ctor_set(v___x_95_, 1, v_todo_55_);
return v___x_95_;
}
}
}
else
{
lean_object* v___x_96_; lean_object* v___x_97_; 
lean_dec_ref(v_e_56_);
v___x_96_ = lean_box(0);
v___x_97_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set(v___x_97_, 1, v_todo_55_);
return v___x_97_;
}
v___jp_57_:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = lean_box(0);
v___x_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
lean_ctor_set(v___x_59_, 1, v_todo_55_);
return v___x_59_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs___boxed(lean_object* v_root_98_, lean_object* v_fnInfos_99_, lean_object* v_todo_100_, lean_object* v_e_101_){
_start:
{
uint8_t v_root_boxed_102_; lean_object* v_res_103_; 
v_root_boxed_102_ = lean_unbox(v_root_98_);
v_res_103_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs(v_root_boxed_102_, v_fnInfos_99_, v_todo_100_, v_e_101_);
lean_dec(v_fnInfos_99_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0(lean_object* v_00_u03b2_104_, lean_object* v_a_105_, lean_object* v_x_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___redArg(v_a_105_, v_x_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0___boxed(lean_object* v_00_u03b2_108_, lean_object* v_a_109_, lean_object* v_x_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs_spec__0(v_00_u03b2_108_, v_a_109_, v_x_110_);
lean_dec(v_x_110_);
lean_dec(v_a_109_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_mkPathAux(uint8_t v_root_112_, lean_object* v_fnInfos_113_, lean_object* v_todo_114_, lean_object* v_keys_115_){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; 
v___x_116_ = lean_array_get_size(v_todo_114_);
v___x_117_ = lean_unsigned_to_nat(0u);
v___x_118_ = lean_nat_dec_eq(v___x_116_, v___x_117_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v_e_122_; lean_object* v_todo_123_; lean_object* v___x_124_; lean_object* v_fst_125_; lean_object* v_snd_126_; lean_object* v___x_127_; 
v___x_119_ = l_Lean_instInhabitedExpr;
v___x_120_ = lean_unsigned_to_nat(1u);
v___x_121_ = lean_nat_sub(v___x_116_, v___x_120_);
v_e_122_ = lean_array_get(v___x_119_, v_todo_114_, v___x_121_);
lean_dec(v___x_121_);
v_todo_123_ = lean_array_pop(v_todo_114_);
v___x_124_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgs(v_root_112_, v_fnInfos_113_, v_todo_123_, v_e_122_);
v_fst_125_ = lean_ctor_get(v___x_124_, 0);
lean_inc(v_fst_125_);
v_snd_126_ = lean_ctor_get(v___x_124_, 1);
lean_inc(v_snd_126_);
lean_dec_ref(v___x_124_);
v___x_127_ = lean_array_push(v_keys_115_, v_fst_125_);
v_root_112_ = v___x_118_;
v_todo_114_ = v_snd_126_;
v_keys_115_ = v___x_127_;
goto _start;
}
else
{
lean_dec_ref(v_todo_114_);
return v_keys_115_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_mkPathAux___boxed(lean_object* v_root_129_, lean_object* v_fnInfos_130_, lean_object* v_todo_131_, lean_object* v_keys_132_){
_start:
{
uint8_t v_root_boxed_133_; lean_object* v_res_134_; 
v_root_boxed_133_ = lean_unbox(v_root_129_);
v_res_134_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_mkPathAux(v_root_boxed_133_, v_fnInfos_130_, v_todo_131_, v_keys_132_);
lean_dec(v_fnInfos_130_);
return v_res_134_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity(void){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_unsigned_to_nat(8u);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Pattern_mkDiscrTreeKeys(lean_object* v_p_136_){
_start:
{
lean_object* v_pattern_137_; lean_object* v_fnInfos_138_; lean_object* v___x_139_; lean_object* v_todo_140_; uint8_t v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v_pattern_137_ = lean_ctor_get(v_p_136_, 3);
lean_inc_ref(v_pattern_137_);
v_fnInfos_138_ = lean_ctor_get(v_p_136_, 4);
lean_inc(v_fnInfos_138_);
lean_dec_ref(v_p_136_);
v___x_139_ = lean_unsigned_to_nat(8u);
v_todo_140_ = lean_mk_empty_array_with_capacity(v___x_139_);
v___x_141_ = 1;
lean_inc_ref(v_todo_140_);
v___x_142_ = lean_array_push(v_todo_140_, v_pattern_137_);
v___x_143_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_mkPathAux(v___x_141_, v_fnInfos_138_, v___x_142_, v_todo_140_);
lean_dec(v_fnInfos_138_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_insertPattern___redArg(lean_object* v_inst_144_, lean_object* v_d_145_, lean_object* v_p_146_, lean_object* v_v_147_){
_start:
{
lean_object* v_keys_148_; lean_object* v___x_149_; 
v_keys_148_ = l_Lean_Meta_Sym_Pattern_mkDiscrTreeKeys(v_p_146_);
v___x_149_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_144_, v_d_145_, v_keys_148_, v_v_147_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_insertPattern(lean_object* v_00_u03b1_150_, lean_object* v_inst_151_, lean_object* v_d_152_, lean_object* v_p_153_, lean_object* v_v_154_){
_start:
{
lean_object* v___x_155_; 
v___x_155_ = l_Lean_Meta_Sym_insertPattern___redArg(v_inst_151_, v_d_152_, v_p_153_, v_v_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(lean_object* v_e_156_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l_Lean_Expr_getAppFn_x27(v_e_156_);
switch(lean_ptr_tag(v___x_157_))
{
case 9:
{
lean_object* v_a_158_; lean_object* v___x_159_; 
v_a_158_ = lean_ctor_get(v___x_157_, 0);
lean_inc_ref(v_a_158_);
lean_dec_ref_known(v___x_157_, 1);
v___x_159_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_159_, 0, v_a_158_);
return v___x_159_;
}
case 4:
{
lean_object* v_declName_160_; lean_object* v___x_161_; lean_object* v___x_162_; 
v_declName_160_ = lean_ctor_get(v___x_157_, 0);
lean_inc(v_declName_160_);
lean_dec_ref_known(v___x_157_, 2);
v___x_161_ = l_Lean_Expr_getAppNumArgs_x27(v_e_156_);
v___x_162_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_162_, 0, v_declName_160_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
return v___x_162_;
}
case 1:
{
lean_object* v_fvarId_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_fvarId_163_ = lean_ctor_get(v___x_157_, 0);
lean_inc(v_fvarId_163_);
lean_dec_ref_known(v___x_157_, 1);
v___x_164_ = l_Lean_Expr_getAppNumArgs_x27(v_e_156_);
v___x_165_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_165_, 0, v_fvarId_163_);
lean_ctor_set(v___x_165_, 1, v___x_164_);
return v___x_165_;
}
case 7:
{
lean_object* v___x_166_; 
lean_dec_ref_known(v___x_157_, 3);
v___x_166_ = lean_box(5);
return v___x_166_;
}
default: 
{
lean_object* v___x_167_; 
lean_dec_ref(v___x_157_);
v___x_167_ = lean_box(1);
return v___x_167_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey___boxed(lean_object* v_e_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(v_e_168_);
lean_dec_ref(v_e_168_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(lean_object* v_mctx_172_, lean_object* v_e_173_){
_start:
{
uint8_t v___x_174_; 
v___x_174_ = l_Lean_Expr_hasExprMVar(v_e_173_);
if (v___x_174_ == 0)
{
return v_e_173_;
}
else
{
lean_object* v___x_175_; 
v___x_175_ = l_Lean_Expr_getAppFn(v_e_173_);
if (lean_ptr_tag(v___x_175_) == 2)
{
lean_object* v_mvarId_176_; lean_object* v___x_177_; 
v_mvarId_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_mvarId_176_);
lean_dec_ref_known(v___x_175_, 1);
v___x_177_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_172_, v_mvarId_176_);
lean_dec(v_mvarId_176_);
if (!lean_is_scalar(v___x_177_))
{
lean_object* v_val_178_; lean_object* v___y_180_; uint8_t v___x_184_; 
v_val_178_ = lean_ctor_get(v___x_177_, 0);
lean_inc(v_val_178_);
lean_dec_ref_known(v___x_177_, 1);
v___x_184_ = l_Lean_Expr_isApp(v_e_173_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; 
lean_dec_ref(v_e_173_);
v___x_185_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___closed__0));
v___y_180_ = v___x_185_;
goto v___jp_179_;
}
else
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_186_ = l_Lean_Expr_getAppNumArgs(v_e_173_);
v___x_187_ = lean_mk_empty_array_with_capacity(v___x_186_);
lean_dec(v___x_186_);
v___x_188_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_173_, v___x_187_);
lean_dec_ref(v_e_173_);
v___y_180_ = v___x_188_;
goto v___jp_179_;
}
v___jp_179_:
{
uint8_t v___x_181_; lean_object* v___x_182_; 
v___x_181_ = 0;
v___x_182_ = l_Lean_Expr_betaRev(v_val_178_, v___y_180_, v___x_181_, v___x_181_);
lean_dec_ref(v___y_180_);
v_e_173_ = v___x_182_;
goto _start;
}
}
else
{
return v_e_173_;
}
}
else
{
lean_dec_ref(v___x_175_);
return v_e_173_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___boxed(lean_object* v_mctx_189_, lean_object* v_e_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(v_mctx_189_, v_e_190_);
lean_dec_ref(v_mctx_189_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsTodo(lean_object* v_todo_192_, lean_object* v_e_193_){
_start:
{
switch(lean_ptr_tag(v_e_193_))
{
case 5:
{
lean_object* v_fn_194_; lean_object* v_arg_195_; lean_object* v___x_196_; 
v_fn_194_ = lean_ctor_get(v_e_193_, 0);
lean_inc_ref(v_fn_194_);
v_arg_195_ = lean_ctor_get(v_e_193_, 1);
lean_inc_ref(v_arg_195_);
lean_dec_ref_known(v_e_193_, 2);
v___x_196_ = lean_array_push(v_todo_192_, v_arg_195_);
v_todo_192_ = v___x_196_;
v_e_193_ = v_fn_194_;
goto _start;
}
case 7:
{
lean_object* v_binderType_198_; lean_object* v_body_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v_binderType_198_ = lean_ctor_get(v_e_193_, 1);
lean_inc_ref(v_binderType_198_);
v_body_199_ = lean_ctor_get(v_e_193_, 2);
lean_inc_ref(v_body_199_);
lean_dec_ref_known(v_e_193_, 3);
v___x_200_ = lean_array_push(v_todo_192_, v_body_199_);
v___x_201_ = lean_array_push(v___x_200_, v_binderType_198_);
return v___x_201_;
}
case 10:
{
lean_object* v_expr_202_; 
v_expr_202_ = lean_ctor_get(v_e_193_, 1);
lean_inc_ref(v_expr_202_);
lean_dec_ref_known(v_e_193_, 2);
v_e_193_ = v_expr_202_;
goto _start;
}
default: 
{
lean_dec_ref(v_e_193_);
return v_todo_192_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__1(lean_object* v_mctx_204_, lean_object* v_todo_205_, lean_object* v_ks_206_, lean_object* v_i_207_){
_start:
{
lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_208_ = lean_array_get_size(v_ks_206_);
v___x_209_ = lean_nat_dec_lt(v_i_207_, v___x_208_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
lean_dec(v_i_207_);
v___x_210_ = lean_array_get_size(v_todo_205_);
lean_dec_ref(v_todo_205_);
v___x_211_ = lean_unsigned_to_nat(0u);
v___x_212_ = lean_nat_dec_eq(v___x_210_, v___x_211_);
return v___x_212_;
}
else
{
lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; 
v___x_213_ = lean_array_get_size(v_todo_205_);
v___x_214_ = lean_unsigned_to_nat(0u);
v___x_215_ = lean_nat_dec_eq(v___x_213_, v___x_214_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v_e_219_; lean_object* v_todo_220_; lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_216_ = l_Lean_instInhabitedExpr;
v___x_217_ = lean_unsigned_to_nat(1u);
v___x_218_ = lean_nat_sub(v___x_213_, v___x_217_);
v_e_219_ = lean_array_get(v___x_216_, v_todo_205_, v___x_218_);
lean_dec(v___x_218_);
v_todo_220_ = lean_array_pop(v_todo_205_);
v___x_221_ = lean_array_fget_borrowed(v_ks_206_, v_i_207_);
v___x_222_ = lean_box(0);
v___x_223_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_221_, v___x_222_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; lean_object* v_e_225_; lean_object* v___x_226_; uint8_t v___x_227_; 
v___x_224_ = l_Lean_Meta_Sym_etaReduce(v_e_219_);
lean_dec(v_e_219_);
v_e_225_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(v_mctx_204_, v___x_224_);
v___x_226_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(v_e_225_);
v___x_227_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_221_, v___x_226_);
lean_dec(v___x_226_);
if (v___x_227_ == 0)
{
lean_dec_ref(v_e_225_);
lean_dec_ref(v_todo_220_);
lean_dec(v_i_207_);
return v___x_227_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsTodo(v_todo_220_, v_e_225_);
v___x_229_ = lean_nat_add(v_i_207_, v___x_217_);
lean_dec(v_i_207_);
v_todo_205_ = v___x_228_;
v_i_207_ = v___x_229_;
goto _start;
}
}
else
{
lean_object* v___x_231_; 
lean_dec(v_e_219_);
v___x_231_ = lean_nat_add(v_i_207_, v___x_217_);
lean_dec(v_i_207_);
v_todo_205_ = v_todo_220_;
v_i_207_ = v___x_231_;
goto _start;
}
}
else
{
uint8_t v___x_233_; 
lean_dec(v_i_207_);
lean_dec_ref(v_todo_205_);
v___x_233_ = 0;
return v___x_233_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__1___boxed(lean_object* v_mctx_234_, lean_object* v_todo_235_, lean_object* v_ks_236_, lean_object* v_i_237_){
_start:
{
uint8_t v_res_238_; lean_object* v_r_239_; 
v_res_238_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__1(v_mctx_234_, v_todo_235_, v_ks_236_, v_i_237_);
lean_dec_ref(v_ks_236_);
lean_dec_ref(v_mctx_234_);
v_r_239_ = lean_box(v_res_238_);
return v_r_239_;
}
}
LEAN_EXPORT uint8_t l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___lam__0(lean_object* v_a_240_, lean_object* v_b_241_){
_start:
{
lean_object* v_fst_242_; lean_object* v_fst_243_; uint8_t v___x_244_; 
v_fst_242_ = lean_ctor_get(v_a_240_, 0);
v_fst_243_ = lean_ctor_get(v_b_241_, 0);
v___x_244_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_242_, v_fst_243_);
return v___x_244_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_a_245_, lean_object* v_b_246_){
_start:
{
uint8_t v_res_247_; lean_object* v_r_248_; 
v_res_247_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_245_, v_b_246_);
lean_dec_ref(v_b_246_);
lean_dec_ref(v_a_245_);
v_r_248_ = lean_box(v_res_247_);
return v_r_248_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg(lean_object* v_as_249_, lean_object* v_k_250_, lean_object* v_x_251_, lean_object* v_x_252_){
_start:
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v_m_255_; lean_object* v_a_256_; uint8_t v___x_257_; 
v___x_253_ = lean_nat_add(v_x_251_, v_x_252_);
v___x_254_ = lean_unsigned_to_nat(1u);
v_m_255_ = lean_nat_shiftr(v___x_253_, v___x_254_);
lean_dec(v___x_253_);
v_a_256_ = lean_array_fget_borrowed(v_as_249_, v_m_255_);
v___x_257_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_a_256_, v_k_250_);
if (v___x_257_ == 0)
{
uint8_t v___x_258_; 
lean_dec(v_x_252_);
v___x_258_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___lam__0(v_k_250_, v_a_256_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; 
lean_dec(v_m_255_);
lean_dec(v_x_251_);
lean_inc(v_a_256_);
v___x_259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_259_, 0, v_a_256_);
return v___x_259_;
}
else
{
lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_260_ = lean_unsigned_to_nat(0u);
v___x_261_ = lean_nat_dec_eq(v_m_255_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_262_ = lean_nat_sub(v_m_255_, v___x_254_);
lean_dec(v_m_255_);
v___x_263_ = lean_nat_dec_lt(v___x_262_, v_x_251_);
if (v___x_263_ == 0)
{
v_x_252_ = v___x_262_;
goto _start;
}
else
{
lean_object* v___x_265_; 
lean_dec(v___x_262_);
lean_dec(v_x_251_);
v___x_265_ = lean_box(0);
return v___x_265_;
}
}
else
{
lean_object* v___x_266_; 
lean_dec(v_m_255_);
lean_dec(v_x_251_);
v___x_266_ = lean_box(0);
return v___x_266_;
}
}
}
else
{
uint8_t v___x_267_; 
lean_dec(v_x_251_);
v___x_267_ = lean_nat_dec_lt(v_m_255_, v_x_252_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; 
lean_dec(v_m_255_);
lean_dec(v_x_252_);
v___x_268_ = lean_box(0);
return v___x_268_;
}
else
{
lean_object* v___x_269_; 
v___x_269_ = lean_nat_add(v_m_255_, v___x_254_);
lean_dec(v_m_255_);
v_x_251_ = v___x_269_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg___boxed(lean_object* v_as_271_, lean_object* v_k_272_, lean_object* v_x_273_, lean_object* v_x_274_){
_start:
{
lean_object* v_res_275_; 
v_res_275_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg(v_as_271_, v_k_272_, v_x_273_, v_x_274_);
lean_dec_ref(v_k_272_);
lean_dec_ref(v_as_271_);
return v_res_275_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(lean_object* v_mctx_281_, lean_object* v_todo_282_, lean_object* v_c_283_, lean_object* v_result_284_){
_start:
{
lean_object* v___y_286_; lean_object* v___y_287_; lean_object* v___y_288_; lean_object* v_val_289_; lean_object* v___y_293_; lean_object* v___y_294_; lean_object* v___y_295_; lean_object* v___y_296_; lean_object* v___y_297_; lean_object* v___y_298_; lean_object* v_val_299_; lean_object* v___y_325_; lean_object* v___y_326_; lean_object* v___y_327_; lean_object* v___y_328_; lean_object* v_result_329_; lean_object* v___y_336_; lean_object* v___y_337_; lean_object* v___y_338_; lean_object* v___y_339_; lean_object* v_val_340_; lean_object* v___y_343_; lean_object* v___y_344_; lean_object* v___y_345_; lean_object* v___y_346_; lean_object* v___y_347_; lean_object* v_val_348_; 
if (lean_ptr_tag(v_c_283_) == 3)
{
lean_object* v_keys_366_; lean_object* v_i_367_; lean_object* v_v_368_; uint8_t v___x_369_; 
v_keys_366_ = lean_ctor_get(v_c_283_, 0);
lean_inc_ref(v_keys_366_);
v_i_367_ = lean_ctor_get(v_c_283_, 1);
lean_inc(v_i_367_);
v_v_368_ = lean_ctor_get(v_c_283_, 2);
lean_inc(v_v_368_);
lean_dec_ref_known(v_c_283_, 3);
v___x_369_ = l_Lean_Meta_DiscrTree_Trie_matchesSuffix___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__1(v_mctx_281_, v_todo_282_, v_keys_366_, v_i_367_);
lean_dec_ref(v_keys_366_);
if (v___x_369_ == 0)
{
lean_dec(v_v_368_);
return v_result_284_;
}
else
{
lean_object* v___x_370_; 
v___x_370_ = lean_array_push(v_result_284_, v_v_368_);
return v___x_370_;
}
}
else
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v_val_374_; uint8_t v___x_379_; 
v___x_371_ = lean_array_get_size(v_todo_282_);
v___x_372_ = lean_unsigned_to_nat(0u);
v___x_379_ = lean_nat_dec_eq(v___x_371_, v___x_372_);
if (v___x_379_ == 0)
{
lean_object* v___x_380_; lean_object* v_val_393_; 
v___x_380_ = l_Lean_instInhabitedExpr;
switch(lean_ptr_tag(v_c_283_))
{
case 2:
{
lean_object* v___x_402_; 
lean_inc_ref(v_c_283_);
v___x_402_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v_val_393_ = v___x_402_;
goto v___jp_392_;
}
case 3:
{
lean_object* v___x_403_; 
lean_inc_ref(v_c_283_);
v___x_403_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v_val_393_ = v___x_403_;
goto v___jp_392_;
}
default: 
{
lean_inc_ref(v_c_283_);
v_val_393_ = v_c_283_;
goto v___jp_392_;
}
}
v___jp_381_:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v_e_384_; lean_object* v_todo_385_; lean_object* v___x_386_; lean_object* v_e_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_382_ = lean_unsigned_to_nat(1u);
v___x_383_ = lean_nat_sub(v___x_371_, v___x_382_);
v_e_384_ = lean_array_get(v___x_380_, v_todo_282_, v___x_383_);
lean_dec(v___x_383_);
v_todo_385_ = lean_array_pop(v_todo_282_);
v___x_386_ = l_Lean_Meta_Sym_etaReduce(v_e_384_);
lean_dec(v_e_384_);
v_e_387_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(v_mctx_281_, v___x_386_);
v___x_388_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(v_e_387_);
v___x_389_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2);
switch(lean_ptr_tag(v_c_283_))
{
case 2:
{
lean_object* v___x_390_; 
lean_inc_ref(v_c_283_);
v___x_390_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_343_ = v___x_388_;
v___y_344_ = v_e_387_;
v___y_345_ = v___x_389_;
v___y_346_ = v___x_382_;
v___y_347_ = v_todo_385_;
v_val_348_ = v___x_390_;
goto v___jp_342_;
}
case 3:
{
lean_object* v___x_391_; 
lean_inc_ref(v_c_283_);
v___x_391_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_343_ = v___x_388_;
v___y_344_ = v_e_387_;
v___y_345_ = v___x_389_;
v___y_346_ = v___x_382_;
v___y_347_ = v_todo_385_;
v_val_348_ = v___x_391_;
goto v___jp_342_;
}
default: 
{
lean_inc_ref(v_c_283_);
v___y_343_ = v___x_388_;
v___y_344_ = v_e_387_;
v___y_345_ = v___x_389_;
v___y_346_ = v___x_382_;
v___y_347_ = v_todo_385_;
v_val_348_ = v_c_283_;
goto v___jp_342_;
}
}
}
v___jp_392_:
{
switch(lean_ptr_tag(v_val_393_))
{
case 0:
{
lean_dec_ref_known(v_val_393_, 2);
goto v___jp_381_;
}
case 1:
{
lean_object* v_children_394_; lean_object* v___x_395_; uint8_t v___x_396_; 
v_children_394_ = lean_ctor_get(v_val_393_, 1);
lean_inc_ref(v_children_394_);
lean_dec_ref_known(v_val_393_, 2);
v___x_395_ = lean_array_get_size(v_children_394_);
lean_dec_ref(v_children_394_);
v___x_396_ = lean_nat_dec_eq(v___x_395_, v___x_372_);
if (v___x_396_ == 0)
{
goto v___jp_381_;
}
else
{
lean_dec_ref(v_c_283_);
lean_dec_ref(v_todo_282_);
return v_result_284_;
}
}
case 4:
{
lean_object* v_children_397_; lean_object* v_base_398_; lean_object* v_updates_399_; lean_object* v___x_400_; uint8_t v___x_401_; 
v_children_397_ = lean_ctor_get(v_val_393_, 1);
lean_inc_ref(v_children_397_);
lean_dec_ref_known(v_val_393_, 2);
v_base_398_ = lean_ctor_get(v_children_397_, 0);
lean_inc_ref(v_base_398_);
v_updates_399_ = lean_ctor_get(v_children_397_, 1);
lean_inc(v_updates_399_);
lean_dec_ref(v_children_397_);
v___x_400_ = lean_array_get_size(v_base_398_);
lean_dec_ref(v_base_398_);
v___x_401_ = lean_nat_dec_eq(v___x_400_, v___x_372_);
if (v___x_401_ == 0)
{
lean_dec(v_updates_399_);
goto v___jp_381_;
}
else
{
if (!lean_is_scalar(v_updates_399_))
{
lean_dec_ref_known(v_updates_399_, 5);
goto v___jp_381_;
}
else
{
lean_dec_ref(v_c_283_);
lean_dec_ref(v_todo_282_);
return v_result_284_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec_ref(v_todo_282_);
switch(lean_ptr_tag(v_c_283_))
{
case 2:
{
lean_object* v___x_404_; 
v___x_404_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v_val_374_ = v___x_404_;
goto v___jp_373_;
}
case 3:
{
lean_object* v___x_405_; 
v___x_405_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v_val_374_ = v___x_405_;
goto v___jp_373_;
}
default: 
{
v_val_374_ = v_c_283_;
goto v___jp_373_;
}
}
}
v___jp_373_:
{
if (lean_ptr_tag(v_val_374_) == 0)
{
lean_object* v___x_375_; lean_object* v___x_376_; 
lean_dec_ref_known(v_val_374_, 2);
v___x_375_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0));
v___x_376_ = l_Array_append___redArg(v_result_284_, v___x_375_);
return v___x_376_;
}
else
{
lean_object* v_vs_377_; lean_object* v___x_378_; 
v_vs_377_ = lean_ctor_get(v_val_374_, 0);
lean_inc_ref(v_vs_377_);
lean_dec_ref(v_val_374_);
v___x_378_ = l_Array_append___redArg(v_result_284_, v_vs_377_);
lean_dec_ref(v_vs_377_);
return v___x_378_;
}
}
}
v___jp_285_:
{
lean_object* v___x_290_; 
v___x_290_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsTodo(v___y_288_, v___y_286_);
v_todo_282_ = v___x_290_;
v_c_283_ = v_val_289_;
v_result_284_ = v___y_287_;
goto _start;
}
v___jp_292_:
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
v___x_302_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_300_, v___y_293_);
lean_dec(v___y_293_);
lean_dec(v_key_300_);
if (v___x_302_ == 0)
{
lean_dec_ref(v_child_301_);
lean_dec_ref(v___y_298_);
lean_dec_ref(v___y_295_);
return v___y_296_;
}
else
{
v___y_286_ = v___y_295_;
v___y_287_ = v___y_296_;
v___y_288_ = v___y_298_;
v_val_289_ = v_child_301_;
goto v___jp_285_;
}
}
case 1:
{
lean_object* v_children_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_319_; 
v_children_303_ = lean_ctor_get(v_val_299_, 1);
v_isSharedCheck_319_ = !lean_is_exclusive(v_val_299_);
if (v_isSharedCheck_319_ == 0)
{
lean_object* v_unused_320_; 
v_unused_320_ = lean_ctor_get(v_val_299_, 0);
lean_dec(v_unused_320_);
v___x_305_ = v_val_299_;
v_isShared_306_ = v_isSharedCheck_319_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_children_303_);
lean_dec(v_val_299_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_319_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = lean_array_get_size(v_children_303_);
v___x_309_ = lean_nat_dec_lt(v___x_307_, v___x_308_);
if (v___x_309_ == 0)
{
lean_del_object(v___x_305_);
lean_dec_ref(v_children_303_);
lean_dec_ref(v___y_298_);
lean_dec_ref(v___y_295_);
lean_dec(v___y_293_);
return v___y_296_;
}
else
{
lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_310_ = lean_nat_sub(v___x_308_, v___y_297_);
v___x_311_ = lean_nat_dec_le(v___x_307_, v___x_310_);
if (v___x_311_ == 0)
{
lean_dec(v___x_310_);
lean_del_object(v___x_305_);
lean_dec_ref(v_children_303_);
lean_dec_ref(v___y_298_);
lean_dec_ref(v___y_295_);
lean_dec(v___y_293_);
return v___y_296_;
}
else
{
lean_object* v___x_312_; lean_object* v___x_314_; 
v___x_312_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__1));
if (v_isShared_306_ == 0)
{
lean_ctor_set_tag(v___x_305_, 0);
lean_ctor_set(v___x_305_, 1, v___x_312_);
lean_ctor_set(v___x_305_, 0, v___y_293_);
v___x_314_ = v___x_305_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___y_293_);
lean_ctor_set(v_reuseFailAlloc_318_, 1, v___x_312_);
v___x_314_ = v_reuseFailAlloc_318_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_315_; 
v___x_315_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg(v_children_303_, v___x_314_, v___x_307_, v___x_310_);
lean_dec_ref(v___x_314_);
lean_dec_ref(v_children_303_);
if (!lean_is_scalar(v___x_315_))
{
lean_object* v_val_316_; lean_object* v_snd_317_; 
v_val_316_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_val_316_);
lean_dec_ref_known(v___x_315_, 1);
v_snd_317_ = lean_ctor_get(v_val_316_, 1);
lean_inc(v_snd_317_);
lean_dec(v_val_316_);
v___y_286_ = v___y_295_;
v___y_287_ = v___y_296_;
v___y_288_ = v___y_298_;
v_val_289_ = v_snd_317_;
goto v___jp_285_;
}
else
{
lean_dec_ref(v___y_298_);
lean_dec_ref(v___y_295_);
return v___y_296_;
}
}
}
}
}
}
case 4:
{
lean_object* v_children_321_; lean_object* v___x_322_; 
v_children_321_ = lean_ctor_get(v_val_299_, 1);
lean_inc_ref(v_children_321_);
lean_dec_ref_known(v_val_299_, 2);
lean_inc_ref(v___y_294_);
v___x_322_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_294_, v_children_321_, v___y_293_);
if (!lean_is_scalar(v___x_322_))
{
lean_object* v_val_323_; 
v_val_323_ = lean_ctor_get(v___x_322_, 0);
lean_inc(v_val_323_);
lean_dec_ref_known(v___x_322_, 1);
v___y_286_ = v___y_295_;
v___y_287_ = v___y_296_;
v___y_288_ = v___y_298_;
v_val_289_ = v_val_323_;
goto v___jp_285_;
}
else
{
lean_dec_ref(v___y_298_);
lean_dec_ref(v___y_295_);
return v___y_296_;
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_324_:
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = lean_box(0);
v___x_331_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___y_325_, v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; 
v___x_332_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2);
switch(lean_ptr_tag(v_c_283_))
{
case 2:
{
lean_object* v___x_333_; 
v___x_333_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_293_ = v___y_325_;
v___y_294_ = v___x_332_;
v___y_295_ = v___y_326_;
v___y_296_ = v_result_329_;
v___y_297_ = v___y_327_;
v___y_298_ = v___y_328_;
v_val_299_ = v___x_333_;
goto v___jp_292_;
}
case 3:
{
lean_object* v___x_334_; 
v___x_334_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_293_ = v___y_325_;
v___y_294_ = v___x_332_;
v___y_295_ = v___y_326_;
v___y_296_ = v_result_329_;
v___y_297_ = v___y_327_;
v___y_298_ = v___y_328_;
v_val_299_ = v___x_334_;
goto v___jp_292_;
}
default: 
{
v___y_293_ = v___y_325_;
v___y_294_ = v___x_332_;
v___y_295_ = v___y_326_;
v___y_296_ = v_result_329_;
v___y_297_ = v___y_327_;
v___y_298_ = v___y_328_;
v_val_299_ = v_c_283_;
goto v___jp_292_;
}
}
}
else
{
lean_dec_ref(v___y_328_);
lean_dec_ref(v___y_326_);
lean_dec(v___y_325_);
lean_dec_ref(v_c_283_);
return v_result_329_;
}
}
v___jp_335_:
{
lean_object* v___x_341_; 
lean_inc_ref(v___y_339_);
v___x_341_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_281_, v___y_339_, v_val_340_, v_result_284_);
v___y_325_ = v___y_336_;
v___y_326_ = v___y_337_;
v___y_327_ = v___y_338_;
v___y_328_ = v___y_339_;
v_result_329_ = v___x_341_;
goto v___jp_324_;
}
v___jp_342_:
{
switch(lean_ptr_tag(v_val_348_))
{
case 0:
{
lean_object* v_key_349_; lean_object* v_child_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v_key_349_ = lean_ctor_get(v_val_348_, 0);
lean_inc(v_key_349_);
v_child_350_ = lean_ctor_get(v_val_348_, 1);
lean_inc_ref(v_child_350_);
lean_dec_ref_known(v_val_348_, 2);
v___x_351_ = lean_box(0);
v___x_352_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_349_, v___x_351_);
lean_dec(v_key_349_);
if (v___x_352_ == 0)
{
lean_dec_ref(v_child_350_);
v___y_325_ = v___y_343_;
v___y_326_ = v___y_344_;
v___y_327_ = v___y_346_;
v___y_328_ = v___y_347_;
v_result_329_ = v_result_284_;
goto v___jp_324_;
}
else
{
v___y_336_ = v___y_343_;
v___y_337_ = v___y_344_;
v___y_338_ = v___y_346_;
v___y_339_ = v___y_347_;
v_val_340_ = v_child_350_;
goto v___jp_335_;
}
}
case 1:
{
lean_object* v_children_353_; lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v_children_353_ = lean_ctor_get(v_val_348_, 1);
lean_inc_ref(v_children_353_);
lean_dec_ref_known(v_val_348_, 2);
v___x_354_ = lean_unsigned_to_nat(0u);
v___x_355_ = lean_array_get_size(v_children_353_);
v___x_356_ = lean_nat_dec_lt(v___x_354_, v___x_355_);
if (v___x_356_ == 0)
{
lean_dec_ref(v_children_353_);
v___y_325_ = v___y_343_;
v___y_326_ = v___y_344_;
v___y_327_ = v___y_346_;
v___y_328_ = v___y_347_;
v_result_329_ = v_result_284_;
goto v___jp_324_;
}
else
{
lean_object* v___x_357_; lean_object* v_fst_358_; lean_object* v_snd_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_357_ = lean_array_fget(v_children_353_, v___x_354_);
lean_dec_ref(v_children_353_);
v_fst_358_ = lean_ctor_get(v___x_357_, 0);
lean_inc(v_fst_358_);
v_snd_359_ = lean_ctor_get(v___x_357_, 1);
lean_inc(v_snd_359_);
lean_dec(v___x_357_);
v___x_360_ = lean_box(0);
v___x_361_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_fst_358_, v___x_360_);
lean_dec(v_fst_358_);
if (v___x_361_ == 0)
{
lean_dec(v_snd_359_);
v___y_325_ = v___y_343_;
v___y_326_ = v___y_344_;
v___y_327_ = v___y_346_;
v___y_328_ = v___y_347_;
v_result_329_ = v_result_284_;
goto v___jp_324_;
}
else
{
v___y_336_ = v___y_343_;
v___y_337_ = v___y_344_;
v___y_338_ = v___y_346_;
v___y_339_ = v___y_347_;
v_val_340_ = v_snd_359_;
goto v___jp_335_;
}
}
}
case 4:
{
lean_object* v_children_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v_children_362_ = lean_ctor_get(v_val_348_, 1);
lean_inc_ref(v_children_362_);
lean_dec_ref_known(v_val_348_, 2);
v___x_363_ = lean_box(0);
lean_inc_ref(v___y_345_);
v___x_364_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_345_, v_children_362_, v___x_363_);
if (!lean_is_scalar(v___x_364_))
{
lean_object* v_val_365_; 
v_val_365_ = lean_ctor_get(v___x_364_, 0);
lean_inc(v_val_365_);
lean_dec_ref_known(v___x_364_, 1);
v___y_336_ = v___y_343_;
v___y_337_ = v___y_344_;
v___y_338_ = v___y_346_;
v___y_339_ = v___y_347_;
v_val_340_ = v_val_365_;
goto v___jp_335_;
}
else
{
v___y_325_ = v___y_343_;
v___y_326_ = v___y_344_;
v___y_327_ = v___y_346_;
v___y_328_ = v___y_347_;
v_result_329_ = v_result_284_;
goto v___jp_324_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___boxed(lean_object* v_mctx_406_, lean_object* v_todo_407_, lean_object* v_c_408_, lean_object* v_result_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_406_, v_todo_407_, v_c_408_, v_result_409_);
lean_dec_ref(v_mctx_406_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop___redArg(lean_object* v_mctx_411_, lean_object* v_todo_412_, lean_object* v_c_413_, lean_object* v_result_414_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_411_, v_todo_412_, v_c_413_, v_result_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop___redArg___boxed(lean_object* v_mctx_416_, lean_object* v_todo_417_, lean_object* v_c_418_, lean_object* v_result_419_){
_start:
{
lean_object* v_res_420_; 
v_res_420_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop___redArg(v_mctx_416_, v_todo_417_, v_c_418_, v_result_419_);
lean_dec_ref(v_mctx_416_);
return v_res_420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop(lean_object* v_00_u03b1_421_, lean_object* v_mctx_422_, lean_object* v_todo_423_, lean_object* v_c_424_, lean_object* v_result_425_){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_422_, v_todo_423_, v_c_424_, v_result_425_);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop___boxed(lean_object* v_00_u03b1_427_, lean_object* v_mctx_428_, lean_object* v_todo_429_, lean_object* v_c_430_, lean_object* v_result_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop(v_00_u03b1_427_, v_mctx_428_, v_todo_429_, v_c_430_, v_result_431_);
lean_dec_ref(v_mctx_428_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0(lean_object* v_mctx_433_, lean_object* v_00_u03b1_434_, lean_object* v_todo_435_, lean_object* v_c_436_, lean_object* v_result_437_){
_start:
{
lean_object* v___x_438_; 
v___x_438_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_433_, v_todo_435_, v_c_436_, v_result_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___boxed(lean_object* v_mctx_439_, lean_object* v_00_u03b1_440_, lean_object* v_todo_441_, lean_object* v_c_442_, lean_object* v_result_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0(v_mctx_439_, v_00_u03b1_440_, v_todo_441_, v_c_442_, v_result_443_);
lean_dec_ref(v_mctx_439_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0(lean_object* v_00_u03b1_445_, lean_object* v_as_446_, lean_object* v_k_447_, lean_object* v_x_448_, lean_object* v_x_449_, lean_object* v_x_450_){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___redArg(v_as_446_, v_k_447_, v_x_448_, v_x_449_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_452_, lean_object* v_as_453_, lean_object* v_k_454_, lean_object* v_x_455_, lean_object* v_x_456_, lean_object* v_x_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_Array_binSearchAux___at___00Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0_spec__0(v_00_u03b1_452_, v_as_453_, v_k_454_, v_x_455_, v_x_456_, v_x_457_);
lean_dec_ref(v_k_454_);
lean_dec_ref(v_as_453_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_459_, lean_object* v_vals_460_, lean_object* v_k_461_, lean_object* v_miss_462_, size_t v_i_463_){
_start:
{
size_t v___x_464_; uint8_t v___x_465_; 
v___x_464_ = lean_array_size(v_keys_459_);
v___x_465_ = lean_usize_dec_lt(v_i_463_, v___x_464_);
if (v___x_465_ == 0)
{
lean_inc(v_miss_462_);
return v_miss_462_;
}
else
{
lean_object* v_key_466_; uint8_t v___x_467_; 
v_key_466_ = lean_array_uget_borrowed(v_keys_459_, v_i_463_);
v___x_467_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_461_, v_key_466_);
if (v___x_467_ == 0)
{
size_t v___x_468_; size_t v___x_469_; 
v___x_468_ = ((size_t)1ULL);
v___x_469_ = lean_usize_add(v_i_463_, v___x_468_);
v_i_463_ = v___x_469_;
goto _start;
}
else
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = lean_array_uget_borrowed(v_vals_460_, v_i_463_);
lean_inc(v___x_471_);
v___x_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_473_, lean_object* v_vals_474_, lean_object* v_k_475_, lean_object* v_miss_476_, lean_object* v_i_477_){
_start:
{
size_t v_i_boxed_478_; lean_object* v_res_479_; 
v_i_boxed_478_ = lean_unbox_usize(v_i_477_);
lean_dec(v_i_477_);
v_res_479_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(v_keys_473_, v_vals_474_, v_k_475_, v_miss_476_, v_i_boxed_478_);
lean_dec(v_miss_476_);
lean_dec(v_k_475_);
lean_dec_ref(v_vals_474_);
lean_dec_ref(v_keys_473_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(lean_object* v_x_480_, size_t v_x_481_, lean_object* v_x_482_){
_start:
{
if (lean_ptr_tag(v_x_480_) == 0)
{
lean_object* v_es_483_; lean_object* v___x_484_; size_t v___x_485_; size_t v___x_486_; lean_object* v_j_487_; lean_object* v___x_488_; 
v_es_483_ = lean_ctor_get(v_x_480_, 0);
v___x_484_ = lean_box(2);
v___x_485_ = ((size_t)31ULL);
v___x_486_ = lean_usize_land(v_x_481_, v___x_485_);
v_j_487_ = lean_usize_to_nat(v___x_486_);
v___x_488_ = lean_array_get_borrowed(v___x_484_, v_es_483_, v_j_487_);
lean_dec(v_j_487_);
switch(lean_obj_tag(v___x_488_))
{
case 0:
{
lean_object* v_key_489_; lean_object* v_val_490_; uint8_t v___x_491_; 
v_key_489_ = lean_ctor_get(v___x_488_, 0);
v_val_490_ = lean_ctor_get(v___x_488_, 1);
v___x_491_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_x_482_, v_key_489_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; 
v___x_492_ = lean_box(0);
return v___x_492_;
}
else
{
lean_object* v___x_493_; 
lean_inc(v_val_490_);
v___x_493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_493_, 0, v_val_490_);
return v___x_493_;
}
}
case 1:
{
lean_object* v_node_494_; size_t v___x_495_; size_t v___x_496_; 
v_node_494_ = lean_ctor_get(v___x_488_, 0);
v___x_495_ = ((size_t)5ULL);
v___x_496_ = lean_usize_shift_right(v_x_481_, v___x_495_);
v_x_480_ = v_node_494_;
v_x_481_ = v___x_496_;
goto _start;
}
case 2:
{
lean_object* v___x_498_; 
v___x_498_ = lean_box(0);
return v___x_498_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_499_; lean_object* v_vs_500_; lean_object* v___x_501_; size_t v_i_502_; lean_object* v___x_503_; 
v_ks_499_ = lean_ctor_get(v_x_480_, 0);
v_vs_500_ = lean_ctor_get(v_x_480_, 1);
v___x_501_ = lean_box(0);
v_i_502_ = ((size_t)0ULL);
v___x_503_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(v_ks_499_, v_vs_500_, v_x_482_, v___x_501_, v_i_502_);
return v___x_503_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg___boxed(lean_object* v_x_504_, lean_object* v_x_505_, lean_object* v_x_506_){
_start:
{
size_t v_x_252__boxed_507_; lean_object* v_res_508_; 
v_x_252__boxed_507_ = lean_unbox_usize(v_x_505_);
lean_dec(v_x_505_);
v_res_508_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(v_x_504_, v_x_252__boxed_507_, v_x_506_);
lean_dec(v_x_506_);
lean_dec_ref(v_x_504_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(lean_object* v_x_509_, lean_object* v_x_510_){
_start:
{
uint64_t v___x_511_; size_t v___x_512_; lean_object* v___x_513_; 
v___x_511_ = l_Lean_Meta_DiscrTree_Key_hash(v_x_510_);
v___x_512_ = lean_uint64_to_usize(v___x_511_);
v___x_513_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(v_x_509_, v___x_512_, v_x_510_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg___boxed(lean_object* v_x_514_, lean_object* v_x_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_x_514_, v_x_515_);
lean_dec(v_x_515_);
lean_dec_ref(v_x_514_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___redArg(lean_object* v_mctx_517_, lean_object* v_d_518_, lean_object* v_e_519_){
_start:
{
lean_object* v___y_521_; lean_object* v_val_531_; lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_534_ = lean_box(0);
v___x_535_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_d_518_, v___x_534_);
if (!lean_is_scalar(v___x_535_))
{
lean_object* v_val_538_; 
v_val_538_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_val_538_);
lean_dec_ref_known(v___x_535_, 1);
switch(lean_obj_tag(v_val_538_))
{
case 2:
{
lean_object* v___x_539_; 
v___x_539_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_538_);
v_val_531_ = v___x_539_;
goto v___jp_530_;
}
case 3:
{
lean_object* v___x_540_; 
v___x_540_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_538_);
v_val_531_ = v___x_540_;
goto v___jp_530_;
}
default: 
{
v_val_531_ = v_val_538_;
goto v___jp_530_;
}
}
}
else
{
lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_536_ = lean_unsigned_to_nat(8u);
v___x_537_ = lean_mk_empty_array_with_capacity(v___x_536_);
v___y_521_ = v___x_537_;
goto v___jp_520_;
}
v___jp_520_:
{
lean_object* v___x_522_; lean_object* v_e_523_; lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_522_ = l_Lean_Meta_Sym_etaReduce(v_e_519_);
v_e_523_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(v_mctx_517_, v___x_522_);
v___x_524_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(v_e_523_);
v___x_525_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_d_518_, v___x_524_);
lean_dec(v___x_524_);
if (!lean_is_scalar(v___x_525_))
{
lean_object* v_val_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v_val_526_ = lean_ctor_get(v___x_525_, 0);
lean_inc(v_val_526_);
lean_dec_ref_known(v___x_525_, 1);
v___x_527_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___closed__0));
v___x_528_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsTodo(v___x_527_, v_e_523_);
v___x_529_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_517_, v___x_528_, v_val_526_, v___y_521_);
return v___x_529_;
}
else
{
lean_dec_ref(v_e_523_);
return v___y_521_;
}
}
v___jp_530_:
{
if (lean_ptr_tag(v_val_531_) == 0)
{
lean_object* v___x_532_; 
lean_dec_ref_known(v_val_531_, 2);
v___x_532_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0));
v___y_521_ = v___x_532_;
goto v___jp_520_;
}
else
{
lean_object* v_vs_533_; 
v_vs_533_ = lean_ctor_get(v_val_531_, 0);
lean_inc_ref(v_vs_533_);
lean_dec_ref(v_val_531_);
v___y_521_ = v_vs_533_;
goto v___jp_520_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___redArg___boxed(lean_object* v_mctx_541_, lean_object* v_d_542_, lean_object* v_e_543_){
_start:
{
lean_object* v_res_544_; 
v_res_544_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_541_, v_d_542_, v_e_543_);
lean_dec_ref(v_e_543_);
lean_dec_ref(v_d_542_);
lean_dec_ref(v_mctx_541_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch(lean_object* v_00_u03b1_545_, lean_object* v_mctx_546_, lean_object* v_d_547_, lean_object* v_e_548_){
_start:
{
lean_object* v___x_549_; 
v___x_549_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_546_, v_d_547_, v_e_548_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___boxed(lean_object* v_00_u03b1_550_, lean_object* v_mctx_551_, lean_object* v_d_552_, lean_object* v_e_553_){
_start:
{
lean_object* v_res_554_; 
v_res_554_ = l_Lean_Meta_Sym_getMatch(v_00_u03b1_550_, v_mctx_551_, v_d_552_, v_e_553_);
lean_dec_ref(v_e_553_);
lean_dec_ref(v_d_552_);
lean_dec_ref(v_mctx_551_);
return v_res_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0(lean_object* v_00_u03b2_555_, lean_object* v_x_556_, lean_object* v_x_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_x_556_, v_x_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___boxed(lean_object* v_00_u03b2_559_, lean_object* v_x_560_, lean_object* v_x_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0(v_00_u03b2_559_, v_x_560_, v_x_561_);
lean_dec(v_x_561_);
lean_dec_ref(v_x_560_);
return v_res_562_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0(lean_object* v_00_u03b2_563_, lean_object* v_x_564_, size_t v_x_565_, lean_object* v_x_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(v_x_564_, v_x_565_, v_x_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___boxed(lean_object* v_00_u03b2_568_, lean_object* v_x_569_, lean_object* v_x_570_, lean_object* v_x_571_){
_start:
{
size_t v_x_376__boxed_572_; lean_object* v_res_573_; 
v_x_376__boxed_572_ = lean_unbox_usize(v_x_570_);
lean_dec(v_x_570_);
v_res_573_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0(v_00_u03b2_568_, v_x_569_, v_x_376__boxed_572_, v_x_571_);
lean_dec(v_x_571_);
lean_dec_ref(v_x_569_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_574_, lean_object* v_keys_575_, lean_object* v_vals_576_, lean_object* v_heq_577_, lean_object* v_k_578_, lean_object* v_miss_579_, size_t v_i_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(v_keys_575_, v_vals_576_, v_k_578_, v_miss_579_, v_i_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_582_, lean_object* v_keys_583_, lean_object* v_vals_584_, lean_object* v_heq_585_, lean_object* v_k_586_, lean_object* v_miss_587_, lean_object* v_i_588_){
_start:
{
size_t v_i_boxed_589_; lean_object* v_res_590_; 
v_i_boxed_589_ = lean_unbox_usize(v_i_588_);
lean_dec(v_i_588_);
v_res_590_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1(v_00_u03b2_582_, v_keys_583_, v_vals_584_, v_heq_585_, v_k_586_, v_miss_587_, v_i_boxed_589_);
lean_dec(v_miss_587_);
lean_dec(v_k_586_);
lean_dec_ref(v_vals_584_);
lean_dec_ref(v_keys_583_);
return v_res_590_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(lean_object* v_d_591_, lean_object* v_k_592_){
_start:
{
lean_object* v_k_594_; 
switch(lean_obj_tag(v_k_592_))
{
case 4:
{
lean_object* v_a_598_; lean_object* v_a_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_611_; 
v_a_598_ = lean_ctor_get(v_k_592_, 0);
v_a_599_ = lean_ctor_get(v_k_592_, 1);
v_isSharedCheck_611_ = !lean_is_exclusive(v_k_592_);
if (v_isSharedCheck_611_ == 0)
{
v___x_601_ = v_k_592_;
v_isShared_602_ = v_isSharedCheck_611_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_a_599_);
lean_inc(v_a_598_);
lean_dec(v_k_592_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_611_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v_zero_603_; uint8_t v_isZero_604_; 
v_zero_603_ = lean_unsigned_to_nat(0u);
v_isZero_604_ = lean_nat_dec_eq(v_a_599_, v_zero_603_);
if (v_isZero_604_ == 0)
{
lean_object* v_one_605_; lean_object* v_n_606_; lean_object* v___x_608_; 
v_one_605_ = lean_unsigned_to_nat(1u);
v_n_606_ = lean_nat_sub(v_a_599_, v_one_605_);
lean_dec(v_a_599_);
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 1, v_n_606_);
v___x_608_ = v___x_601_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_a_598_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_n_606_);
v___x_608_ = v_reuseFailAlloc_609_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
v_k_594_ = v___x_608_;
goto v___jp_593_;
}
}
else
{
uint8_t v___x_610_; 
lean_del_object(v___x_601_);
lean_dec(v_a_599_);
lean_dec(v_a_598_);
v___x_610_ = 0;
return v___x_610_;
}
}
}
case 3:
{
lean_object* v_a_612_; lean_object* v_a_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_625_; 
v_a_612_ = lean_ctor_get(v_k_592_, 0);
v_a_613_ = lean_ctor_get(v_k_592_, 1);
v_isSharedCheck_625_ = !lean_is_exclusive(v_k_592_);
if (v_isSharedCheck_625_ == 0)
{
v___x_615_ = v_k_592_;
v_isShared_616_ = v_isSharedCheck_625_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_a_613_);
lean_inc(v_a_612_);
lean_dec(v_k_592_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_625_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v_zero_617_; uint8_t v_isZero_618_; 
v_zero_617_ = lean_unsigned_to_nat(0u);
v_isZero_618_ = lean_nat_dec_eq(v_a_613_, v_zero_617_);
if (v_isZero_618_ == 0)
{
lean_object* v_one_619_; lean_object* v_n_620_; lean_object* v___x_622_; 
v_one_619_ = lean_unsigned_to_nat(1u);
v_n_620_ = lean_nat_sub(v_a_613_, v_one_619_);
lean_dec(v_a_613_);
if (v_isShared_616_ == 0)
{
lean_ctor_set(v___x_615_, 1, v_n_620_);
v___x_622_ = v___x_615_;
goto v_reusejp_621_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v_a_612_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v_n_620_);
v___x_622_ = v_reuseFailAlloc_623_;
goto v_reusejp_621_;
}
v_reusejp_621_:
{
v_k_594_ = v___x_622_;
goto v___jp_593_;
}
}
else
{
uint8_t v___x_624_; 
lean_del_object(v___x_615_);
lean_dec(v_a_613_);
lean_dec(v_a_612_);
v___x_624_ = 0;
return v___x_624_;
}
}
}
default: 
{
uint8_t v___x_626_; 
lean_dec(v_k_592_);
v___x_626_ = 0;
return v___x_626_;
}
}
v___jp_593_:
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_d_591_, v_k_594_);
if (!lean_is_scalar(v___x_595_))
{
uint8_t v___x_597_; 
lean_dec_ref_known(v___x_595_, 1);
lean_dec(v_k_594_);
v___x_597_ = 1;
return v___x_597_;
}
else
{
v_k_592_ = v_k_594_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object* v_d_627_, lean_object* v_k_628_){
_start:
{
uint8_t v_res_629_; lean_object* v_r_630_; 
v_res_629_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(v_d_627_, v_k_628_);
lean_dec_ref(v_d_627_);
v_r_630_ = lean_box(v_res_629_);
return v_r_630_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix(lean_object* v_00_u03b1_631_, lean_object* v_d_632_, lean_object* v_k_633_){
_start:
{
uint8_t v___x_634_; 
v___x_634_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(v_d_632_, v_k_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___boxed(lean_object* v_00_u03b1_635_, lean_object* v_d_636_, lean_object* v_k_637_){
_start:
{
uint8_t v_res_638_; lean_object* v_r_639_; 
v_res_638_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix(v_00_u03b1_635_, v_d_636_, v_k_637_);
lean_dec_ref(v_d_636_);
v_r_639_ = lean_box(v_res_638_);
return v_r_639_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(lean_object* v_numExtra_640_, size_t v_sz_641_, size_t v_i_642_, lean_object* v_bs_643_){
_start:
{
uint8_t v___x_644_; 
v___x_644_ = lean_usize_dec_lt(v_i_642_, v_sz_641_);
if (v___x_644_ == 0)
{
lean_dec(v_numExtra_640_);
return v_bs_643_;
}
else
{
lean_object* v_v_645_; lean_object* v___x_646_; lean_object* v_bs_x27_647_; lean_object* v___x_648_; size_t v___x_649_; size_t v___x_650_; lean_object* v___x_651_; 
v_v_645_ = lean_array_uget(v_bs_643_, v_i_642_);
v___x_646_ = lean_unsigned_to_nat(0u);
v_bs_x27_647_ = lean_array_uset(v_bs_643_, v_i_642_, v___x_646_);
lean_inc(v_numExtra_640_);
v___x_648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_648_, 0, v_v_645_);
lean_ctor_set(v___x_648_, 1, v_numExtra_640_);
v___x_649_ = ((size_t)1ULL);
v___x_650_ = lean_usize_add(v_i_642_, v___x_649_);
v___x_651_ = lean_array_uset(v_bs_x27_647_, v_i_642_, v___x_648_);
v_i_642_ = v___x_650_;
v_bs_643_ = v___x_651_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object* v_numExtra_653_, lean_object* v_sz_654_, lean_object* v_i_655_, lean_object* v_bs_656_){
_start:
{
size_t v_sz_boxed_657_; size_t v_i_boxed_658_; lean_object* v_res_659_; 
v_sz_boxed_657_ = lean_unbox_usize(v_sz_654_);
lean_dec(v_sz_654_);
v_i_boxed_658_ = lean_unbox_usize(v_i_655_);
lean_dec(v_i_655_);
v_res_659_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(v_numExtra_653_, v_sz_boxed_657_, v_i_boxed_658_, v_bs_656_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(lean_object* v_mctx_660_, lean_object* v_d_661_, lean_object* v_e_662_, lean_object* v_numExtra_663_, lean_object* v_result_664_){
_start:
{
lean_object* v___x_665_; size_t v_sz_666_; size_t v___x_667_; lean_object* v___x_668_; lean_object* v_result_669_; lean_object* v_e_670_; uint8_t v___x_671_; 
v___x_665_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_660_, v_d_661_, v_e_662_);
v_sz_666_ = lean_array_size(v___x_665_);
v___x_667_ = ((size_t)0ULL);
lean_inc(v_numExtra_663_);
v___x_668_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(v_numExtra_663_, v_sz_666_, v___x_667_, v___x_665_);
v_result_669_ = l_Array_append___redArg(v_result_664_, v___x_668_);
lean_dec_ref(v___x_668_);
v_e_670_ = l_Lean_Expr_consumeMData(v_e_662_);
lean_dec_ref(v_e_662_);
v___x_671_ = l_Lean_Expr_isApp(v_e_670_);
if (v___x_671_ == 0)
{
lean_dec_ref(v_e_670_);
lean_dec(v_numExtra_663_);
return v_result_669_;
}
else
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_672_ = l_Lean_Expr_appFn_x21(v_e_670_);
lean_dec_ref(v_e_670_);
v___x_673_ = lean_unsigned_to_nat(1u);
v___x_674_ = lean_nat_add(v_numExtra_663_, v___x_673_);
lean_dec(v_numExtra_663_);
v_e_662_ = v___x_672_;
v_numExtra_663_ = v___x_674_;
v_result_664_ = v_result_669_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg___boxed(lean_object* v_mctx_676_, lean_object* v_d_677_, lean_object* v_e_678_, lean_object* v_numExtra_679_, lean_object* v_result_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(v_mctx_676_, v_d_677_, v_e_678_, v_numExtra_679_, v_result_680_);
lean_dec_ref(v_d_677_);
lean_dec_ref(v_mctx_676_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go(lean_object* v_00_u03b1_682_, lean_object* v_mctx_683_, lean_object* v_d_684_, lean_object* v_e_685_, lean_object* v_numExtra_686_, lean_object* v_result_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(v_mctx_683_, v_d_684_, v_e_685_, v_numExtra_686_, v_result_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___boxed(lean_object* v_00_u03b1_689_, lean_object* v_mctx_690_, lean_object* v_d_691_, lean_object* v_e_692_, lean_object* v_numExtra_693_, lean_object* v_result_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go(v_00_u03b1_689_, v_mctx_690_, v_d_691_, v_e_692_, v_numExtra_693_, v_result_694_);
lean_dec_ref(v_d_691_);
lean_dec_ref(v_mctx_690_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0(lean_object* v_00_u03b1_696_, lean_object* v_numExtra_697_, size_t v_sz_698_, size_t v_i_699_, lean_object* v_bs_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(v_numExtra_697_, v_sz_698_, v_i_699_, v_bs_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___boxed(lean_object* v_00_u03b1_702_, lean_object* v_numExtra_703_, lean_object* v_sz_704_, lean_object* v_i_705_, lean_object* v_bs_706_){
_start:
{
size_t v_sz_boxed_707_; size_t v_i_boxed_708_; lean_object* v_res_709_; 
v_sz_boxed_707_ = lean_unbox_usize(v_sz_704_);
lean_dec(v_sz_704_);
v_i_boxed_708_ = lean_unbox_usize(v_i_705_);
lean_dec(v_i_705_);
v_res_709_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0(v_00_u03b1_702_, v_numExtra_703_, v_sz_boxed_707_, v_i_boxed_708_, v_bs_706_);
return v_res_709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(size_t v_sz_710_, size_t v_i_711_, lean_object* v_bs_712_){
_start:
{
uint8_t v___x_713_; 
v___x_713_ = lean_usize_dec_lt(v_i_711_, v_sz_710_);
if (v___x_713_ == 0)
{
return v_bs_712_;
}
else
{
lean_object* v_v_714_; lean_object* v___x_715_; lean_object* v_bs_x27_716_; lean_object* v___x_717_; size_t v___x_718_; size_t v___x_719_; lean_object* v___x_720_; 
v_v_714_ = lean_array_uget(v_bs_712_, v_i_711_);
v___x_715_ = lean_unsigned_to_nat(0u);
v_bs_x27_716_ = lean_array_uset(v_bs_712_, v_i_711_, v___x_715_);
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v_v_714_);
lean_ctor_set(v___x_717_, 1, v___x_715_);
v___x_718_ = ((size_t)1ULL);
v___x_719_ = lean_usize_add(v_i_711_, v___x_718_);
v___x_720_ = lean_array_uset(v_bs_x27_716_, v_i_711_, v___x_717_);
v_i_711_ = v___x_719_;
v_bs_712_ = v___x_720_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg___boxed(lean_object* v_sz_722_, lean_object* v_i_723_, lean_object* v_bs_724_){
_start:
{
size_t v_sz_boxed_725_; size_t v_i_boxed_726_; lean_object* v_res_727_; 
v_sz_boxed_725_ = lean_unbox_usize(v_sz_722_);
lean_dec(v_sz_722_);
v_i_boxed_726_ = lean_unbox_usize(v_i_723_);
lean_dec(v_i_723_);
v_res_727_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(v_sz_boxed_725_, v_i_boxed_726_, v_bs_724_);
return v_res_727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___redArg(lean_object* v_mctx_728_, lean_object* v_d_729_, lean_object* v_e_730_){
_start:
{
lean_object* v___x_731_; lean_object* v_e_732_; lean_object* v_e_733_; lean_object* v_result_734_; size_t v_sz_735_; size_t v___x_736_; lean_object* v_result_737_; uint8_t v___x_738_; 
v___x_731_ = l_Lean_Meta_Sym_etaReduce(v_e_730_);
v_e_732_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(v_mctx_728_, v___x_731_);
v_e_733_ = l_Lean_Expr_consumeMData(v_e_732_);
lean_dec_ref(v_e_732_);
v_result_734_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_728_, v_d_729_, v_e_733_);
v_sz_735_ = lean_array_size(v_result_734_);
v___x_736_ = ((size_t)0ULL);
v_result_737_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(v_sz_735_, v___x_736_, v_result_734_);
v___x_738_ = l_Lean_Expr_isApp(v_e_733_);
if (v___x_738_ == 0)
{
lean_dec_ref(v_e_733_);
return v_result_737_;
}
else
{
lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_739_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(v_e_733_);
v___x_740_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(v_d_729_, v___x_739_);
if (v___x_740_ == 0)
{
lean_dec_ref(v_e_733_);
return v_result_737_;
}
else
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_741_ = l_Lean_Expr_appFn_x21(v_e_733_);
lean_dec_ref(v_e_733_);
v___x_742_ = lean_unsigned_to_nat(1u);
v___x_743_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(v_mctx_728_, v_d_729_, v___x_741_, v___x_742_, v_result_737_);
return v___x_743_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___redArg___boxed(lean_object* v_mctx_744_, lean_object* v_d_745_, lean_object* v_e_746_){
_start:
{
lean_object* v_res_747_; 
v_res_747_ = l_Lean_Meta_Sym_getMatchWithExtra___redArg(v_mctx_744_, v_d_745_, v_e_746_);
lean_dec_ref(v_e_746_);
lean_dec_ref(v_d_745_);
lean_dec_ref(v_mctx_744_);
return v_res_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra(lean_object* v_00_u03b1_748_, lean_object* v_mctx_749_, lean_object* v_d_750_, lean_object* v_e_751_){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = l_Lean_Meta_Sym_getMatchWithExtra___redArg(v_mctx_749_, v_d_750_, v_e_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___boxed(lean_object* v_00_u03b1_753_, lean_object* v_mctx_754_, lean_object* v_d_755_, lean_object* v_e_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_Lean_Meta_Sym_getMatchWithExtra(v_00_u03b1_753_, v_mctx_754_, v_d_755_, v_e_756_);
lean_dec_ref(v_e_756_);
lean_dec_ref(v_d_755_);
lean_dec_ref(v_mctx_754_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0(lean_object* v_00_u03b1_758_, size_t v_sz_759_, size_t v_i_760_, lean_object* v_bs_761_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(v_sz_759_, v_i_760_, v_bs_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___boxed(lean_object* v_00_u03b1_763_, lean_object* v_sz_764_, lean_object* v_i_765_, lean_object* v_bs_766_){
_start:
{
size_t v_sz_boxed_767_; size_t v_i_boxed_768_; lean_object* v_res_769_; 
v_sz_boxed_767_ = lean_unbox_usize(v_sz_764_);
lean_dec(v_sz_764_);
v_i_boxed_768_ = lean_unbox_usize(v_i_765_);
lean_dec(v_i_765_);
v_res_769_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0(v_00_u03b1_763_, v_sz_boxed_767_, v_i_boxed_768_, v_bs_766_);
return v_res_769_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Pattern(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_DiscrTree_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Offset(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Eta(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_DiscrTree(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DiscrTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Offset(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Eta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity = _init_l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity();
lean_mark_persistent(l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_initCapacity);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_DiscrTree(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Pattern(uint8_t builtin);
lean_object* initialize_Lean_Meta_DiscrTree_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Offset(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Eta(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_DiscrTree(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_DiscrTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Offset(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Eta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_DiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_DiscrTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_DiscrTree(builtin);
}
#ifdef __cplusplus
}
#endif
