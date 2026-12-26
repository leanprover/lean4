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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_e_12_) == 5)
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
if (lean_obj_tag(v_e_22_) == 5)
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
if (lean_obj_tag(v_x_42_) == 0)
{
lean_object* v___x_43_; 
v___x_43_ = lean_box(0);
return v___x_43_;
}
else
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
switch(lean_obj_tag(v_fn_61_))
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
switch(lean_obj_tag(v___x_157_))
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
if (lean_obj_tag(v___x_175_) == 2)
{
lean_object* v_mvarId_176_; lean_object* v___x_177_; 
v_mvarId_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc(v_mvarId_176_);
lean_dec_ref_known(v___x_175_, 1);
v___x_177_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_172_, v_mvarId_176_);
lean_dec(v_mvarId_176_);
if (lean_obj_tag(v___x_177_) == 0)
{
return v_e_173_;
}
else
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
switch(lean_obj_tag(v_e_193_))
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
lean_object* v___x_267_; uint8_t v___x_268_; 
lean_dec(v_x_251_);
v___x_267_ = lean_nat_add(v_m_255_, v___x_254_);
lean_dec(v_m_255_);
v___x_268_ = lean_nat_dec_le(v___x_267_, v_x_252_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; 
lean_dec(v___x_267_);
lean_dec(v_x_252_);
v___x_269_ = lean_box(0);
return v___x_269_;
}
else
{
v_x_251_ = v___x_267_;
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
if (lean_obj_tag(v_c_283_) == 3)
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
switch(lean_obj_tag(v_c_283_))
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
switch(lean_obj_tag(v_c_283_))
{
case 2:
{
lean_object* v___x_390_; 
lean_inc_ref(v_c_283_);
v___x_390_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_343_ = v_todo_385_;
v___y_344_ = v_e_387_;
v___y_345_ = v___x_389_;
v___y_346_ = v___x_388_;
v___y_347_ = v___x_382_;
v_val_348_ = v___x_390_;
goto v___jp_342_;
}
case 3:
{
lean_object* v___x_391_; 
lean_inc_ref(v_c_283_);
v___x_391_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_343_ = v_todo_385_;
v___y_344_ = v_e_387_;
v___y_345_ = v___x_389_;
v___y_346_ = v___x_388_;
v___y_347_ = v___x_382_;
v_val_348_ = v___x_391_;
goto v___jp_342_;
}
default: 
{
lean_inc_ref(v_c_283_);
v___y_343_ = v_todo_385_;
v___y_344_ = v_e_387_;
v___y_345_ = v___x_389_;
v___y_346_ = v___x_388_;
v___y_347_ = v___x_382_;
v_val_348_ = v_c_283_;
goto v___jp_342_;
}
}
}
v___jp_392_:
{
switch(lean_obj_tag(v_val_393_))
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
default: 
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
if (lean_obj_tag(v_updates_399_) == 0)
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
}
}
}
else
{
lean_dec_ref(v_todo_282_);
switch(lean_obj_tag(v_c_283_))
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
if (lean_obj_tag(v_val_374_) == 0)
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
v___x_290_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsTodo(v___y_286_, v___y_287_);
v_todo_282_ = v___x_290_;
v_c_283_ = v_val_289_;
v_result_284_ = v___y_288_;
goto _start;
}
v___jp_292_:
{
switch(lean_obj_tag(v_val_299_))
{
case 0:
{
lean_object* v_key_300_; lean_object* v_child_301_; uint8_t v___x_302_; 
v_key_300_ = lean_ctor_get(v_val_299_, 0);
lean_inc(v_key_300_);
v_child_301_ = lean_ctor_get(v_val_299_, 1);
lean_inc_ref(v_child_301_);
lean_dec_ref_known(v_val_299_, 2);
v___x_302_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_300_, v___y_297_);
lean_dec(v___y_297_);
lean_dec(v_key_300_);
if (v___x_302_ == 0)
{
lean_dec_ref(v_child_301_);
lean_dec_ref(v___y_294_);
lean_dec_ref(v___y_293_);
return v___y_298_;
}
else
{
v___y_286_ = v___y_293_;
v___y_287_ = v___y_294_;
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
lean_dec(v___y_297_);
lean_dec_ref(v___y_294_);
lean_dec_ref(v___y_293_);
return v___y_298_;
}
else
{
lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_310_ = lean_nat_sub(v___x_308_, v___y_296_);
v___x_311_ = lean_nat_dec_le(v___x_307_, v___x_310_);
if (v___x_311_ == 0)
{
lean_dec(v___x_310_);
lean_del_object(v___x_305_);
lean_dec_ref(v_children_303_);
lean_dec(v___y_297_);
lean_dec_ref(v___y_294_);
lean_dec_ref(v___y_293_);
return v___y_298_;
}
else
{
lean_object* v___x_312_; lean_object* v___x_314_; 
v___x_312_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__1));
if (v_isShared_306_ == 0)
{
lean_ctor_set_tag(v___x_305_, 0);
lean_ctor_set(v___x_305_, 1, v___x_312_);
lean_ctor_set(v___x_305_, 0, v___y_297_);
v___x_314_ = v___x_305_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___y_297_);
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
if (lean_obj_tag(v___x_315_) == 0)
{
lean_dec_ref(v___y_294_);
lean_dec_ref(v___y_293_);
return v___y_298_;
}
else
{
lean_object* v_val_316_; lean_object* v_snd_317_; 
v_val_316_ = lean_ctor_get(v___x_315_, 0);
lean_inc(v_val_316_);
lean_dec_ref_known(v___x_315_, 1);
v_snd_317_ = lean_ctor_get(v_val_316_, 1);
lean_inc(v_snd_317_);
lean_dec(v_val_316_);
v___y_286_ = v___y_293_;
v___y_287_ = v___y_294_;
v___y_288_ = v___y_298_;
v_val_289_ = v_snd_317_;
goto v___jp_285_;
}
}
}
}
}
}
default: 
{
lean_object* v_children_321_; lean_object* v___x_322_; 
v_children_321_ = lean_ctor_get(v_val_299_, 1);
lean_inc_ref(v_children_321_);
lean_dec_ref_known(v_val_299_, 2);
lean_inc_ref(v___y_295_);
v___x_322_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_295_, v_children_321_, v___y_297_);
if (lean_obj_tag(v___x_322_) == 0)
{
lean_dec_ref(v___y_294_);
lean_dec_ref(v___y_293_);
return v___y_298_;
}
else
{
lean_object* v_val_323_; 
v_val_323_ = lean_ctor_get(v___x_322_, 0);
lean_inc(v_val_323_);
lean_dec_ref_known(v___x_322_, 1);
v___y_286_ = v___y_293_;
v___y_287_ = v___y_294_;
v___y_288_ = v___y_298_;
v_val_289_ = v_val_323_;
goto v___jp_285_;
}
}
}
}
v___jp_324_:
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = lean_box(0);
v___x_331_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___y_328_, v___x_330_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; 
v___x_332_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2, &l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2_once, _init_l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__2);
switch(lean_obj_tag(v_c_283_))
{
case 2:
{
lean_object* v___x_333_; 
v___x_333_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_293_ = v___y_325_;
v___y_294_ = v___y_326_;
v___y_295_ = v___x_332_;
v___y_296_ = v___y_327_;
v___y_297_ = v___y_328_;
v___y_298_ = v_result_329_;
v_val_299_ = v___x_333_;
goto v___jp_292_;
}
case 3:
{
lean_object* v___x_334_; 
v___x_334_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_c_283_);
v___y_293_ = v___y_325_;
v___y_294_ = v___y_326_;
v___y_295_ = v___x_332_;
v___y_296_ = v___y_327_;
v___y_297_ = v___y_328_;
v___y_298_ = v_result_329_;
v_val_299_ = v___x_334_;
goto v___jp_292_;
}
default: 
{
v___y_293_ = v___y_325_;
v___y_294_ = v___y_326_;
v___y_295_ = v___x_332_;
v___y_296_ = v___y_327_;
v___y_297_ = v___y_328_;
v___y_298_ = v_result_329_;
v_val_299_ = v_c_283_;
goto v___jp_292_;
}
}
}
else
{
lean_dec(v___y_328_);
lean_dec_ref(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec_ref(v_c_283_);
return v_result_329_;
}
}
v___jp_335_:
{
lean_object* v___x_341_; 
lean_inc_ref(v___y_336_);
v___x_341_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_281_, v___y_336_, v_val_340_, v_result_284_);
v___y_325_ = v___y_336_;
v___y_326_ = v___y_337_;
v___y_327_ = v___y_339_;
v___y_328_ = v___y_338_;
v_result_329_ = v___x_341_;
goto v___jp_324_;
}
v___jp_342_:
{
switch(lean_obj_tag(v_val_348_))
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
v___y_327_ = v___y_347_;
v___y_328_ = v___y_346_;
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
v___y_327_ = v___y_347_;
v___y_328_ = v___y_346_;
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
v___y_327_ = v___y_347_;
v___y_328_ = v___y_346_;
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
default: 
{
lean_object* v_children_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v_children_362_ = lean_ctor_get(v_val_348_, 1);
lean_inc_ref(v_children_362_);
lean_dec_ref_known(v_val_348_, 2);
v___x_363_ = lean_box(0);
lean_inc_ref(v___y_345_);
v___x_364_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___y_345_, v_children_362_, v___x_363_);
if (lean_obj_tag(v___x_364_) == 0)
{
v___y_325_ = v___y_343_;
v___y_326_ = v___y_344_;
v___y_327_ = v___y_347_;
v___y_328_ = v___y_346_;
v_result_329_ = v_result_284_;
goto v___jp_324_;
}
else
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
}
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_459_, lean_object* v_vals_460_, lean_object* v_i_461_, lean_object* v_k_462_){
_start:
{
lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_463_ = lean_array_get_size(v_keys_459_);
v___x_464_ = lean_nat_dec_lt(v_i_461_, v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; 
lean_dec(v_i_461_);
v___x_465_ = lean_box(0);
return v___x_465_;
}
else
{
lean_object* v_k_x27_466_; uint8_t v___x_467_; 
v_k_x27_466_ = lean_array_fget_borrowed(v_keys_459_, v_i_461_);
v___x_467_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_462_, v_k_x27_466_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_468_ = lean_unsigned_to_nat(1u);
v___x_469_ = lean_nat_add(v_i_461_, v___x_468_);
lean_dec(v_i_461_);
v_i_461_ = v___x_469_;
goto _start;
}
else
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = lean_array_fget_borrowed(v_vals_460_, v_i_461_);
lean_dec(v_i_461_);
lean_inc(v___x_471_);
v___x_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_473_, lean_object* v_vals_474_, lean_object* v_i_475_, lean_object* v_k_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(v_keys_473_, v_vals_474_, v_i_475_, v_k_476_);
lean_dec(v_k_476_);
lean_dec_ref(v_vals_474_);
lean_dec_ref(v_keys_473_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(lean_object* v_x_478_, size_t v_x_479_, lean_object* v_x_480_){
_start:
{
if (lean_obj_tag(v_x_478_) == 0)
{
lean_object* v_es_481_; lean_object* v___x_482_; size_t v___x_483_; size_t v___x_484_; lean_object* v_j_485_; lean_object* v___x_486_; 
v_es_481_ = lean_ctor_get(v_x_478_, 0);
v___x_482_ = lean_box(2);
v___x_483_ = ((size_t)31ULL);
v___x_484_ = lean_usize_land(v_x_479_, v___x_483_);
v_j_485_ = lean_usize_to_nat(v___x_484_);
v___x_486_ = lean_array_get_borrowed(v___x_482_, v_es_481_, v_j_485_);
lean_dec(v_j_485_);
switch(lean_obj_tag(v___x_486_))
{
case 0:
{
lean_object* v_key_487_; lean_object* v_val_488_; uint8_t v___x_489_; 
v_key_487_ = lean_ctor_get(v___x_486_, 0);
v_val_488_ = lean_ctor_get(v___x_486_, 1);
v___x_489_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_x_480_, v_key_487_);
if (v___x_489_ == 0)
{
lean_object* v___x_490_; 
v___x_490_ = lean_box(0);
return v___x_490_;
}
else
{
lean_object* v___x_491_; 
lean_inc(v_val_488_);
v___x_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_491_, 0, v_val_488_);
return v___x_491_;
}
}
case 1:
{
lean_object* v_node_492_; size_t v___x_493_; size_t v___x_494_; 
v_node_492_ = lean_ctor_get(v___x_486_, 0);
v___x_493_ = ((size_t)5ULL);
v___x_494_ = lean_usize_shift_right(v_x_479_, v___x_493_);
v_x_478_ = v_node_492_;
v_x_479_ = v___x_494_;
goto _start;
}
default: 
{
lean_object* v___x_496_; 
v___x_496_ = lean_box(0);
return v___x_496_;
}
}
}
else
{
lean_object* v_ks_497_; lean_object* v_vs_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v_ks_497_ = lean_ctor_get(v_x_478_, 0);
v_vs_498_ = lean_ctor_get(v_x_478_, 1);
v___x_499_ = lean_unsigned_to_nat(0u);
v___x_500_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(v_ks_497_, v_vs_498_, v___x_499_, v_x_480_);
return v___x_500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg___boxed(lean_object* v_x_501_, lean_object* v_x_502_, lean_object* v_x_503_){
_start:
{
size_t v_x_233__boxed_504_; lean_object* v_res_505_; 
v_x_233__boxed_504_ = lean_unbox_usize(v_x_502_);
lean_dec(v_x_502_);
v_res_505_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(v_x_501_, v_x_233__boxed_504_, v_x_503_);
lean_dec(v_x_503_);
lean_dec_ref(v_x_501_);
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(lean_object* v_x_506_, lean_object* v_x_507_){
_start:
{
uint64_t v___x_508_; size_t v___x_509_; lean_object* v___x_510_; 
v___x_508_ = l_Lean_Meta_DiscrTree_Key_hash(v_x_507_);
v___x_509_ = lean_uint64_to_usize(v___x_508_);
v___x_510_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(v_x_506_, v___x_509_, v_x_507_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg___boxed(lean_object* v_x_511_, lean_object* v_x_512_){
_start:
{
lean_object* v_res_513_; 
v_res_513_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_x_511_, v_x_512_);
lean_dec(v_x_512_);
lean_dec_ref(v_x_511_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___redArg(lean_object* v_mctx_514_, lean_object* v_d_515_, lean_object* v_e_516_){
_start:
{
lean_object* v___y_518_; lean_object* v_val_528_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_531_ = lean_box(0);
v___x_532_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_d_515_, v___x_531_);
if (lean_obj_tag(v___x_532_) == 0)
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = lean_unsigned_to_nat(8u);
v___x_534_ = lean_mk_empty_array_with_capacity(v___x_533_);
v___y_518_ = v___x_534_;
goto v___jp_517_;
}
else
{
lean_object* v_val_535_; 
v_val_535_ = lean_ctor_get(v___x_532_, 0);
lean_inc(v_val_535_);
lean_dec_ref_known(v___x_532_, 1);
switch(lean_obj_tag(v_val_535_))
{
case 2:
{
lean_object* v___x_536_; 
v___x_536_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_535_);
v_val_528_ = v___x_536_;
goto v___jp_527_;
}
case 3:
{
lean_object* v___x_537_; 
v___x_537_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_box(0), v_val_535_);
v_val_528_ = v___x_537_;
goto v___jp_527_;
}
default: 
{
v_val_528_ = v_val_535_;
goto v___jp_527_;
}
}
}
v___jp_517_:
{
lean_object* v___x_519_; lean_object* v_e_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_519_ = l_Lean_Meta_Sym_etaReduce(v_e_516_);
v_e_520_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(v_mctx_514_, v___x_519_);
v___x_521_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(v_e_520_);
v___x_522_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_d_515_, v___x_521_);
lean_dec(v___x_521_);
if (lean_obj_tag(v___x_522_) == 0)
{
lean_dec_ref(v_e_520_);
return v___y_518_;
}
else
{
lean_object* v_val_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v_val_523_ = lean_ctor_get(v___x_522_, 0);
lean_inc(v_val_523_);
lean_dec_ref_known(v___x_522_, 1);
v___x_524_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars___closed__0));
v___x_525_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_pushArgsTodo(v___x_524_, v_e_520_);
v___x_526_ = l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg(v_mctx_514_, v___x_525_, v_val_523_, v___y_518_);
return v___x_526_;
}
}
v___jp_527_:
{
if (lean_obj_tag(v_val_528_) == 0)
{
lean_object* v___x_529_; 
lean_dec_ref_known(v_val_528_, 2);
v___x_529_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_getMatchLoop___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchLoop_spec__0___redArg___closed__0));
v___y_518_ = v___x_529_;
goto v___jp_517_;
}
else
{
lean_object* v_vs_530_; 
v_vs_530_ = lean_ctor_get(v_val_528_, 0);
lean_inc_ref(v_vs_530_);
lean_dec_ref(v_val_528_);
v___y_518_ = v_vs_530_;
goto v___jp_517_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___redArg___boxed(lean_object* v_mctx_538_, lean_object* v_d_539_, lean_object* v_e_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_538_, v_d_539_, v_e_540_);
lean_dec_ref(v_e_540_);
lean_dec_ref(v_d_539_);
lean_dec_ref(v_mctx_538_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch(lean_object* v_00_u03b1_542_, lean_object* v_mctx_543_, lean_object* v_d_544_, lean_object* v_e_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_543_, v_d_544_, v_e_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatch___boxed(lean_object* v_00_u03b1_547_, lean_object* v_mctx_548_, lean_object* v_d_549_, lean_object* v_e_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Lean_Meta_Sym_getMatch(v_00_u03b1_547_, v_mctx_548_, v_d_549_, v_e_550_);
lean_dec_ref(v_e_550_);
lean_dec_ref(v_d_549_);
lean_dec_ref(v_mctx_548_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0(lean_object* v_00_u03b2_552_, lean_object* v_x_553_, lean_object* v_x_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_x_553_, v_x_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___boxed(lean_object* v_00_u03b2_556_, lean_object* v_x_557_, lean_object* v_x_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0(v_00_u03b2_556_, v_x_557_, v_x_558_);
lean_dec(v_x_558_);
lean_dec_ref(v_x_557_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0(lean_object* v_00_u03b2_560_, lean_object* v_x_561_, size_t v_x_562_, lean_object* v_x_563_){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___redArg(v_x_561_, v_x_562_, v_x_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0___boxed(lean_object* v_00_u03b2_565_, lean_object* v_x_566_, lean_object* v_x_567_, lean_object* v_x_568_){
_start:
{
size_t v_x_357__boxed_569_; lean_object* v_res_570_; 
v_x_357__boxed_569_ = lean_unbox_usize(v_x_567_);
lean_dec(v_x_567_);
v_res_570_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0(v_00_u03b2_565_, v_x_566_, v_x_357__boxed_569_, v_x_568_);
lean_dec(v_x_568_);
lean_dec_ref(v_x_566_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_571_, lean_object* v_keys_572_, lean_object* v_vals_573_, lean_object* v_heq_574_, lean_object* v_i_575_, lean_object* v_k_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___redArg(v_keys_572_, v_vals_573_, v_i_575_, v_k_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_578_, lean_object* v_keys_579_, lean_object* v_vals_580_, lean_object* v_heq_581_, lean_object* v_i_582_, lean_object* v_k_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0_spec__0_spec__1(v_00_u03b2_578_, v_keys_579_, v_vals_580_, v_heq_581_, v_i_582_, v_k_583_);
lean_dec(v_k_583_);
lean_dec_ref(v_vals_580_);
lean_dec_ref(v_keys_579_);
return v_res_584_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(lean_object* v_d_585_, lean_object* v_k_586_){
_start:
{
lean_object* v_k_588_; 
switch(lean_obj_tag(v_k_586_))
{
case 4:
{
lean_object* v_a_592_; lean_object* v_a_593_; lean_object* v___x_595_; uint8_t v_isShared_596_; uint8_t v_isSharedCheck_605_; 
v_a_592_ = lean_ctor_get(v_k_586_, 0);
v_a_593_ = lean_ctor_get(v_k_586_, 1);
v_isSharedCheck_605_ = !lean_is_exclusive(v_k_586_);
if (v_isSharedCheck_605_ == 0)
{
v___x_595_ = v_k_586_;
v_isShared_596_ = v_isSharedCheck_605_;
goto v_resetjp_594_;
}
else
{
lean_inc(v_a_593_);
lean_inc(v_a_592_);
lean_dec(v_k_586_);
v___x_595_ = lean_box(0);
v_isShared_596_ = v_isSharedCheck_605_;
goto v_resetjp_594_;
}
v_resetjp_594_:
{
lean_object* v_zero_597_; uint8_t v_isZero_598_; 
v_zero_597_ = lean_unsigned_to_nat(0u);
v_isZero_598_ = lean_nat_dec_eq(v_a_593_, v_zero_597_);
if (v_isZero_598_ == 0)
{
lean_object* v_one_599_; lean_object* v_n_600_; lean_object* v___x_602_; 
v_one_599_ = lean_unsigned_to_nat(1u);
v_n_600_ = lean_nat_sub(v_a_593_, v_one_599_);
lean_dec(v_a_593_);
if (v_isShared_596_ == 0)
{
lean_ctor_set(v___x_595_, 1, v_n_600_);
v___x_602_ = v___x_595_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_a_592_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_n_600_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
v_k_588_ = v___x_602_;
goto v___jp_587_;
}
}
else
{
uint8_t v___x_604_; 
lean_del_object(v___x_595_);
lean_dec(v_a_593_);
lean_dec(v_a_592_);
v___x_604_ = 0;
return v___x_604_;
}
}
}
case 3:
{
lean_object* v_a_606_; lean_object* v_a_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_619_; 
v_a_606_ = lean_ctor_get(v_k_586_, 0);
v_a_607_ = lean_ctor_get(v_k_586_, 1);
v_isSharedCheck_619_ = !lean_is_exclusive(v_k_586_);
if (v_isSharedCheck_619_ == 0)
{
v___x_609_ = v_k_586_;
v_isShared_610_ = v_isSharedCheck_619_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_a_607_);
lean_inc(v_a_606_);
lean_dec(v_k_586_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_619_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v_zero_611_; uint8_t v_isZero_612_; 
v_zero_611_ = lean_unsigned_to_nat(0u);
v_isZero_612_ = lean_nat_dec_eq(v_a_607_, v_zero_611_);
if (v_isZero_612_ == 0)
{
lean_object* v_one_613_; lean_object* v_n_614_; lean_object* v___x_616_; 
v_one_613_ = lean_unsigned_to_nat(1u);
v_n_614_ = lean_nat_sub(v_a_607_, v_one_613_);
lean_dec(v_a_607_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v_n_614_);
v___x_616_ = v___x_609_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v_a_606_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v_n_614_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
v_k_588_ = v___x_616_;
goto v___jp_587_;
}
}
else
{
uint8_t v___x_618_; 
lean_del_object(v___x_609_);
lean_dec(v_a_607_);
lean_dec(v_a_606_);
v___x_618_ = 0;
return v___x_618_;
}
}
}
default: 
{
uint8_t v___x_620_; 
lean_dec(v_k_586_);
v___x_620_ = 0;
return v___x_620_;
}
}
v___jp_587_:
{
lean_object* v___x_589_; 
v___x_589_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_getMatch_spec__0___redArg(v_d_585_, v_k_588_);
if (lean_obj_tag(v___x_589_) == 0)
{
v_k_586_ = v_k_588_;
goto _start;
}
else
{
uint8_t v___x_591_; 
lean_dec_ref_known(v___x_589_, 1);
lean_dec(v_k_588_);
v___x_591_ = 1;
return v___x_591_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg___boxed(lean_object* v_d_621_, lean_object* v_k_622_){
_start:
{
uint8_t v_res_623_; lean_object* v_r_624_; 
v_res_623_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(v_d_621_, v_k_622_);
lean_dec_ref(v_d_621_);
v_r_624_ = lean_box(v_res_623_);
return v_r_624_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix(lean_object* v_00_u03b1_625_, lean_object* v_d_626_, lean_object* v_k_627_){
_start:
{
uint8_t v___x_628_; 
v___x_628_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(v_d_626_, v_k_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___boxed(lean_object* v_00_u03b1_629_, lean_object* v_d_630_, lean_object* v_k_631_){
_start:
{
uint8_t v_res_632_; lean_object* v_r_633_; 
v_res_632_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix(v_00_u03b1_629_, v_d_630_, v_k_631_);
lean_dec_ref(v_d_630_);
v_r_633_ = lean_box(v_res_632_);
return v_r_633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(lean_object* v_numExtra_634_, size_t v_sz_635_, size_t v_i_636_, lean_object* v_bs_637_){
_start:
{
uint8_t v___x_638_; 
v___x_638_ = lean_usize_dec_lt(v_i_636_, v_sz_635_);
if (v___x_638_ == 0)
{
lean_dec(v_numExtra_634_);
return v_bs_637_;
}
else
{
lean_object* v_v_639_; lean_object* v___x_640_; lean_object* v_bs_x27_641_; lean_object* v___x_642_; size_t v___x_643_; size_t v___x_644_; lean_object* v___x_645_; 
v_v_639_ = lean_array_uget(v_bs_637_, v_i_636_);
v___x_640_ = lean_unsigned_to_nat(0u);
v_bs_x27_641_ = lean_array_uset(v_bs_637_, v_i_636_, v___x_640_);
lean_inc(v_numExtra_634_);
v___x_642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_642_, 0, v_v_639_);
lean_ctor_set(v___x_642_, 1, v_numExtra_634_);
v___x_643_ = ((size_t)1ULL);
v___x_644_ = lean_usize_add(v_i_636_, v___x_643_);
v___x_645_ = lean_array_uset(v_bs_x27_641_, v_i_636_, v___x_642_);
v_i_636_ = v___x_644_;
v_bs_637_ = v___x_645_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg___boxed(lean_object* v_numExtra_647_, lean_object* v_sz_648_, lean_object* v_i_649_, lean_object* v_bs_650_){
_start:
{
size_t v_sz_boxed_651_; size_t v_i_boxed_652_; lean_object* v_res_653_; 
v_sz_boxed_651_ = lean_unbox_usize(v_sz_648_);
lean_dec(v_sz_648_);
v_i_boxed_652_ = lean_unbox_usize(v_i_649_);
lean_dec(v_i_649_);
v_res_653_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(v_numExtra_647_, v_sz_boxed_651_, v_i_boxed_652_, v_bs_650_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(lean_object* v_mctx_654_, lean_object* v_d_655_, lean_object* v_e_656_, lean_object* v_numExtra_657_, lean_object* v_result_658_){
_start:
{
lean_object* v___x_659_; size_t v_sz_660_; size_t v___x_661_; lean_object* v___x_662_; lean_object* v_result_663_; lean_object* v_e_664_; uint8_t v___x_665_; 
v___x_659_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_654_, v_d_655_, v_e_656_);
v_sz_660_ = lean_array_size(v___x_659_);
v___x_661_ = ((size_t)0ULL);
lean_inc(v_numExtra_657_);
v___x_662_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(v_numExtra_657_, v_sz_660_, v___x_661_, v___x_659_);
v_result_663_ = l_Array_append___redArg(v_result_658_, v___x_662_);
lean_dec_ref(v___x_662_);
v_e_664_ = l_Lean_Expr_consumeMData(v_e_656_);
lean_dec_ref(v_e_656_);
v___x_665_ = l_Lean_Expr_isApp(v_e_664_);
if (v___x_665_ == 0)
{
lean_dec_ref(v_e_664_);
lean_dec(v_numExtra_657_);
return v_result_663_;
}
else
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_666_ = l_Lean_Expr_appFn_x21(v_e_664_);
lean_dec_ref(v_e_664_);
v___x_667_ = lean_unsigned_to_nat(1u);
v___x_668_ = lean_nat_add(v_numExtra_657_, v___x_667_);
lean_dec(v_numExtra_657_);
v_e_656_ = v___x_666_;
v_numExtra_657_ = v___x_668_;
v_result_658_ = v_result_663_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg___boxed(lean_object* v_mctx_670_, lean_object* v_d_671_, lean_object* v_e_672_, lean_object* v_numExtra_673_, lean_object* v_result_674_){
_start:
{
lean_object* v_res_675_; 
v_res_675_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(v_mctx_670_, v_d_671_, v_e_672_, v_numExtra_673_, v_result_674_);
lean_dec_ref(v_d_671_);
lean_dec_ref(v_mctx_670_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go(lean_object* v_00_u03b1_676_, lean_object* v_mctx_677_, lean_object* v_d_678_, lean_object* v_e_679_, lean_object* v_numExtra_680_, lean_object* v_result_681_){
_start:
{
lean_object* v___x_682_; 
v___x_682_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(v_mctx_677_, v_d_678_, v_e_679_, v_numExtra_680_, v_result_681_);
return v___x_682_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___boxed(lean_object* v_00_u03b1_683_, lean_object* v_mctx_684_, lean_object* v_d_685_, lean_object* v_e_686_, lean_object* v_numExtra_687_, lean_object* v_result_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go(v_00_u03b1_683_, v_mctx_684_, v_d_685_, v_e_686_, v_numExtra_687_, v_result_688_);
lean_dec_ref(v_d_685_);
lean_dec_ref(v_mctx_684_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0(lean_object* v_00_u03b1_690_, lean_object* v_numExtra_691_, size_t v_sz_692_, size_t v_i_693_, lean_object* v_bs_694_){
_start:
{
lean_object* v___x_695_; 
v___x_695_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___redArg(v_numExtra_691_, v_sz_692_, v_i_693_, v_bs_694_);
return v___x_695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0___boxed(lean_object* v_00_u03b1_696_, lean_object* v_numExtra_697_, lean_object* v_sz_698_, lean_object* v_i_699_, lean_object* v_bs_700_){
_start:
{
size_t v_sz_boxed_701_; size_t v_i_boxed_702_; lean_object* v_res_703_; 
v_sz_boxed_701_ = lean_unbox_usize(v_sz_698_);
lean_dec(v_sz_698_);
v_i_boxed_702_ = lean_unbox_usize(v_i_699_);
lean_dec(v_i_699_);
v_res_703_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go_spec__0(v_00_u03b1_696_, v_numExtra_697_, v_sz_boxed_701_, v_i_boxed_702_, v_bs_700_);
return v_res_703_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(size_t v_sz_704_, size_t v_i_705_, lean_object* v_bs_706_){
_start:
{
uint8_t v___x_707_; 
v___x_707_ = lean_usize_dec_lt(v_i_705_, v_sz_704_);
if (v___x_707_ == 0)
{
return v_bs_706_;
}
else
{
lean_object* v_v_708_; lean_object* v___x_709_; lean_object* v_bs_x27_710_; lean_object* v___x_711_; size_t v___x_712_; size_t v___x_713_; lean_object* v___x_714_; 
v_v_708_ = lean_array_uget(v_bs_706_, v_i_705_);
v___x_709_ = lean_unsigned_to_nat(0u);
v_bs_x27_710_ = lean_array_uset(v_bs_706_, v_i_705_, v___x_709_);
v___x_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_711_, 0, v_v_708_);
lean_ctor_set(v___x_711_, 1, v___x_709_);
v___x_712_ = ((size_t)1ULL);
v___x_713_ = lean_usize_add(v_i_705_, v___x_712_);
v___x_714_ = lean_array_uset(v_bs_x27_710_, v_i_705_, v___x_711_);
v_i_705_ = v___x_713_;
v_bs_706_ = v___x_714_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg___boxed(lean_object* v_sz_716_, lean_object* v_i_717_, lean_object* v_bs_718_){
_start:
{
size_t v_sz_boxed_719_; size_t v_i_boxed_720_; lean_object* v_res_721_; 
v_sz_boxed_719_ = lean_unbox_usize(v_sz_716_);
lean_dec(v_sz_716_);
v_i_boxed_720_ = lean_unbox_usize(v_i_717_);
lean_dec(v_i_717_);
v_res_721_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(v_sz_boxed_719_, v_i_boxed_720_, v_bs_718_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___redArg(lean_object* v_mctx_722_, lean_object* v_d_723_, lean_object* v_e_724_){
_start:
{
lean_object* v___x_725_; lean_object* v_e_726_; lean_object* v_e_727_; lean_object* v_result_728_; size_t v_sz_729_; size_t v___x_730_; lean_object* v_result_731_; uint8_t v___x_732_; 
v___x_725_ = l_Lean_Meta_Sym_etaReduce(v_e_724_);
v_e_726_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_resolveAssignedMVars(v_mctx_722_, v___x_725_);
v_e_727_ = l_Lean_Expr_consumeMData(v_e_726_);
lean_dec_ref(v_e_726_);
v_result_728_ = l_Lean_Meta_Sym_getMatch___redArg(v_mctx_722_, v_d_723_, v_e_727_);
v_sz_729_ = lean_array_size(v_result_728_);
v___x_730_ = ((size_t)0ULL);
v_result_731_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(v_sz_729_, v___x_730_, v_result_728_);
v___x_732_ = l_Lean_Expr_isApp(v_e_727_);
if (v___x_732_ == 0)
{
lean_dec_ref(v_e_727_);
return v_result_731_;
}
else
{
lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_733_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getKey(v_e_727_);
v___x_734_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_mayMatchPrefix___redArg(v_d_723_, v___x_733_);
if (v___x_734_ == 0)
{
lean_dec_ref(v_e_727_);
return v_result_731_;
}
else
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_735_ = l_Lean_Expr_appFn_x21(v_e_727_);
lean_dec_ref(v_e_727_);
v___x_736_ = lean_unsigned_to_nat(1u);
v___x_737_ = l___private_Lean_Meta_Sym_Simp_DiscrTree_0__Lean_Meta_Sym_getMatchWithExtra_go___redArg(v_mctx_722_, v_d_723_, v___x_735_, v___x_736_, v_result_731_);
return v___x_737_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___redArg___boxed(lean_object* v_mctx_738_, lean_object* v_d_739_, lean_object* v_e_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Lean_Meta_Sym_getMatchWithExtra___redArg(v_mctx_738_, v_d_739_, v_e_740_);
lean_dec_ref(v_e_740_);
lean_dec_ref(v_d_739_);
lean_dec_ref(v_mctx_738_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra(lean_object* v_00_u03b1_742_, lean_object* v_mctx_743_, lean_object* v_d_744_, lean_object* v_e_745_){
_start:
{
lean_object* v___x_746_; 
v___x_746_ = l_Lean_Meta_Sym_getMatchWithExtra___redArg(v_mctx_743_, v_d_744_, v_e_745_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_getMatchWithExtra___boxed(lean_object* v_00_u03b1_747_, lean_object* v_mctx_748_, lean_object* v_d_749_, lean_object* v_e_750_){
_start:
{
lean_object* v_res_751_; 
v_res_751_ = l_Lean_Meta_Sym_getMatchWithExtra(v_00_u03b1_747_, v_mctx_748_, v_d_749_, v_e_750_);
lean_dec_ref(v_e_750_);
lean_dec_ref(v_d_749_);
lean_dec_ref(v_mctx_748_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0(lean_object* v_00_u03b1_752_, size_t v_sz_753_, size_t v_i_754_, lean_object* v_bs_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___redArg(v_sz_753_, v_i_754_, v_bs_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0___boxed(lean_object* v_00_u03b1_757_, lean_object* v_sz_758_, lean_object* v_i_759_, lean_object* v_bs_760_){
_start:
{
size_t v_sz_boxed_761_; size_t v_i_boxed_762_; lean_object* v_res_763_; 
v_sz_boxed_761_ = lean_unbox_usize(v_sz_758_);
lean_dec(v_sz_758_);
v_i_boxed_762_ = lean_unbox_usize(v_i_759_);
lean_dec(v_i_759_);
v_res_763_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Sym_getMatchWithExtra_spec__0(v_00_u03b1_757_, v_sz_boxed_761_, v_i_boxed_762_, v_bs_760_);
return v_res_763_;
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
