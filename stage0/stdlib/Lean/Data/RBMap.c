// Lean compiler output
// Module: Lean.Data.RBMap
// Imports: public import Init.Data.Ord.Basic public import Init.Data.Nat.Internal.Linear public import Init.Data.Array.Basic import Init.WFTactics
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
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_List_repr___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_instReprTupleOfRepr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Prod_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_leaf_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_leaf_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_node_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_node_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_depth___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_depth___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_depth(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_depth___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_min___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_min___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_min(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_min___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_max___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_max___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_max(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_max___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_forM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_forIn___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_revFold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_revFold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_all(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_any(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_singleton___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_singleton(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_isSingleton___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_isSingleton___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_isSingleton(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_isSingleton___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balance1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balance1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balance2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balance2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_isRed___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_isRed___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_isRed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_isRed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_isBlack___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_isBlack___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_isBlack(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_isBlack___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ins(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_setBlack___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_setBlack(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_setRed___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_setRed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balLeft___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balLeft(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balRight___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_balRight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_size(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_size___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_depth_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_depth_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_appendTrees___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_appendTrees(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_appendTrees_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_appendTrees_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_isRed_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_isRed_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_del___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_del(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_erase___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_find___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_find(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_lowerBound___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_lowerBound(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_map___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_RBNode_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_RBNode_toArray___redArg___closed__0 = (const lean_object*)&l_Lean_RBNode_toArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Lean_RBNode_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_instEmptyCollection(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRBMap___redArg();
LEAN_EXPORT lean_object* l_Lean_mkRBMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRBMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRBMap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_RBMap_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_empty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_empty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_depth___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_depth___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_depth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_depth___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_isSingleton___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_isSingleton___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_isSingleton(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_isSingleton___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_revFold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_revFold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_revFold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_foldM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_isEmpty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_isEmpty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_RBMap_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_RBMap_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_toList___redArg___closed__0 = (const lean_object*)&l_Lean_RBMap_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_RBMap_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_toList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_toList___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_RBMap_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_RBMap_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_toArray___redArg___closed__0 = (const lean_object*)&l_Lean_RBMap_toArray___redArg___closed__0_value;
static const lean_array_object l_Lean_RBMap_toArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_RBMap_toArray___redArg___closed__1 = (const lean_object*)&l_Lean_RBMap_toArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_min___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_min___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_min(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_min___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_max___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_max___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_max(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_max___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_RBMap_instRepr___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.rbmapOf "};
static const lean_object* l_Lean_RBMap_instRepr___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_RBMap_instRepr___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_RBMap_instRepr___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_RBMap_instRepr___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_RBMap_instRepr___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_RBMap_instRepr___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_erase___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_erase(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_ofList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_ofList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_findCore_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_findCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_findD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_findD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_findD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_findD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_lowerBound___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_lowerBound(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_contains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fromList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fromList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fromList(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fromArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_RBMap_fromArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__0 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__0_value;
static const lean_closure_object l_Lean_RBMap_fromArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__1 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__1_value;
static const lean_closure_object l_Lean_RBMap_fromArray___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__2 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__2_value;
static const lean_closure_object l_Lean_RBMap_fromArray___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__3 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__3_value;
static const lean_closure_object l_Lean_RBMap_fromArray___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__4 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__4_value;
static const lean_closure_object l_Lean_RBMap_fromArray___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__5 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__5_value;
static const lean_closure_object l_Lean_RBMap_fromArray___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__6 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__6_value;
static const lean_ctor_object l_Lean_RBMap_fromArray___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__0_value),((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__1_value)}};
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__7 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__7_value;
static const lean_ctor_object l_Lean_RBMap_fromArray___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__7_value),((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__2_value),((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__3_value),((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__4_value),((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__5_value)}};
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__8 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__8_value;
static const lean_ctor_object l_Lean_RBMap_fromArray___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__8_value),((lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__6_value)}};
static const lean_object* l_Lean_RBMap_fromArray___redArg___closed__9 = (const lean_object*)&l_Lean_RBMap_fromArray___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_RBMap_fromArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_fromArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_all(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBMap_any(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_size(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_size___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_RBMap_maxDepth___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_RBMap_maxDepth___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBMap_maxDepth___redArg___closed__0 = (const lean_object*)&l_Lean_RBMap_maxDepth___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_RBMap_min_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.Data.RBMap"};
static const lean_object* l_Lean_RBMap_min_x21___redArg___closed__0 = (const lean_object*)&l_Lean_RBMap_min_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_RBMap_min_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.RBMap.min!"};
static const lean_object* l_Lean_RBMap_min_x21___redArg___closed__1 = (const lean_object*)&l_Lean_RBMap_min_x21___redArg___closed__1_value;
static const lean_string_object l_Lean_RBMap_min_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "map is empty"};
static const lean_object* l_Lean_RBMap_min_x21___redArg___closed__2 = (const lean_object*)&l_Lean_RBMap_min_x21___redArg___closed__2_value;
static lean_once_cell_t l_Lean_RBMap_min_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_RBMap_min_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_RBMap_max_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "Lean.RBMap.max!"};
static const lean_object* l_Lean_RBMap_max_x21___redArg___closed__0 = (const lean_object*)&l_Lean_RBMap_max_x21___redArg___closed__0_value;
static lean_once_cell_t l_Lean_RBMap_max_x21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_RBMap_max_x21___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_RBMap_find_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.RBMap.find!"};
static const lean_object* l_Lean_RBMap_find_x21___redArg___closed__0 = (const lean_object*)&l_Lean_RBMap_find_x21___redArg___closed__0_value;
static const lean_string_object l_Lean_RBMap_find_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "key is not in the map"};
static const lean_object* l_Lean_RBMap_find_x21___redArg___closed__1 = (const lean_object*)&l_Lean_RBMap_find_x21___redArg___closed__1_value;
static lean_once_cell_t l_Lean_RBMap_find_x21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_RBMap_find_x21___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_find___at___00Lean_RBMap_mergeBy_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_mergeBy___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_mergeBy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_find___at___00Lean_RBMap_mergeBy_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_intersectBy_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_intersectBy___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_intersectBy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_intersectBy_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filter_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_filter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_filter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filterMap_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_filterMap___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBMap_filterMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filterMap_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_rbmapOf_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_rbmapOf___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_rbmapOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_rbmapOf_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_RBColor_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_RBColor_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_RBColor_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim___redArg(lean_object* v_red_22_){
_start:
{
lean_inc(v_red_22_);
return v_red_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim___redArg___boxed(lean_object* v_red_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_RBColor_red_elim___redArg(v_red_23_);
lean_dec(v_red_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_red_28_){
_start:
{
lean_inc(v_red_28_);
return v_red_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_red_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_red_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_RBColor_red_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_red_32_);
lean_dec(v_red_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim___redArg(lean_object* v_black_35_){
_start:
{
lean_inc(v_black_35_);
return v_black_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim___redArg___boxed(lean_object* v_black_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_RBColor_black_elim___redArg(v_black_36_);
lean_dec(v_black_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_black_41_){
_start:
{
lean_inc(v_black_41_);
return v_black_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBColor_black_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_black_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_RBColor_black_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_black_45_);
lean_dec(v_black_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl___redArg(lean_object* v_x_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = lean_obj_tag_nat(v_x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl___redArg___boxed(lean_object* v_x_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Lean_RBNode_ctorIdx___impl___redArg(v_x_50_);
lean_dec(v_x_50_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl(lean_object* v_00_u03b1_52_, lean_object* v_00_u03b2_53_, lean_object* v_x_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lean_obj_tag_nat(v_x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorIdx___impl___boxed(lean_object* v_00_u03b1_56_, lean_object* v_00_u03b2_57_, lean_object* v_x_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l_Lean_RBNode_ctorIdx___impl(v_00_u03b1_56_, v_00_u03b2_57_, v_x_58_);
lean_dec(v_x_58_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorElim___redArg(lean_object* v_t_60_, lean_object* v_k_61_){
_start:
{
if (lean_obj_tag(v_t_60_) == 0)
{
return v_k_61_;
}
else
{
uint8_t v_color_62_; lean_object* v_lchild_63_; lean_object* v_key_64_; lean_object* v_val_65_; lean_object* v_rchild_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v_color_62_ = lean_ctor_get_uint8(v_t_60_, sizeof(void*)*4);
v_lchild_63_ = lean_ctor_get(v_t_60_, 0);
lean_inc(v_lchild_63_);
v_key_64_ = lean_ctor_get(v_t_60_, 1);
lean_inc(v_key_64_);
v_val_65_ = lean_ctor_get(v_t_60_, 2);
lean_inc(v_val_65_);
v_rchild_66_ = lean_ctor_get(v_t_60_, 3);
lean_inc(v_rchild_66_);
lean_dec_ref_known(v_t_60_, 4);
v___x_67_ = lean_box(v_color_62_);
v___x_68_ = lean_apply_5(v_k_61_, v___x_67_, v_lchild_63_, v_key_64_, v_val_65_, v_rchild_66_);
return v___x_68_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorElim(lean_object* v_00_u03b1_69_, lean_object* v_00_u03b2_70_, lean_object* v_motive_71_, lean_object* v_ctorIdx_72_, lean_object* v_t_73_, lean_object* v_h_74_, lean_object* v_k_75_){
_start:
{
lean_object* v___x_76_; 
v___x_76_ = l_Lean_RBNode_ctorElim___redArg(v_t_73_, v_k_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ctorElim___boxed(lean_object* v_00_u03b1_77_, lean_object* v_00_u03b2_78_, lean_object* v_motive_79_, lean_object* v_ctorIdx_80_, lean_object* v_t_81_, lean_object* v_h_82_, lean_object* v_k_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Lean_RBNode_ctorElim(v_00_u03b1_77_, v_00_u03b2_78_, v_motive_79_, v_ctorIdx_80_, v_t_81_, v_h_82_, v_k_83_);
lean_dec(v_ctorIdx_80_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_leaf_elim___redArg(lean_object* v_t_85_, lean_object* v_leaf_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = l_Lean_RBNode_ctorElim___redArg(v_t_85_, v_leaf_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_leaf_elim(lean_object* v_00_u03b1_88_, lean_object* v_00_u03b2_89_, lean_object* v_motive_90_, lean_object* v_t_91_, lean_object* v_h_92_, lean_object* v_leaf_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l_Lean_RBNode_ctorElim___redArg(v_t_91_, v_leaf_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_node_elim___redArg(lean_object* v_t_95_, lean_object* v_node_96_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = l_Lean_RBNode_ctorElim___redArg(v_t_95_, v_node_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_node_elim(lean_object* v_00_u03b1_98_, lean_object* v_00_u03b2_99_, lean_object* v_motive_100_, lean_object* v_t_101_, lean_object* v_h_102_, lean_object* v_node_103_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l_Lean_RBNode_ctorElim___redArg(v_t_101_, v_node_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_depth___redArg(lean_object* v_f_105_, lean_object* v_x_106_){
_start:
{
if (lean_obj_tag(v_x_106_) == 0)
{
lean_object* v___x_107_; 
lean_dec_ref(v_f_105_);
v___x_107_ = lean_unsigned_to_nat(0u);
return v___x_107_;
}
else
{
lean_object* v_lchild_108_; lean_object* v_rchild_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v_lchild_108_ = lean_ctor_get(v_x_106_, 0);
v_rchild_109_ = lean_ctor_get(v_x_106_, 3);
lean_inc_ref_n(v_f_105_, 2);
v___x_110_ = l_Lean_RBNode_depth___redArg(v_f_105_, v_lchild_108_);
v___x_111_ = l_Lean_RBNode_depth___redArg(v_f_105_, v_rchild_109_);
v___x_112_ = lean_apply_2(v_f_105_, v___x_110_, v___x_111_);
v___x_113_ = lean_unsigned_to_nat(1u);
v___x_114_ = lean_nat_add(v___x_112_, v___x_113_);
lean_dec(v___x_112_);
return v___x_114_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_depth___redArg___boxed(lean_object* v_f_115_, lean_object* v_x_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_Lean_RBNode_depth___redArg(v_f_115_, v_x_116_);
lean_dec(v_x_116_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_depth(lean_object* v_00_u03b1_118_, lean_object* v_00_u03b2_119_, lean_object* v_f_120_, lean_object* v_x_121_){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Lean_RBNode_depth___redArg(v_f_120_, v_x_121_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_depth___boxed(lean_object* v_00_u03b1_123_, lean_object* v_00_u03b2_124_, lean_object* v_f_125_, lean_object* v_x_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lean_RBNode_depth(v_00_u03b1_123_, v_00_u03b2_124_, v_f_125_, v_x_126_);
lean_dec(v_x_126_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_min___redArg(lean_object* v_x_128_){
_start:
{
if (lean_obj_tag(v_x_128_) == 0)
{
lean_object* v___x_129_; 
v___x_129_ = lean_box(0);
return v___x_129_;
}
else
{
lean_object* v_lchild_130_; 
v_lchild_130_ = lean_ctor_get(v_x_128_, 0);
if (lean_obj_tag(v_lchild_130_) == 0)
{
lean_object* v_key_131_; lean_object* v_val_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v_key_131_ = lean_ctor_get(v_x_128_, 1);
v_val_132_ = lean_ctor_get(v_x_128_, 2);
lean_inc(v_val_132_);
lean_inc(v_key_131_);
v___x_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_133_, 0, v_key_131_);
lean_ctor_set(v___x_133_, 1, v_val_132_);
v___x_134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
return v___x_134_;
}
else
{
v_x_128_ = v_lchild_130_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_min___redArg___boxed(lean_object* v_x_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Lean_RBNode_min___redArg(v_x_136_);
lean_dec(v_x_136_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_min(lean_object* v_00_u03b1_138_, lean_object* v_00_u03b2_139_, lean_object* v_x_140_){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = l_Lean_RBNode_min___redArg(v_x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_min___boxed(lean_object* v_00_u03b1_142_, lean_object* v_00_u03b2_143_, lean_object* v_x_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Lean_RBNode_min(v_00_u03b1_142_, v_00_u03b2_143_, v_x_144_);
lean_dec(v_x_144_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_max___redArg(lean_object* v_x_146_){
_start:
{
if (lean_obj_tag(v_x_146_) == 0)
{
lean_object* v___x_147_; 
v___x_147_ = lean_box(0);
return v___x_147_;
}
else
{
lean_object* v_rchild_148_; 
v_rchild_148_ = lean_ctor_get(v_x_146_, 3);
if (lean_obj_tag(v_rchild_148_) == 0)
{
lean_object* v_key_149_; lean_object* v_val_150_; lean_object* v___x_151_; lean_object* v___x_152_; 
v_key_149_ = lean_ctor_get(v_x_146_, 1);
v_val_150_ = lean_ctor_get(v_x_146_, 2);
lean_inc(v_val_150_);
lean_inc(v_key_149_);
v___x_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_151_, 0, v_key_149_);
lean_ctor_set(v___x_151_, 1, v_val_150_);
v___x_152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_152_, 0, v___x_151_);
return v___x_152_;
}
else
{
v_x_146_ = v_rchild_148_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_max___redArg___boxed(lean_object* v_x_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_RBNode_max___redArg(v_x_154_);
lean_dec(v_x_154_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_max(lean_object* v_00_u03b1_156_, lean_object* v_00_u03b2_157_, lean_object* v_x_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Lean_RBNode_max___redArg(v_x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_max___boxed(lean_object* v_00_u03b1_160_, lean_object* v_00_u03b2_161_, lean_object* v_x_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Lean_RBNode_max(v_00_u03b1_160_, v_00_u03b2_161_, v_x_162_);
lean_dec(v_x_162_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___redArg(lean_object* v_f_164_, lean_object* v_x_165_, lean_object* v_x_166_){
_start:
{
if (lean_obj_tag(v_x_166_) == 0)
{
lean_dec(v_f_164_);
return v_x_165_;
}
else
{
lean_object* v_lchild_167_; lean_object* v_key_168_; lean_object* v_val_169_; lean_object* v_rchild_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v_lchild_167_ = lean_ctor_get(v_x_166_, 0);
lean_inc(v_lchild_167_);
v_key_168_ = lean_ctor_get(v_x_166_, 1);
lean_inc(v_key_168_);
v_val_169_ = lean_ctor_get(v_x_166_, 2);
lean_inc(v_val_169_);
v_rchild_170_ = lean_ctor_get(v_x_166_, 3);
lean_inc(v_rchild_170_);
lean_dec_ref_known(v_x_166_, 4);
lean_inc_n(v_f_164_, 2);
v___x_171_ = l_Lean_RBNode_fold___redArg(v_f_164_, v_x_165_, v_lchild_167_);
v___x_172_ = lean_apply_3(v_f_164_, v___x_171_, v_key_168_, v_val_169_);
v_x_165_ = v___x_172_;
v_x_166_ = v_rchild_170_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold(lean_object* v_00_u03b1_174_, lean_object* v_00_u03b2_175_, lean_object* v_00_u03c3_176_, lean_object* v_f_177_, lean_object* v_x_178_, lean_object* v_x_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = l_Lean_RBNode_fold___redArg(v_f_177_, v_x_178_, v_x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_forM___redArg___lam__1(lean_object* v_f_181_, lean_object* v_key_182_, lean_object* v_val_183_, lean_object* v_toBind_184_, lean_object* v___f_185_, lean_object* v_____r_186_){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_187_ = lean_apply_2(v_f_181_, v_key_182_, v_val_183_);
v___x_188_ = lean_apply_4(v_toBind_184_, lean_box(0), lean_box(0), v___x_187_, v___f_185_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_forM___redArg(lean_object* v_inst_189_, lean_object* v_f_190_, lean_object* v_x_191_){
_start:
{
if (lean_obj_tag(v_x_191_) == 0)
{
lean_object* v_toApplicative_192_; lean_object* v_toPure_193_; lean_object* v___x_194_; lean_object* v___x_195_; 
v_toApplicative_192_ = lean_ctor_get(v_inst_189_, 0);
lean_inc_ref(v_toApplicative_192_);
lean_dec(v_f_190_);
lean_dec_ref(v_inst_189_);
v_toPure_193_ = lean_ctor_get(v_toApplicative_192_, 1);
lean_inc(v_toPure_193_);
lean_dec_ref(v_toApplicative_192_);
v___x_194_ = lean_box(0);
v___x_195_ = lean_apply_2(v_toPure_193_, lean_box(0), v___x_194_);
return v___x_195_;
}
else
{
lean_object* v_toBind_196_; lean_object* v_lchild_197_; lean_object* v_key_198_; lean_object* v_val_199_; lean_object* v_rchild_200_; lean_object* v___f_201_; lean_object* v___f_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v_toBind_196_ = lean_ctor_get(v_inst_189_, 1);
lean_inc_n(v_toBind_196_, 2);
v_lchild_197_ = lean_ctor_get(v_x_191_, 0);
lean_inc(v_lchild_197_);
v_key_198_ = lean_ctor_get(v_x_191_, 1);
lean_inc(v_key_198_);
v_val_199_ = lean_ctor_get(v_x_191_, 2);
lean_inc(v_val_199_);
v_rchild_200_ = lean_ctor_get(v_x_191_, 3);
lean_inc(v_rchild_200_);
lean_dec_ref_known(v_x_191_, 4);
lean_inc_n(v_f_190_, 2);
lean_inc_ref(v_inst_189_);
v___f_201_ = lean_alloc_closure((void*)(l_Lean_RBNode_forM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_201_, 0, v_inst_189_);
lean_closure_set(v___f_201_, 1, v_f_190_);
lean_closure_set(v___f_201_, 2, v_rchild_200_);
v___f_202_ = lean_alloc_closure((void*)(l_Lean_RBNode_forM___redArg___lam__1), 6, 5);
lean_closure_set(v___f_202_, 0, v_f_190_);
lean_closure_set(v___f_202_, 1, v_key_198_);
lean_closure_set(v___f_202_, 2, v_val_199_);
lean_closure_set(v___f_202_, 3, v_toBind_196_);
lean_closure_set(v___f_202_, 4, v___f_201_);
v___x_203_ = l_Lean_RBNode_forM___redArg(v_inst_189_, v_f_190_, v_lchild_197_);
v___x_204_ = lean_apply_4(v_toBind_196_, lean_box(0), lean_box(0), v___x_203_, v___f_202_);
return v___x_204_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_forM___redArg___lam__0(lean_object* v_inst_205_, lean_object* v_f_206_, lean_object* v_rchild_207_, lean_object* v_____r_208_){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = l_Lean_RBNode_forM___redArg(v_inst_205_, v_f_206_, v_rchild_207_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_forM(lean_object* v_00_u03b1_210_, lean_object* v_00_u03b2_211_, lean_object* v_m_212_, lean_object* v_inst_213_, lean_object* v_f_214_, lean_object* v_x_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_RBNode_forM___redArg(v_inst_213_, v_f_214_, v_x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM___redArg___lam__1(lean_object* v_f_217_, lean_object* v_key_218_, lean_object* v_val_219_, lean_object* v_toBind_220_, lean_object* v___f_221_, lean_object* v_b_222_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_223_ = lean_apply_3(v_f_217_, v_b_222_, v_key_218_, v_val_219_);
v___x_224_ = lean_apply_4(v_toBind_220_, lean_box(0), lean_box(0), v___x_223_, v___f_221_);
return v___x_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM___redArg(lean_object* v_inst_225_, lean_object* v_f_226_, lean_object* v_x_227_, lean_object* v_x_228_){
_start:
{
if (lean_obj_tag(v_x_228_) == 0)
{
lean_object* v_toApplicative_229_; lean_object* v_toPure_230_; lean_object* v___x_231_; 
v_toApplicative_229_ = lean_ctor_get(v_inst_225_, 0);
lean_inc_ref(v_toApplicative_229_);
lean_dec(v_f_226_);
lean_dec_ref(v_inst_225_);
v_toPure_230_ = lean_ctor_get(v_toApplicative_229_, 1);
lean_inc(v_toPure_230_);
lean_dec_ref(v_toApplicative_229_);
v___x_231_ = lean_apply_2(v_toPure_230_, lean_box(0), v_x_227_);
return v___x_231_;
}
else
{
lean_object* v_toBind_232_; lean_object* v_lchild_233_; lean_object* v_key_234_; lean_object* v_val_235_; lean_object* v_rchild_236_; lean_object* v___f_237_; lean_object* v___f_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v_toBind_232_ = lean_ctor_get(v_inst_225_, 1);
lean_inc_n(v_toBind_232_, 2);
v_lchild_233_ = lean_ctor_get(v_x_228_, 0);
lean_inc(v_lchild_233_);
v_key_234_ = lean_ctor_get(v_x_228_, 1);
lean_inc(v_key_234_);
v_val_235_ = lean_ctor_get(v_x_228_, 2);
lean_inc(v_val_235_);
v_rchild_236_ = lean_ctor_get(v_x_228_, 3);
lean_inc(v_rchild_236_);
lean_dec_ref_known(v_x_228_, 4);
lean_inc_n(v_f_226_, 2);
lean_inc_ref(v_inst_225_);
v___f_237_ = lean_alloc_closure((void*)(l_Lean_RBNode_foldM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_237_, 0, v_inst_225_);
lean_closure_set(v___f_237_, 1, v_f_226_);
lean_closure_set(v___f_237_, 2, v_rchild_236_);
v___f_238_ = lean_alloc_closure((void*)(l_Lean_RBNode_foldM___redArg___lam__1), 6, 5);
lean_closure_set(v___f_238_, 0, v_f_226_);
lean_closure_set(v___f_238_, 1, v_key_234_);
lean_closure_set(v___f_238_, 2, v_val_235_);
lean_closure_set(v___f_238_, 3, v_toBind_232_);
lean_closure_set(v___f_238_, 4, v___f_237_);
v___x_239_ = l_Lean_RBNode_foldM___redArg(v_inst_225_, v_f_226_, v_x_227_, v_lchild_233_);
v___x_240_ = lean_apply_4(v_toBind_232_, lean_box(0), lean_box(0), v___x_239_, v___f_238_);
return v___x_240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM___redArg___lam__0(lean_object* v_inst_241_, lean_object* v_f_242_, lean_object* v_rchild_243_, lean_object* v_b_244_){
_start:
{
lean_object* v___x_245_; 
v___x_245_ = l_Lean_RBNode_foldM___redArg(v_inst_241_, v_f_242_, v_b_244_, v_rchild_243_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_foldM(lean_object* v_00_u03b1_246_, lean_object* v_00_u03b2_247_, lean_object* v_00_u03c3_248_, lean_object* v_m_249_, lean_object* v_inst_250_, lean_object* v_f_251_, lean_object* v_x_252_, lean_object* v_x_253_){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = l_Lean_RBNode_foldM___redArg(v_inst_250_, v_f_251_, v_x_252_, v_x_253_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg___lam__1(lean_object* v_toPure_255_, lean_object* v_f_256_, lean_object* v_key_257_, lean_object* v_val_258_, lean_object* v_toBind_259_, lean_object* v___f_260_, lean_object* v_____do__lift_261_){
_start:
{
if (lean_obj_tag(v_____do__lift_261_) == 0)
{
lean_object* v___x_262_; 
lean_dec(v___f_260_);
lean_dec(v_toBind_259_);
lean_dec(v_val_258_);
lean_dec(v_key_257_);
lean_dec(v_f_256_);
v___x_262_ = lean_apply_2(v_toPure_255_, lean_box(0), v_____do__lift_261_);
return v___x_262_;
}
else
{
lean_object* v_a_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
lean_dec(v_toPure_255_);
v_a_263_ = lean_ctor_get(v_____do__lift_261_, 0);
lean_inc(v_a_263_);
lean_dec_ref_known(v_____do__lift_261_, 1);
v___x_264_ = lean_apply_3(v_f_256_, v_key_257_, v_val_258_, v_a_263_);
v___x_265_ = lean_apply_4(v_toBind_259_, lean_box(0), lean_box(0), v___x_264_, v___f_260_);
return v___x_265_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(lean_object* v_inst_266_, lean_object* v_f_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
if (lean_obj_tag(v_a_268_) == 0)
{
lean_object* v_toApplicative_270_; lean_object* v_toPure_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v_toApplicative_270_ = lean_ctor_get(v_inst_266_, 0);
lean_inc_ref(v_toApplicative_270_);
lean_dec(v_f_267_);
lean_dec_ref(v_inst_266_);
v_toPure_271_ = lean_ctor_get(v_toApplicative_270_, 1);
lean_inc(v_toPure_271_);
lean_dec_ref(v_toApplicative_270_);
v___x_272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_272_, 0, v_a_269_);
v___x_273_ = lean_apply_2(v_toPure_271_, lean_box(0), v___x_272_);
return v___x_273_;
}
else
{
lean_object* v_toApplicative_274_; lean_object* v_toBind_275_; lean_object* v_toPure_276_; lean_object* v_lchild_277_; lean_object* v_key_278_; lean_object* v_val_279_; lean_object* v_rchild_280_; lean_object* v___f_281_; lean_object* v___f_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v_toApplicative_274_ = lean_ctor_get(v_inst_266_, 0);
v_toBind_275_ = lean_ctor_get(v_inst_266_, 1);
lean_inc_n(v_toBind_275_, 2);
v_toPure_276_ = lean_ctor_get(v_toApplicative_274_, 1);
v_lchild_277_ = lean_ctor_get(v_a_268_, 0);
lean_inc(v_lchild_277_);
v_key_278_ = lean_ctor_get(v_a_268_, 1);
lean_inc(v_key_278_);
v_val_279_ = lean_ctor_get(v_a_268_, 2);
lean_inc(v_val_279_);
v_rchild_280_ = lean_ctor_get(v_a_268_, 3);
lean_inc(v_rchild_280_);
lean_dec_ref_known(v_a_268_, 4);
lean_inc_n(v_f_267_, 2);
lean_inc_ref(v_inst_266_);
lean_inc_n(v_toPure_276_, 2);
v___f_281_ = lean_alloc_closure((void*)(l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg___lam__0), 5, 4);
lean_closure_set(v___f_281_, 0, v_toPure_276_);
lean_closure_set(v___f_281_, 1, v_inst_266_);
lean_closure_set(v___f_281_, 2, v_f_267_);
lean_closure_set(v___f_281_, 3, v_rchild_280_);
v___f_282_ = lean_alloc_closure((void*)(l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg___lam__1), 7, 6);
lean_closure_set(v___f_282_, 0, v_toPure_276_);
lean_closure_set(v___f_282_, 1, v_f_267_);
lean_closure_set(v___f_282_, 2, v_key_278_);
lean_closure_set(v___f_282_, 3, v_val_279_);
lean_closure_set(v___f_282_, 4, v_toBind_275_);
lean_closure_set(v___f_282_, 5, v___f_281_);
v___x_283_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_266_, v_f_267_, v_lchild_277_, v_a_269_);
v___x_284_ = lean_apply_4(v_toBind_275_, lean_box(0), lean_box(0), v___x_283_, v___f_282_);
return v___x_284_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg___lam__0(lean_object* v_toPure_285_, lean_object* v_inst_286_, lean_object* v_f_287_, lean_object* v_rchild_288_, lean_object* v_____do__lift_289_){
_start:
{
if (lean_obj_tag(v_____do__lift_289_) == 0)
{
lean_object* v___x_290_; 
lean_dec(v_rchild_288_);
lean_dec(v_f_287_);
lean_dec_ref(v_inst_286_);
v___x_290_ = lean_apply_2(v_toPure_285_, lean_box(0), v_____do__lift_289_);
return v___x_290_;
}
else
{
lean_object* v_a_291_; lean_object* v___x_292_; 
lean_dec(v_toPure_285_);
v_a_291_ = lean_ctor_get(v_____do__lift_289_, 0);
lean_inc(v_a_291_);
lean_dec_ref_known(v_____do__lift_289_, 1);
v___x_292_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_286_, v_f_287_, v_rchild_288_, v_a_291_);
return v___x_292_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit(lean_object* v_00_u03b1_293_, lean_object* v_00_u03b2_294_, lean_object* v_00_u03c3_295_, lean_object* v_m_296_, lean_object* v_inst_297_, lean_object* v_f_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v___x_301_; 
v___x_301_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_297_, v_f_298_, v_a_299_, v_a_300_);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_forIn___redArg___lam__0(lean_object* v_toPure_302_, lean_object* v_____do__lift_303_){
_start:
{
lean_object* v_a_304_; lean_object* v___x_305_; 
v_a_304_ = lean_ctor_get(v_____do__lift_303_, 0);
lean_inc(v_a_304_);
lean_dec_ref(v_____do__lift_303_);
v___x_305_ = lean_apply_2(v_toPure_302_, lean_box(0), v_a_304_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_forIn___redArg(lean_object* v_inst_306_, lean_object* v_as_307_, lean_object* v_init_308_, lean_object* v_f_309_){
_start:
{
lean_object* v_toApplicative_310_; lean_object* v_toBind_311_; lean_object* v_toPure_312_; lean_object* v___x_313_; lean_object* v___f_314_; lean_object* v___x_315_; 
v_toApplicative_310_ = lean_ctor_get(v_inst_306_, 0);
v_toBind_311_ = lean_ctor_get(v_inst_306_, 1);
lean_inc(v_toBind_311_);
v_toPure_312_ = lean_ctor_get(v_toApplicative_310_, 1);
lean_inc(v_toPure_312_);
v___x_313_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_306_, v_f_309_, v_as_307_, v_init_308_);
v___f_314_ = lean_alloc_closure((void*)(l_Lean_RBNode_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_314_, 0, v_toPure_312_);
v___x_315_ = lean_apply_4(v_toBind_311_, lean_box(0), lean_box(0), v___x_313_, v___f_314_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_forIn(lean_object* v_00_u03b1_316_, lean_object* v_00_u03b2_317_, lean_object* v_00_u03c3_318_, lean_object* v_m_319_, lean_object* v_inst_320_, lean_object* v_as_321_, lean_object* v_init_322_, lean_object* v_f_323_){
_start:
{
lean_object* v_toApplicative_324_; lean_object* v_toBind_325_; lean_object* v_toPure_326_; lean_object* v___x_327_; lean_object* v___f_328_; lean_object* v___x_329_; 
v_toApplicative_324_ = lean_ctor_get(v_inst_320_, 0);
v_toBind_325_ = lean_ctor_get(v_inst_320_, 1);
lean_inc(v_toBind_325_);
v_toPure_326_ = lean_ctor_get(v_toApplicative_324_, 1);
lean_inc(v_toPure_326_);
v___x_327_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_320_, v_f_323_, v_as_321_, v_init_322_);
v___f_328_ = lean_alloc_closure((void*)(l_Lean_RBNode_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_328_, 0, v_toPure_326_);
v___x_329_ = lean_apply_4(v_toBind_325_, lean_box(0), lean_box(0), v___x_327_, v___f_328_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_revFold___redArg(lean_object* v_f_330_, lean_object* v_x_331_, lean_object* v_x_332_){
_start:
{
if (lean_obj_tag(v_x_332_) == 0)
{
lean_dec(v_f_330_);
return v_x_331_;
}
else
{
lean_object* v_lchild_333_; lean_object* v_key_334_; lean_object* v_val_335_; lean_object* v_rchild_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v_lchild_333_ = lean_ctor_get(v_x_332_, 0);
lean_inc(v_lchild_333_);
v_key_334_ = lean_ctor_get(v_x_332_, 1);
lean_inc(v_key_334_);
v_val_335_ = lean_ctor_get(v_x_332_, 2);
lean_inc(v_val_335_);
v_rchild_336_ = lean_ctor_get(v_x_332_, 3);
lean_inc(v_rchild_336_);
lean_dec_ref_known(v_x_332_, 4);
lean_inc_n(v_f_330_, 2);
v___x_337_ = l_Lean_RBNode_revFold___redArg(v_f_330_, v_x_331_, v_rchild_336_);
v___x_338_ = lean_apply_3(v_f_330_, v___x_337_, v_key_334_, v_val_335_);
v_x_331_ = v___x_338_;
v_x_332_ = v_lchild_333_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_revFold(lean_object* v_00_u03b1_340_, lean_object* v_00_u03b2_341_, lean_object* v_00_u03c3_342_, lean_object* v_f_343_, lean_object* v_x_344_, lean_object* v_x_345_){
_start:
{
lean_object* v___x_346_; 
v___x_346_ = l_Lean_RBNode_revFold___redArg(v_f_343_, v_x_344_, v_x_345_);
return v___x_346_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_all___redArg(lean_object* v_p_347_, lean_object* v_x_348_){
_start:
{
if (lean_obj_tag(v_x_348_) == 0)
{
uint8_t v___x_349_; 
lean_dec_ref(v_p_347_);
v___x_349_ = 1;
return v___x_349_;
}
else
{
lean_object* v_lchild_350_; lean_object* v_key_351_; lean_object* v_val_352_; lean_object* v_rchild_353_; lean_object* v___x_354_; uint8_t v___x_355_; 
v_lchild_350_ = lean_ctor_get(v_x_348_, 0);
lean_inc(v_lchild_350_);
v_key_351_ = lean_ctor_get(v_x_348_, 1);
lean_inc(v_key_351_);
v_val_352_ = lean_ctor_get(v_x_348_, 2);
lean_inc(v_val_352_);
v_rchild_353_ = lean_ctor_get(v_x_348_, 3);
lean_inc(v_rchild_353_);
lean_dec_ref_known(v_x_348_, 4);
lean_inc_ref(v_p_347_);
v___x_354_ = lean_apply_2(v_p_347_, v_key_351_, v_val_352_);
v___x_355_ = lean_unbox(v___x_354_);
if (v___x_355_ == 0)
{
uint8_t v___x_356_; 
lean_dec(v_rchild_353_);
lean_dec(v_lchild_350_);
lean_dec_ref(v_p_347_);
v___x_356_ = lean_unbox(v___x_354_);
return v___x_356_;
}
else
{
uint8_t v___x_357_; 
lean_inc_ref(v_p_347_);
v___x_357_ = l_Lean_RBNode_all___redArg(v_p_347_, v_lchild_350_);
if (v___x_357_ == 0)
{
lean_dec(v_rchild_353_);
lean_dec_ref(v_p_347_);
return v___x_357_;
}
else
{
v_x_348_ = v_rchild_353_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_all___redArg___boxed(lean_object* v_p_359_, lean_object* v_x_360_){
_start:
{
uint8_t v_res_361_; lean_object* v_r_362_; 
v_res_361_ = l_Lean_RBNode_all___redArg(v_p_359_, v_x_360_);
v_r_362_ = lean_box(v_res_361_);
return v_r_362_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_all(lean_object* v_00_u03b1_363_, lean_object* v_00_u03b2_364_, lean_object* v_p_365_, lean_object* v_x_366_){
_start:
{
uint8_t v___x_367_; 
v___x_367_ = l_Lean_RBNode_all___redArg(v_p_365_, v_x_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_all___boxed(lean_object* v_00_u03b1_368_, lean_object* v_00_u03b2_369_, lean_object* v_p_370_, lean_object* v_x_371_){
_start:
{
uint8_t v_res_372_; lean_object* v_r_373_; 
v_res_372_ = l_Lean_RBNode_all(v_00_u03b1_368_, v_00_u03b2_369_, v_p_370_, v_x_371_);
v_r_373_ = lean_box(v_res_372_);
return v_r_373_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_any___redArg(lean_object* v_p_374_, lean_object* v_x_375_){
_start:
{
if (lean_obj_tag(v_x_375_) == 0)
{
uint8_t v___x_376_; 
lean_dec_ref(v_p_374_);
v___x_376_ = 0;
return v___x_376_;
}
else
{
lean_object* v_lchild_377_; lean_object* v_key_378_; lean_object* v_val_379_; lean_object* v_rchild_380_; lean_object* v___x_381_; uint8_t v___x_382_; 
v_lchild_377_ = lean_ctor_get(v_x_375_, 0);
lean_inc(v_lchild_377_);
v_key_378_ = lean_ctor_get(v_x_375_, 1);
lean_inc(v_key_378_);
v_val_379_ = lean_ctor_get(v_x_375_, 2);
lean_inc(v_val_379_);
v_rchild_380_ = lean_ctor_get(v_x_375_, 3);
lean_inc(v_rchild_380_);
lean_dec_ref_known(v_x_375_, 4);
lean_inc_ref(v_p_374_);
v___x_381_ = lean_apply_2(v_p_374_, v_key_378_, v_val_379_);
v___x_382_ = lean_unbox(v___x_381_);
if (v___x_382_ == 0)
{
uint8_t v___x_383_; 
lean_inc_ref(v_p_374_);
v___x_383_ = l_Lean_RBNode_any___redArg(v_p_374_, v_lchild_377_);
if (v___x_383_ == 0)
{
v_x_375_ = v_rchild_380_;
goto _start;
}
else
{
lean_dec(v_rchild_380_);
lean_dec_ref(v_p_374_);
return v___x_383_;
}
}
else
{
uint8_t v___x_385_; 
lean_dec(v_rchild_380_);
lean_dec(v_lchild_377_);
lean_dec_ref(v_p_374_);
v___x_385_ = lean_unbox(v___x_381_);
return v___x_385_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_any___redArg___boxed(lean_object* v_p_386_, lean_object* v_x_387_){
_start:
{
uint8_t v_res_388_; lean_object* v_r_389_; 
v_res_388_ = l_Lean_RBNode_any___redArg(v_p_386_, v_x_387_);
v_r_389_ = lean_box(v_res_388_);
return v_r_389_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_any(lean_object* v_00_u03b1_390_, lean_object* v_00_u03b2_391_, lean_object* v_p_392_, lean_object* v_x_393_){
_start:
{
uint8_t v___x_394_; 
v___x_394_ = l_Lean_RBNode_any___redArg(v_p_392_, v_x_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_any___boxed(lean_object* v_00_u03b1_395_, lean_object* v_00_u03b2_396_, lean_object* v_p_397_, lean_object* v_x_398_){
_start:
{
uint8_t v_res_399_; lean_object* v_r_400_; 
v_res_399_ = l_Lean_RBNode_any(v_00_u03b1_395_, v_00_u03b2_396_, v_p_397_, v_x_398_);
v_r_400_ = lean_box(v_res_399_);
return v_r_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_singleton___redArg(lean_object* v_k_401_, lean_object* v_v_402_){
_start:
{
uint8_t v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_403_ = 0;
v___x_404_ = lean_box(0);
v___x_405_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_405_, 0, v___x_404_);
lean_ctor_set(v___x_405_, 1, v_k_401_);
lean_ctor_set(v___x_405_, 2, v_v_402_);
lean_ctor_set(v___x_405_, 3, v___x_404_);
lean_ctor_set_uint8(v___x_405_, sizeof(void*)*4, v___x_403_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_singleton(lean_object* v_00_u03b1_406_, lean_object* v_00_u03b2_407_, lean_object* v_k_408_, lean_object* v_v_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Lean_RBNode_singleton___redArg(v_k_408_, v_v_409_);
return v___x_410_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_isSingleton___redArg(lean_object* v_x_411_){
_start:
{
if (lean_obj_tag(v_x_411_) == 0)
{
uint8_t v___x_412_; 
v___x_412_ = 0;
return v___x_412_;
}
else
{
lean_object* v_lchild_413_; 
v_lchild_413_ = lean_ctor_get(v_x_411_, 0);
if (lean_obj_tag(v_lchild_413_) == 0)
{
lean_object* v_rchild_414_; 
v_rchild_414_ = lean_ctor_get(v_x_411_, 3);
if (lean_obj_tag(v_rchild_414_) == 0)
{
uint8_t v___x_415_; 
v___x_415_ = 1;
return v___x_415_;
}
else
{
uint8_t v___x_416_; 
v___x_416_ = 0;
return v___x_416_;
}
}
else
{
uint8_t v___x_417_; 
v___x_417_ = 0;
return v___x_417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_isSingleton___redArg___boxed(lean_object* v_x_418_){
_start:
{
uint8_t v_res_419_; lean_object* v_r_420_; 
v_res_419_ = l_Lean_RBNode_isSingleton___redArg(v_x_418_);
lean_dec(v_x_418_);
v_r_420_ = lean_box(v_res_419_);
return v_r_420_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_isSingleton(lean_object* v_00_u03b1_421_, lean_object* v_00_u03b2_422_, lean_object* v_x_423_){
_start:
{
uint8_t v___x_424_; 
v___x_424_ = l_Lean_RBNode_isSingleton___redArg(v_x_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_isSingleton___boxed(lean_object* v_00_u03b1_425_, lean_object* v_00_u03b2_426_, lean_object* v_x_427_){
_start:
{
uint8_t v_res_428_; lean_object* v_r_429_; 
v_res_428_ = l_Lean_RBNode_isSingleton(v_00_u03b1_425_, v_00_u03b2_426_, v_x_427_);
lean_dec(v_x_427_);
v_r_429_ = lean_box(v_res_428_);
return v_r_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balance1___redArg(lean_object* v_x_430_, lean_object* v_x_431_, lean_object* v_x_432_, lean_object* v_x_433_){
_start:
{
lean_object* v_a_435_; lean_object* v_kx_436_; lean_object* v_vx_437_; lean_object* v_b_438_; 
if (lean_obj_tag(v_x_430_) == 0)
{
v_a_435_ = v_x_430_;
v_kx_436_ = v_x_431_;
v_vx_437_ = v_x_432_;
v_b_438_ = v_x_433_;
goto v___jp_434_;
}
else
{
uint8_t v_color_441_; lean_object* v_lchild_442_; lean_object* v_key_443_; lean_object* v_val_444_; lean_object* v_rchild_445_; lean_object* v_a_447_; lean_object* v_kx_448_; lean_object* v_vx_449_; lean_object* v_b_450_; lean_object* v_ky_451_; lean_object* v_vy_452_; lean_object* v_c_453_; lean_object* v_kz_454_; lean_object* v_vz_455_; lean_object* v_d_456_; 
v_color_441_ = lean_ctor_get_uint8(v_x_430_, sizeof(void*)*4);
v_lchild_442_ = lean_ctor_get(v_x_430_, 0);
lean_inc(v_lchild_442_);
v_key_443_ = lean_ctor_get(v_x_430_, 1);
v_val_444_ = lean_ctor_get(v_x_430_, 2);
v_rchild_445_ = lean_ctor_get(v_x_430_, 3);
if (v_color_441_ == 0)
{
if (lean_obj_tag(v_lchild_442_) == 0)
{
if (lean_obj_tag(v_rchild_445_) == 0)
{
lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_467_; 
lean_inc(v_rchild_445_);
lean_inc(v_val_444_);
lean_inc(v_key_443_);
v_isSharedCheck_467_ = !lean_is_exclusive(v_x_430_);
if (v_isSharedCheck_467_ == 0)
{
lean_object* v_unused_468_; lean_object* v_unused_469_; lean_object* v_unused_470_; lean_object* v_unused_471_; 
v_unused_468_ = lean_ctor_get(v_x_430_, 3);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_x_430_, 2);
lean_dec(v_unused_469_);
v_unused_470_ = lean_ctor_get(v_x_430_, 1);
lean_dec(v_unused_470_);
v_unused_471_ = lean_ctor_get(v_x_430_, 0);
lean_dec(v_unused_471_);
v___x_462_ = v_x_430_;
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
else
{
lean_dec(v_x_430_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_467_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
lean_object* v___x_465_; 
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 0, v_rchild_445_);
v___x_465_ = v___x_462_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_rchild_445_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_key_443_);
lean_ctor_set(v_reuseFailAlloc_466_, 2, v_val_444_);
lean_ctor_set(v_reuseFailAlloc_466_, 3, v_rchild_445_);
lean_ctor_set_uint8(v_reuseFailAlloc_466_, sizeof(void*)*4, v_color_441_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
v_a_435_ = v___x_465_;
v_kx_436_ = v_x_431_;
v_vx_437_ = v_x_432_;
v_b_438_ = v_x_433_;
goto v___jp_434_;
}
}
}
else
{
uint8_t v_color_472_; 
v_color_472_ = lean_ctor_get_uint8(v_rchild_445_, sizeof(void*)*4);
if (v_color_472_ == 0)
{
lean_object* v_lchild_473_; lean_object* v_key_474_; lean_object* v_val_475_; lean_object* v_rchild_476_; 
lean_inc_ref(v_rchild_445_);
lean_inc(v_val_444_);
lean_inc(v_key_443_);
lean_dec_ref_known(v_x_430_, 4);
v_lchild_473_ = lean_ctor_get(v_rchild_445_, 0);
lean_inc(v_lchild_473_);
v_key_474_ = lean_ctor_get(v_rchild_445_, 1);
lean_inc(v_key_474_);
v_val_475_ = lean_ctor_get(v_rchild_445_, 2);
lean_inc(v_val_475_);
v_rchild_476_ = lean_ctor_get(v_rchild_445_, 3);
lean_inc(v_rchild_476_);
lean_dec_ref_known(v_rchild_445_, 4);
v_a_447_ = v_lchild_442_;
v_kx_448_ = v_key_443_;
v_vx_449_ = v_val_444_;
v_b_450_ = v_lchild_473_;
v_ky_451_ = v_key_474_;
v_vy_452_ = v_val_475_;
v_c_453_ = v_rchild_476_;
v_kz_454_ = v_x_431_;
v_vz_455_ = v_x_432_;
v_d_456_ = v_x_433_;
goto v___jp_446_;
}
else
{
v_a_435_ = v_x_430_;
v_kx_436_ = v_x_431_;
v_vx_437_ = v_x_432_;
v_b_438_ = v_x_433_;
goto v___jp_434_;
}
}
}
else
{
uint8_t v_color_477_; 
v_color_477_ = lean_ctor_get_uint8(v_lchild_442_, sizeof(void*)*4);
if (v_color_477_ == 0)
{
lean_object* v_lchild_478_; lean_object* v_key_479_; lean_object* v_val_480_; lean_object* v_rchild_481_; 
lean_inc(v_rchild_445_);
lean_inc(v_val_444_);
lean_inc(v_key_443_);
lean_dec_ref_known(v_x_430_, 4);
v_lchild_478_ = lean_ctor_get(v_lchild_442_, 0);
lean_inc(v_lchild_478_);
v_key_479_ = lean_ctor_get(v_lchild_442_, 1);
lean_inc(v_key_479_);
v_val_480_ = lean_ctor_get(v_lchild_442_, 2);
lean_inc(v_val_480_);
v_rchild_481_ = lean_ctor_get(v_lchild_442_, 3);
lean_inc(v_rchild_481_);
lean_dec_ref_known(v_lchild_442_, 4);
v_a_447_ = v_lchild_478_;
v_kx_448_ = v_key_479_;
v_vx_449_ = v_val_480_;
v_b_450_ = v_rchild_481_;
v_ky_451_ = v_key_443_;
v_vy_452_ = v_val_444_;
v_c_453_ = v_rchild_445_;
v_kz_454_ = v_x_431_;
v_vz_455_ = v_x_432_;
v_d_456_ = v_x_433_;
goto v___jp_446_;
}
else
{
if (lean_obj_tag(v_rchild_445_) == 0)
{
lean_dec_ref_known(v_lchild_442_, 4);
v_a_435_ = v_x_430_;
v_kx_436_ = v_x_431_;
v_vx_437_ = v_x_432_;
v_b_438_ = v_x_433_;
goto v___jp_434_;
}
else
{
lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_504_; 
lean_inc_ref(v_rchild_445_);
lean_inc(v_val_444_);
lean_inc(v_key_443_);
v_isSharedCheck_504_ = !lean_is_exclusive(v_x_430_);
if (v_isSharedCheck_504_ == 0)
{
lean_object* v_unused_505_; lean_object* v_unused_506_; lean_object* v_unused_507_; lean_object* v_unused_508_; 
v_unused_505_ = lean_ctor_get(v_x_430_, 3);
lean_dec(v_unused_505_);
v_unused_506_ = lean_ctor_get(v_x_430_, 2);
lean_dec(v_unused_506_);
v_unused_507_ = lean_ctor_get(v_x_430_, 1);
lean_dec(v_unused_507_);
v_unused_508_ = lean_ctor_get(v_x_430_, 0);
lean_dec(v_unused_508_);
v___x_483_ = v_x_430_;
v_isShared_484_ = v_isSharedCheck_504_;
goto v_resetjp_482_;
}
else
{
lean_dec(v_x_430_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_504_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
uint8_t v_color_485_; 
v_color_485_ = lean_ctor_get_uint8(v_rchild_445_, sizeof(void*)*4);
if (v_color_485_ == 0)
{
lean_object* v_lchild_486_; lean_object* v_key_487_; lean_object* v_val_488_; lean_object* v_rchild_489_; 
lean_del_object(v___x_483_);
v_lchild_486_ = lean_ctor_get(v_rchild_445_, 0);
lean_inc(v_lchild_486_);
v_key_487_ = lean_ctor_get(v_rchild_445_, 1);
lean_inc(v_key_487_);
v_val_488_ = lean_ctor_get(v_rchild_445_, 2);
lean_inc(v_val_488_);
v_rchild_489_ = lean_ctor_get(v_rchild_445_, 3);
lean_inc(v_rchild_489_);
lean_dec_ref_known(v_rchild_445_, 4);
v_a_447_ = v_lchild_442_;
v_kx_448_ = v_key_443_;
v_vx_449_ = v_val_444_;
v_b_450_ = v_lchild_486_;
v_ky_451_ = v_key_487_;
v_vy_452_ = v_val_488_;
v_c_453_ = v_rchild_489_;
v_kz_454_ = v_x_431_;
v_vz_455_ = v_x_432_;
v_d_456_ = v_x_433_;
goto v___jp_446_;
}
else
{
lean_object* v_lchild_490_; lean_object* v_key_491_; lean_object* v_val_492_; lean_object* v_rchild_493_; lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_503_; 
v_lchild_490_ = lean_ctor_get(v_lchild_442_, 0);
v_key_491_ = lean_ctor_get(v_lchild_442_, 1);
v_val_492_ = lean_ctor_get(v_lchild_442_, 2);
v_rchild_493_ = lean_ctor_get(v_lchild_442_, 3);
v_isSharedCheck_503_ = !lean_is_exclusive(v_lchild_442_);
if (v_isSharedCheck_503_ == 0)
{
v___x_495_ = v_lchild_442_;
v_isShared_496_ = v_isSharedCheck_503_;
goto v_resetjp_494_;
}
else
{
lean_inc(v_rchild_493_);
lean_inc(v_val_492_);
lean_inc(v_key_491_);
lean_inc(v_lchild_490_);
lean_dec(v_lchild_442_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_503_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_498_; 
if (v_isShared_496_ == 0)
{
v___x_498_ = v___x_495_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_lchild_490_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v_key_491_);
lean_ctor_set(v_reuseFailAlloc_502_, 2, v_val_492_);
lean_ctor_set(v_reuseFailAlloc_502_, 3, v_rchild_493_);
v___x_498_ = v_reuseFailAlloc_502_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
lean_object* v___x_500_; 
lean_ctor_set_uint8(v___x_498_, sizeof(void*)*4, v_color_485_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 0, v___x_498_);
v___x_500_ = v___x_483_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v___x_498_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_key_443_);
lean_ctor_set(v_reuseFailAlloc_501_, 2, v_val_444_);
lean_ctor_set(v_reuseFailAlloc_501_, 3, v_rchild_445_);
lean_ctor_set_uint8(v_reuseFailAlloc_501_, sizeof(void*)*4, v_color_441_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
v_a_435_ = v___x_500_;
v_kx_436_ = v_x_431_;
v_vx_437_ = v_x_432_;
v_b_438_ = v_x_433_;
goto v___jp_434_;
}
}
}
}
}
}
}
}
}
else
{
lean_dec(v_lchild_442_);
v_a_435_ = v_x_430_;
v_kx_436_ = v_x_431_;
v_vx_437_ = v_x_432_;
v_b_438_ = v_x_433_;
goto v___jp_434_;
}
v___jp_446_:
{
uint8_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_457_ = 1;
v___x_458_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_458_, 0, v_a_447_);
lean_ctor_set(v___x_458_, 1, v_kx_448_);
lean_ctor_set(v___x_458_, 2, v_vx_449_);
lean_ctor_set(v___x_458_, 3, v_b_450_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*4, v___x_457_);
v___x_459_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_459_, 0, v_c_453_);
lean_ctor_set(v___x_459_, 1, v_kz_454_);
lean_ctor_set(v___x_459_, 2, v_vz_455_);
lean_ctor_set(v___x_459_, 3, v_d_456_);
lean_ctor_set_uint8(v___x_459_, sizeof(void*)*4, v___x_457_);
v___x_460_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_460_, 0, v___x_458_);
lean_ctor_set(v___x_460_, 1, v_ky_451_);
lean_ctor_set(v___x_460_, 2, v_vy_452_);
lean_ctor_set(v___x_460_, 3, v___x_459_);
lean_ctor_set_uint8(v___x_460_, sizeof(void*)*4, v_color_441_);
return v___x_460_;
}
}
v___jp_434_:
{
uint8_t v___x_439_; lean_object* v___x_440_; 
v___x_439_ = 1;
v___x_440_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_440_, 0, v_a_435_);
lean_ctor_set(v___x_440_, 1, v_kx_436_);
lean_ctor_set(v___x_440_, 2, v_vx_437_);
lean_ctor_set(v___x_440_, 3, v_b_438_);
lean_ctor_set_uint8(v___x_440_, sizeof(void*)*4, v___x_439_);
return v___x_440_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balance1(lean_object* v_00_u03b1_509_, lean_object* v_00_u03b2_510_, lean_object* v_x_511_, lean_object* v_x_512_, lean_object* v_x_513_, lean_object* v_x_514_){
_start:
{
lean_object* v_a_516_; lean_object* v_kx_517_; lean_object* v_vx_518_; lean_object* v_b_519_; 
if (lean_obj_tag(v_x_511_) == 0)
{
v_a_516_ = v_x_511_;
v_kx_517_ = v_x_512_;
v_vx_518_ = v_x_513_;
v_b_519_ = v_x_514_;
goto v___jp_515_;
}
else
{
uint8_t v_color_522_; lean_object* v_lchild_523_; lean_object* v_key_524_; lean_object* v_val_525_; lean_object* v_rchild_526_; lean_object* v_a_528_; lean_object* v_kx_529_; lean_object* v_vx_530_; lean_object* v_b_531_; lean_object* v_ky_532_; lean_object* v_vy_533_; lean_object* v_c_534_; lean_object* v_kz_535_; lean_object* v_vz_536_; lean_object* v_d_537_; 
v_color_522_ = lean_ctor_get_uint8(v_x_511_, sizeof(void*)*4);
v_lchild_523_ = lean_ctor_get(v_x_511_, 0);
lean_inc(v_lchild_523_);
v_key_524_ = lean_ctor_get(v_x_511_, 1);
v_val_525_ = lean_ctor_get(v_x_511_, 2);
v_rchild_526_ = lean_ctor_get(v_x_511_, 3);
if (v_color_522_ == 0)
{
if (lean_obj_tag(v_lchild_523_) == 0)
{
if (lean_obj_tag(v_rchild_526_) == 0)
{
lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_548_; 
lean_inc(v_rchild_526_);
lean_inc(v_val_525_);
lean_inc(v_key_524_);
v_isSharedCheck_548_ = !lean_is_exclusive(v_x_511_);
if (v_isSharedCheck_548_ == 0)
{
lean_object* v_unused_549_; lean_object* v_unused_550_; lean_object* v_unused_551_; lean_object* v_unused_552_; 
v_unused_549_ = lean_ctor_get(v_x_511_, 3);
lean_dec(v_unused_549_);
v_unused_550_ = lean_ctor_get(v_x_511_, 2);
lean_dec(v_unused_550_);
v_unused_551_ = lean_ctor_get(v_x_511_, 1);
lean_dec(v_unused_551_);
v_unused_552_ = lean_ctor_get(v_x_511_, 0);
lean_dec(v_unused_552_);
v___x_543_ = v_x_511_;
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
else
{
lean_dec(v_x_511_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 0, v_rchild_526_);
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_rchild_526_);
lean_ctor_set(v_reuseFailAlloc_547_, 1, v_key_524_);
lean_ctor_set(v_reuseFailAlloc_547_, 2, v_val_525_);
lean_ctor_set(v_reuseFailAlloc_547_, 3, v_rchild_526_);
lean_ctor_set_uint8(v_reuseFailAlloc_547_, sizeof(void*)*4, v_color_522_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
v_a_516_ = v___x_546_;
v_kx_517_ = v_x_512_;
v_vx_518_ = v_x_513_;
v_b_519_ = v_x_514_;
goto v___jp_515_;
}
}
}
else
{
uint8_t v_color_553_; 
v_color_553_ = lean_ctor_get_uint8(v_rchild_526_, sizeof(void*)*4);
if (v_color_553_ == 0)
{
lean_object* v_lchild_554_; lean_object* v_key_555_; lean_object* v_val_556_; lean_object* v_rchild_557_; 
lean_inc_ref(v_rchild_526_);
lean_inc(v_val_525_);
lean_inc(v_key_524_);
lean_dec_ref_known(v_x_511_, 4);
v_lchild_554_ = lean_ctor_get(v_rchild_526_, 0);
lean_inc(v_lchild_554_);
v_key_555_ = lean_ctor_get(v_rchild_526_, 1);
lean_inc(v_key_555_);
v_val_556_ = lean_ctor_get(v_rchild_526_, 2);
lean_inc(v_val_556_);
v_rchild_557_ = lean_ctor_get(v_rchild_526_, 3);
lean_inc(v_rchild_557_);
lean_dec_ref_known(v_rchild_526_, 4);
v_a_528_ = v_lchild_523_;
v_kx_529_ = v_key_524_;
v_vx_530_ = v_val_525_;
v_b_531_ = v_lchild_554_;
v_ky_532_ = v_key_555_;
v_vy_533_ = v_val_556_;
v_c_534_ = v_rchild_557_;
v_kz_535_ = v_x_512_;
v_vz_536_ = v_x_513_;
v_d_537_ = v_x_514_;
goto v___jp_527_;
}
else
{
v_a_516_ = v_x_511_;
v_kx_517_ = v_x_512_;
v_vx_518_ = v_x_513_;
v_b_519_ = v_x_514_;
goto v___jp_515_;
}
}
}
else
{
uint8_t v_color_558_; 
v_color_558_ = lean_ctor_get_uint8(v_lchild_523_, sizeof(void*)*4);
if (v_color_558_ == 0)
{
lean_object* v_lchild_559_; lean_object* v_key_560_; lean_object* v_val_561_; lean_object* v_rchild_562_; 
lean_inc(v_rchild_526_);
lean_inc(v_val_525_);
lean_inc(v_key_524_);
lean_dec_ref_known(v_x_511_, 4);
v_lchild_559_ = lean_ctor_get(v_lchild_523_, 0);
lean_inc(v_lchild_559_);
v_key_560_ = lean_ctor_get(v_lchild_523_, 1);
lean_inc(v_key_560_);
v_val_561_ = lean_ctor_get(v_lchild_523_, 2);
lean_inc(v_val_561_);
v_rchild_562_ = lean_ctor_get(v_lchild_523_, 3);
lean_inc(v_rchild_562_);
lean_dec_ref_known(v_lchild_523_, 4);
v_a_528_ = v_lchild_559_;
v_kx_529_ = v_key_560_;
v_vx_530_ = v_val_561_;
v_b_531_ = v_rchild_562_;
v_ky_532_ = v_key_524_;
v_vy_533_ = v_val_525_;
v_c_534_ = v_rchild_526_;
v_kz_535_ = v_x_512_;
v_vz_536_ = v_x_513_;
v_d_537_ = v_x_514_;
goto v___jp_527_;
}
else
{
if (lean_obj_tag(v_rchild_526_) == 0)
{
lean_dec_ref_known(v_lchild_523_, 4);
v_a_516_ = v_x_511_;
v_kx_517_ = v_x_512_;
v_vx_518_ = v_x_513_;
v_b_519_ = v_x_514_;
goto v___jp_515_;
}
else
{
lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_585_; 
lean_inc_ref(v_rchild_526_);
lean_inc(v_val_525_);
lean_inc(v_key_524_);
v_isSharedCheck_585_ = !lean_is_exclusive(v_x_511_);
if (v_isSharedCheck_585_ == 0)
{
lean_object* v_unused_586_; lean_object* v_unused_587_; lean_object* v_unused_588_; lean_object* v_unused_589_; 
v_unused_586_ = lean_ctor_get(v_x_511_, 3);
lean_dec(v_unused_586_);
v_unused_587_ = lean_ctor_get(v_x_511_, 2);
lean_dec(v_unused_587_);
v_unused_588_ = lean_ctor_get(v_x_511_, 1);
lean_dec(v_unused_588_);
v_unused_589_ = lean_ctor_get(v_x_511_, 0);
lean_dec(v_unused_589_);
v___x_564_ = v_x_511_;
v_isShared_565_ = v_isSharedCheck_585_;
goto v_resetjp_563_;
}
else
{
lean_dec(v_x_511_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_585_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
uint8_t v_color_566_; 
v_color_566_ = lean_ctor_get_uint8(v_rchild_526_, sizeof(void*)*4);
if (v_color_566_ == 0)
{
lean_object* v_lchild_567_; lean_object* v_key_568_; lean_object* v_val_569_; lean_object* v_rchild_570_; 
lean_del_object(v___x_564_);
v_lchild_567_ = lean_ctor_get(v_rchild_526_, 0);
lean_inc(v_lchild_567_);
v_key_568_ = lean_ctor_get(v_rchild_526_, 1);
lean_inc(v_key_568_);
v_val_569_ = lean_ctor_get(v_rchild_526_, 2);
lean_inc(v_val_569_);
v_rchild_570_ = lean_ctor_get(v_rchild_526_, 3);
lean_inc(v_rchild_570_);
lean_dec_ref_known(v_rchild_526_, 4);
v_a_528_ = v_lchild_523_;
v_kx_529_ = v_key_524_;
v_vx_530_ = v_val_525_;
v_b_531_ = v_lchild_567_;
v_ky_532_ = v_key_568_;
v_vy_533_ = v_val_569_;
v_c_534_ = v_rchild_570_;
v_kz_535_ = v_x_512_;
v_vz_536_ = v_x_513_;
v_d_537_ = v_x_514_;
goto v___jp_527_;
}
else
{
lean_object* v_lchild_571_; lean_object* v_key_572_; lean_object* v_val_573_; lean_object* v_rchild_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_584_; 
v_lchild_571_ = lean_ctor_get(v_lchild_523_, 0);
v_key_572_ = lean_ctor_get(v_lchild_523_, 1);
v_val_573_ = lean_ctor_get(v_lchild_523_, 2);
v_rchild_574_ = lean_ctor_get(v_lchild_523_, 3);
v_isSharedCheck_584_ = !lean_is_exclusive(v_lchild_523_);
if (v_isSharedCheck_584_ == 0)
{
v___x_576_ = v_lchild_523_;
v_isShared_577_ = v_isSharedCheck_584_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_rchild_574_);
lean_inc(v_val_573_);
lean_inc(v_key_572_);
lean_inc(v_lchild_571_);
lean_dec(v_lchild_523_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_584_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v___x_579_; 
if (v_isShared_577_ == 0)
{
v___x_579_ = v___x_576_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_lchild_571_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_key_572_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_val_573_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_rchild_574_);
v___x_579_ = v_reuseFailAlloc_583_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
lean_object* v___x_581_; 
lean_ctor_set_uint8(v___x_579_, sizeof(void*)*4, v_color_566_);
if (v_isShared_565_ == 0)
{
lean_ctor_set(v___x_564_, 0, v___x_579_);
v___x_581_ = v___x_564_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_579_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_key_524_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_val_525_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v_rchild_526_);
lean_ctor_set_uint8(v_reuseFailAlloc_582_, sizeof(void*)*4, v_color_522_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
v_a_516_ = v___x_581_;
v_kx_517_ = v_x_512_;
v_vx_518_ = v_x_513_;
v_b_519_ = v_x_514_;
goto v___jp_515_;
}
}
}
}
}
}
}
}
}
else
{
lean_dec(v_lchild_523_);
v_a_516_ = v_x_511_;
v_kx_517_ = v_x_512_;
v_vx_518_ = v_x_513_;
v_b_519_ = v_x_514_;
goto v___jp_515_;
}
v___jp_527_:
{
uint8_t v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_538_ = 1;
v___x_539_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_539_, 0, v_a_528_);
lean_ctor_set(v___x_539_, 1, v_kx_529_);
lean_ctor_set(v___x_539_, 2, v_vx_530_);
lean_ctor_set(v___x_539_, 3, v_b_531_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*4, v___x_538_);
v___x_540_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_540_, 0, v_c_534_);
lean_ctor_set(v___x_540_, 1, v_kz_535_);
lean_ctor_set(v___x_540_, 2, v_vz_536_);
lean_ctor_set(v___x_540_, 3, v_d_537_);
lean_ctor_set_uint8(v___x_540_, sizeof(void*)*4, v___x_538_);
v___x_541_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_541_, 0, v___x_539_);
lean_ctor_set(v___x_541_, 1, v_ky_532_);
lean_ctor_set(v___x_541_, 2, v_vy_533_);
lean_ctor_set(v___x_541_, 3, v___x_540_);
lean_ctor_set_uint8(v___x_541_, sizeof(void*)*4, v_color_522_);
return v___x_541_;
}
}
v___jp_515_:
{
uint8_t v___x_520_; lean_object* v___x_521_; 
v___x_520_ = 1;
v___x_521_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_521_, 0, v_a_516_);
lean_ctor_set(v___x_521_, 1, v_kx_517_);
lean_ctor_set(v___x_521_, 2, v_vx_518_);
lean_ctor_set(v___x_521_, 3, v_b_519_);
lean_ctor_set_uint8(v___x_521_, sizeof(void*)*4, v___x_520_);
return v___x_521_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balance2___redArg(lean_object* v_x_590_, lean_object* v_x_591_, lean_object* v_x_592_, lean_object* v_x_593_){
_start:
{
lean_object* v_a_595_; lean_object* v_kx_596_; lean_object* v_vx_597_; lean_object* v_b_598_; 
if (lean_obj_tag(v_x_593_) == 0)
{
v_a_595_ = v_x_590_;
v_kx_596_ = v_x_591_;
v_vx_597_ = v_x_592_;
v_b_598_ = v_x_593_;
goto v___jp_594_;
}
else
{
uint8_t v_color_601_; lean_object* v_lchild_602_; lean_object* v_key_603_; lean_object* v_val_604_; lean_object* v_rchild_605_; lean_object* v_a_607_; lean_object* v_kx_608_; lean_object* v_vx_609_; lean_object* v_b_610_; lean_object* v_ky_611_; lean_object* v_vy_612_; lean_object* v_c_613_; lean_object* v_kz_614_; lean_object* v_vz_615_; lean_object* v_d_616_; 
v_color_601_ = lean_ctor_get_uint8(v_x_593_, sizeof(void*)*4);
v_lchild_602_ = lean_ctor_get(v_x_593_, 0);
lean_inc(v_lchild_602_);
v_key_603_ = lean_ctor_get(v_x_593_, 1);
v_val_604_ = lean_ctor_get(v_x_593_, 2);
v_rchild_605_ = lean_ctor_get(v_x_593_, 3);
if (v_color_601_ == 0)
{
if (lean_obj_tag(v_lchild_602_) == 0)
{
if (lean_obj_tag(v_rchild_605_) == 0)
{
lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_627_; 
lean_inc(v_rchild_605_);
lean_inc(v_val_604_);
lean_inc(v_key_603_);
v_isSharedCheck_627_ = !lean_is_exclusive(v_x_593_);
if (v_isSharedCheck_627_ == 0)
{
lean_object* v_unused_628_; lean_object* v_unused_629_; lean_object* v_unused_630_; lean_object* v_unused_631_; 
v_unused_628_ = lean_ctor_get(v_x_593_, 3);
lean_dec(v_unused_628_);
v_unused_629_ = lean_ctor_get(v_x_593_, 2);
lean_dec(v_unused_629_);
v_unused_630_ = lean_ctor_get(v_x_593_, 1);
lean_dec(v_unused_630_);
v_unused_631_ = lean_ctor_get(v_x_593_, 0);
lean_dec(v_unused_631_);
v___x_622_ = v_x_593_;
v_isShared_623_ = v_isSharedCheck_627_;
goto v_resetjp_621_;
}
else
{
lean_dec(v_x_593_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_627_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___x_625_; 
if (v_isShared_623_ == 0)
{
lean_ctor_set(v___x_622_, 0, v_rchild_605_);
v___x_625_ = v___x_622_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v_rchild_605_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v_key_603_);
lean_ctor_set(v_reuseFailAlloc_626_, 2, v_val_604_);
lean_ctor_set(v_reuseFailAlloc_626_, 3, v_rchild_605_);
lean_ctor_set_uint8(v_reuseFailAlloc_626_, sizeof(void*)*4, v_color_601_);
v___x_625_ = v_reuseFailAlloc_626_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
v_a_595_ = v_x_590_;
v_kx_596_ = v_x_591_;
v_vx_597_ = v_x_592_;
v_b_598_ = v___x_625_;
goto v___jp_594_;
}
}
}
else
{
uint8_t v_color_632_; 
v_color_632_ = lean_ctor_get_uint8(v_rchild_605_, sizeof(void*)*4);
if (v_color_632_ == 0)
{
lean_object* v_lchild_633_; lean_object* v_key_634_; lean_object* v_val_635_; lean_object* v_rchild_636_; 
lean_inc_ref(v_rchild_605_);
lean_inc(v_val_604_);
lean_inc(v_key_603_);
lean_dec_ref_known(v_x_593_, 4);
v_lchild_633_ = lean_ctor_get(v_rchild_605_, 0);
lean_inc(v_lchild_633_);
v_key_634_ = lean_ctor_get(v_rchild_605_, 1);
lean_inc(v_key_634_);
v_val_635_ = lean_ctor_get(v_rchild_605_, 2);
lean_inc(v_val_635_);
v_rchild_636_ = lean_ctor_get(v_rchild_605_, 3);
lean_inc(v_rchild_636_);
lean_dec_ref_known(v_rchild_605_, 4);
v_a_607_ = v_x_590_;
v_kx_608_ = v_x_591_;
v_vx_609_ = v_x_592_;
v_b_610_ = v_lchild_602_;
v_ky_611_ = v_key_603_;
v_vy_612_ = v_val_604_;
v_c_613_ = v_lchild_633_;
v_kz_614_ = v_key_634_;
v_vz_615_ = v_val_635_;
v_d_616_ = v_rchild_636_;
goto v___jp_606_;
}
else
{
v_a_595_ = v_x_590_;
v_kx_596_ = v_x_591_;
v_vx_597_ = v_x_592_;
v_b_598_ = v_x_593_;
goto v___jp_594_;
}
}
}
else
{
uint8_t v_color_637_; 
v_color_637_ = lean_ctor_get_uint8(v_lchild_602_, sizeof(void*)*4);
if (v_color_637_ == 0)
{
lean_object* v_lchild_638_; lean_object* v_key_639_; lean_object* v_val_640_; lean_object* v_rchild_641_; 
lean_inc(v_rchild_605_);
lean_inc(v_val_604_);
lean_inc(v_key_603_);
lean_dec_ref_known(v_x_593_, 4);
v_lchild_638_ = lean_ctor_get(v_lchild_602_, 0);
lean_inc(v_lchild_638_);
v_key_639_ = lean_ctor_get(v_lchild_602_, 1);
lean_inc(v_key_639_);
v_val_640_ = lean_ctor_get(v_lchild_602_, 2);
lean_inc(v_val_640_);
v_rchild_641_ = lean_ctor_get(v_lchild_602_, 3);
lean_inc(v_rchild_641_);
lean_dec_ref_known(v_lchild_602_, 4);
v_a_607_ = v_x_590_;
v_kx_608_ = v_x_591_;
v_vx_609_ = v_x_592_;
v_b_610_ = v_lchild_638_;
v_ky_611_ = v_key_639_;
v_vy_612_ = v_val_640_;
v_c_613_ = v_rchild_641_;
v_kz_614_ = v_key_603_;
v_vz_615_ = v_val_604_;
v_d_616_ = v_rchild_605_;
goto v___jp_606_;
}
else
{
if (lean_obj_tag(v_rchild_605_) == 0)
{
lean_dec_ref_known(v_lchild_602_, 4);
v_a_595_ = v_x_590_;
v_kx_596_ = v_x_591_;
v_vx_597_ = v_x_592_;
v_b_598_ = v_x_593_;
goto v___jp_594_;
}
else
{
lean_object* v___x_643_; uint8_t v_isShared_644_; uint8_t v_isSharedCheck_664_; 
lean_inc_ref(v_rchild_605_);
lean_inc(v_val_604_);
lean_inc(v_key_603_);
v_isSharedCheck_664_ = !lean_is_exclusive(v_x_593_);
if (v_isSharedCheck_664_ == 0)
{
lean_object* v_unused_665_; lean_object* v_unused_666_; lean_object* v_unused_667_; lean_object* v_unused_668_; 
v_unused_665_ = lean_ctor_get(v_x_593_, 3);
lean_dec(v_unused_665_);
v_unused_666_ = lean_ctor_get(v_x_593_, 2);
lean_dec(v_unused_666_);
v_unused_667_ = lean_ctor_get(v_x_593_, 1);
lean_dec(v_unused_667_);
v_unused_668_ = lean_ctor_get(v_x_593_, 0);
lean_dec(v_unused_668_);
v___x_643_ = v_x_593_;
v_isShared_644_ = v_isSharedCheck_664_;
goto v_resetjp_642_;
}
else
{
lean_dec(v_x_593_);
v___x_643_ = lean_box(0);
v_isShared_644_ = v_isSharedCheck_664_;
goto v_resetjp_642_;
}
v_resetjp_642_:
{
uint8_t v_color_645_; 
v_color_645_ = lean_ctor_get_uint8(v_rchild_605_, sizeof(void*)*4);
if (v_color_645_ == 0)
{
lean_object* v_lchild_646_; lean_object* v_key_647_; lean_object* v_val_648_; lean_object* v_rchild_649_; 
lean_del_object(v___x_643_);
v_lchild_646_ = lean_ctor_get(v_rchild_605_, 0);
lean_inc(v_lchild_646_);
v_key_647_ = lean_ctor_get(v_rchild_605_, 1);
lean_inc(v_key_647_);
v_val_648_ = lean_ctor_get(v_rchild_605_, 2);
lean_inc(v_val_648_);
v_rchild_649_ = lean_ctor_get(v_rchild_605_, 3);
lean_inc(v_rchild_649_);
lean_dec_ref_known(v_rchild_605_, 4);
v_a_607_ = v_x_590_;
v_kx_608_ = v_x_591_;
v_vx_609_ = v_x_592_;
v_b_610_ = v_lchild_602_;
v_ky_611_ = v_key_603_;
v_vy_612_ = v_val_604_;
v_c_613_ = v_lchild_646_;
v_kz_614_ = v_key_647_;
v_vz_615_ = v_val_648_;
v_d_616_ = v_rchild_649_;
goto v___jp_606_;
}
else
{
lean_object* v_lchild_650_; lean_object* v_key_651_; lean_object* v_val_652_; lean_object* v_rchild_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_663_; 
v_lchild_650_ = lean_ctor_get(v_lchild_602_, 0);
v_key_651_ = lean_ctor_get(v_lchild_602_, 1);
v_val_652_ = lean_ctor_get(v_lchild_602_, 2);
v_rchild_653_ = lean_ctor_get(v_lchild_602_, 3);
v_isSharedCheck_663_ = !lean_is_exclusive(v_lchild_602_);
if (v_isSharedCheck_663_ == 0)
{
v___x_655_ = v_lchild_602_;
v_isShared_656_ = v_isSharedCheck_663_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_rchild_653_);
lean_inc(v_val_652_);
lean_inc(v_key_651_);
lean_inc(v_lchild_650_);
lean_dec(v_lchild_602_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_663_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_658_; 
if (v_isShared_656_ == 0)
{
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v_lchild_650_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v_key_651_);
lean_ctor_set(v_reuseFailAlloc_662_, 2, v_val_652_);
lean_ctor_set(v_reuseFailAlloc_662_, 3, v_rchild_653_);
v___x_658_ = v_reuseFailAlloc_662_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
lean_object* v___x_660_; 
lean_ctor_set_uint8(v___x_658_, sizeof(void*)*4, v_color_645_);
if (v_isShared_644_ == 0)
{
lean_ctor_set(v___x_643_, 0, v___x_658_);
v___x_660_ = v___x_643_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v_key_603_);
lean_ctor_set(v_reuseFailAlloc_661_, 2, v_val_604_);
lean_ctor_set(v_reuseFailAlloc_661_, 3, v_rchild_605_);
lean_ctor_set_uint8(v_reuseFailAlloc_661_, sizeof(void*)*4, v_color_601_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
v_a_595_ = v_x_590_;
v_kx_596_ = v_x_591_;
v_vx_597_ = v_x_592_;
v_b_598_ = v___x_660_;
goto v___jp_594_;
}
}
}
}
}
}
}
}
}
else
{
lean_dec(v_lchild_602_);
v_a_595_ = v_x_590_;
v_kx_596_ = v_x_591_;
v_vx_597_ = v_x_592_;
v_b_598_ = v_x_593_;
goto v___jp_594_;
}
v___jp_606_:
{
uint8_t v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_617_ = 1;
v___x_618_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_618_, 0, v_a_607_);
lean_ctor_set(v___x_618_, 1, v_kx_608_);
lean_ctor_set(v___x_618_, 2, v_vx_609_);
lean_ctor_set(v___x_618_, 3, v_b_610_);
lean_ctor_set_uint8(v___x_618_, sizeof(void*)*4, v___x_617_);
v___x_619_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_619_, 0, v_c_613_);
lean_ctor_set(v___x_619_, 1, v_kz_614_);
lean_ctor_set(v___x_619_, 2, v_vz_615_);
lean_ctor_set(v___x_619_, 3, v_d_616_);
lean_ctor_set_uint8(v___x_619_, sizeof(void*)*4, v___x_617_);
v___x_620_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_620_, 0, v___x_618_);
lean_ctor_set(v___x_620_, 1, v_ky_611_);
lean_ctor_set(v___x_620_, 2, v_vy_612_);
lean_ctor_set(v___x_620_, 3, v___x_619_);
lean_ctor_set_uint8(v___x_620_, sizeof(void*)*4, v_color_601_);
return v___x_620_;
}
}
v___jp_594_:
{
uint8_t v___x_599_; lean_object* v___x_600_; 
v___x_599_ = 1;
v___x_600_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_600_, 0, v_a_595_);
lean_ctor_set(v___x_600_, 1, v_kx_596_);
lean_ctor_set(v___x_600_, 2, v_vx_597_);
lean_ctor_set(v___x_600_, 3, v_b_598_);
lean_ctor_set_uint8(v___x_600_, sizeof(void*)*4, v___x_599_);
return v___x_600_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balance2(lean_object* v_00_u03b1_669_, lean_object* v_00_u03b2_670_, lean_object* v_x_671_, lean_object* v_x_672_, lean_object* v_x_673_, lean_object* v_x_674_){
_start:
{
lean_object* v_a_676_; lean_object* v_kx_677_; lean_object* v_vx_678_; lean_object* v_b_679_; 
if (lean_obj_tag(v_x_674_) == 0)
{
v_a_676_ = v_x_671_;
v_kx_677_ = v_x_672_;
v_vx_678_ = v_x_673_;
v_b_679_ = v_x_674_;
goto v___jp_675_;
}
else
{
uint8_t v_color_682_; lean_object* v_lchild_683_; lean_object* v_key_684_; lean_object* v_val_685_; lean_object* v_rchild_686_; lean_object* v_a_688_; lean_object* v_kx_689_; lean_object* v_vx_690_; lean_object* v_b_691_; lean_object* v_ky_692_; lean_object* v_vy_693_; lean_object* v_c_694_; lean_object* v_kz_695_; lean_object* v_vz_696_; lean_object* v_d_697_; 
v_color_682_ = lean_ctor_get_uint8(v_x_674_, sizeof(void*)*4);
v_lchild_683_ = lean_ctor_get(v_x_674_, 0);
lean_inc(v_lchild_683_);
v_key_684_ = lean_ctor_get(v_x_674_, 1);
v_val_685_ = lean_ctor_get(v_x_674_, 2);
v_rchild_686_ = lean_ctor_get(v_x_674_, 3);
if (v_color_682_ == 0)
{
if (lean_obj_tag(v_lchild_683_) == 0)
{
if (lean_obj_tag(v_rchild_686_) == 0)
{
lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_708_; 
lean_inc(v_rchild_686_);
lean_inc(v_val_685_);
lean_inc(v_key_684_);
v_isSharedCheck_708_ = !lean_is_exclusive(v_x_674_);
if (v_isSharedCheck_708_ == 0)
{
lean_object* v_unused_709_; lean_object* v_unused_710_; lean_object* v_unused_711_; lean_object* v_unused_712_; 
v_unused_709_ = lean_ctor_get(v_x_674_, 3);
lean_dec(v_unused_709_);
v_unused_710_ = lean_ctor_get(v_x_674_, 2);
lean_dec(v_unused_710_);
v_unused_711_ = lean_ctor_get(v_x_674_, 1);
lean_dec(v_unused_711_);
v_unused_712_ = lean_ctor_get(v_x_674_, 0);
lean_dec(v_unused_712_);
v___x_703_ = v_x_674_;
v_isShared_704_ = v_isSharedCheck_708_;
goto v_resetjp_702_;
}
else
{
lean_dec(v_x_674_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_708_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v___x_706_; 
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 0, v_rchild_686_);
v___x_706_ = v___x_703_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_rchild_686_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_key_684_);
lean_ctor_set(v_reuseFailAlloc_707_, 2, v_val_685_);
lean_ctor_set(v_reuseFailAlloc_707_, 3, v_rchild_686_);
lean_ctor_set_uint8(v_reuseFailAlloc_707_, sizeof(void*)*4, v_color_682_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
v_a_676_ = v_x_671_;
v_kx_677_ = v_x_672_;
v_vx_678_ = v_x_673_;
v_b_679_ = v___x_706_;
goto v___jp_675_;
}
}
}
else
{
uint8_t v_color_713_; 
v_color_713_ = lean_ctor_get_uint8(v_rchild_686_, sizeof(void*)*4);
if (v_color_713_ == 0)
{
lean_object* v_lchild_714_; lean_object* v_key_715_; lean_object* v_val_716_; lean_object* v_rchild_717_; 
lean_inc_ref(v_rchild_686_);
lean_inc(v_val_685_);
lean_inc(v_key_684_);
lean_dec_ref_known(v_x_674_, 4);
v_lchild_714_ = lean_ctor_get(v_rchild_686_, 0);
lean_inc(v_lchild_714_);
v_key_715_ = lean_ctor_get(v_rchild_686_, 1);
lean_inc(v_key_715_);
v_val_716_ = lean_ctor_get(v_rchild_686_, 2);
lean_inc(v_val_716_);
v_rchild_717_ = lean_ctor_get(v_rchild_686_, 3);
lean_inc(v_rchild_717_);
lean_dec_ref_known(v_rchild_686_, 4);
v_a_688_ = v_x_671_;
v_kx_689_ = v_x_672_;
v_vx_690_ = v_x_673_;
v_b_691_ = v_lchild_683_;
v_ky_692_ = v_key_684_;
v_vy_693_ = v_val_685_;
v_c_694_ = v_lchild_714_;
v_kz_695_ = v_key_715_;
v_vz_696_ = v_val_716_;
v_d_697_ = v_rchild_717_;
goto v___jp_687_;
}
else
{
v_a_676_ = v_x_671_;
v_kx_677_ = v_x_672_;
v_vx_678_ = v_x_673_;
v_b_679_ = v_x_674_;
goto v___jp_675_;
}
}
}
else
{
uint8_t v_color_718_; 
v_color_718_ = lean_ctor_get_uint8(v_lchild_683_, sizeof(void*)*4);
if (v_color_718_ == 0)
{
lean_object* v_lchild_719_; lean_object* v_key_720_; lean_object* v_val_721_; lean_object* v_rchild_722_; 
lean_inc(v_rchild_686_);
lean_inc(v_val_685_);
lean_inc(v_key_684_);
lean_dec_ref_known(v_x_674_, 4);
v_lchild_719_ = lean_ctor_get(v_lchild_683_, 0);
lean_inc(v_lchild_719_);
v_key_720_ = lean_ctor_get(v_lchild_683_, 1);
lean_inc(v_key_720_);
v_val_721_ = lean_ctor_get(v_lchild_683_, 2);
lean_inc(v_val_721_);
v_rchild_722_ = lean_ctor_get(v_lchild_683_, 3);
lean_inc(v_rchild_722_);
lean_dec_ref_known(v_lchild_683_, 4);
v_a_688_ = v_x_671_;
v_kx_689_ = v_x_672_;
v_vx_690_ = v_x_673_;
v_b_691_ = v_lchild_719_;
v_ky_692_ = v_key_720_;
v_vy_693_ = v_val_721_;
v_c_694_ = v_rchild_722_;
v_kz_695_ = v_key_684_;
v_vz_696_ = v_val_685_;
v_d_697_ = v_rchild_686_;
goto v___jp_687_;
}
else
{
if (lean_obj_tag(v_rchild_686_) == 0)
{
lean_dec_ref_known(v_lchild_683_, 4);
v_a_676_ = v_x_671_;
v_kx_677_ = v_x_672_;
v_vx_678_ = v_x_673_;
v_b_679_ = v_x_674_;
goto v___jp_675_;
}
else
{
lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_745_; 
lean_inc_ref(v_rchild_686_);
lean_inc(v_val_685_);
lean_inc(v_key_684_);
v_isSharedCheck_745_ = !lean_is_exclusive(v_x_674_);
if (v_isSharedCheck_745_ == 0)
{
lean_object* v_unused_746_; lean_object* v_unused_747_; lean_object* v_unused_748_; lean_object* v_unused_749_; 
v_unused_746_ = lean_ctor_get(v_x_674_, 3);
lean_dec(v_unused_746_);
v_unused_747_ = lean_ctor_get(v_x_674_, 2);
lean_dec(v_unused_747_);
v_unused_748_ = lean_ctor_get(v_x_674_, 1);
lean_dec(v_unused_748_);
v_unused_749_ = lean_ctor_get(v_x_674_, 0);
lean_dec(v_unused_749_);
v___x_724_ = v_x_674_;
v_isShared_725_ = v_isSharedCheck_745_;
goto v_resetjp_723_;
}
else
{
lean_dec(v_x_674_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_745_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
uint8_t v_color_726_; 
v_color_726_ = lean_ctor_get_uint8(v_rchild_686_, sizeof(void*)*4);
if (v_color_726_ == 0)
{
lean_object* v_lchild_727_; lean_object* v_key_728_; lean_object* v_val_729_; lean_object* v_rchild_730_; 
lean_del_object(v___x_724_);
v_lchild_727_ = lean_ctor_get(v_rchild_686_, 0);
lean_inc(v_lchild_727_);
v_key_728_ = lean_ctor_get(v_rchild_686_, 1);
lean_inc(v_key_728_);
v_val_729_ = lean_ctor_get(v_rchild_686_, 2);
lean_inc(v_val_729_);
v_rchild_730_ = lean_ctor_get(v_rchild_686_, 3);
lean_inc(v_rchild_730_);
lean_dec_ref_known(v_rchild_686_, 4);
v_a_688_ = v_x_671_;
v_kx_689_ = v_x_672_;
v_vx_690_ = v_x_673_;
v_b_691_ = v_lchild_683_;
v_ky_692_ = v_key_684_;
v_vy_693_ = v_val_685_;
v_c_694_ = v_lchild_727_;
v_kz_695_ = v_key_728_;
v_vz_696_ = v_val_729_;
v_d_697_ = v_rchild_730_;
goto v___jp_687_;
}
else
{
lean_object* v_lchild_731_; lean_object* v_key_732_; lean_object* v_val_733_; lean_object* v_rchild_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_744_; 
v_lchild_731_ = lean_ctor_get(v_lchild_683_, 0);
v_key_732_ = lean_ctor_get(v_lchild_683_, 1);
v_val_733_ = lean_ctor_get(v_lchild_683_, 2);
v_rchild_734_ = lean_ctor_get(v_lchild_683_, 3);
v_isSharedCheck_744_ = !lean_is_exclusive(v_lchild_683_);
if (v_isSharedCheck_744_ == 0)
{
v___x_736_ = v_lchild_683_;
v_isShared_737_ = v_isSharedCheck_744_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_rchild_734_);
lean_inc(v_val_733_);
lean_inc(v_key_732_);
lean_inc(v_lchild_731_);
lean_dec(v_lchild_683_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_744_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_739_; 
if (v_isShared_737_ == 0)
{
v___x_739_ = v___x_736_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v_lchild_731_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_key_732_);
lean_ctor_set(v_reuseFailAlloc_743_, 2, v_val_733_);
lean_ctor_set(v_reuseFailAlloc_743_, 3, v_rchild_734_);
v___x_739_ = v_reuseFailAlloc_743_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_741_; 
lean_ctor_set_uint8(v___x_739_, sizeof(void*)*4, v_color_726_);
if (v_isShared_725_ == 0)
{
lean_ctor_set(v___x_724_, 0, v___x_739_);
v___x_741_ = v___x_724_;
goto v_reusejp_740_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_key_684_);
lean_ctor_set(v_reuseFailAlloc_742_, 2, v_val_685_);
lean_ctor_set(v_reuseFailAlloc_742_, 3, v_rchild_686_);
lean_ctor_set_uint8(v_reuseFailAlloc_742_, sizeof(void*)*4, v_color_682_);
v___x_741_ = v_reuseFailAlloc_742_;
goto v_reusejp_740_;
}
v_reusejp_740_:
{
v_a_676_ = v_x_671_;
v_kx_677_ = v_x_672_;
v_vx_678_ = v_x_673_;
v_b_679_ = v___x_741_;
goto v___jp_675_;
}
}
}
}
}
}
}
}
}
else
{
lean_dec(v_lchild_683_);
v_a_676_ = v_x_671_;
v_kx_677_ = v_x_672_;
v_vx_678_ = v_x_673_;
v_b_679_ = v_x_674_;
goto v___jp_675_;
}
v___jp_687_:
{
uint8_t v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_698_ = 1;
v___x_699_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_699_, 0, v_a_688_);
lean_ctor_set(v___x_699_, 1, v_kx_689_);
lean_ctor_set(v___x_699_, 2, v_vx_690_);
lean_ctor_set(v___x_699_, 3, v_b_691_);
lean_ctor_set_uint8(v___x_699_, sizeof(void*)*4, v___x_698_);
v___x_700_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_700_, 0, v_c_694_);
lean_ctor_set(v___x_700_, 1, v_kz_695_);
lean_ctor_set(v___x_700_, 2, v_vz_696_);
lean_ctor_set(v___x_700_, 3, v_d_697_);
lean_ctor_set_uint8(v___x_700_, sizeof(void*)*4, v___x_698_);
v___x_701_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_701_, 0, v___x_699_);
lean_ctor_set(v___x_701_, 1, v_ky_692_);
lean_ctor_set(v___x_701_, 2, v_vy_693_);
lean_ctor_set(v___x_701_, 3, v___x_700_);
lean_ctor_set_uint8(v___x_701_, sizeof(void*)*4, v_color_682_);
return v___x_701_;
}
}
v___jp_675_:
{
uint8_t v___x_680_; lean_object* v___x_681_; 
v___x_680_ = 1;
v___x_681_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_681_, 0, v_a_676_);
lean_ctor_set(v___x_681_, 1, v_kx_677_);
lean_ctor_set(v___x_681_, 2, v_vx_678_);
lean_ctor_set(v___x_681_, 3, v_b_679_);
lean_ctor_set_uint8(v___x_681_, sizeof(void*)*4, v___x_680_);
return v___x_681_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_isRed___redArg(lean_object* v_x_750_){
_start:
{
if (lean_obj_tag(v_x_750_) == 0)
{
uint8_t v___x_751_; 
v___x_751_ = 0;
return v___x_751_;
}
else
{
uint8_t v_color_752_; 
v_color_752_ = lean_ctor_get_uint8(v_x_750_, sizeof(void*)*4);
if (v_color_752_ == 0)
{
uint8_t v___x_753_; 
v___x_753_ = 1;
return v___x_753_;
}
else
{
uint8_t v___x_754_; 
v___x_754_ = 0;
return v___x_754_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_isRed___redArg___boxed(lean_object* v_x_755_){
_start:
{
uint8_t v_res_756_; lean_object* v_r_757_; 
v_res_756_ = l_Lean_RBNode_isRed___redArg(v_x_755_);
lean_dec(v_x_755_);
v_r_757_ = lean_box(v_res_756_);
return v_r_757_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_isRed(lean_object* v_00_u03b1_758_, lean_object* v_00_u03b2_759_, lean_object* v_x_760_){
_start:
{
uint8_t v___x_761_; 
v___x_761_ = l_Lean_RBNode_isRed___redArg(v_x_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_isRed___boxed(lean_object* v_00_u03b1_762_, lean_object* v_00_u03b2_763_, lean_object* v_x_764_){
_start:
{
uint8_t v_res_765_; lean_object* v_r_766_; 
v_res_765_ = l_Lean_RBNode_isRed(v_00_u03b1_762_, v_00_u03b2_763_, v_x_764_);
lean_dec(v_x_764_);
v_r_766_ = lean_box(v_res_765_);
return v_r_766_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_isBlack___redArg(lean_object* v_x_767_){
_start:
{
if (lean_obj_tag(v_x_767_) == 0)
{
uint8_t v___x_768_; 
v___x_768_ = 0;
return v___x_768_;
}
else
{
uint8_t v_color_769_; 
v_color_769_ = lean_ctor_get_uint8(v_x_767_, sizeof(void*)*4);
if (v_color_769_ == 0)
{
uint8_t v___x_770_; 
v___x_770_ = 0;
return v___x_770_;
}
else
{
uint8_t v___x_771_; 
v___x_771_ = 1;
return v___x_771_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_isBlack___redArg___boxed(lean_object* v_x_772_){
_start:
{
uint8_t v_res_773_; lean_object* v_r_774_; 
v_res_773_ = l_Lean_RBNode_isBlack___redArg(v_x_772_);
lean_dec(v_x_772_);
v_r_774_ = lean_box(v_res_773_);
return v_r_774_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_isBlack(lean_object* v_00_u03b1_775_, lean_object* v_00_u03b2_776_, lean_object* v_x_777_){
_start:
{
uint8_t v___x_778_; 
v___x_778_ = l_Lean_RBNode_isBlack___redArg(v_x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_isBlack___boxed(lean_object* v_00_u03b1_779_, lean_object* v_00_u03b2_780_, lean_object* v_x_781_){
_start:
{
uint8_t v_res_782_; lean_object* v_r_783_; 
v_res_782_ = l_Lean_RBNode_isBlack(v_00_u03b1_779_, v_00_u03b2_780_, v_x_781_);
lean_dec(v_x_781_);
v_r_783_ = lean_box(v_res_782_);
return v_r_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___redArg(lean_object* v_cmp_784_, lean_object* v_x_785_, lean_object* v_x_786_, lean_object* v_x_787_){
_start:
{
if (lean_obj_tag(v_x_785_) == 0)
{
uint8_t v___x_788_; lean_object* v___x_789_; 
lean_dec_ref(v_cmp_784_);
v___x_788_ = 0;
v___x_789_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_789_, 0, v_x_785_);
lean_ctor_set(v___x_789_, 1, v_x_786_);
lean_ctor_set(v___x_789_, 2, v_x_787_);
lean_ctor_set(v___x_789_, 3, v_x_785_);
lean_ctor_set_uint8(v___x_789_, sizeof(void*)*4, v___x_788_);
return v___x_789_;
}
else
{
uint8_t v_color_790_; 
v_color_790_ = lean_ctor_get_uint8(v_x_785_, sizeof(void*)*4);
if (v_color_790_ == 0)
{
lean_object* v_lchild_791_; lean_object* v_key_792_; lean_object* v_val_793_; lean_object* v_rchild_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_811_; 
v_lchild_791_ = lean_ctor_get(v_x_785_, 0);
v_key_792_ = lean_ctor_get(v_x_785_, 1);
v_val_793_ = lean_ctor_get(v_x_785_, 2);
v_rchild_794_ = lean_ctor_get(v_x_785_, 3);
v_isSharedCheck_811_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_811_ == 0)
{
v___x_796_ = v_x_785_;
v_isShared_797_ = v_isSharedCheck_811_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_rchild_794_);
lean_inc(v_val_793_);
lean_inc(v_key_792_);
lean_inc(v_lchild_791_);
lean_dec(v_x_785_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_811_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_798_; uint8_t v___x_799_; 
lean_inc_ref(v_cmp_784_);
lean_inc(v_key_792_);
lean_inc(v_x_786_);
v___x_798_ = lean_apply_2(v_cmp_784_, v_x_786_, v_key_792_);
v___x_799_ = lean_unbox(v___x_798_);
switch(v___x_799_)
{
case 0:
{
lean_object* v___x_800_; lean_object* v___x_802_; 
v___x_800_ = l_Lean_RBNode_ins___redArg(v_cmp_784_, v_lchild_791_, v_x_786_, v_x_787_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 0, v___x_800_);
v___x_802_ = v___x_796_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_800_);
lean_ctor_set(v_reuseFailAlloc_803_, 1, v_key_792_);
lean_ctor_set(v_reuseFailAlloc_803_, 2, v_val_793_);
lean_ctor_set(v_reuseFailAlloc_803_, 3, v_rchild_794_);
lean_ctor_set_uint8(v_reuseFailAlloc_803_, sizeof(void*)*4, v_color_790_);
v___x_802_ = v_reuseFailAlloc_803_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
return v___x_802_;
}
}
case 1:
{
lean_object* v___x_805_; 
lean_dec(v_val_793_);
lean_dec(v_key_792_);
lean_dec_ref(v_cmp_784_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 2, v_x_787_);
lean_ctor_set(v___x_796_, 1, v_x_786_);
v___x_805_ = v___x_796_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_lchild_791_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_x_786_);
lean_ctor_set(v_reuseFailAlloc_806_, 2, v_x_787_);
lean_ctor_set(v_reuseFailAlloc_806_, 3, v_rchild_794_);
lean_ctor_set_uint8(v_reuseFailAlloc_806_, sizeof(void*)*4, v_color_790_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
return v___x_805_;
}
}
default: 
{
lean_object* v___x_807_; lean_object* v___x_809_; 
v___x_807_ = l_Lean_RBNode_ins___redArg(v_cmp_784_, v_rchild_794_, v_x_786_, v_x_787_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 3, v___x_807_);
v___x_809_ = v___x_796_;
goto v_reusejp_808_;
}
else
{
lean_object* v_reuseFailAlloc_810_; 
v_reuseFailAlloc_810_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_810_, 0, v_lchild_791_);
lean_ctor_set(v_reuseFailAlloc_810_, 1, v_key_792_);
lean_ctor_set(v_reuseFailAlloc_810_, 2, v_val_793_);
lean_ctor_set(v_reuseFailAlloc_810_, 3, v___x_807_);
lean_ctor_set_uint8(v_reuseFailAlloc_810_, sizeof(void*)*4, v_color_790_);
v___x_809_ = v_reuseFailAlloc_810_;
goto v_reusejp_808_;
}
v_reusejp_808_:
{
return v___x_809_;
}
}
}
}
}
else
{
lean_object* v_lchild_812_; lean_object* v_key_813_; lean_object* v_val_814_; lean_object* v_rchild_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_1014_; 
v_lchild_812_ = lean_ctor_get(v_x_785_, 0);
v_key_813_ = lean_ctor_get(v_x_785_, 1);
v_val_814_ = lean_ctor_get(v_x_785_, 2);
v_rchild_815_ = lean_ctor_get(v_x_785_, 3);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_x_785_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_817_ = v_x_785_;
v_isShared_818_ = v_isSharedCheck_1014_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_rchild_815_);
lean_inc(v_val_814_);
lean_inc(v_key_813_);
lean_inc(v_lchild_812_);
lean_dec(v_x_785_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_1014_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; uint8_t v___x_820_; 
lean_inc_ref(v_cmp_784_);
lean_inc(v_key_813_);
lean_inc(v_x_786_);
v___x_819_ = lean_apply_2(v_cmp_784_, v_x_786_, v_key_813_);
v___x_820_ = lean_unbox(v___x_819_);
switch(v___x_820_)
{
case 0:
{
lean_object* v___x_821_; uint8_t v_color_822_; lean_object* v_lchild_823_; lean_object* v_key_824_; lean_object* v_val_825_; lean_object* v_rchild_826_; lean_object* v_a_828_; lean_object* v_kx_829_; lean_object* v_vx_830_; lean_object* v_b_831_; lean_object* v_ky_832_; lean_object* v_vy_833_; lean_object* v_c_834_; lean_object* v_kz_835_; lean_object* v_vz_836_; lean_object* v_d_837_; 
v___x_821_ = l_Lean_RBNode_ins___redArg(v_cmp_784_, v_lchild_812_, v_x_786_, v_x_787_);
v_color_822_ = lean_ctor_get_uint8(v___x_821_, sizeof(void*)*4);
v_lchild_823_ = lean_ctor_get(v___x_821_, 0);
lean_inc(v_lchild_823_);
v_key_824_ = lean_ctor_get(v___x_821_, 1);
v_val_825_ = lean_ctor_get(v___x_821_, 2);
v_rchild_826_ = lean_ctor_get(v___x_821_, 3);
lean_inc(v_rchild_826_);
if (v_color_822_ == 0)
{
if (lean_obj_tag(v_lchild_823_) == 0)
{
if (lean_obj_tag(v_rchild_826_) == 0)
{
lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_850_; 
lean_inc(v_val_825_);
lean_inc(v_key_824_);
lean_del_object(v___x_817_);
v_isSharedCheck_850_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_850_ == 0)
{
lean_object* v_unused_851_; lean_object* v_unused_852_; lean_object* v_unused_853_; lean_object* v_unused_854_; 
v_unused_851_ = lean_ctor_get(v___x_821_, 3);
lean_dec(v_unused_851_);
v_unused_852_ = lean_ctor_get(v___x_821_, 2);
lean_dec(v_unused_852_);
v_unused_853_ = lean_ctor_get(v___x_821_, 1);
lean_dec(v_unused_853_);
v_unused_854_ = lean_ctor_get(v___x_821_, 0);
lean_dec(v_unused_854_);
v___x_844_ = v___x_821_;
v_isShared_845_ = v_isSharedCheck_850_;
goto v_resetjp_843_;
}
else
{
lean_dec(v___x_821_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_850_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_847_; 
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 0, v_rchild_826_);
v___x_847_ = v___x_844_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v_rchild_826_);
lean_ctor_set(v_reuseFailAlloc_849_, 1, v_key_824_);
lean_ctor_set(v_reuseFailAlloc_849_, 2, v_val_825_);
lean_ctor_set(v_reuseFailAlloc_849_, 3, v_rchild_826_);
lean_ctor_set_uint8(v_reuseFailAlloc_849_, sizeof(void*)*4, v_color_822_);
v___x_847_ = v_reuseFailAlloc_849_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
lean_object* v___x_848_; 
v___x_848_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_848_, 0, v___x_847_);
lean_ctor_set(v___x_848_, 1, v_key_813_);
lean_ctor_set(v___x_848_, 2, v_val_814_);
lean_ctor_set(v___x_848_, 3, v_rchild_815_);
lean_ctor_set_uint8(v___x_848_, sizeof(void*)*4, v_color_790_);
return v___x_848_;
}
}
}
else
{
uint8_t v_color_855_; 
v_color_855_ = lean_ctor_get_uint8(v_rchild_826_, sizeof(void*)*4);
if (v_color_855_ == 0)
{
lean_object* v_lchild_856_; lean_object* v_key_857_; lean_object* v_val_858_; lean_object* v_rchild_859_; 
lean_inc(v_val_825_);
lean_inc(v_key_824_);
lean_dec(v___x_821_);
v_lchild_856_ = lean_ctor_get(v_rchild_826_, 0);
lean_inc(v_lchild_856_);
v_key_857_ = lean_ctor_get(v_rchild_826_, 1);
lean_inc(v_key_857_);
v_val_858_ = lean_ctor_get(v_rchild_826_, 2);
lean_inc(v_val_858_);
v_rchild_859_ = lean_ctor_get(v_rchild_826_, 3);
lean_inc(v_rchild_859_);
lean_dec_ref_known(v_rchild_826_, 4);
v_a_828_ = v_lchild_823_;
v_kx_829_ = v_key_824_;
v_vx_830_ = v_val_825_;
v_b_831_ = v_lchild_856_;
v_ky_832_ = v_key_857_;
v_vy_833_ = v_val_858_;
v_c_834_ = v_rchild_859_;
v_kz_835_ = v_key_813_;
v_vz_836_ = v_val_814_;
v_d_837_ = v_rchild_815_;
goto v___jp_827_;
}
else
{
lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_866_; 
lean_del_object(v___x_817_);
v_isSharedCheck_866_ = !lean_is_exclusive(v_rchild_826_);
if (v_isSharedCheck_866_ == 0)
{
lean_object* v_unused_867_; lean_object* v_unused_868_; lean_object* v_unused_869_; lean_object* v_unused_870_; 
v_unused_867_ = lean_ctor_get(v_rchild_826_, 3);
lean_dec(v_unused_867_);
v_unused_868_ = lean_ctor_get(v_rchild_826_, 2);
lean_dec(v_unused_868_);
v_unused_869_ = lean_ctor_get(v_rchild_826_, 1);
lean_dec(v_unused_869_);
v_unused_870_ = lean_ctor_get(v_rchild_826_, 0);
lean_dec(v_unused_870_);
v___x_861_ = v_rchild_826_;
v_isShared_862_ = v_isSharedCheck_866_;
goto v_resetjp_860_;
}
else
{
lean_dec(v_rchild_826_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_866_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_864_; 
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 3, v_rchild_815_);
lean_ctor_set(v___x_861_, 2, v_val_814_);
lean_ctor_set(v___x_861_, 1, v_key_813_);
lean_ctor_set(v___x_861_, 0, v___x_821_);
v___x_864_ = v___x_861_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_865_, 1, v_key_813_);
lean_ctor_set(v_reuseFailAlloc_865_, 2, v_val_814_);
lean_ctor_set(v_reuseFailAlloc_865_, 3, v_rchild_815_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_ctor_set_uint8(v___x_864_, sizeof(void*)*4, v_color_790_);
return v___x_864_;
}
}
}
}
}
else
{
uint8_t v_color_871_; 
v_color_871_ = lean_ctor_get_uint8(v_lchild_823_, sizeof(void*)*4);
if (v_color_871_ == 0)
{
lean_object* v_lchild_872_; lean_object* v_key_873_; lean_object* v_val_874_; lean_object* v_rchild_875_; 
lean_inc(v_val_825_);
lean_inc(v_key_824_);
lean_dec(v___x_821_);
v_lchild_872_ = lean_ctor_get(v_lchild_823_, 0);
lean_inc(v_lchild_872_);
v_key_873_ = lean_ctor_get(v_lchild_823_, 1);
lean_inc(v_key_873_);
v_val_874_ = lean_ctor_get(v_lchild_823_, 2);
lean_inc(v_val_874_);
v_rchild_875_ = lean_ctor_get(v_lchild_823_, 3);
lean_inc(v_rchild_875_);
lean_dec_ref_known(v_lchild_823_, 4);
v_a_828_ = v_lchild_872_;
v_kx_829_ = v_key_873_;
v_vx_830_ = v_val_874_;
v_b_831_ = v_rchild_875_;
v_ky_832_ = v_key_824_;
v_vy_833_ = v_val_825_;
v_c_834_ = v_rchild_826_;
v_kz_835_ = v_key_813_;
v_vz_836_ = v_val_814_;
v_d_837_ = v_rchild_815_;
goto v___jp_827_;
}
else
{
if (lean_obj_tag(v_rchild_826_) == 0)
{
lean_object* v___x_877_; uint8_t v_isShared_878_; uint8_t v_isSharedCheck_882_; 
lean_del_object(v___x_817_);
v_isSharedCheck_882_ = !lean_is_exclusive(v_lchild_823_);
if (v_isSharedCheck_882_ == 0)
{
lean_object* v_unused_883_; lean_object* v_unused_884_; lean_object* v_unused_885_; lean_object* v_unused_886_; 
v_unused_883_ = lean_ctor_get(v_lchild_823_, 3);
lean_dec(v_unused_883_);
v_unused_884_ = lean_ctor_get(v_lchild_823_, 2);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_lchild_823_, 1);
lean_dec(v_unused_885_);
v_unused_886_ = lean_ctor_get(v_lchild_823_, 0);
lean_dec(v_unused_886_);
v___x_877_ = v_lchild_823_;
v_isShared_878_ = v_isSharedCheck_882_;
goto v_resetjp_876_;
}
else
{
lean_dec(v_lchild_823_);
v___x_877_ = lean_box(0);
v_isShared_878_ = v_isSharedCheck_882_;
goto v_resetjp_876_;
}
v_resetjp_876_:
{
lean_object* v___x_880_; 
if (v_isShared_878_ == 0)
{
lean_ctor_set(v___x_877_, 3, v_rchild_815_);
lean_ctor_set(v___x_877_, 2, v_val_814_);
lean_ctor_set(v___x_877_, 1, v_key_813_);
lean_ctor_set(v___x_877_, 0, v___x_821_);
v___x_880_ = v___x_877_;
goto v_reusejp_879_;
}
else
{
lean_object* v_reuseFailAlloc_881_; 
v_reuseFailAlloc_881_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_881_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_881_, 1, v_key_813_);
lean_ctor_set(v_reuseFailAlloc_881_, 2, v_val_814_);
lean_ctor_set(v_reuseFailAlloc_881_, 3, v_rchild_815_);
v___x_880_ = v_reuseFailAlloc_881_;
goto v_reusejp_879_;
}
v_reusejp_879_:
{
lean_ctor_set_uint8(v___x_880_, sizeof(void*)*4, v_color_790_);
return v___x_880_;
}
}
}
else
{
lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_910_; 
lean_inc(v_val_825_);
lean_inc(v_key_824_);
v_isSharedCheck_910_ = !lean_is_exclusive(v___x_821_);
if (v_isSharedCheck_910_ == 0)
{
lean_object* v_unused_911_; lean_object* v_unused_912_; lean_object* v_unused_913_; lean_object* v_unused_914_; 
v_unused_911_ = lean_ctor_get(v___x_821_, 3);
lean_dec(v_unused_911_);
v_unused_912_ = lean_ctor_get(v___x_821_, 2);
lean_dec(v_unused_912_);
v_unused_913_ = lean_ctor_get(v___x_821_, 1);
lean_dec(v_unused_913_);
v_unused_914_ = lean_ctor_get(v___x_821_, 0);
lean_dec(v_unused_914_);
v___x_888_ = v___x_821_;
v_isShared_889_ = v_isSharedCheck_910_;
goto v_resetjp_887_;
}
else
{
lean_dec(v___x_821_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_910_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
uint8_t v_color_890_; 
v_color_890_ = lean_ctor_get_uint8(v_rchild_826_, sizeof(void*)*4);
if (v_color_890_ == 0)
{
lean_object* v_lchild_891_; lean_object* v_key_892_; lean_object* v_val_893_; lean_object* v_rchild_894_; 
lean_del_object(v___x_888_);
v_lchild_891_ = lean_ctor_get(v_rchild_826_, 0);
lean_inc(v_lchild_891_);
v_key_892_ = lean_ctor_get(v_rchild_826_, 1);
lean_inc(v_key_892_);
v_val_893_ = lean_ctor_get(v_rchild_826_, 2);
lean_inc(v_val_893_);
v_rchild_894_ = lean_ctor_get(v_rchild_826_, 3);
lean_inc(v_rchild_894_);
lean_dec_ref_known(v_rchild_826_, 4);
v_a_828_ = v_lchild_823_;
v_kx_829_ = v_key_824_;
v_vx_830_ = v_val_825_;
v_b_831_ = v_lchild_891_;
v_ky_832_ = v_key_892_;
v_vy_833_ = v_val_893_;
v_c_834_ = v_rchild_894_;
v_kz_835_ = v_key_813_;
v_vz_836_ = v_val_814_;
v_d_837_ = v_rchild_815_;
goto v___jp_827_;
}
else
{
lean_object* v_lchild_895_; lean_object* v_key_896_; lean_object* v_val_897_; lean_object* v_rchild_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_909_; 
lean_del_object(v___x_817_);
v_lchild_895_ = lean_ctor_get(v_lchild_823_, 0);
v_key_896_ = lean_ctor_get(v_lchild_823_, 1);
v_val_897_ = lean_ctor_get(v_lchild_823_, 2);
v_rchild_898_ = lean_ctor_get(v_lchild_823_, 3);
v_isSharedCheck_909_ = !lean_is_exclusive(v_lchild_823_);
if (v_isSharedCheck_909_ == 0)
{
v___x_900_ = v_lchild_823_;
v_isShared_901_ = v_isSharedCheck_909_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_rchild_898_);
lean_inc(v_val_897_);
lean_inc(v_key_896_);
lean_inc(v_lchild_895_);
lean_dec(v_lchild_823_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_909_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_903_; 
if (v_isShared_901_ == 0)
{
v___x_903_ = v___x_900_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v_lchild_895_);
lean_ctor_set(v_reuseFailAlloc_908_, 1, v_key_896_);
lean_ctor_set(v_reuseFailAlloc_908_, 2, v_val_897_);
lean_ctor_set(v_reuseFailAlloc_908_, 3, v_rchild_898_);
v___x_903_ = v_reuseFailAlloc_908_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v___x_905_; 
lean_ctor_set_uint8(v___x_903_, sizeof(void*)*4, v_color_890_);
if (v_isShared_889_ == 0)
{
lean_ctor_set(v___x_888_, 0, v___x_903_);
v___x_905_ = v___x_888_;
goto v_reusejp_904_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_903_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v_key_824_);
lean_ctor_set(v_reuseFailAlloc_907_, 2, v_val_825_);
lean_ctor_set(v_reuseFailAlloc_907_, 3, v_rchild_826_);
lean_ctor_set_uint8(v_reuseFailAlloc_907_, sizeof(void*)*4, v_color_822_);
v___x_905_ = v_reuseFailAlloc_907_;
goto v_reusejp_904_;
}
v_reusejp_904_:
{
lean_object* v___x_906_; 
v___x_906_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_906_, 0, v___x_905_);
lean_ctor_set(v___x_906_, 1, v_key_813_);
lean_ctor_set(v___x_906_, 2, v_val_814_);
lean_ctor_set(v___x_906_, 3, v_rchild_815_);
lean_ctor_set_uint8(v___x_906_, sizeof(void*)*4, v_color_790_);
return v___x_906_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_915_; 
lean_dec(v_rchild_826_);
lean_dec(v_lchild_823_);
lean_del_object(v___x_817_);
v___x_915_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_915_, 0, v___x_821_);
lean_ctor_set(v___x_915_, 1, v_key_813_);
lean_ctor_set(v___x_915_, 2, v_val_814_);
lean_ctor_set(v___x_915_, 3, v_rchild_815_);
lean_ctor_set_uint8(v___x_915_, sizeof(void*)*4, v_color_790_);
return v___x_915_;
}
v___jp_827_:
{
lean_object* v___x_839_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 3, v_b_831_);
lean_ctor_set(v___x_817_, 2, v_vx_830_);
lean_ctor_set(v___x_817_, 1, v_kx_829_);
lean_ctor_set(v___x_817_, 0, v_a_828_);
v___x_839_ = v___x_817_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_a_828_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_kx_829_);
lean_ctor_set(v_reuseFailAlloc_842_, 2, v_vx_830_);
lean_ctor_set(v_reuseFailAlloc_842_, 3, v_b_831_);
lean_ctor_set_uint8(v_reuseFailAlloc_842_, sizeof(void*)*4, v_color_790_);
v___x_839_ = v_reuseFailAlloc_842_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_840_, 0, v_c_834_);
lean_ctor_set(v___x_840_, 1, v_kz_835_);
lean_ctor_set(v___x_840_, 2, v_vz_836_);
lean_ctor_set(v___x_840_, 3, v_d_837_);
lean_ctor_set_uint8(v___x_840_, sizeof(void*)*4, v_color_790_);
v___x_841_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_841_, 0, v___x_839_);
lean_ctor_set(v___x_841_, 1, v_ky_832_);
lean_ctor_set(v___x_841_, 2, v_vy_833_);
lean_ctor_set(v___x_841_, 3, v___x_840_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*4, v_color_822_);
return v___x_841_;
}
}
}
case 1:
{
lean_object* v___x_917_; 
lean_dec(v_val_814_);
lean_dec(v_key_813_);
lean_dec_ref(v_cmp_784_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 2, v_x_787_);
lean_ctor_set(v___x_817_, 1, v_x_786_);
v___x_917_ = v___x_817_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_lchild_812_);
lean_ctor_set(v_reuseFailAlloc_918_, 1, v_x_786_);
lean_ctor_set(v_reuseFailAlloc_918_, 2, v_x_787_);
lean_ctor_set(v_reuseFailAlloc_918_, 3, v_rchild_815_);
lean_ctor_set_uint8(v_reuseFailAlloc_918_, sizeof(void*)*4, v_color_790_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
default: 
{
lean_object* v___x_919_; uint8_t v_color_920_; lean_object* v_lchild_921_; lean_object* v_key_922_; lean_object* v_val_923_; lean_object* v_rchild_924_; lean_object* v_a_926_; lean_object* v_kx_927_; lean_object* v_vx_928_; lean_object* v_b_929_; lean_object* v_ky_930_; lean_object* v_vy_931_; lean_object* v_c_932_; lean_object* v_kz_933_; lean_object* v_vz_934_; lean_object* v_d_935_; 
v___x_919_ = l_Lean_RBNode_ins___redArg(v_cmp_784_, v_rchild_815_, v_x_786_, v_x_787_);
v_color_920_ = lean_ctor_get_uint8(v___x_919_, sizeof(void*)*4);
v_lchild_921_ = lean_ctor_get(v___x_919_, 0);
lean_inc(v_lchild_921_);
v_key_922_ = lean_ctor_get(v___x_919_, 1);
v_val_923_ = lean_ctor_get(v___x_919_, 2);
v_rchild_924_ = lean_ctor_get(v___x_919_, 3);
lean_inc(v_rchild_924_);
if (v_color_920_ == 0)
{
if (lean_obj_tag(v_lchild_921_) == 0)
{
if (lean_obj_tag(v_rchild_924_) == 0)
{
lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_948_; 
lean_inc(v_val_923_);
lean_inc(v_key_922_);
lean_del_object(v___x_817_);
v_isSharedCheck_948_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_948_ == 0)
{
lean_object* v_unused_949_; lean_object* v_unused_950_; lean_object* v_unused_951_; lean_object* v_unused_952_; 
v_unused_949_ = lean_ctor_get(v___x_919_, 3);
lean_dec(v_unused_949_);
v_unused_950_ = lean_ctor_get(v___x_919_, 2);
lean_dec(v_unused_950_);
v_unused_951_ = lean_ctor_get(v___x_919_, 1);
lean_dec(v_unused_951_);
v_unused_952_ = lean_ctor_get(v___x_919_, 0);
lean_dec(v_unused_952_);
v___x_942_ = v___x_919_;
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
else
{
lean_dec(v___x_919_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_948_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v___x_945_; 
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 0, v_rchild_924_);
v___x_945_ = v___x_942_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_rchild_924_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_key_922_);
lean_ctor_set(v_reuseFailAlloc_947_, 2, v_val_923_);
lean_ctor_set(v_reuseFailAlloc_947_, 3, v_rchild_924_);
lean_ctor_set_uint8(v_reuseFailAlloc_947_, sizeof(void*)*4, v_color_920_);
v___x_945_ = v_reuseFailAlloc_947_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
lean_object* v___x_946_; 
v___x_946_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_946_, 0, v_lchild_812_);
lean_ctor_set(v___x_946_, 1, v_key_813_);
lean_ctor_set(v___x_946_, 2, v_val_814_);
lean_ctor_set(v___x_946_, 3, v___x_945_);
lean_ctor_set_uint8(v___x_946_, sizeof(void*)*4, v_color_790_);
return v___x_946_;
}
}
}
else
{
uint8_t v_color_953_; 
v_color_953_ = lean_ctor_get_uint8(v_rchild_924_, sizeof(void*)*4);
if (v_color_953_ == 0)
{
lean_object* v_lchild_954_; lean_object* v_key_955_; lean_object* v_val_956_; lean_object* v_rchild_957_; 
lean_inc(v_val_923_);
lean_inc(v_key_922_);
lean_dec(v___x_919_);
v_lchild_954_ = lean_ctor_get(v_rchild_924_, 0);
lean_inc(v_lchild_954_);
v_key_955_ = lean_ctor_get(v_rchild_924_, 1);
lean_inc(v_key_955_);
v_val_956_ = lean_ctor_get(v_rchild_924_, 2);
lean_inc(v_val_956_);
v_rchild_957_ = lean_ctor_get(v_rchild_924_, 3);
lean_inc(v_rchild_957_);
lean_dec_ref_known(v_rchild_924_, 4);
v_a_926_ = v_lchild_812_;
v_kx_927_ = v_key_813_;
v_vx_928_ = v_val_814_;
v_b_929_ = v_lchild_921_;
v_ky_930_ = v_key_922_;
v_vy_931_ = v_val_923_;
v_c_932_ = v_lchild_954_;
v_kz_933_ = v_key_955_;
v_vz_934_ = v_val_956_;
v_d_935_ = v_rchild_957_;
goto v___jp_925_;
}
else
{
lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_964_; 
lean_del_object(v___x_817_);
v_isSharedCheck_964_ = !lean_is_exclusive(v_rchild_924_);
if (v_isSharedCheck_964_ == 0)
{
lean_object* v_unused_965_; lean_object* v_unused_966_; lean_object* v_unused_967_; lean_object* v_unused_968_; 
v_unused_965_ = lean_ctor_get(v_rchild_924_, 3);
lean_dec(v_unused_965_);
v_unused_966_ = lean_ctor_get(v_rchild_924_, 2);
lean_dec(v_unused_966_);
v_unused_967_ = lean_ctor_get(v_rchild_924_, 1);
lean_dec(v_unused_967_);
v_unused_968_ = lean_ctor_get(v_rchild_924_, 0);
lean_dec(v_unused_968_);
v___x_959_ = v_rchild_924_;
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
else
{
lean_dec(v_rchild_924_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_962_; 
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 3, v___x_919_);
lean_ctor_set(v___x_959_, 2, v_val_814_);
lean_ctor_set(v___x_959_, 1, v_key_813_);
lean_ctor_set(v___x_959_, 0, v_lchild_812_);
v___x_962_ = v___x_959_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_lchild_812_);
lean_ctor_set(v_reuseFailAlloc_963_, 1, v_key_813_);
lean_ctor_set(v_reuseFailAlloc_963_, 2, v_val_814_);
lean_ctor_set(v_reuseFailAlloc_963_, 3, v___x_919_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
lean_ctor_set_uint8(v___x_962_, sizeof(void*)*4, v_color_790_);
return v___x_962_;
}
}
}
}
}
else
{
uint8_t v_color_969_; 
v_color_969_ = lean_ctor_get_uint8(v_lchild_921_, sizeof(void*)*4);
if (v_color_969_ == 0)
{
lean_object* v_lchild_970_; lean_object* v_key_971_; lean_object* v_val_972_; lean_object* v_rchild_973_; 
lean_inc(v_val_923_);
lean_inc(v_key_922_);
lean_dec(v___x_919_);
v_lchild_970_ = lean_ctor_get(v_lchild_921_, 0);
lean_inc(v_lchild_970_);
v_key_971_ = lean_ctor_get(v_lchild_921_, 1);
lean_inc(v_key_971_);
v_val_972_ = lean_ctor_get(v_lchild_921_, 2);
lean_inc(v_val_972_);
v_rchild_973_ = lean_ctor_get(v_lchild_921_, 3);
lean_inc(v_rchild_973_);
lean_dec_ref_known(v_lchild_921_, 4);
v_a_926_ = v_lchild_812_;
v_kx_927_ = v_key_813_;
v_vx_928_ = v_val_814_;
v_b_929_ = v_lchild_970_;
v_ky_930_ = v_key_971_;
v_vy_931_ = v_val_972_;
v_c_932_ = v_rchild_973_;
v_kz_933_ = v_key_922_;
v_vz_934_ = v_val_923_;
v_d_935_ = v_rchild_924_;
goto v___jp_925_;
}
else
{
if (lean_obj_tag(v_rchild_924_) == 0)
{
lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_980_; 
lean_del_object(v___x_817_);
v_isSharedCheck_980_ = !lean_is_exclusive(v_lchild_921_);
if (v_isSharedCheck_980_ == 0)
{
lean_object* v_unused_981_; lean_object* v_unused_982_; lean_object* v_unused_983_; lean_object* v_unused_984_; 
v_unused_981_ = lean_ctor_get(v_lchild_921_, 3);
lean_dec(v_unused_981_);
v_unused_982_ = lean_ctor_get(v_lchild_921_, 2);
lean_dec(v_unused_982_);
v_unused_983_ = lean_ctor_get(v_lchild_921_, 1);
lean_dec(v_unused_983_);
v_unused_984_ = lean_ctor_get(v_lchild_921_, 0);
lean_dec(v_unused_984_);
v___x_975_ = v_lchild_921_;
v_isShared_976_ = v_isSharedCheck_980_;
goto v_resetjp_974_;
}
else
{
lean_dec(v_lchild_921_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_980_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_978_; 
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 3, v___x_919_);
lean_ctor_set(v___x_975_, 2, v_val_814_);
lean_ctor_set(v___x_975_, 1, v_key_813_);
lean_ctor_set(v___x_975_, 0, v_lchild_812_);
v___x_978_ = v___x_975_;
goto v_reusejp_977_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v_lchild_812_);
lean_ctor_set(v_reuseFailAlloc_979_, 1, v_key_813_);
lean_ctor_set(v_reuseFailAlloc_979_, 2, v_val_814_);
lean_ctor_set(v_reuseFailAlloc_979_, 3, v___x_919_);
v___x_978_ = v_reuseFailAlloc_979_;
goto v_reusejp_977_;
}
v_reusejp_977_:
{
lean_ctor_set_uint8(v___x_978_, sizeof(void*)*4, v_color_790_);
return v___x_978_;
}
}
}
else
{
lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_1008_; 
lean_inc(v_val_923_);
lean_inc(v_key_922_);
v_isSharedCheck_1008_ = !lean_is_exclusive(v___x_919_);
if (v_isSharedCheck_1008_ == 0)
{
lean_object* v_unused_1009_; lean_object* v_unused_1010_; lean_object* v_unused_1011_; lean_object* v_unused_1012_; 
v_unused_1009_ = lean_ctor_get(v___x_919_, 3);
lean_dec(v_unused_1009_);
v_unused_1010_ = lean_ctor_get(v___x_919_, 2);
lean_dec(v_unused_1010_);
v_unused_1011_ = lean_ctor_get(v___x_919_, 1);
lean_dec(v_unused_1011_);
v_unused_1012_ = lean_ctor_get(v___x_919_, 0);
lean_dec(v_unused_1012_);
v___x_986_ = v___x_919_;
v_isShared_987_ = v_isSharedCheck_1008_;
goto v_resetjp_985_;
}
else
{
lean_dec(v___x_919_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_1008_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
uint8_t v_color_988_; 
v_color_988_ = lean_ctor_get_uint8(v_rchild_924_, sizeof(void*)*4);
if (v_color_988_ == 0)
{
lean_object* v_lchild_989_; lean_object* v_key_990_; lean_object* v_val_991_; lean_object* v_rchild_992_; 
lean_del_object(v___x_986_);
v_lchild_989_ = lean_ctor_get(v_rchild_924_, 0);
lean_inc(v_lchild_989_);
v_key_990_ = lean_ctor_get(v_rchild_924_, 1);
lean_inc(v_key_990_);
v_val_991_ = lean_ctor_get(v_rchild_924_, 2);
lean_inc(v_val_991_);
v_rchild_992_ = lean_ctor_get(v_rchild_924_, 3);
lean_inc(v_rchild_992_);
lean_dec_ref_known(v_rchild_924_, 4);
v_a_926_ = v_lchild_812_;
v_kx_927_ = v_key_813_;
v_vx_928_ = v_val_814_;
v_b_929_ = v_lchild_921_;
v_ky_930_ = v_key_922_;
v_vy_931_ = v_val_923_;
v_c_932_ = v_lchild_989_;
v_kz_933_ = v_key_990_;
v_vz_934_ = v_val_991_;
v_d_935_ = v_rchild_992_;
goto v___jp_925_;
}
else
{
lean_object* v_lchild_993_; lean_object* v_key_994_; lean_object* v_val_995_; lean_object* v_rchild_996_; lean_object* v___x_998_; uint8_t v_isShared_999_; uint8_t v_isSharedCheck_1007_; 
lean_del_object(v___x_817_);
v_lchild_993_ = lean_ctor_get(v_lchild_921_, 0);
v_key_994_ = lean_ctor_get(v_lchild_921_, 1);
v_val_995_ = lean_ctor_get(v_lchild_921_, 2);
v_rchild_996_ = lean_ctor_get(v_lchild_921_, 3);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_lchild_921_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_998_ = v_lchild_921_;
v_isShared_999_ = v_isSharedCheck_1007_;
goto v_resetjp_997_;
}
else
{
lean_inc(v_rchild_996_);
lean_inc(v_val_995_);
lean_inc(v_key_994_);
lean_inc(v_lchild_993_);
lean_dec(v_lchild_921_);
v___x_998_ = lean_box(0);
v_isShared_999_ = v_isSharedCheck_1007_;
goto v_resetjp_997_;
}
v_resetjp_997_:
{
lean_object* v___x_1001_; 
if (v_isShared_999_ == 0)
{
v___x_1001_ = v___x_998_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_lchild_993_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_key_994_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_val_995_);
lean_ctor_set(v_reuseFailAlloc_1006_, 3, v_rchild_996_);
v___x_1001_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
lean_object* v___x_1003_; 
lean_ctor_set_uint8(v___x_1001_, sizeof(void*)*4, v_color_988_);
if (v_isShared_987_ == 0)
{
lean_ctor_set(v___x_986_, 0, v___x_1001_);
v___x_1003_ = v___x_986_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v___x_1001_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v_key_922_);
lean_ctor_set(v_reuseFailAlloc_1005_, 2, v_val_923_);
lean_ctor_set(v_reuseFailAlloc_1005_, 3, v_rchild_924_);
lean_ctor_set_uint8(v_reuseFailAlloc_1005_, sizeof(void*)*4, v_color_920_);
v___x_1003_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
lean_object* v___x_1004_; 
v___x_1004_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1004_, 0, v_lchild_812_);
lean_ctor_set(v___x_1004_, 1, v_key_813_);
lean_ctor_set(v___x_1004_, 2, v_val_814_);
lean_ctor_set(v___x_1004_, 3, v___x_1003_);
lean_ctor_set_uint8(v___x_1004_, sizeof(void*)*4, v_color_790_);
return v___x_1004_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1013_; 
lean_dec(v_rchild_924_);
lean_dec(v_lchild_921_);
lean_del_object(v___x_817_);
v___x_1013_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1013_, 0, v_lchild_812_);
lean_ctor_set(v___x_1013_, 1, v_key_813_);
lean_ctor_set(v___x_1013_, 2, v_val_814_);
lean_ctor_set(v___x_1013_, 3, v___x_919_);
lean_ctor_set_uint8(v___x_1013_, sizeof(void*)*4, v_color_790_);
return v___x_1013_;
}
v___jp_925_:
{
lean_object* v___x_937_; 
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 3, v_b_929_);
lean_ctor_set(v___x_817_, 2, v_vx_928_);
lean_ctor_set(v___x_817_, 1, v_kx_927_);
lean_ctor_set(v___x_817_, 0, v_a_926_);
v___x_937_ = v___x_817_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v_a_926_);
lean_ctor_set(v_reuseFailAlloc_940_, 1, v_kx_927_);
lean_ctor_set(v_reuseFailAlloc_940_, 2, v_vx_928_);
lean_ctor_set(v_reuseFailAlloc_940_, 3, v_b_929_);
lean_ctor_set_uint8(v_reuseFailAlloc_940_, sizeof(void*)*4, v_color_790_);
v___x_937_ = v_reuseFailAlloc_940_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_938_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_938_, 0, v_c_932_);
lean_ctor_set(v___x_938_, 1, v_kz_933_);
lean_ctor_set(v___x_938_, 2, v_vz_934_);
lean_ctor_set(v___x_938_, 3, v_d_935_);
lean_ctor_set_uint8(v___x_938_, sizeof(void*)*4, v_color_790_);
v___x_939_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_939_, 0, v___x_937_);
lean_ctor_set(v___x_939_, 1, v_ky_930_);
lean_ctor_set(v___x_939_, 2, v_vy_931_);
lean_ctor_set(v___x_939_, 3, v___x_938_);
lean_ctor_set_uint8(v___x_939_, sizeof(void*)*4, v_color_920_);
return v___x_939_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ins(lean_object* v_00_u03b1_1015_, lean_object* v_00_u03b2_1016_, lean_object* v_cmp_1017_, lean_object* v_x_1018_, lean_object* v_x_1019_, lean_object* v_x_1020_){
_start:
{
lean_object* v___x_1021_; 
v___x_1021_ = l_Lean_RBNode_ins___redArg(v_cmp_1017_, v_x_1018_, v_x_1019_, v_x_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_setBlack___redArg(lean_object* v_x_1022_){
_start:
{
if (lean_obj_tag(v_x_1022_) == 0)
{
return v_x_1022_;
}
else
{
lean_object* v_lchild_1023_; lean_object* v_key_1024_; lean_object* v_val_1025_; lean_object* v_rchild_1026_; lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1034_; 
v_lchild_1023_ = lean_ctor_get(v_x_1022_, 0);
v_key_1024_ = lean_ctor_get(v_x_1022_, 1);
v_val_1025_ = lean_ctor_get(v_x_1022_, 2);
v_rchild_1026_ = lean_ctor_get(v_x_1022_, 3);
v_isSharedCheck_1034_ = !lean_is_exclusive(v_x_1022_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1028_ = v_x_1022_;
v_isShared_1029_ = v_isSharedCheck_1034_;
goto v_resetjp_1027_;
}
else
{
lean_inc(v_rchild_1026_);
lean_inc(v_val_1025_);
lean_inc(v_key_1024_);
lean_inc(v_lchild_1023_);
lean_dec(v_x_1022_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1034_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
uint8_t v___x_1030_; lean_object* v___x_1032_; 
v___x_1030_ = 1;
if (v_isShared_1029_ == 0)
{
v___x_1032_ = v___x_1028_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_lchild_1023_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_key_1024_);
lean_ctor_set(v_reuseFailAlloc_1033_, 2, v_val_1025_);
lean_ctor_set(v_reuseFailAlloc_1033_, 3, v_rchild_1026_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_ctor_set_uint8(v___x_1032_, sizeof(void*)*4, v___x_1030_);
return v___x_1032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_setBlack(lean_object* v_00_u03b1_1035_, lean_object* v_00_u03b2_1036_, lean_object* v_x_1037_){
_start:
{
lean_object* v___x_1038_; 
v___x_1038_ = l_Lean_RBNode_setBlack___redArg(v_x_1037_);
return v___x_1038_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___redArg(lean_object* v_cmp_1039_, lean_object* v_t_1040_, lean_object* v_k_1041_, lean_object* v_v_1042_){
_start:
{
uint8_t v___x_1043_; 
v___x_1043_ = l_Lean_RBNode_isRed___redArg(v_t_1040_);
if (v___x_1043_ == 0)
{
lean_object* v___x_1044_; 
v___x_1044_ = l_Lean_RBNode_ins___redArg(v_cmp_1039_, v_t_1040_, v_k_1041_, v_v_1042_);
return v___x_1044_;
}
else
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1045_ = l_Lean_RBNode_ins___redArg(v_cmp_1039_, v_t_1040_, v_k_1041_, v_v_1042_);
v___x_1046_ = l_Lean_RBNode_setBlack___redArg(v___x_1045_);
return v___x_1046_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_insert(lean_object* v_00_u03b1_1047_, lean_object* v_00_u03b2_1048_, lean_object* v_cmp_1049_, lean_object* v_t_1050_, lean_object* v_k_1051_, lean_object* v_v_1052_){
_start:
{
lean_object* v___x_1053_; 
v___x_1053_ = l_Lean_RBNode_insert___redArg(v_cmp_1049_, v_t_1050_, v_k_1051_, v_v_1052_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_setRed___redArg(lean_object* v_x_1054_){
_start:
{
if (lean_obj_tag(v_x_1054_) == 0)
{
return v_x_1054_;
}
else
{
lean_object* v_lchild_1055_; lean_object* v_key_1056_; lean_object* v_val_1057_; lean_object* v_rchild_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1066_; 
v_lchild_1055_ = lean_ctor_get(v_x_1054_, 0);
v_key_1056_ = lean_ctor_get(v_x_1054_, 1);
v_val_1057_ = lean_ctor_get(v_x_1054_, 2);
v_rchild_1058_ = lean_ctor_get(v_x_1054_, 3);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_x_1054_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1060_ = v_x_1054_;
v_isShared_1061_ = v_isSharedCheck_1066_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_rchild_1058_);
lean_inc(v_val_1057_);
lean_inc(v_key_1056_);
lean_inc(v_lchild_1055_);
lean_dec(v_x_1054_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1066_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
uint8_t v___x_1062_; lean_object* v___x_1064_; 
v___x_1062_ = 0;
if (v_isShared_1061_ == 0)
{
v___x_1064_ = v___x_1060_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_lchild_1055_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v_key_1056_);
lean_ctor_set(v_reuseFailAlloc_1065_, 2, v_val_1057_);
lean_ctor_set(v_reuseFailAlloc_1065_, 3, v_rchild_1058_);
v___x_1064_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_ctor_set_uint8(v___x_1064_, sizeof(void*)*4, v___x_1062_);
return v___x_1064_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_setRed(lean_object* v_00_u03b1_1067_, lean_object* v_00_u03b2_1068_, lean_object* v_x_1069_){
_start:
{
lean_object* v___x_1070_; 
v___x_1070_ = l_Lean_RBNode_setRed___redArg(v_x_1069_);
return v___x_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balLeft___redArg(lean_object* v_x_1071_, lean_object* v_x_1072_, lean_object* v_x_1073_, lean_object* v_x_1074_){
_start:
{
lean_object* v_a_1076_; lean_object* v_kx_1077_; lean_object* v_vx_1078_; lean_object* v_b_1079_; lean_object* v_a_1083_; lean_object* v_kx_1084_; lean_object* v_vx_1085_; lean_object* v_b_1086_; lean_object* v_ky_1087_; lean_object* v_vy_1088_; lean_object* v_c_1089_; lean_object* v_kz_1090_; lean_object* v_vz_1091_; lean_object* v_d_1092_; lean_object* v_l_1099_; lean_object* v_k_1100_; lean_object* v_v_1101_; lean_object* v_a_1102_; lean_object* v_ky_1103_; lean_object* v_vy_1104_; lean_object* v_b_1105_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; uint8_t v___y_1140_; uint8_t v___y_1141_; lean_object* v_a_1142_; lean_object* v_kx_1143_; lean_object* v_vx_1144_; lean_object* v_b_1145_; lean_object* v_ky_1146_; lean_object* v_vy_1147_; lean_object* v_c_1148_; lean_object* v_kz_1149_; lean_object* v_vz_1150_; lean_object* v_d_1151_; lean_object* v___y_1157_; lean_object* v___y_1158_; lean_object* v___y_1159_; uint8_t v___y_1160_; uint8_t v___y_1161_; lean_object* v_a_1162_; lean_object* v_kx_1163_; lean_object* v_vx_1164_; lean_object* v_b_1165_; lean_object* v_l_1169_; lean_object* v_k_1170_; lean_object* v_v_1171_; lean_object* v_a_1172_; lean_object* v_ky_1173_; lean_object* v_vy_1174_; lean_object* v_b_1175_; lean_object* v_kz_1176_; lean_object* v_vz_1177_; lean_object* v_c_1178_; lean_object* v_l_1243_; lean_object* v_k_1244_; lean_object* v_v_1245_; lean_object* v_r_1246_; 
if (lean_obj_tag(v_x_1071_) == 0)
{
if (lean_obj_tag(v_x_1074_) == 0)
{
v_l_1243_ = v_x_1074_;
v_k_1244_ = v_x_1072_;
v_v_1245_ = v_x_1073_;
v_r_1246_ = v_x_1074_;
goto v___jp_1242_;
}
else
{
uint8_t v_color_1249_; 
v_color_1249_ = lean_ctor_get_uint8(v_x_1074_, sizeof(void*)*4);
if (v_color_1249_ == 0)
{
lean_object* v_lchild_1250_; 
v_lchild_1250_ = lean_ctor_get(v_x_1074_, 0);
lean_inc(v_lchild_1250_);
if (lean_obj_tag(v_lchild_1250_) == 0)
{
v_l_1243_ = v_lchild_1250_;
v_k_1244_ = v_x_1072_;
v_v_1245_ = v_x_1073_;
v_r_1246_ = v_x_1074_;
goto v___jp_1242_;
}
else
{
uint8_t v_color_1251_; 
v_color_1251_ = lean_ctor_get_uint8(v_lchild_1250_, sizeof(void*)*4);
if (v_color_1251_ == 0)
{
lean_object* v_key_1252_; lean_object* v_val_1253_; lean_object* v_rchild_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1261_; 
v_key_1252_ = lean_ctor_get(v_x_1074_, 1);
v_val_1253_ = lean_ctor_get(v_x_1074_, 2);
v_rchild_1254_ = lean_ctor_get(v_x_1074_, 3);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_x_1074_);
if (v_isSharedCheck_1261_ == 0)
{
lean_object* v_unused_1262_; 
v_unused_1262_ = lean_ctor_get(v_x_1074_, 0);
lean_dec(v_unused_1262_);
v___x_1256_ = v_x_1074_;
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_rchild_1254_);
lean_inc(v_val_1253_);
lean_inc(v_key_1252_);
lean_dec(v_x_1074_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1259_; 
if (v_isShared_1257_ == 0)
{
v___x_1259_ = v___x_1256_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_lchild_1250_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v_key_1252_);
lean_ctor_set(v_reuseFailAlloc_1260_, 2, v_val_1253_);
lean_ctor_set(v_reuseFailAlloc_1260_, 3, v_rchild_1254_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
lean_ctor_set_uint8(v___x_1259_, sizeof(void*)*4, v_color_1251_);
v_l_1243_ = v_x_1071_;
v_k_1244_ = v_x_1072_;
v_v_1245_ = v_x_1073_;
v_r_1246_ = v___x_1259_;
goto v___jp_1242_;
}
}
}
else
{
lean_object* v_key_1263_; lean_object* v_val_1264_; lean_object* v_rchild_1265_; lean_object* v_lchild_1266_; lean_object* v_key_1267_; lean_object* v_val_1268_; lean_object* v_rchild_1269_; 
v_key_1263_ = lean_ctor_get(v_x_1074_, 1);
lean_inc(v_key_1263_);
v_val_1264_ = lean_ctor_get(v_x_1074_, 2);
lean_inc(v_val_1264_);
v_rchild_1265_ = lean_ctor_get(v_x_1074_, 3);
lean_inc(v_rchild_1265_);
lean_dec_ref_known(v_x_1074_, 4);
v_lchild_1266_ = lean_ctor_get(v_lchild_1250_, 0);
lean_inc(v_lchild_1266_);
v_key_1267_ = lean_ctor_get(v_lchild_1250_, 1);
lean_inc(v_key_1267_);
v_val_1268_ = lean_ctor_get(v_lchild_1250_, 2);
lean_inc(v_val_1268_);
v_rchild_1269_ = lean_ctor_get(v_lchild_1250_, 3);
lean_inc(v_rchild_1269_);
lean_dec_ref_known(v_lchild_1250_, 4);
v_l_1169_ = v_x_1071_;
v_k_1170_ = v_x_1072_;
v_v_1171_ = v_x_1073_;
v_a_1172_ = v_lchild_1266_;
v_ky_1173_ = v_key_1267_;
v_vy_1174_ = v_val_1268_;
v_b_1175_ = v_rchild_1269_;
v_kz_1176_ = v_key_1263_;
v_vz_1177_ = v_val_1264_;
v_c_1178_ = v_rchild_1265_;
goto v___jp_1168_;
}
}
}
else
{
lean_object* v_lchild_1270_; lean_object* v_key_1271_; lean_object* v_val_1272_; lean_object* v_rchild_1273_; 
v_lchild_1270_ = lean_ctor_get(v_x_1074_, 0);
lean_inc(v_lchild_1270_);
v_key_1271_ = lean_ctor_get(v_x_1074_, 1);
lean_inc(v_key_1271_);
v_val_1272_ = lean_ctor_get(v_x_1074_, 2);
lean_inc(v_val_1272_);
v_rchild_1273_ = lean_ctor_get(v_x_1074_, 3);
lean_inc(v_rchild_1273_);
lean_dec_ref_known(v_x_1074_, 4);
v_l_1099_ = v_x_1071_;
v_k_1100_ = v_x_1072_;
v_v_1101_ = v_x_1073_;
v_a_1102_ = v_lchild_1270_;
v_ky_1103_ = v_key_1271_;
v_vy_1104_ = v_val_1272_;
v_b_1105_ = v_rchild_1273_;
goto v___jp_1098_;
}
}
}
else
{
uint8_t v_color_1274_; 
v_color_1274_ = lean_ctor_get_uint8(v_x_1071_, sizeof(void*)*4);
if (v_color_1274_ == 0)
{
lean_object* v_lchild_1275_; lean_object* v_key_1276_; lean_object* v_val_1277_; lean_object* v_rchild_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1287_; 
v_lchild_1275_ = lean_ctor_get(v_x_1071_, 0);
v_key_1276_ = lean_ctor_get(v_x_1071_, 1);
v_val_1277_ = lean_ctor_get(v_x_1071_, 2);
v_rchild_1278_ = lean_ctor_get(v_x_1071_, 3);
v_isSharedCheck_1287_ = !lean_is_exclusive(v_x_1071_);
if (v_isSharedCheck_1287_ == 0)
{
v___x_1280_ = v_x_1071_;
v_isShared_1281_ = v_isSharedCheck_1287_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_rchild_1278_);
lean_inc(v_val_1277_);
lean_inc(v_key_1276_);
lean_inc(v_lchild_1275_);
lean_dec(v_x_1071_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1287_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
uint8_t v___x_1282_; lean_object* v___x_1284_; 
v___x_1282_ = 1;
if (v_isShared_1281_ == 0)
{
v___x_1284_ = v___x_1280_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_lchild_1275_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v_key_1276_);
lean_ctor_set(v_reuseFailAlloc_1286_, 2, v_val_1277_);
lean_ctor_set(v_reuseFailAlloc_1286_, 3, v_rchild_1278_);
v___x_1284_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
lean_object* v___x_1285_; 
lean_ctor_set_uint8(v___x_1284_, sizeof(void*)*4, v___x_1282_);
v___x_1285_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
lean_ctor_set(v___x_1285_, 1, v_x_1072_);
lean_ctor_set(v___x_1285_, 2, v_x_1073_);
lean_ctor_set(v___x_1285_, 3, v_x_1074_);
lean_ctor_set_uint8(v___x_1285_, sizeof(void*)*4, v_color_1274_);
return v___x_1285_;
}
}
}
else
{
if (lean_obj_tag(v_x_1074_) == 0)
{
v_l_1243_ = v_x_1071_;
v_k_1244_ = v_x_1072_;
v_v_1245_ = v_x_1073_;
v_r_1246_ = v_x_1074_;
goto v___jp_1242_;
}
else
{
uint8_t v_color_1288_; 
v_color_1288_ = lean_ctor_get_uint8(v_x_1074_, sizeof(void*)*4);
if (v_color_1288_ == 0)
{
lean_object* v_lchild_1289_; 
v_lchild_1289_ = lean_ctor_get(v_x_1074_, 0);
lean_inc(v_lchild_1289_);
if (lean_obj_tag(v_lchild_1289_) == 0)
{
v_l_1243_ = v_x_1071_;
v_k_1244_ = v_x_1072_;
v_v_1245_ = v_x_1073_;
v_r_1246_ = v_x_1074_;
goto v___jp_1242_;
}
else
{
uint8_t v_color_1290_; 
v_color_1290_ = lean_ctor_get_uint8(v_lchild_1289_, sizeof(void*)*4);
if (v_color_1290_ == 0)
{
lean_object* v_key_1291_; lean_object* v_val_1292_; lean_object* v_rchild_1293_; lean_object* v___x_1295_; uint8_t v_isShared_1296_; uint8_t v_isSharedCheck_1300_; 
v_key_1291_ = lean_ctor_get(v_x_1074_, 1);
v_val_1292_ = lean_ctor_get(v_x_1074_, 2);
v_rchild_1293_ = lean_ctor_get(v_x_1074_, 3);
v_isSharedCheck_1300_ = !lean_is_exclusive(v_x_1074_);
if (v_isSharedCheck_1300_ == 0)
{
lean_object* v_unused_1301_; 
v_unused_1301_ = lean_ctor_get(v_x_1074_, 0);
lean_dec(v_unused_1301_);
v___x_1295_ = v_x_1074_;
v_isShared_1296_ = v_isSharedCheck_1300_;
goto v_resetjp_1294_;
}
else
{
lean_inc(v_rchild_1293_);
lean_inc(v_val_1292_);
lean_inc(v_key_1291_);
lean_dec(v_x_1074_);
v___x_1295_ = lean_box(0);
v_isShared_1296_ = v_isSharedCheck_1300_;
goto v_resetjp_1294_;
}
v_resetjp_1294_:
{
lean_object* v___x_1298_; 
if (v_isShared_1296_ == 0)
{
v___x_1298_ = v___x_1295_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v_lchild_1289_);
lean_ctor_set(v_reuseFailAlloc_1299_, 1, v_key_1291_);
lean_ctor_set(v_reuseFailAlloc_1299_, 2, v_val_1292_);
lean_ctor_set(v_reuseFailAlloc_1299_, 3, v_rchild_1293_);
v___x_1298_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
lean_ctor_set_uint8(v___x_1298_, sizeof(void*)*4, v_color_1290_);
v_l_1243_ = v_x_1071_;
v_k_1244_ = v_x_1072_;
v_v_1245_ = v_x_1073_;
v_r_1246_ = v___x_1298_;
goto v___jp_1242_;
}
}
}
else
{
lean_object* v_lchild_1302_; lean_object* v_key_1303_; lean_object* v_val_1304_; lean_object* v_rchild_1305_; lean_object* v_key_1306_; lean_object* v_val_1307_; lean_object* v_rchild_1308_; lean_object* v_lchild_1309_; lean_object* v_key_1310_; lean_object* v_val_1311_; lean_object* v_rchild_1312_; lean_object* v___x_1314_; uint8_t v_isShared_1315_; uint8_t v_isSharedCheck_1319_; 
v_lchild_1302_ = lean_ctor_get(v_x_1071_, 0);
lean_inc(v_lchild_1302_);
v_key_1303_ = lean_ctor_get(v_x_1071_, 1);
lean_inc(v_key_1303_);
v_val_1304_ = lean_ctor_get(v_x_1071_, 2);
lean_inc(v_val_1304_);
v_rchild_1305_ = lean_ctor_get(v_x_1071_, 3);
lean_inc(v_rchild_1305_);
lean_dec_ref_known(v_x_1071_, 4);
v_key_1306_ = lean_ctor_get(v_x_1074_, 1);
lean_inc(v_key_1306_);
v_val_1307_ = lean_ctor_get(v_x_1074_, 2);
lean_inc(v_val_1307_);
v_rchild_1308_ = lean_ctor_get(v_x_1074_, 3);
lean_inc(v_rchild_1308_);
lean_dec_ref_known(v_x_1074_, 4);
v_lchild_1309_ = lean_ctor_get(v_lchild_1289_, 0);
v_key_1310_ = lean_ctor_get(v_lchild_1289_, 1);
v_val_1311_ = lean_ctor_get(v_lchild_1289_, 2);
v_rchild_1312_ = lean_ctor_get(v_lchild_1289_, 3);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_lchild_1289_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1314_ = v_lchild_1289_;
v_isShared_1315_ = v_isSharedCheck_1319_;
goto v_resetjp_1313_;
}
else
{
lean_inc(v_rchild_1312_);
lean_inc(v_val_1311_);
lean_inc(v_key_1310_);
lean_inc(v_lchild_1309_);
lean_dec(v_lchild_1289_);
v___x_1314_ = lean_box(0);
v_isShared_1315_ = v_isSharedCheck_1319_;
goto v_resetjp_1313_;
}
v_resetjp_1313_:
{
lean_object* v___x_1317_; 
if (v_isShared_1315_ == 0)
{
lean_ctor_set(v___x_1314_, 3, v_rchild_1305_);
lean_ctor_set(v___x_1314_, 2, v_val_1304_);
lean_ctor_set(v___x_1314_, 1, v_key_1303_);
lean_ctor_set(v___x_1314_, 0, v_lchild_1302_);
v___x_1317_ = v___x_1314_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_lchild_1302_);
lean_ctor_set(v_reuseFailAlloc_1318_, 1, v_key_1303_);
lean_ctor_set(v_reuseFailAlloc_1318_, 2, v_val_1304_);
lean_ctor_set(v_reuseFailAlloc_1318_, 3, v_rchild_1305_);
lean_ctor_set_uint8(v_reuseFailAlloc_1318_, sizeof(void*)*4, v_color_1290_);
v___x_1317_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
v_l_1169_ = v___x_1317_;
v_k_1170_ = v_x_1072_;
v_v_1171_ = v_x_1073_;
v_a_1172_ = v_lchild_1309_;
v_ky_1173_ = v_key_1310_;
v_vy_1174_ = v_val_1311_;
v_b_1175_ = v_rchild_1312_;
v_kz_1176_ = v_key_1306_;
v_vz_1177_ = v_val_1307_;
v_c_1178_ = v_rchild_1308_;
goto v___jp_1168_;
}
}
}
}
}
else
{
lean_object* v_lchild_1320_; lean_object* v_key_1321_; lean_object* v_val_1322_; lean_object* v_rchild_1323_; lean_object* v_lchild_1324_; lean_object* v_key_1325_; lean_object* v_val_1326_; lean_object* v_rchild_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1334_; 
v_lchild_1320_ = lean_ctor_get(v_x_1071_, 0);
lean_inc(v_lchild_1320_);
v_key_1321_ = lean_ctor_get(v_x_1071_, 1);
lean_inc(v_key_1321_);
v_val_1322_ = lean_ctor_get(v_x_1071_, 2);
lean_inc(v_val_1322_);
v_rchild_1323_ = lean_ctor_get(v_x_1071_, 3);
lean_inc(v_rchild_1323_);
lean_dec_ref_known(v_x_1071_, 4);
v_lchild_1324_ = lean_ctor_get(v_x_1074_, 0);
v_key_1325_ = lean_ctor_get(v_x_1074_, 1);
v_val_1326_ = lean_ctor_get(v_x_1074_, 2);
v_rchild_1327_ = lean_ctor_get(v_x_1074_, 3);
v_isSharedCheck_1334_ = !lean_is_exclusive(v_x_1074_);
if (v_isSharedCheck_1334_ == 0)
{
v___x_1329_ = v_x_1074_;
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_rchild_1327_);
lean_inc(v_val_1326_);
lean_inc(v_key_1325_);
lean_inc(v_lchild_1324_);
lean_dec(v_x_1074_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1334_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1332_; 
if (v_isShared_1330_ == 0)
{
lean_ctor_set(v___x_1329_, 3, v_rchild_1323_);
lean_ctor_set(v___x_1329_, 2, v_val_1322_);
lean_ctor_set(v___x_1329_, 1, v_key_1321_);
lean_ctor_set(v___x_1329_, 0, v_lchild_1320_);
v___x_1332_ = v___x_1329_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_lchild_1320_);
lean_ctor_set(v_reuseFailAlloc_1333_, 1, v_key_1321_);
lean_ctor_set(v_reuseFailAlloc_1333_, 2, v_val_1322_);
lean_ctor_set(v_reuseFailAlloc_1333_, 3, v_rchild_1323_);
lean_ctor_set_uint8(v_reuseFailAlloc_1333_, sizeof(void*)*4, v_color_1288_);
v___x_1332_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
v_l_1099_ = v___x_1332_;
v_k_1100_ = v_x_1072_;
v_v_1101_ = v_x_1073_;
v_a_1102_ = v_lchild_1324_;
v_ky_1103_ = v_key_1325_;
v_vy_1104_ = v_val_1326_;
v_b_1105_ = v_rchild_1327_;
goto v___jp_1098_;
}
}
}
}
}
}
v___jp_1075_:
{
uint8_t v___x_1080_; lean_object* v___x_1081_; 
v___x_1080_ = 1;
v___x_1081_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1081_, 0, v_a_1076_);
lean_ctor_set(v___x_1081_, 1, v_kx_1077_);
lean_ctor_set(v___x_1081_, 2, v_vx_1078_);
lean_ctor_set(v___x_1081_, 3, v_b_1079_);
lean_ctor_set_uint8(v___x_1081_, sizeof(void*)*4, v___x_1080_);
return v___x_1081_;
}
v___jp_1082_:
{
uint8_t v___x_1093_; uint8_t v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1093_ = 0;
v___x_1094_ = 1;
v___x_1095_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1095_, 0, v_a_1083_);
lean_ctor_set(v___x_1095_, 1, v_kx_1084_);
lean_ctor_set(v___x_1095_, 2, v_vx_1085_);
lean_ctor_set(v___x_1095_, 3, v_b_1086_);
lean_ctor_set_uint8(v___x_1095_, sizeof(void*)*4, v___x_1094_);
v___x_1096_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1096_, 0, v_c_1089_);
lean_ctor_set(v___x_1096_, 1, v_kz_1090_);
lean_ctor_set(v___x_1096_, 2, v_vz_1091_);
lean_ctor_set(v___x_1096_, 3, v_d_1092_);
lean_ctor_set_uint8(v___x_1096_, sizeof(void*)*4, v___x_1094_);
v___x_1097_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1097_, 0, v___x_1095_);
lean_ctor_set(v___x_1097_, 1, v_ky_1087_);
lean_ctor_set(v___x_1097_, 2, v_vy_1088_);
lean_ctor_set(v___x_1097_, 3, v___x_1096_);
lean_ctor_set_uint8(v___x_1097_, sizeof(void*)*4, v___x_1093_);
return v___x_1097_;
}
v___jp_1098_:
{
uint8_t v___x_1106_; lean_object* v___x_1107_; 
v___x_1106_ = 0;
lean_inc(v_b_1105_);
lean_inc(v_vy_1104_);
lean_inc(v_ky_1103_);
lean_inc(v_a_1102_);
v___x_1107_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1107_, 0, v_a_1102_);
lean_ctor_set(v___x_1107_, 1, v_ky_1103_);
lean_ctor_set(v___x_1107_, 2, v_vy_1104_);
lean_ctor_set(v___x_1107_, 3, v_b_1105_);
lean_ctor_set_uint8(v___x_1107_, sizeof(void*)*4, v___x_1106_);
if (lean_obj_tag(v_a_1102_) == 0)
{
if (lean_obj_tag(v_b_1105_) == 0)
{
lean_object* v___x_1108_; 
lean_dec_ref_known(v___x_1107_, 4);
v___x_1108_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1108_, 0, v_b_1105_);
lean_ctor_set(v___x_1108_, 1, v_ky_1103_);
lean_ctor_set(v___x_1108_, 2, v_vy_1104_);
lean_ctor_set(v___x_1108_, 3, v_b_1105_);
lean_ctor_set_uint8(v___x_1108_, sizeof(void*)*4, v___x_1106_);
v_a_1076_ = v_l_1099_;
v_kx_1077_ = v_k_1100_;
v_vx_1078_ = v_v_1101_;
v_b_1079_ = v___x_1108_;
goto v___jp_1075_;
}
else
{
uint8_t v_color_1109_; 
v_color_1109_ = lean_ctor_get_uint8(v_b_1105_, sizeof(void*)*4);
if (v_color_1109_ == 0)
{
lean_object* v_lchild_1110_; lean_object* v_key_1111_; lean_object* v_val_1112_; lean_object* v_rchild_1113_; 
lean_dec_ref_known(v___x_1107_, 4);
v_lchild_1110_ = lean_ctor_get(v_b_1105_, 0);
lean_inc(v_lchild_1110_);
v_key_1111_ = lean_ctor_get(v_b_1105_, 1);
lean_inc(v_key_1111_);
v_val_1112_ = lean_ctor_get(v_b_1105_, 2);
lean_inc(v_val_1112_);
v_rchild_1113_ = lean_ctor_get(v_b_1105_, 3);
lean_inc(v_rchild_1113_);
lean_dec_ref_known(v_b_1105_, 4);
v_a_1083_ = v_l_1099_;
v_kx_1084_ = v_k_1100_;
v_vx_1085_ = v_v_1101_;
v_b_1086_ = v_a_1102_;
v_ky_1087_ = v_ky_1103_;
v_vy_1088_ = v_vy_1104_;
v_c_1089_ = v_lchild_1110_;
v_kz_1090_ = v_key_1111_;
v_vz_1091_ = v_val_1112_;
v_d_1092_ = v_rchild_1113_;
goto v___jp_1082_;
}
else
{
lean_dec_ref_known(v_b_1105_, 4);
lean_dec(v_vy_1104_);
lean_dec(v_ky_1103_);
v_a_1076_ = v_l_1099_;
v_kx_1077_ = v_k_1100_;
v_vx_1078_ = v_v_1101_;
v_b_1079_ = v___x_1107_;
goto v___jp_1075_;
}
}
}
else
{
uint8_t v_color_1114_; 
v_color_1114_ = lean_ctor_get_uint8(v_a_1102_, sizeof(void*)*4);
if (v_color_1114_ == 0)
{
lean_object* v_lchild_1115_; lean_object* v_key_1116_; lean_object* v_val_1117_; lean_object* v_rchild_1118_; 
lean_dec_ref_known(v___x_1107_, 4);
v_lchild_1115_ = lean_ctor_get(v_a_1102_, 0);
lean_inc(v_lchild_1115_);
v_key_1116_ = lean_ctor_get(v_a_1102_, 1);
lean_inc(v_key_1116_);
v_val_1117_ = lean_ctor_get(v_a_1102_, 2);
lean_inc(v_val_1117_);
v_rchild_1118_ = lean_ctor_get(v_a_1102_, 3);
lean_inc(v_rchild_1118_);
lean_dec_ref_known(v_a_1102_, 4);
v_a_1083_ = v_l_1099_;
v_kx_1084_ = v_k_1100_;
v_vx_1085_ = v_v_1101_;
v_b_1086_ = v_lchild_1115_;
v_ky_1087_ = v_key_1116_;
v_vy_1088_ = v_val_1117_;
v_c_1089_ = v_rchild_1118_;
v_kz_1090_ = v_ky_1103_;
v_vz_1091_ = v_vy_1104_;
v_d_1092_ = v_b_1105_;
goto v___jp_1082_;
}
else
{
if (lean_obj_tag(v_b_1105_) == 0)
{
lean_dec_ref_known(v_a_1102_, 4);
lean_dec(v_vy_1104_);
lean_dec(v_ky_1103_);
v_a_1076_ = v_l_1099_;
v_kx_1077_ = v_k_1100_;
v_vx_1078_ = v_v_1101_;
v_b_1079_ = v___x_1107_;
goto v___jp_1075_;
}
else
{
uint8_t v_color_1119_; 
lean_dec_ref_known(v___x_1107_, 4);
v_color_1119_ = lean_ctor_get_uint8(v_b_1105_, sizeof(void*)*4);
if (v_color_1119_ == 0)
{
lean_object* v_lchild_1120_; lean_object* v_key_1121_; lean_object* v_val_1122_; lean_object* v_rchild_1123_; 
v_lchild_1120_ = lean_ctor_get(v_b_1105_, 0);
lean_inc(v_lchild_1120_);
v_key_1121_ = lean_ctor_get(v_b_1105_, 1);
lean_inc(v_key_1121_);
v_val_1122_ = lean_ctor_get(v_b_1105_, 2);
lean_inc(v_val_1122_);
v_rchild_1123_ = lean_ctor_get(v_b_1105_, 3);
lean_inc(v_rchild_1123_);
lean_dec_ref_known(v_b_1105_, 4);
v_a_1083_ = v_l_1099_;
v_kx_1084_ = v_k_1100_;
v_vx_1085_ = v_v_1101_;
v_b_1086_ = v_a_1102_;
v_ky_1087_ = v_ky_1103_;
v_vy_1088_ = v_vy_1104_;
v_c_1089_ = v_lchild_1120_;
v_kz_1090_ = v_key_1121_;
v_vz_1091_ = v_val_1122_;
v_d_1092_ = v_rchild_1123_;
goto v___jp_1082_;
}
else
{
lean_object* v_lchild_1124_; lean_object* v_key_1125_; lean_object* v_val_1126_; lean_object* v_rchild_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1135_; 
v_lchild_1124_ = lean_ctor_get(v_a_1102_, 0);
v_key_1125_ = lean_ctor_get(v_a_1102_, 1);
v_val_1126_ = lean_ctor_get(v_a_1102_, 2);
v_rchild_1127_ = lean_ctor_get(v_a_1102_, 3);
v_isSharedCheck_1135_ = !lean_is_exclusive(v_a_1102_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1129_ = v_a_1102_;
v_isShared_1130_ = v_isSharedCheck_1135_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_rchild_1127_);
lean_inc(v_val_1126_);
lean_inc(v_key_1125_);
lean_inc(v_lchild_1124_);
lean_dec(v_a_1102_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1135_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1132_; 
if (v_isShared_1130_ == 0)
{
v___x_1132_ = v___x_1129_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v_lchild_1124_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v_key_1125_);
lean_ctor_set(v_reuseFailAlloc_1134_, 2, v_val_1126_);
lean_ctor_set(v_reuseFailAlloc_1134_, 3, v_rchild_1127_);
v___x_1132_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
lean_object* v___x_1133_; 
lean_ctor_set_uint8(v___x_1132_, sizeof(void*)*4, v_color_1119_);
v___x_1133_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
lean_ctor_set(v___x_1133_, 1, v_ky_1103_);
lean_ctor_set(v___x_1133_, 2, v_vy_1104_);
lean_ctor_set(v___x_1133_, 3, v_b_1105_);
lean_ctor_set_uint8(v___x_1133_, sizeof(void*)*4, v___x_1106_);
v_a_1076_ = v_l_1099_;
v_kx_1077_ = v_k_1100_;
v_vx_1078_ = v_v_1101_;
v_b_1079_ = v___x_1133_;
goto v___jp_1075_;
}
}
}
}
}
}
}
v___jp_1136_:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1152_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1152_, 0, v_a_1142_);
lean_ctor_set(v___x_1152_, 1, v_kx_1143_);
lean_ctor_set(v___x_1152_, 2, v_vx_1144_);
lean_ctor_set(v___x_1152_, 3, v_b_1145_);
lean_ctor_set_uint8(v___x_1152_, sizeof(void*)*4, v___y_1141_);
v___x_1153_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1153_, 0, v_c_1148_);
lean_ctor_set(v___x_1153_, 1, v_kz_1149_);
lean_ctor_set(v___x_1153_, 2, v_vz_1150_);
lean_ctor_set(v___x_1153_, 3, v_d_1151_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*4, v___y_1141_);
v___x_1154_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1154_, 0, v___x_1152_);
lean_ctor_set(v___x_1154_, 1, v_ky_1146_);
lean_ctor_set(v___x_1154_, 2, v_vy_1147_);
lean_ctor_set(v___x_1154_, 3, v___x_1153_);
lean_ctor_set_uint8(v___x_1154_, sizeof(void*)*4, v___y_1140_);
v___x_1155_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1155_, 0, v___y_1139_);
lean_ctor_set(v___x_1155_, 1, v___y_1137_);
lean_ctor_set(v___x_1155_, 2, v___y_1138_);
lean_ctor_set(v___x_1155_, 3, v___x_1154_);
lean_ctor_set_uint8(v___x_1155_, sizeof(void*)*4, v___y_1140_);
return v___x_1155_;
}
v___jp_1156_:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1166_, 0, v_a_1162_);
lean_ctor_set(v___x_1166_, 1, v_kx_1163_);
lean_ctor_set(v___x_1166_, 2, v_vx_1164_);
lean_ctor_set(v___x_1166_, 3, v_b_1165_);
lean_ctor_set_uint8(v___x_1166_, sizeof(void*)*4, v___y_1161_);
v___x_1167_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1167_, 0, v___y_1159_);
lean_ctor_set(v___x_1167_, 1, v___y_1157_);
lean_ctor_set(v___x_1167_, 2, v___y_1158_);
lean_ctor_set(v___x_1167_, 3, v___x_1166_);
lean_ctor_set_uint8(v___x_1167_, sizeof(void*)*4, v___y_1160_);
return v___x_1167_;
}
v___jp_1168_:
{
uint8_t v___x_1179_; uint8_t v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; 
v___x_1179_ = 0;
v___x_1180_ = 1;
v___x_1181_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1181_, 0, v_l_1169_);
lean_ctor_set(v___x_1181_, 1, v_k_1170_);
lean_ctor_set(v___x_1181_, 2, v_v_1171_);
lean_ctor_set(v___x_1181_, 3, v_a_1172_);
lean_ctor_set_uint8(v___x_1181_, sizeof(void*)*4, v___x_1180_);
v___x_1182_ = l_Lean_RBNode_setRed___redArg(v_c_1178_);
if (lean_obj_tag(v___x_1182_) == 0)
{
v___y_1157_ = v_ky_1173_;
v___y_1158_ = v_vy_1174_;
v___y_1159_ = v___x_1181_;
v___y_1160_ = v___x_1179_;
v___y_1161_ = v___x_1180_;
v_a_1162_ = v_b_1175_;
v_kx_1163_ = v_kz_1176_;
v_vx_1164_ = v_vz_1177_;
v_b_1165_ = v___x_1182_;
goto v___jp_1156_;
}
else
{
uint8_t v_color_1183_; 
v_color_1183_ = lean_ctor_get_uint8(v___x_1182_, sizeof(void*)*4);
if (v_color_1183_ == 0)
{
lean_object* v_lchild_1184_; 
v_lchild_1184_ = lean_ctor_get(v___x_1182_, 0);
lean_inc(v_lchild_1184_);
if (lean_obj_tag(v_lchild_1184_) == 0)
{
lean_object* v_rchild_1185_; 
v_rchild_1185_ = lean_ctor_get(v___x_1182_, 3);
if (lean_obj_tag(v_rchild_1185_) == 0)
{
lean_object* v_key_1186_; lean_object* v_val_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1194_; 
lean_inc(v_rchild_1185_);
v_key_1186_ = lean_ctor_get(v___x_1182_, 1);
v_val_1187_ = lean_ctor_get(v___x_1182_, 2);
v_isSharedCheck_1194_ = !lean_is_exclusive(v___x_1182_);
if (v_isSharedCheck_1194_ == 0)
{
lean_object* v_unused_1195_; lean_object* v_unused_1196_; 
v_unused_1195_ = lean_ctor_get(v___x_1182_, 3);
lean_dec(v_unused_1195_);
v_unused_1196_ = lean_ctor_get(v___x_1182_, 0);
lean_dec(v_unused_1196_);
v___x_1189_ = v___x_1182_;
v_isShared_1190_ = v_isSharedCheck_1194_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_val_1187_);
lean_inc(v_key_1186_);
lean_dec(v___x_1182_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1194_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v___x_1192_; 
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 0, v_rchild_1185_);
v___x_1192_ = v___x_1189_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1193_; 
v_reuseFailAlloc_1193_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1193_, 0, v_rchild_1185_);
lean_ctor_set(v_reuseFailAlloc_1193_, 1, v_key_1186_);
lean_ctor_set(v_reuseFailAlloc_1193_, 2, v_val_1187_);
lean_ctor_set(v_reuseFailAlloc_1193_, 3, v_rchild_1185_);
lean_ctor_set_uint8(v_reuseFailAlloc_1193_, sizeof(void*)*4, v_color_1183_);
v___x_1192_ = v_reuseFailAlloc_1193_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
v___y_1157_ = v_ky_1173_;
v___y_1158_ = v_vy_1174_;
v___y_1159_ = v___x_1181_;
v___y_1160_ = v___x_1179_;
v___y_1161_ = v___x_1180_;
v_a_1162_ = v_b_1175_;
v_kx_1163_ = v_kz_1176_;
v_vx_1164_ = v_vz_1177_;
v_b_1165_ = v___x_1192_;
goto v___jp_1156_;
}
}
}
else
{
uint8_t v_color_1197_; 
v_color_1197_ = lean_ctor_get_uint8(v_rchild_1185_, sizeof(void*)*4);
if (v_color_1197_ == 0)
{
lean_object* v_key_1198_; lean_object* v_val_1199_; lean_object* v_lchild_1200_; lean_object* v_key_1201_; lean_object* v_val_1202_; lean_object* v_rchild_1203_; 
lean_inc_ref(v_rchild_1185_);
v_key_1198_ = lean_ctor_get(v___x_1182_, 1);
lean_inc(v_key_1198_);
v_val_1199_ = lean_ctor_get(v___x_1182_, 2);
lean_inc(v_val_1199_);
lean_dec_ref_known(v___x_1182_, 4);
v_lchild_1200_ = lean_ctor_get(v_rchild_1185_, 0);
lean_inc(v_lchild_1200_);
v_key_1201_ = lean_ctor_get(v_rchild_1185_, 1);
lean_inc(v_key_1201_);
v_val_1202_ = lean_ctor_get(v_rchild_1185_, 2);
lean_inc(v_val_1202_);
v_rchild_1203_ = lean_ctor_get(v_rchild_1185_, 3);
lean_inc(v_rchild_1203_);
lean_dec_ref_known(v_rchild_1185_, 4);
v___y_1137_ = v_ky_1173_;
v___y_1138_ = v_vy_1174_;
v___y_1139_ = v___x_1181_;
v___y_1140_ = v___x_1179_;
v___y_1141_ = v___x_1180_;
v_a_1142_ = v_b_1175_;
v_kx_1143_ = v_kz_1176_;
v_vx_1144_ = v_vz_1177_;
v_b_1145_ = v_lchild_1184_;
v_ky_1146_ = v_key_1198_;
v_vy_1147_ = v_val_1199_;
v_c_1148_ = v_lchild_1200_;
v_kz_1149_ = v_key_1201_;
v_vz_1150_ = v_val_1202_;
v_d_1151_ = v_rchild_1203_;
goto v___jp_1136_;
}
else
{
v___y_1157_ = v_ky_1173_;
v___y_1158_ = v_vy_1174_;
v___y_1159_ = v___x_1181_;
v___y_1160_ = v___x_1179_;
v___y_1161_ = v___x_1180_;
v_a_1162_ = v_b_1175_;
v_kx_1163_ = v_kz_1176_;
v_vx_1164_ = v_vz_1177_;
v_b_1165_ = v___x_1182_;
goto v___jp_1156_;
}
}
}
else
{
uint8_t v_color_1204_; 
v_color_1204_ = lean_ctor_get_uint8(v_lchild_1184_, sizeof(void*)*4);
if (v_color_1204_ == 0)
{
lean_object* v_key_1205_; lean_object* v_val_1206_; lean_object* v_rchild_1207_; lean_object* v_lchild_1208_; lean_object* v_key_1209_; lean_object* v_val_1210_; lean_object* v_rchild_1211_; 
v_key_1205_ = lean_ctor_get(v___x_1182_, 1);
lean_inc(v_key_1205_);
v_val_1206_ = lean_ctor_get(v___x_1182_, 2);
lean_inc(v_val_1206_);
v_rchild_1207_ = lean_ctor_get(v___x_1182_, 3);
lean_inc(v_rchild_1207_);
lean_dec_ref_known(v___x_1182_, 4);
v_lchild_1208_ = lean_ctor_get(v_lchild_1184_, 0);
lean_inc(v_lchild_1208_);
v_key_1209_ = lean_ctor_get(v_lchild_1184_, 1);
lean_inc(v_key_1209_);
v_val_1210_ = lean_ctor_get(v_lchild_1184_, 2);
lean_inc(v_val_1210_);
v_rchild_1211_ = lean_ctor_get(v_lchild_1184_, 3);
lean_inc(v_rchild_1211_);
lean_dec_ref_known(v_lchild_1184_, 4);
v___y_1137_ = v_ky_1173_;
v___y_1138_ = v_vy_1174_;
v___y_1139_ = v___x_1181_;
v___y_1140_ = v___x_1179_;
v___y_1141_ = v___x_1180_;
v_a_1142_ = v_b_1175_;
v_kx_1143_ = v_kz_1176_;
v_vx_1144_ = v_vz_1177_;
v_b_1145_ = v_lchild_1208_;
v_ky_1146_ = v_key_1209_;
v_vy_1147_ = v_val_1210_;
v_c_1148_ = v_rchild_1211_;
v_kz_1149_ = v_key_1205_;
v_vz_1150_ = v_val_1206_;
v_d_1151_ = v_rchild_1207_;
goto v___jp_1136_;
}
else
{
lean_object* v_rchild_1212_; 
v_rchild_1212_ = lean_ctor_get(v___x_1182_, 3);
if (lean_obj_tag(v_rchild_1212_) == 0)
{
lean_dec_ref_known(v_lchild_1184_, 4);
v___y_1157_ = v_ky_1173_;
v___y_1158_ = v_vy_1174_;
v___y_1159_ = v___x_1181_;
v___y_1160_ = v___x_1179_;
v___y_1161_ = v___x_1180_;
v_a_1162_ = v_b_1175_;
v_kx_1163_ = v_kz_1176_;
v_vx_1164_ = v_vz_1177_;
v_b_1165_ = v___x_1182_;
goto v___jp_1156_;
}
else
{
uint8_t v_color_1213_; 
lean_inc_ref(v_rchild_1212_);
v_color_1213_ = lean_ctor_get_uint8(v_rchild_1212_, sizeof(void*)*4);
if (v_color_1213_ == 0)
{
lean_object* v_key_1214_; lean_object* v_val_1215_; lean_object* v_lchild_1216_; lean_object* v_key_1217_; lean_object* v_val_1218_; lean_object* v_rchild_1219_; 
v_key_1214_ = lean_ctor_get(v___x_1182_, 1);
lean_inc(v_key_1214_);
v_val_1215_ = lean_ctor_get(v___x_1182_, 2);
lean_inc(v_val_1215_);
lean_dec_ref_known(v___x_1182_, 4);
v_lchild_1216_ = lean_ctor_get(v_rchild_1212_, 0);
lean_inc(v_lchild_1216_);
v_key_1217_ = lean_ctor_get(v_rchild_1212_, 1);
lean_inc(v_key_1217_);
v_val_1218_ = lean_ctor_get(v_rchild_1212_, 2);
lean_inc(v_val_1218_);
v_rchild_1219_ = lean_ctor_get(v_rchild_1212_, 3);
lean_inc(v_rchild_1219_);
lean_dec_ref_known(v_rchild_1212_, 4);
v___y_1137_ = v_ky_1173_;
v___y_1138_ = v_vy_1174_;
v___y_1139_ = v___x_1181_;
v___y_1140_ = v___x_1179_;
v___y_1141_ = v___x_1180_;
v_a_1142_ = v_b_1175_;
v_kx_1143_ = v_kz_1176_;
v_vx_1144_ = v_vz_1177_;
v_b_1145_ = v_lchild_1184_;
v_ky_1146_ = v_key_1214_;
v_vy_1147_ = v_val_1215_;
v_c_1148_ = v_lchild_1216_;
v_kz_1149_ = v_key_1217_;
v_vz_1150_ = v_val_1218_;
v_d_1151_ = v_rchild_1219_;
goto v___jp_1136_;
}
else
{
lean_object* v_key_1220_; lean_object* v_val_1221_; lean_object* v___x_1223_; uint8_t v_isShared_1224_; uint8_t v_isSharedCheck_1239_; 
v_key_1220_ = lean_ctor_get(v___x_1182_, 1);
v_val_1221_ = lean_ctor_get(v___x_1182_, 2);
v_isSharedCheck_1239_ = !lean_is_exclusive(v___x_1182_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; lean_object* v_unused_1241_; 
v_unused_1240_ = lean_ctor_get(v___x_1182_, 3);
lean_dec(v_unused_1240_);
v_unused_1241_ = lean_ctor_get(v___x_1182_, 0);
lean_dec(v_unused_1241_);
v___x_1223_ = v___x_1182_;
v_isShared_1224_ = v_isSharedCheck_1239_;
goto v_resetjp_1222_;
}
else
{
lean_inc(v_val_1221_);
lean_inc(v_key_1220_);
lean_dec(v___x_1182_);
v___x_1223_ = lean_box(0);
v_isShared_1224_ = v_isSharedCheck_1239_;
goto v_resetjp_1222_;
}
v_resetjp_1222_:
{
lean_object* v_lchild_1225_; lean_object* v_key_1226_; lean_object* v_val_1227_; lean_object* v_rchild_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1238_; 
v_lchild_1225_ = lean_ctor_get(v_lchild_1184_, 0);
v_key_1226_ = lean_ctor_get(v_lchild_1184_, 1);
v_val_1227_ = lean_ctor_get(v_lchild_1184_, 2);
v_rchild_1228_ = lean_ctor_get(v_lchild_1184_, 3);
v_isSharedCheck_1238_ = !lean_is_exclusive(v_lchild_1184_);
if (v_isSharedCheck_1238_ == 0)
{
v___x_1230_ = v_lchild_1184_;
v_isShared_1231_ = v_isSharedCheck_1238_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_rchild_1228_);
lean_inc(v_val_1227_);
lean_inc(v_key_1226_);
lean_inc(v_lchild_1225_);
lean_dec(v_lchild_1184_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1238_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1233_; 
if (v_isShared_1231_ == 0)
{
v___x_1233_ = v___x_1230_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1237_; 
v_reuseFailAlloc_1237_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1237_, 0, v_lchild_1225_);
lean_ctor_set(v_reuseFailAlloc_1237_, 1, v_key_1226_);
lean_ctor_set(v_reuseFailAlloc_1237_, 2, v_val_1227_);
lean_ctor_set(v_reuseFailAlloc_1237_, 3, v_rchild_1228_);
v___x_1233_ = v_reuseFailAlloc_1237_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
lean_object* v___x_1235_; 
lean_ctor_set_uint8(v___x_1233_, sizeof(void*)*4, v_color_1213_);
if (v_isShared_1224_ == 0)
{
lean_ctor_set(v___x_1223_, 0, v___x_1233_);
v___x_1235_ = v___x_1223_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1233_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v_key_1220_);
lean_ctor_set(v_reuseFailAlloc_1236_, 2, v_val_1221_);
lean_ctor_set(v_reuseFailAlloc_1236_, 3, v_rchild_1212_);
lean_ctor_set_uint8(v_reuseFailAlloc_1236_, sizeof(void*)*4, v_color_1183_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
v___y_1157_ = v_ky_1173_;
v___y_1158_ = v_vy_1174_;
v___y_1159_ = v___x_1181_;
v___y_1160_ = v___x_1179_;
v___y_1161_ = v___x_1180_;
v_a_1162_ = v_b_1175_;
v_kx_1163_ = v_kz_1176_;
v_vx_1164_ = v_vz_1177_;
v_b_1165_ = v___x_1235_;
goto v___jp_1156_;
}
}
}
}
}
}
}
}
}
else
{
v___y_1157_ = v_ky_1173_;
v___y_1158_ = v_vy_1174_;
v___y_1159_ = v___x_1181_;
v___y_1160_ = v___x_1179_;
v___y_1161_ = v___x_1180_;
v_a_1162_ = v_b_1175_;
v_kx_1163_ = v_kz_1176_;
v_vx_1164_ = v_vz_1177_;
v_b_1165_ = v___x_1182_;
goto v___jp_1156_;
}
}
}
v___jp_1242_:
{
uint8_t v___x_1247_; lean_object* v___x_1248_; 
v___x_1247_ = 0;
v___x_1248_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1248_, 0, v_l_1243_);
lean_ctor_set(v___x_1248_, 1, v_k_1244_);
lean_ctor_set(v___x_1248_, 2, v_v_1245_);
lean_ctor_set(v___x_1248_, 3, v_r_1246_);
lean_ctor_set_uint8(v___x_1248_, sizeof(void*)*4, v___x_1247_);
return v___x_1248_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balLeft(lean_object* v_00_u03b1_1335_, lean_object* v_00_u03b2_1336_, lean_object* v_x_1337_, lean_object* v_x_1338_, lean_object* v_x_1339_, lean_object* v_x_1340_){
_start:
{
lean_object* v___x_1341_; 
v___x_1341_ = l_Lean_RBNode_balLeft___redArg(v_x_1337_, v_x_1338_, v_x_1339_, v_x_1340_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balRight___redArg(lean_object* v_l_1342_, lean_object* v_k_1343_, lean_object* v_v_1344_, lean_object* v_r_1345_){
_start:
{
uint8_t v___y_1350_; lean_object* v_a_1351_; lean_object* v_kx_1352_; lean_object* v_vx_1353_; lean_object* v_b_1354_; lean_object* v_ky_1355_; lean_object* v_vy_1356_; lean_object* v_c_1357_; lean_object* v_kz_1358_; lean_object* v_vz_1359_; lean_object* v_d_1360_; uint8_t v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1368_; uint8_t v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; lean_object* v___y_1375_; uint8_t v___y_1376_; lean_object* v___y_1377_; uint8_t v___y_1378_; lean_object* v___y_1379_; lean_object* v_a_1380_; lean_object* v_kx_1381_; lean_object* v_vx_1382_; lean_object* v_b_1383_; lean_object* v_ky_1384_; lean_object* v_vy_1385_; lean_object* v_c_1386_; lean_object* v_kz_1387_; lean_object* v_vz_1388_; lean_object* v_d_1389_; lean_object* v___y_1394_; uint8_t v___y_1395_; lean_object* v___y_1396_; uint8_t v___y_1397_; lean_object* v___y_1398_; lean_object* v_a_1399_; lean_object* v_kx_1400_; lean_object* v_vx_1401_; lean_object* v_b_1402_; 
if (lean_obj_tag(v_r_1345_) == 0)
{
goto v___jp_1404_;
}
else
{
uint8_t v_color_1539_; 
v_color_1539_ = lean_ctor_get_uint8(v_r_1345_, sizeof(void*)*4);
if (v_color_1539_ == 0)
{
lean_object* v_lchild_1540_; lean_object* v_key_1541_; lean_object* v_val_1542_; lean_object* v_rchild_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1552_; 
v_lchild_1540_ = lean_ctor_get(v_r_1345_, 0);
v_key_1541_ = lean_ctor_get(v_r_1345_, 1);
v_val_1542_ = lean_ctor_get(v_r_1345_, 2);
v_rchild_1543_ = lean_ctor_get(v_r_1345_, 3);
v_isSharedCheck_1552_ = !lean_is_exclusive(v_r_1345_);
if (v_isSharedCheck_1552_ == 0)
{
v___x_1545_ = v_r_1345_;
v_isShared_1546_ = v_isSharedCheck_1552_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_rchild_1543_);
lean_inc(v_val_1542_);
lean_inc(v_key_1541_);
lean_inc(v_lchild_1540_);
lean_dec(v_r_1345_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1552_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
uint8_t v___x_1547_; lean_object* v___x_1549_; 
v___x_1547_ = 1;
if (v_isShared_1546_ == 0)
{
v___x_1549_ = v___x_1545_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_lchild_1540_);
lean_ctor_set(v_reuseFailAlloc_1551_, 1, v_key_1541_);
lean_ctor_set(v_reuseFailAlloc_1551_, 2, v_val_1542_);
lean_ctor_set(v_reuseFailAlloc_1551_, 3, v_rchild_1543_);
v___x_1549_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
lean_object* v___x_1550_; 
lean_ctor_set_uint8(v___x_1549_, sizeof(void*)*4, v___x_1547_);
v___x_1550_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1550_, 0, v_l_1342_);
lean_ctor_set(v___x_1550_, 1, v_k_1343_);
lean_ctor_set(v___x_1550_, 2, v_v_1344_);
lean_ctor_set(v___x_1550_, 3, v___x_1549_);
lean_ctor_set_uint8(v___x_1550_, sizeof(void*)*4, v_color_1539_);
return v___x_1550_;
}
}
}
else
{
goto v___jp_1404_;
}
}
v___jp_1346_:
{
uint8_t v___x_1347_; lean_object* v___x_1348_; 
v___x_1347_ = 0;
v___x_1348_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1348_, 0, v_l_1342_);
lean_ctor_set(v___x_1348_, 1, v_k_1343_);
lean_ctor_set(v___x_1348_, 2, v_v_1344_);
lean_ctor_set(v___x_1348_, 3, v_r_1345_);
lean_ctor_set_uint8(v___x_1348_, sizeof(void*)*4, v___x_1347_);
return v___x_1348_;
}
v___jp_1349_:
{
uint8_t v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1361_ = 0;
v___x_1362_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1362_, 0, v_a_1351_);
lean_ctor_set(v___x_1362_, 1, v_kx_1352_);
lean_ctor_set(v___x_1362_, 2, v_vx_1353_);
lean_ctor_set(v___x_1362_, 3, v_b_1354_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*4, v___y_1350_);
v___x_1363_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1363_, 0, v_c_1357_);
lean_ctor_set(v___x_1363_, 1, v_kz_1358_);
lean_ctor_set(v___x_1363_, 2, v_vz_1359_);
lean_ctor_set(v___x_1363_, 3, v_d_1360_);
lean_ctor_set_uint8(v___x_1363_, sizeof(void*)*4, v___y_1350_);
v___x_1364_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1364_, 0, v___x_1362_);
lean_ctor_set(v___x_1364_, 1, v_ky_1355_);
lean_ctor_set(v___x_1364_, 2, v_vy_1356_);
lean_ctor_set(v___x_1364_, 3, v___x_1363_);
lean_ctor_set_uint8(v___x_1364_, sizeof(void*)*4, v___x_1361_);
return v___x_1364_;
}
v___jp_1365_:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1372_, 0, v___y_1367_);
lean_ctor_set(v___x_1372_, 1, v_k_1343_);
lean_ctor_set(v___x_1372_, 2, v_v_1344_);
lean_ctor_set(v___x_1372_, 3, v_r_1345_);
lean_ctor_set_uint8(v___x_1372_, sizeof(void*)*4, v___y_1369_);
v___x_1373_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1373_, 0, v___y_1371_);
lean_ctor_set(v___x_1373_, 1, v___y_1370_);
lean_ctor_set(v___x_1373_, 2, v___y_1368_);
lean_ctor_set(v___x_1373_, 3, v___x_1372_);
lean_ctor_set_uint8(v___x_1373_, sizeof(void*)*4, v___y_1366_);
return v___x_1373_;
}
v___jp_1374_:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1390_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1390_, 0, v_a_1380_);
lean_ctor_set(v___x_1390_, 1, v_kx_1381_);
lean_ctor_set(v___x_1390_, 2, v_vx_1382_);
lean_ctor_set(v___x_1390_, 3, v_b_1383_);
lean_ctor_set_uint8(v___x_1390_, sizeof(void*)*4, v___y_1378_);
v___x_1391_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1391_, 0, v_c_1386_);
lean_ctor_set(v___x_1391_, 1, v_kz_1387_);
lean_ctor_set(v___x_1391_, 2, v_vz_1388_);
lean_ctor_set(v___x_1391_, 3, v_d_1389_);
lean_ctor_set_uint8(v___x_1391_, sizeof(void*)*4, v___y_1378_);
v___x_1392_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1392_, 0, v___x_1390_);
lean_ctor_set(v___x_1392_, 1, v_ky_1384_);
lean_ctor_set(v___x_1392_, 2, v_vy_1385_);
lean_ctor_set(v___x_1392_, 3, v___x_1391_);
lean_ctor_set_uint8(v___x_1392_, sizeof(void*)*4, v___y_1376_);
v___y_1366_ = v___y_1376_;
v___y_1367_ = v___y_1375_;
v___y_1368_ = v___y_1377_;
v___y_1369_ = v___y_1378_;
v___y_1370_ = v___y_1379_;
v___y_1371_ = v___x_1392_;
goto v___jp_1365_;
}
v___jp_1393_:
{
lean_object* v___x_1403_; 
v___x_1403_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1403_, 0, v_a_1399_);
lean_ctor_set(v___x_1403_, 1, v_kx_1400_);
lean_ctor_set(v___x_1403_, 2, v_vx_1401_);
lean_ctor_set(v___x_1403_, 3, v_b_1402_);
lean_ctor_set_uint8(v___x_1403_, sizeof(void*)*4, v___y_1397_);
v___y_1366_ = v___y_1395_;
v___y_1367_ = v___y_1394_;
v___y_1368_ = v___y_1396_;
v___y_1369_ = v___y_1397_;
v___y_1370_ = v___y_1398_;
v___y_1371_ = v___x_1403_;
goto v___jp_1365_;
}
v___jp_1404_:
{
if (lean_obj_tag(v_l_1342_) == 0)
{
goto v___jp_1346_;
}
else
{
uint8_t v_color_1405_; 
v_color_1405_ = lean_ctor_get_uint8(v_l_1342_, sizeof(void*)*4);
if (v_color_1405_ == 0)
{
lean_object* v_rchild_1406_; 
v_rchild_1406_ = lean_ctor_get(v_l_1342_, 3);
if (lean_obj_tag(v_rchild_1406_) == 0)
{
goto v___jp_1346_;
}
else
{
uint8_t v_color_1407_; 
v_color_1407_ = lean_ctor_get_uint8(v_rchild_1406_, sizeof(void*)*4);
if (v_color_1407_ == 0)
{
goto v___jp_1346_;
}
else
{
lean_object* v_lchild_1408_; lean_object* v_key_1409_; lean_object* v_val_1410_; lean_object* v_lchild_1411_; lean_object* v_key_1412_; lean_object* v_val_1413_; lean_object* v_rchild_1414_; lean_object* v___x_1415_; 
lean_inc_ref(v_rchild_1406_);
v_lchild_1408_ = lean_ctor_get(v_l_1342_, 0);
lean_inc(v_lchild_1408_);
v_key_1409_ = lean_ctor_get(v_l_1342_, 1);
lean_inc(v_key_1409_);
v_val_1410_ = lean_ctor_get(v_l_1342_, 2);
lean_inc(v_val_1410_);
lean_dec_ref_known(v_l_1342_, 4);
v_lchild_1411_ = lean_ctor_get(v_rchild_1406_, 0);
lean_inc(v_lchild_1411_);
v_key_1412_ = lean_ctor_get(v_rchild_1406_, 1);
lean_inc(v_key_1412_);
v_val_1413_ = lean_ctor_get(v_rchild_1406_, 2);
lean_inc(v_val_1413_);
v_rchild_1414_ = lean_ctor_get(v_rchild_1406_, 3);
lean_inc(v_rchild_1414_);
lean_dec_ref_known(v_rchild_1406_, 4);
v___x_1415_ = l_Lean_RBNode_setRed___redArg(v_lchild_1408_);
if (lean_obj_tag(v___x_1415_) == 0)
{
v___y_1394_ = v_rchild_1414_;
v___y_1395_ = v_color_1405_;
v___y_1396_ = v_val_1413_;
v___y_1397_ = v_color_1407_;
v___y_1398_ = v_key_1412_;
v_a_1399_ = v___x_1415_;
v_kx_1400_ = v_key_1409_;
v_vx_1401_ = v_val_1410_;
v_b_1402_ = v_lchild_1411_;
goto v___jp_1393_;
}
else
{
uint8_t v_color_1416_; 
v_color_1416_ = lean_ctor_get_uint8(v___x_1415_, sizeof(void*)*4);
if (v_color_1416_ == 0)
{
lean_object* v_lchild_1417_; 
v_lchild_1417_ = lean_ctor_get(v___x_1415_, 0);
lean_inc(v_lchild_1417_);
if (lean_obj_tag(v_lchild_1417_) == 0)
{
lean_object* v_rchild_1418_; 
v_rchild_1418_ = lean_ctor_get(v___x_1415_, 3);
if (lean_obj_tag(v_rchild_1418_) == 0)
{
lean_object* v_key_1419_; lean_object* v_val_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1427_; 
lean_inc(v_rchild_1418_);
v_key_1419_ = lean_ctor_get(v___x_1415_, 1);
v_val_1420_ = lean_ctor_get(v___x_1415_, 2);
v_isSharedCheck_1427_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1427_ == 0)
{
lean_object* v_unused_1428_; lean_object* v_unused_1429_; 
v_unused_1428_ = lean_ctor_get(v___x_1415_, 3);
lean_dec(v_unused_1428_);
v_unused_1429_ = lean_ctor_get(v___x_1415_, 0);
lean_dec(v_unused_1429_);
v___x_1422_ = v___x_1415_;
v_isShared_1423_ = v_isSharedCheck_1427_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_val_1420_);
lean_inc(v_key_1419_);
lean_dec(v___x_1415_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1427_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
lean_object* v___x_1425_; 
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 0, v_rchild_1418_);
v___x_1425_ = v___x_1422_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v_rchild_1418_);
lean_ctor_set(v_reuseFailAlloc_1426_, 1, v_key_1419_);
lean_ctor_set(v_reuseFailAlloc_1426_, 2, v_val_1420_);
lean_ctor_set(v_reuseFailAlloc_1426_, 3, v_rchild_1418_);
lean_ctor_set_uint8(v_reuseFailAlloc_1426_, sizeof(void*)*4, v_color_1416_);
v___x_1425_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
v___y_1394_ = v_rchild_1414_;
v___y_1395_ = v_color_1405_;
v___y_1396_ = v_val_1413_;
v___y_1397_ = v_color_1407_;
v___y_1398_ = v_key_1412_;
v_a_1399_ = v___x_1425_;
v_kx_1400_ = v_key_1409_;
v_vx_1401_ = v_val_1410_;
v_b_1402_ = v_lchild_1411_;
goto v___jp_1393_;
}
}
}
else
{
uint8_t v_color_1430_; 
v_color_1430_ = lean_ctor_get_uint8(v_rchild_1418_, sizeof(void*)*4);
if (v_color_1430_ == 0)
{
lean_object* v_key_1431_; lean_object* v_val_1432_; lean_object* v_lchild_1433_; lean_object* v_key_1434_; lean_object* v_val_1435_; lean_object* v_rchild_1436_; 
lean_inc_ref(v_rchild_1418_);
v_key_1431_ = lean_ctor_get(v___x_1415_, 1);
lean_inc(v_key_1431_);
v_val_1432_ = lean_ctor_get(v___x_1415_, 2);
lean_inc(v_val_1432_);
lean_dec_ref_known(v___x_1415_, 4);
v_lchild_1433_ = lean_ctor_get(v_rchild_1418_, 0);
lean_inc(v_lchild_1433_);
v_key_1434_ = lean_ctor_get(v_rchild_1418_, 1);
lean_inc(v_key_1434_);
v_val_1435_ = lean_ctor_get(v_rchild_1418_, 2);
lean_inc(v_val_1435_);
v_rchild_1436_ = lean_ctor_get(v_rchild_1418_, 3);
lean_inc(v_rchild_1436_);
lean_dec_ref_known(v_rchild_1418_, 4);
v___y_1375_ = v_rchild_1414_;
v___y_1376_ = v_color_1405_;
v___y_1377_ = v_val_1413_;
v___y_1378_ = v_color_1407_;
v___y_1379_ = v_key_1412_;
v_a_1380_ = v_lchild_1417_;
v_kx_1381_ = v_key_1431_;
v_vx_1382_ = v_val_1432_;
v_b_1383_ = v_lchild_1433_;
v_ky_1384_ = v_key_1434_;
v_vy_1385_ = v_val_1435_;
v_c_1386_ = v_rchild_1436_;
v_kz_1387_ = v_key_1409_;
v_vz_1388_ = v_val_1410_;
v_d_1389_ = v_lchild_1411_;
goto v___jp_1374_;
}
else
{
v___y_1394_ = v_rchild_1414_;
v___y_1395_ = v_color_1405_;
v___y_1396_ = v_val_1413_;
v___y_1397_ = v_color_1407_;
v___y_1398_ = v_key_1412_;
v_a_1399_ = v___x_1415_;
v_kx_1400_ = v_key_1409_;
v_vx_1401_ = v_val_1410_;
v_b_1402_ = v_lchild_1411_;
goto v___jp_1393_;
}
}
}
else
{
uint8_t v_color_1437_; 
v_color_1437_ = lean_ctor_get_uint8(v_lchild_1417_, sizeof(void*)*4);
if (v_color_1437_ == 0)
{
lean_object* v_key_1438_; lean_object* v_val_1439_; lean_object* v_rchild_1440_; lean_object* v_lchild_1441_; lean_object* v_key_1442_; lean_object* v_val_1443_; lean_object* v_rchild_1444_; 
v_key_1438_ = lean_ctor_get(v___x_1415_, 1);
lean_inc(v_key_1438_);
v_val_1439_ = lean_ctor_get(v___x_1415_, 2);
lean_inc(v_val_1439_);
v_rchild_1440_ = lean_ctor_get(v___x_1415_, 3);
lean_inc(v_rchild_1440_);
lean_dec_ref_known(v___x_1415_, 4);
v_lchild_1441_ = lean_ctor_get(v_lchild_1417_, 0);
lean_inc(v_lchild_1441_);
v_key_1442_ = lean_ctor_get(v_lchild_1417_, 1);
lean_inc(v_key_1442_);
v_val_1443_ = lean_ctor_get(v_lchild_1417_, 2);
lean_inc(v_val_1443_);
v_rchild_1444_ = lean_ctor_get(v_lchild_1417_, 3);
lean_inc(v_rchild_1444_);
lean_dec_ref_known(v_lchild_1417_, 4);
v___y_1375_ = v_rchild_1414_;
v___y_1376_ = v_color_1405_;
v___y_1377_ = v_val_1413_;
v___y_1378_ = v_color_1407_;
v___y_1379_ = v_key_1412_;
v_a_1380_ = v_lchild_1441_;
v_kx_1381_ = v_key_1442_;
v_vx_1382_ = v_val_1443_;
v_b_1383_ = v_rchild_1444_;
v_ky_1384_ = v_key_1438_;
v_vy_1385_ = v_val_1439_;
v_c_1386_ = v_rchild_1440_;
v_kz_1387_ = v_key_1409_;
v_vz_1388_ = v_val_1410_;
v_d_1389_ = v_lchild_1411_;
goto v___jp_1374_;
}
else
{
lean_object* v_rchild_1445_; 
v_rchild_1445_ = lean_ctor_get(v___x_1415_, 3);
if (lean_obj_tag(v_rchild_1445_) == 0)
{
lean_dec_ref_known(v_lchild_1417_, 4);
v___y_1394_ = v_rchild_1414_;
v___y_1395_ = v_color_1405_;
v___y_1396_ = v_val_1413_;
v___y_1397_ = v_color_1407_;
v___y_1398_ = v_key_1412_;
v_a_1399_ = v___x_1415_;
v_kx_1400_ = v_key_1409_;
v_vx_1401_ = v_val_1410_;
v_b_1402_ = v_lchild_1411_;
goto v___jp_1393_;
}
else
{
uint8_t v_color_1446_; 
lean_inc_ref(v_rchild_1445_);
v_color_1446_ = lean_ctor_get_uint8(v_rchild_1445_, sizeof(void*)*4);
if (v_color_1446_ == 0)
{
lean_object* v_key_1447_; lean_object* v_val_1448_; lean_object* v_lchild_1449_; lean_object* v_key_1450_; lean_object* v_val_1451_; lean_object* v_rchild_1452_; 
v_key_1447_ = lean_ctor_get(v___x_1415_, 1);
lean_inc(v_key_1447_);
v_val_1448_ = lean_ctor_get(v___x_1415_, 2);
lean_inc(v_val_1448_);
lean_dec_ref_known(v___x_1415_, 4);
v_lchild_1449_ = lean_ctor_get(v_rchild_1445_, 0);
lean_inc(v_lchild_1449_);
v_key_1450_ = lean_ctor_get(v_rchild_1445_, 1);
lean_inc(v_key_1450_);
v_val_1451_ = lean_ctor_get(v_rchild_1445_, 2);
lean_inc(v_val_1451_);
v_rchild_1452_ = lean_ctor_get(v_rchild_1445_, 3);
lean_inc(v_rchild_1452_);
lean_dec_ref_known(v_rchild_1445_, 4);
v___y_1375_ = v_rchild_1414_;
v___y_1376_ = v_color_1405_;
v___y_1377_ = v_val_1413_;
v___y_1378_ = v_color_1407_;
v___y_1379_ = v_key_1412_;
v_a_1380_ = v_lchild_1417_;
v_kx_1381_ = v_key_1447_;
v_vx_1382_ = v_val_1448_;
v_b_1383_ = v_lchild_1449_;
v_ky_1384_ = v_key_1450_;
v_vy_1385_ = v_val_1451_;
v_c_1386_ = v_rchild_1452_;
v_kz_1387_ = v_key_1409_;
v_vz_1388_ = v_val_1410_;
v_d_1389_ = v_lchild_1411_;
goto v___jp_1374_;
}
else
{
lean_object* v_key_1453_; lean_object* v_val_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1472_; 
v_key_1453_ = lean_ctor_get(v___x_1415_, 1);
v_val_1454_ = lean_ctor_get(v___x_1415_, 2);
v_isSharedCheck_1472_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1472_ == 0)
{
lean_object* v_unused_1473_; lean_object* v_unused_1474_; 
v_unused_1473_ = lean_ctor_get(v___x_1415_, 3);
lean_dec(v_unused_1473_);
v_unused_1474_ = lean_ctor_get(v___x_1415_, 0);
lean_dec(v_unused_1474_);
v___x_1456_ = v___x_1415_;
v_isShared_1457_ = v_isSharedCheck_1472_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_val_1454_);
lean_inc(v_key_1453_);
lean_dec(v___x_1415_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1472_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
lean_object* v_lchild_1458_; lean_object* v_key_1459_; lean_object* v_val_1460_; lean_object* v_rchild_1461_; lean_object* v___x_1463_; uint8_t v_isShared_1464_; uint8_t v_isSharedCheck_1471_; 
v_lchild_1458_ = lean_ctor_get(v_lchild_1417_, 0);
v_key_1459_ = lean_ctor_get(v_lchild_1417_, 1);
v_val_1460_ = lean_ctor_get(v_lchild_1417_, 2);
v_rchild_1461_ = lean_ctor_get(v_lchild_1417_, 3);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_lchild_1417_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1463_ = v_lchild_1417_;
v_isShared_1464_ = v_isSharedCheck_1471_;
goto v_resetjp_1462_;
}
else
{
lean_inc(v_rchild_1461_);
lean_inc(v_val_1460_);
lean_inc(v_key_1459_);
lean_inc(v_lchild_1458_);
lean_dec(v_lchild_1417_);
v___x_1463_ = lean_box(0);
v_isShared_1464_ = v_isSharedCheck_1471_;
goto v_resetjp_1462_;
}
v_resetjp_1462_:
{
lean_object* v___x_1466_; 
if (v_isShared_1464_ == 0)
{
v___x_1466_ = v___x_1463_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_lchild_1458_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_key_1459_);
lean_ctor_set(v_reuseFailAlloc_1470_, 2, v_val_1460_);
lean_ctor_set(v_reuseFailAlloc_1470_, 3, v_rchild_1461_);
v___x_1466_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
lean_object* v___x_1468_; 
lean_ctor_set_uint8(v___x_1466_, sizeof(void*)*4, v_color_1446_);
if (v_isShared_1457_ == 0)
{
lean_ctor_set(v___x_1456_, 0, v___x_1466_);
v___x_1468_ = v___x_1456_;
goto v_reusejp_1467_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v___x_1466_);
lean_ctor_set(v_reuseFailAlloc_1469_, 1, v_key_1453_);
lean_ctor_set(v_reuseFailAlloc_1469_, 2, v_val_1454_);
lean_ctor_set(v_reuseFailAlloc_1469_, 3, v_rchild_1445_);
lean_ctor_set_uint8(v_reuseFailAlloc_1469_, sizeof(void*)*4, v_color_1416_);
v___x_1468_ = v_reuseFailAlloc_1469_;
goto v_reusejp_1467_;
}
v_reusejp_1467_:
{
v___y_1394_ = v_rchild_1414_;
v___y_1395_ = v_color_1405_;
v___y_1396_ = v_val_1413_;
v___y_1397_ = v_color_1407_;
v___y_1398_ = v_key_1412_;
v_a_1399_ = v___x_1468_;
v_kx_1400_ = v_key_1409_;
v_vx_1401_ = v_val_1410_;
v_b_1402_ = v_lchild_1411_;
goto v___jp_1393_;
}
}
}
}
}
}
}
}
}
else
{
v___y_1394_ = v_rchild_1414_;
v___y_1395_ = v_color_1405_;
v___y_1396_ = v_val_1413_;
v___y_1397_ = v_color_1407_;
v___y_1398_ = v_key_1412_;
v_a_1399_ = v___x_1415_;
v_kx_1400_ = v_key_1409_;
v_vx_1401_ = v_val_1410_;
v_b_1402_ = v_lchild_1411_;
goto v___jp_1393_;
}
}
}
}
}
else
{
lean_object* v_lchild_1475_; lean_object* v_key_1476_; lean_object* v_val_1477_; lean_object* v_rchild_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1538_; 
v_lchild_1475_ = lean_ctor_get(v_l_1342_, 0);
v_key_1476_ = lean_ctor_get(v_l_1342_, 1);
v_val_1477_ = lean_ctor_get(v_l_1342_, 2);
v_rchild_1478_ = lean_ctor_get(v_l_1342_, 3);
v_isSharedCheck_1538_ = !lean_is_exclusive(v_l_1342_);
if (v_isSharedCheck_1538_ == 0)
{
v___x_1480_ = v_l_1342_;
v_isShared_1481_ = v_isSharedCheck_1538_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_rchild_1478_);
lean_inc(v_val_1477_);
lean_inc(v_key_1476_);
lean_inc(v_lchild_1475_);
lean_dec(v_l_1342_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1538_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
uint8_t v___x_1482_; lean_object* v___x_1484_; 
v___x_1482_ = 0;
lean_inc(v_rchild_1478_);
lean_inc(v_val_1477_);
lean_inc(v_key_1476_);
lean_inc(v_lchild_1475_);
if (v_isShared_1481_ == 0)
{
v___x_1484_ = v___x_1480_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_lchild_1475_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_key_1476_);
lean_ctor_set(v_reuseFailAlloc_1537_, 2, v_val_1477_);
lean_ctor_set(v_reuseFailAlloc_1537_, 3, v_rchild_1478_);
v___x_1484_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
lean_ctor_set_uint8(v___x_1484_, sizeof(void*)*4, v___x_1482_);
if (lean_obj_tag(v_lchild_1475_) == 0)
{
if (lean_obj_tag(v_rchild_1478_) == 0)
{
lean_object* v___x_1485_; lean_object* v___x_1486_; 
lean_dec_ref(v___x_1484_);
v___x_1485_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1485_, 0, v_rchild_1478_);
lean_ctor_set(v___x_1485_, 1, v_key_1476_);
lean_ctor_set(v___x_1485_, 2, v_val_1477_);
lean_ctor_set(v___x_1485_, 3, v_rchild_1478_);
lean_ctor_set_uint8(v___x_1485_, sizeof(void*)*4, v___x_1482_);
v___x_1486_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1486_, 0, v___x_1485_);
lean_ctor_set(v___x_1486_, 1, v_k_1343_);
lean_ctor_set(v___x_1486_, 2, v_v_1344_);
lean_ctor_set(v___x_1486_, 3, v_r_1345_);
lean_ctor_set_uint8(v___x_1486_, sizeof(void*)*4, v_color_1405_);
return v___x_1486_;
}
else
{
uint8_t v_color_1487_; 
v_color_1487_ = lean_ctor_get_uint8(v_rchild_1478_, sizeof(void*)*4);
if (v_color_1487_ == 0)
{
lean_object* v_lchild_1488_; lean_object* v_key_1489_; lean_object* v_val_1490_; lean_object* v_rchild_1491_; 
lean_dec_ref(v___x_1484_);
v_lchild_1488_ = lean_ctor_get(v_rchild_1478_, 0);
lean_inc(v_lchild_1488_);
v_key_1489_ = lean_ctor_get(v_rchild_1478_, 1);
lean_inc(v_key_1489_);
v_val_1490_ = lean_ctor_get(v_rchild_1478_, 2);
lean_inc(v_val_1490_);
v_rchild_1491_ = lean_ctor_get(v_rchild_1478_, 3);
lean_inc(v_rchild_1491_);
lean_dec_ref_known(v_rchild_1478_, 4);
v___y_1350_ = v_color_1405_;
v_a_1351_ = v_lchild_1475_;
v_kx_1352_ = v_key_1476_;
v_vx_1353_ = v_val_1477_;
v_b_1354_ = v_lchild_1488_;
v_ky_1355_ = v_key_1489_;
v_vy_1356_ = v_val_1490_;
v_c_1357_ = v_rchild_1491_;
v_kz_1358_ = v_k_1343_;
v_vz_1359_ = v_v_1344_;
v_d_1360_ = v_r_1345_;
goto v___jp_1349_;
}
else
{
lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1498_; 
lean_dec(v_val_1477_);
lean_dec(v_key_1476_);
v_isSharedCheck_1498_ = !lean_is_exclusive(v_rchild_1478_);
if (v_isSharedCheck_1498_ == 0)
{
lean_object* v_unused_1499_; lean_object* v_unused_1500_; lean_object* v_unused_1501_; lean_object* v_unused_1502_; 
v_unused_1499_ = lean_ctor_get(v_rchild_1478_, 3);
lean_dec(v_unused_1499_);
v_unused_1500_ = lean_ctor_get(v_rchild_1478_, 2);
lean_dec(v_unused_1500_);
v_unused_1501_ = lean_ctor_get(v_rchild_1478_, 1);
lean_dec(v_unused_1501_);
v_unused_1502_ = lean_ctor_get(v_rchild_1478_, 0);
lean_dec(v_unused_1502_);
v___x_1493_ = v_rchild_1478_;
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
else
{
lean_dec(v_rchild_1478_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1498_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1496_; 
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 3, v_r_1345_);
lean_ctor_set(v___x_1493_, 2, v_v_1344_);
lean_ctor_set(v___x_1493_, 1, v_k_1343_);
lean_ctor_set(v___x_1493_, 0, v___x_1484_);
v___x_1496_ = v___x_1493_;
goto v_reusejp_1495_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_k_1343_);
lean_ctor_set(v_reuseFailAlloc_1497_, 2, v_v_1344_);
lean_ctor_set(v_reuseFailAlloc_1497_, 3, v_r_1345_);
v___x_1496_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1495_;
}
v_reusejp_1495_:
{
lean_ctor_set_uint8(v___x_1496_, sizeof(void*)*4, v_color_1405_);
return v___x_1496_;
}
}
}
}
}
else
{
uint8_t v_color_1503_; 
v_color_1503_ = lean_ctor_get_uint8(v_lchild_1475_, sizeof(void*)*4);
if (v_color_1503_ == 0)
{
lean_object* v_lchild_1504_; lean_object* v_key_1505_; lean_object* v_val_1506_; lean_object* v_rchild_1507_; 
lean_dec_ref(v___x_1484_);
v_lchild_1504_ = lean_ctor_get(v_lchild_1475_, 0);
lean_inc(v_lchild_1504_);
v_key_1505_ = lean_ctor_get(v_lchild_1475_, 1);
lean_inc(v_key_1505_);
v_val_1506_ = lean_ctor_get(v_lchild_1475_, 2);
lean_inc(v_val_1506_);
v_rchild_1507_ = lean_ctor_get(v_lchild_1475_, 3);
lean_inc(v_rchild_1507_);
lean_dec_ref_known(v_lchild_1475_, 4);
v___y_1350_ = v_color_1405_;
v_a_1351_ = v_lchild_1504_;
v_kx_1352_ = v_key_1505_;
v_vx_1353_ = v_val_1506_;
v_b_1354_ = v_rchild_1507_;
v_ky_1355_ = v_key_1476_;
v_vy_1356_ = v_val_1477_;
v_c_1357_ = v_rchild_1478_;
v_kz_1358_ = v_k_1343_;
v_vz_1359_ = v_v_1344_;
v_d_1360_ = v_r_1345_;
goto v___jp_1349_;
}
else
{
if (lean_obj_tag(v_rchild_1478_) == 0)
{
lean_object* v___x_1509_; uint8_t v_isShared_1510_; uint8_t v_isSharedCheck_1514_; 
lean_dec(v_val_1477_);
lean_dec(v_key_1476_);
v_isSharedCheck_1514_ = !lean_is_exclusive(v_lchild_1475_);
if (v_isSharedCheck_1514_ == 0)
{
lean_object* v_unused_1515_; lean_object* v_unused_1516_; lean_object* v_unused_1517_; lean_object* v_unused_1518_; 
v_unused_1515_ = lean_ctor_get(v_lchild_1475_, 3);
lean_dec(v_unused_1515_);
v_unused_1516_ = lean_ctor_get(v_lchild_1475_, 2);
lean_dec(v_unused_1516_);
v_unused_1517_ = lean_ctor_get(v_lchild_1475_, 1);
lean_dec(v_unused_1517_);
v_unused_1518_ = lean_ctor_get(v_lchild_1475_, 0);
lean_dec(v_unused_1518_);
v___x_1509_ = v_lchild_1475_;
v_isShared_1510_ = v_isSharedCheck_1514_;
goto v_resetjp_1508_;
}
else
{
lean_dec(v_lchild_1475_);
v___x_1509_ = lean_box(0);
v_isShared_1510_ = v_isSharedCheck_1514_;
goto v_resetjp_1508_;
}
v_resetjp_1508_:
{
lean_object* v___x_1512_; 
if (v_isShared_1510_ == 0)
{
lean_ctor_set(v___x_1509_, 3, v_r_1345_);
lean_ctor_set(v___x_1509_, 2, v_v_1344_);
lean_ctor_set(v___x_1509_, 1, v_k_1343_);
lean_ctor_set(v___x_1509_, 0, v___x_1484_);
v___x_1512_ = v___x_1509_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v___x_1484_);
lean_ctor_set(v_reuseFailAlloc_1513_, 1, v_k_1343_);
lean_ctor_set(v_reuseFailAlloc_1513_, 2, v_v_1344_);
lean_ctor_set(v_reuseFailAlloc_1513_, 3, v_r_1345_);
v___x_1512_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
lean_ctor_set_uint8(v___x_1512_, sizeof(void*)*4, v_color_1405_);
return v___x_1512_;
}
}
}
else
{
uint8_t v_color_1519_; 
lean_dec_ref(v___x_1484_);
v_color_1519_ = lean_ctor_get_uint8(v_rchild_1478_, sizeof(void*)*4);
if (v_color_1519_ == 0)
{
lean_object* v_lchild_1520_; lean_object* v_key_1521_; lean_object* v_val_1522_; lean_object* v_rchild_1523_; 
v_lchild_1520_ = lean_ctor_get(v_rchild_1478_, 0);
lean_inc(v_lchild_1520_);
v_key_1521_ = lean_ctor_get(v_rchild_1478_, 1);
lean_inc(v_key_1521_);
v_val_1522_ = lean_ctor_get(v_rchild_1478_, 2);
lean_inc(v_val_1522_);
v_rchild_1523_ = lean_ctor_get(v_rchild_1478_, 3);
lean_inc(v_rchild_1523_);
lean_dec_ref_known(v_rchild_1478_, 4);
v___y_1350_ = v_color_1405_;
v_a_1351_ = v_lchild_1475_;
v_kx_1352_ = v_key_1476_;
v_vx_1353_ = v_val_1477_;
v_b_1354_ = v_lchild_1520_;
v_ky_1355_ = v_key_1521_;
v_vy_1356_ = v_val_1522_;
v_c_1357_ = v_rchild_1523_;
v_kz_1358_ = v_k_1343_;
v_vz_1359_ = v_v_1344_;
v_d_1360_ = v_r_1345_;
goto v___jp_1349_;
}
else
{
lean_object* v_lchild_1524_; lean_object* v_key_1525_; lean_object* v_val_1526_; lean_object* v_rchild_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1536_; 
v_lchild_1524_ = lean_ctor_get(v_lchild_1475_, 0);
v_key_1525_ = lean_ctor_get(v_lchild_1475_, 1);
v_val_1526_ = lean_ctor_get(v_lchild_1475_, 2);
v_rchild_1527_ = lean_ctor_get(v_lchild_1475_, 3);
v_isSharedCheck_1536_ = !lean_is_exclusive(v_lchild_1475_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1529_ = v_lchild_1475_;
v_isShared_1530_ = v_isSharedCheck_1536_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_rchild_1527_);
lean_inc(v_val_1526_);
lean_inc(v_key_1525_);
lean_inc(v_lchild_1524_);
lean_dec(v_lchild_1475_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1536_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
lean_object* v___x_1532_; 
if (v_isShared_1530_ == 0)
{
v___x_1532_ = v___x_1529_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_lchild_1524_);
lean_ctor_set(v_reuseFailAlloc_1535_, 1, v_key_1525_);
lean_ctor_set(v_reuseFailAlloc_1535_, 2, v_val_1526_);
lean_ctor_set(v_reuseFailAlloc_1535_, 3, v_rchild_1527_);
v___x_1532_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; 
lean_ctor_set_uint8(v___x_1532_, sizeof(void*)*4, v_color_1519_);
v___x_1533_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v_key_1476_);
lean_ctor_set(v___x_1533_, 2, v_val_1477_);
lean_ctor_set(v___x_1533_, 3, v_rchild_1478_);
lean_ctor_set_uint8(v___x_1533_, sizeof(void*)*4, v___x_1482_);
v___x_1534_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1534_, 0, v___x_1533_);
lean_ctor_set(v___x_1534_, 1, v_k_1343_);
lean_ctor_set(v___x_1534_, 2, v_v_1344_);
lean_ctor_set(v___x_1534_, 3, v_r_1345_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*4, v_color_1405_);
return v___x_1534_;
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
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_balRight(lean_object* v_00_u03b1_1553_, lean_object* v_00_u03b2_1554_, lean_object* v_l_1555_, lean_object* v_k_1556_, lean_object* v_v_1557_, lean_object* v_r_1558_){
_start:
{
lean_object* v___x_1559_; 
v___x_1559_ = l_Lean_RBNode_balRight___redArg(v_l_1555_, v_k_1556_, v_v_1557_, v_r_1558_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_size___redArg(lean_object* v_x_1560_){
_start:
{
if (lean_obj_tag(v_x_1560_) == 0)
{
lean_object* v___x_1561_; 
v___x_1561_ = lean_unsigned_to_nat(0u);
return v___x_1561_;
}
else
{
lean_object* v_lchild_1562_; lean_object* v_rchild_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v_lchild_1562_ = lean_ctor_get(v_x_1560_, 0);
v_rchild_1563_ = lean_ctor_get(v_x_1560_, 3);
v___x_1564_ = l_Lean_RBNode_size___redArg(v_lchild_1562_);
v___x_1565_ = l_Lean_RBNode_size___redArg(v_rchild_1563_);
v___x_1566_ = lean_nat_add(v___x_1564_, v___x_1565_);
lean_dec(v___x_1565_);
lean_dec(v___x_1564_);
v___x_1567_ = lean_unsigned_to_nat(1u);
v___x_1568_ = lean_nat_add(v___x_1566_, v___x_1567_);
lean_dec(v___x_1566_);
return v___x_1568_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_size___redArg___boxed(lean_object* v_x_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l_Lean_RBNode_size___redArg(v_x_1569_);
lean_dec(v_x_1569_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_size(lean_object* v_00_u03b1_1571_, lean_object* v_00_u03b2_1572_, lean_object* v_x_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_Lean_RBNode_size___redArg(v_x_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_size___boxed(lean_object* v_00_u03b1_1575_, lean_object* v_00_u03b2_1576_, lean_object* v_x_1577_){
_start:
{
lean_object* v_res_1578_; 
v_res_1578_ = l_Lean_RBNode_size(v_00_u03b1_1575_, v_00_u03b2_1576_, v_x_1577_);
lean_dec(v_x_1577_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_depth_match__1_splitter___redArg(lean_object* v_x_1579_, lean_object* v_h__1_1580_, lean_object* v_h__2_1581_){
_start:
{
if (lean_obj_tag(v_x_1579_) == 0)
{
lean_object* v___x_1582_; lean_object* v___x_1583_; 
lean_dec(v_h__2_1581_);
v___x_1582_ = lean_box(0);
v___x_1583_ = lean_apply_1(v_h__1_1580_, v___x_1582_);
return v___x_1583_;
}
else
{
uint8_t v_color_1584_; lean_object* v_lchild_1585_; lean_object* v_key_1586_; lean_object* v_val_1587_; lean_object* v_rchild_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
lean_dec(v_h__1_1580_);
v_color_1584_ = lean_ctor_get_uint8(v_x_1579_, sizeof(void*)*4);
v_lchild_1585_ = lean_ctor_get(v_x_1579_, 0);
lean_inc(v_lchild_1585_);
v_key_1586_ = lean_ctor_get(v_x_1579_, 1);
lean_inc(v_key_1586_);
v_val_1587_ = lean_ctor_get(v_x_1579_, 2);
lean_inc(v_val_1587_);
v_rchild_1588_ = lean_ctor_get(v_x_1579_, 3);
lean_inc(v_rchild_1588_);
lean_dec_ref_known(v_x_1579_, 4);
v___x_1589_ = lean_box(v_color_1584_);
v___x_1590_ = lean_apply_5(v_h__2_1581_, v___x_1589_, v_lchild_1585_, v_key_1586_, v_val_1587_, v_rchild_1588_);
return v___x_1590_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_depth_match__1_splitter(lean_object* v_00_u03b1_1591_, lean_object* v_00_u03b2_1592_, lean_object* v_motive_1593_, lean_object* v_x_1594_, lean_object* v_h__1_1595_, lean_object* v_h__2_1596_){
_start:
{
if (lean_obj_tag(v_x_1594_) == 0)
{
lean_object* v___x_1597_; lean_object* v___x_1598_; 
lean_dec(v_h__2_1596_);
v___x_1597_ = lean_box(0);
v___x_1598_ = lean_apply_1(v_h__1_1595_, v___x_1597_);
return v___x_1598_;
}
else
{
uint8_t v_color_1599_; lean_object* v_lchild_1600_; lean_object* v_key_1601_; lean_object* v_val_1602_; lean_object* v_rchild_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
lean_dec(v_h__1_1595_);
v_color_1599_ = lean_ctor_get_uint8(v_x_1594_, sizeof(void*)*4);
v_lchild_1600_ = lean_ctor_get(v_x_1594_, 0);
lean_inc(v_lchild_1600_);
v_key_1601_ = lean_ctor_get(v_x_1594_, 1);
lean_inc(v_key_1601_);
v_val_1602_ = lean_ctor_get(v_x_1594_, 2);
lean_inc(v_val_1602_);
v_rchild_1603_ = lean_ctor_get(v_x_1594_, 3);
lean_inc(v_rchild_1603_);
lean_dec_ref_known(v_x_1594_, 4);
v___x_1604_ = lean_box(v_color_1599_);
v___x_1605_ = lean_apply_5(v_h__2_1596_, v___x_1604_, v_lchild_1600_, v_key_1601_, v_val_1602_, v_rchild_1603_);
return v___x_1605_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_appendTrees___redArg(lean_object* v_x_1606_, lean_object* v_x_1607_){
_start:
{
if (lean_obj_tag(v_x_1606_) == 0)
{
return v_x_1607_;
}
else
{
if (lean_obj_tag(v_x_1607_) == 0)
{
return v_x_1606_;
}
else
{
uint8_t v_color_1608_; lean_object* v_lchild_1609_; lean_object* v_key_1610_; lean_object* v_val_1611_; lean_object* v_rchild_1612_; uint8_t v_color_1613_; lean_object* v_lchild_1614_; lean_object* v_key_1615_; lean_object* v_val_1616_; lean_object* v_rchild_1617_; lean_object* v_bc_1619_; lean_object* v_bc_1623_; 
v_color_1608_ = lean_ctor_get_uint8(v_x_1606_, sizeof(void*)*4);
v_lchild_1609_ = lean_ctor_get(v_x_1606_, 0);
v_key_1610_ = lean_ctor_get(v_x_1606_, 1);
v_val_1611_ = lean_ctor_get(v_x_1606_, 2);
v_rchild_1612_ = lean_ctor_get(v_x_1606_, 3);
v_color_1613_ = lean_ctor_get_uint8(v_x_1607_, sizeof(void*)*4);
v_lchild_1614_ = lean_ctor_get(v_x_1607_, 0);
v_key_1615_ = lean_ctor_get(v_x_1607_, 1);
v_val_1616_ = lean_ctor_get(v_x_1607_, 2);
v_rchild_1617_ = lean_ctor_get(v_x_1607_, 3);
if (v_color_1613_ == 0)
{
lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1660_; 
lean_inc(v_rchild_1617_);
lean_inc(v_val_1616_);
lean_inc(v_key_1615_);
lean_inc(v_lchild_1614_);
v_isSharedCheck_1660_ = !lean_is_exclusive(v_x_1607_);
if (v_isSharedCheck_1660_ == 0)
{
lean_object* v_unused_1661_; lean_object* v_unused_1662_; lean_object* v_unused_1663_; lean_object* v_unused_1664_; 
v_unused_1661_ = lean_ctor_get(v_x_1607_, 3);
lean_dec(v_unused_1661_);
v_unused_1662_ = lean_ctor_get(v_x_1607_, 2);
lean_dec(v_unused_1662_);
v_unused_1663_ = lean_ctor_get(v_x_1607_, 1);
lean_dec(v_unused_1663_);
v_unused_1664_ = lean_ctor_get(v_x_1607_, 0);
lean_dec(v_unused_1664_);
v___x_1627_ = v_x_1607_;
v_isShared_1628_ = v_isSharedCheck_1660_;
goto v_resetjp_1626_;
}
else
{
lean_dec(v_x_1607_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1660_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
if (v_color_1608_ == 0)
{
lean_object* v___x_1630_; uint8_t v_isShared_1631_; uint8_t v_isSharedCheck_1651_; 
lean_inc(v_rchild_1612_);
lean_inc(v_val_1611_);
lean_inc(v_key_1610_);
lean_inc(v_lchild_1609_);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_x_1606_);
if (v_isSharedCheck_1651_ == 0)
{
lean_object* v_unused_1652_; lean_object* v_unused_1653_; lean_object* v_unused_1654_; lean_object* v_unused_1655_; 
v_unused_1652_ = lean_ctor_get(v_x_1606_, 3);
lean_dec(v_unused_1652_);
v_unused_1653_ = lean_ctor_get(v_x_1606_, 2);
lean_dec(v_unused_1653_);
v_unused_1654_ = lean_ctor_get(v_x_1606_, 1);
lean_dec(v_unused_1654_);
v_unused_1655_ = lean_ctor_get(v_x_1606_, 0);
lean_dec(v_unused_1655_);
v___x_1630_ = v_x_1606_;
v_isShared_1631_ = v_isSharedCheck_1651_;
goto v_resetjp_1629_;
}
else
{
lean_dec(v_x_1606_);
v___x_1630_ = lean_box(0);
v_isShared_1631_ = v_isSharedCheck_1651_;
goto v_resetjp_1629_;
}
v_resetjp_1629_:
{
lean_object* v___x_1632_; 
v___x_1632_ = l_Lean_RBNode_appendTrees___redArg(v_rchild_1612_, v_lchild_1614_);
if (lean_obj_tag(v___x_1632_) == 0)
{
lean_del_object(v___x_1630_);
lean_del_object(v___x_1627_);
v_bc_1623_ = v___x_1632_;
goto v___jp_1622_;
}
else
{
uint8_t v_color_1633_; 
v_color_1633_ = lean_ctor_get_uint8(v___x_1632_, sizeof(void*)*4);
if (v_color_1633_ == 0)
{
lean_object* v_lchild_1634_; lean_object* v_key_1635_; lean_object* v_val_1636_; lean_object* v_rchild_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1650_; 
v_lchild_1634_ = lean_ctor_get(v___x_1632_, 0);
v_key_1635_ = lean_ctor_get(v___x_1632_, 1);
v_val_1636_ = lean_ctor_get(v___x_1632_, 2);
v_rchild_1637_ = lean_ctor_get(v___x_1632_, 3);
v_isSharedCheck_1650_ = !lean_is_exclusive(v___x_1632_);
if (v_isSharedCheck_1650_ == 0)
{
v___x_1639_ = v___x_1632_;
v_isShared_1640_ = v_isSharedCheck_1650_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_rchild_1637_);
lean_inc(v_val_1636_);
lean_inc(v_key_1635_);
lean_inc(v_lchild_1634_);
lean_dec(v___x_1632_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1650_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v___x_1642_; 
if (v_isShared_1640_ == 0)
{
lean_ctor_set(v___x_1639_, 3, v_lchild_1634_);
lean_ctor_set(v___x_1639_, 2, v_val_1611_);
lean_ctor_set(v___x_1639_, 1, v_key_1610_);
lean_ctor_set(v___x_1639_, 0, v_lchild_1609_);
v___x_1642_ = v___x_1639_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v_lchild_1609_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v_key_1610_);
lean_ctor_set(v_reuseFailAlloc_1649_, 2, v_val_1611_);
lean_ctor_set(v_reuseFailAlloc_1649_, 3, v_lchild_1634_);
lean_ctor_set_uint8(v_reuseFailAlloc_1649_, sizeof(void*)*4, v_color_1633_);
v___x_1642_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
lean_object* v___x_1644_; 
if (v_isShared_1628_ == 0)
{
lean_ctor_set(v___x_1627_, 0, v_rchild_1637_);
v___x_1644_ = v___x_1627_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v_rchild_1637_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_key_1615_);
lean_ctor_set(v_reuseFailAlloc_1648_, 2, v_val_1616_);
lean_ctor_set(v_reuseFailAlloc_1648_, 3, v_rchild_1617_);
v___x_1644_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
lean_object* v___x_1646_; 
lean_ctor_set_uint8(v___x_1644_, sizeof(void*)*4, v_color_1633_);
if (v_isShared_1631_ == 0)
{
lean_ctor_set(v___x_1630_, 3, v___x_1644_);
lean_ctor_set(v___x_1630_, 2, v_val_1636_);
lean_ctor_set(v___x_1630_, 1, v_key_1635_);
lean_ctor_set(v___x_1630_, 0, v___x_1642_);
v___x_1646_ = v___x_1630_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1647_, 1, v_key_1635_);
lean_ctor_set(v_reuseFailAlloc_1647_, 2, v_val_1636_);
lean_ctor_set(v_reuseFailAlloc_1647_, 3, v___x_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
lean_ctor_set_uint8(v___x_1646_, sizeof(void*)*4, v_color_1633_);
return v___x_1646_;
}
}
}
}
}
else
{
lean_del_object(v___x_1630_);
lean_del_object(v___x_1627_);
v_bc_1623_ = v___x_1632_;
goto v___jp_1622_;
}
}
}
}
else
{
lean_object* v___x_1656_; lean_object* v___x_1658_; 
v___x_1656_ = l_Lean_RBNode_appendTrees___redArg(v_x_1606_, v_lchild_1614_);
if (v_isShared_1628_ == 0)
{
lean_ctor_set(v___x_1627_, 0, v___x_1656_);
v___x_1658_ = v___x_1627_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v___x_1656_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_key_1615_);
lean_ctor_set(v_reuseFailAlloc_1659_, 2, v_val_1616_);
lean_ctor_set(v_reuseFailAlloc_1659_, 3, v_rchild_1617_);
lean_ctor_set_uint8(v_reuseFailAlloc_1659_, sizeof(void*)*4, v_color_1613_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
}
}
else
{
lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1699_; 
lean_inc(v_rchild_1612_);
lean_inc(v_val_1611_);
lean_inc(v_key_1610_);
lean_inc(v_lchild_1609_);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_x_1606_);
if (v_isSharedCheck_1699_ == 0)
{
lean_object* v_unused_1700_; lean_object* v_unused_1701_; lean_object* v_unused_1702_; lean_object* v_unused_1703_; 
v_unused_1700_ = lean_ctor_get(v_x_1606_, 3);
lean_dec(v_unused_1700_);
v_unused_1701_ = lean_ctor_get(v_x_1606_, 2);
lean_dec(v_unused_1701_);
v_unused_1702_ = lean_ctor_get(v_x_1606_, 1);
lean_dec(v_unused_1702_);
v_unused_1703_ = lean_ctor_get(v_x_1606_, 0);
lean_dec(v_unused_1703_);
v___x_1666_ = v_x_1606_;
v_isShared_1667_ = v_isSharedCheck_1699_;
goto v_resetjp_1665_;
}
else
{
lean_dec(v_x_1606_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1699_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
if (v_color_1608_ == 0)
{
lean_object* v___x_1668_; lean_object* v___x_1670_; 
v___x_1668_ = l_Lean_RBNode_appendTrees___redArg(v_rchild_1612_, v_x_1607_);
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 3, v___x_1668_);
v___x_1670_ = v___x_1666_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v_lchild_1609_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_key_1610_);
lean_ctor_set(v_reuseFailAlloc_1671_, 2, v_val_1611_);
lean_ctor_set(v_reuseFailAlloc_1671_, 3, v___x_1668_);
lean_ctor_set_uint8(v_reuseFailAlloc_1671_, sizeof(void*)*4, v_color_1608_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
else
{
lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1694_; 
lean_inc(v_rchild_1617_);
lean_inc(v_val_1616_);
lean_inc(v_key_1615_);
lean_inc(v_lchild_1614_);
v_isSharedCheck_1694_ = !lean_is_exclusive(v_x_1607_);
if (v_isSharedCheck_1694_ == 0)
{
lean_object* v_unused_1695_; lean_object* v_unused_1696_; lean_object* v_unused_1697_; lean_object* v_unused_1698_; 
v_unused_1695_ = lean_ctor_get(v_x_1607_, 3);
lean_dec(v_unused_1695_);
v_unused_1696_ = lean_ctor_get(v_x_1607_, 2);
lean_dec(v_unused_1696_);
v_unused_1697_ = lean_ctor_get(v_x_1607_, 1);
lean_dec(v_unused_1697_);
v_unused_1698_ = lean_ctor_get(v_x_1607_, 0);
lean_dec(v_unused_1698_);
v___x_1673_ = v_x_1607_;
v_isShared_1674_ = v_isSharedCheck_1694_;
goto v_resetjp_1672_;
}
else
{
lean_dec(v_x_1607_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1694_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1675_; 
v___x_1675_ = l_Lean_RBNode_appendTrees___redArg(v_rchild_1612_, v_lchild_1614_);
if (lean_obj_tag(v___x_1675_) == 0)
{
lean_del_object(v___x_1673_);
lean_del_object(v___x_1666_);
v_bc_1619_ = v___x_1675_;
goto v___jp_1618_;
}
else
{
uint8_t v_color_1676_; 
v_color_1676_ = lean_ctor_get_uint8(v___x_1675_, sizeof(void*)*4);
if (v_color_1676_ == 0)
{
lean_object* v_lchild_1677_; lean_object* v_key_1678_; lean_object* v_val_1679_; lean_object* v_rchild_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1693_; 
v_lchild_1677_ = lean_ctor_get(v___x_1675_, 0);
v_key_1678_ = lean_ctor_get(v___x_1675_, 1);
v_val_1679_ = lean_ctor_get(v___x_1675_, 2);
v_rchild_1680_ = lean_ctor_get(v___x_1675_, 3);
v_isSharedCheck_1693_ = !lean_is_exclusive(v___x_1675_);
if (v_isSharedCheck_1693_ == 0)
{
v___x_1682_ = v___x_1675_;
v_isShared_1683_ = v_isSharedCheck_1693_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_rchild_1680_);
lean_inc(v_val_1679_);
lean_inc(v_key_1678_);
lean_inc(v_lchild_1677_);
lean_dec(v___x_1675_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1693_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___x_1685_; 
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 3, v_lchild_1677_);
lean_ctor_set(v___x_1682_, 2, v_val_1611_);
lean_ctor_set(v___x_1682_, 1, v_key_1610_);
lean_ctor_set(v___x_1682_, 0, v_lchild_1609_);
v___x_1685_ = v___x_1682_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v_lchild_1609_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v_key_1610_);
lean_ctor_set(v_reuseFailAlloc_1692_, 2, v_val_1611_);
lean_ctor_set(v_reuseFailAlloc_1692_, 3, v_lchild_1677_);
v___x_1685_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
lean_object* v___x_1687_; 
lean_ctor_set_uint8(v___x_1685_, sizeof(void*)*4, v_color_1608_);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 0, v_rchild_1680_);
v___x_1687_ = v___x_1673_;
goto v_reusejp_1686_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v_rchild_1680_);
lean_ctor_set(v_reuseFailAlloc_1691_, 1, v_key_1615_);
lean_ctor_set(v_reuseFailAlloc_1691_, 2, v_val_1616_);
lean_ctor_set(v_reuseFailAlloc_1691_, 3, v_rchild_1617_);
v___x_1687_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1686_;
}
v_reusejp_1686_:
{
lean_object* v___x_1689_; 
lean_ctor_set_uint8(v___x_1687_, sizeof(void*)*4, v_color_1608_);
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 3, v___x_1687_);
lean_ctor_set(v___x_1666_, 2, v_val_1679_);
lean_ctor_set(v___x_1666_, 1, v_key_1678_);
lean_ctor_set(v___x_1666_, 0, v___x_1685_);
v___x_1689_ = v___x_1666_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1690_; 
v_reuseFailAlloc_1690_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1690_, 0, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1690_, 1, v_key_1678_);
lean_ctor_set(v_reuseFailAlloc_1690_, 2, v_val_1679_);
lean_ctor_set(v_reuseFailAlloc_1690_, 3, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1690_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_ctor_set_uint8(v___x_1689_, sizeof(void*)*4, v_color_1676_);
return v___x_1689_;
}
}
}
}
}
else
{
lean_del_object(v___x_1673_);
lean_del_object(v___x_1666_);
v_bc_1619_ = v___x_1675_;
goto v___jp_1618_;
}
}
}
}
}
}
v___jp_1618_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1620_, 0, v_bc_1619_);
lean_ctor_set(v___x_1620_, 1, v_key_1615_);
lean_ctor_set(v___x_1620_, 2, v_val_1616_);
lean_ctor_set(v___x_1620_, 3, v_rchild_1617_);
lean_ctor_set_uint8(v___x_1620_, sizeof(void*)*4, v_color_1608_);
v___x_1621_ = l_Lean_RBNode_balLeft___redArg(v_lchild_1609_, v_key_1610_, v_val_1611_, v___x_1620_);
return v___x_1621_;
}
v___jp_1622_:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1624_, 0, v_bc_1623_);
lean_ctor_set(v___x_1624_, 1, v_key_1615_);
lean_ctor_set(v___x_1624_, 2, v_val_1616_);
lean_ctor_set(v___x_1624_, 3, v_rchild_1617_);
lean_ctor_set_uint8(v___x_1624_, sizeof(void*)*4, v_color_1608_);
v___x_1625_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1625_, 0, v_lchild_1609_);
lean_ctor_set(v___x_1625_, 1, v_key_1610_);
lean_ctor_set(v___x_1625_, 2, v_val_1611_);
lean_ctor_set(v___x_1625_, 3, v___x_1624_);
lean_ctor_set_uint8(v___x_1625_, sizeof(void*)*4, v_color_1608_);
return v___x_1625_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_appendTrees(lean_object* v_00_u03b1_1704_, lean_object* v_00_u03b2_1705_, lean_object* v_x_1706_, lean_object* v_x_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Lean_RBNode_appendTrees___redArg(v_x_1706_, v_x_1707_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_appendTrees_match__1_splitter___redArg(lean_object* v_x_1709_, lean_object* v_x_1710_, lean_object* v_h__1_1711_, lean_object* v_h__2_1712_, lean_object* v_h__3_1713_, lean_object* v_h__4_1714_, lean_object* v_h__5_1715_, lean_object* v_h__6_1716_){
_start:
{
if (lean_obj_tag(v_x_1709_) == 0)
{
lean_object* v___x_1717_; 
lean_dec(v_h__6_1716_);
lean_dec(v_h__5_1715_);
lean_dec(v_h__4_1714_);
lean_dec(v_h__3_1713_);
lean_dec(v_h__2_1712_);
v___x_1717_ = lean_apply_1(v_h__1_1711_, v_x_1710_);
return v___x_1717_;
}
else
{
lean_dec(v_h__1_1711_);
if (lean_obj_tag(v_x_1710_) == 0)
{
lean_object* v___x_1718_; 
lean_dec(v_h__6_1716_);
lean_dec(v_h__5_1715_);
lean_dec(v_h__4_1714_);
lean_dec(v_h__3_1713_);
v___x_1718_ = lean_apply_2(v_h__2_1712_, v_x_1709_, lean_box(0));
return v___x_1718_;
}
else
{
uint8_t v_color_1719_; 
lean_dec(v_h__2_1712_);
v_color_1719_ = lean_ctor_get_uint8(v_x_1710_, sizeof(void*)*4);
if (v_color_1719_ == 0)
{
uint8_t v_color_1720_; 
lean_dec(v_h__6_1716_);
lean_dec(v_h__4_1714_);
v_color_1720_ = lean_ctor_get_uint8(v_x_1709_, sizeof(void*)*4);
if (v_color_1720_ == 0)
{
lean_object* v_lchild_1721_; lean_object* v_key_1722_; lean_object* v_val_1723_; lean_object* v_rchild_1724_; lean_object* v_lchild_1725_; lean_object* v_key_1726_; lean_object* v_val_1727_; lean_object* v_rchild_1728_; lean_object* v___x_1729_; 
lean_dec(v_h__5_1715_);
v_lchild_1721_ = lean_ctor_get(v_x_1709_, 0);
lean_inc(v_lchild_1721_);
v_key_1722_ = lean_ctor_get(v_x_1709_, 1);
lean_inc(v_key_1722_);
v_val_1723_ = lean_ctor_get(v_x_1709_, 2);
lean_inc(v_val_1723_);
v_rchild_1724_ = lean_ctor_get(v_x_1709_, 3);
lean_inc(v_rchild_1724_);
lean_dec_ref_known(v_x_1709_, 4);
v_lchild_1725_ = lean_ctor_get(v_x_1710_, 0);
lean_inc(v_lchild_1725_);
v_key_1726_ = lean_ctor_get(v_x_1710_, 1);
lean_inc(v_key_1726_);
v_val_1727_ = lean_ctor_get(v_x_1710_, 2);
lean_inc(v_val_1727_);
v_rchild_1728_ = lean_ctor_get(v_x_1710_, 3);
lean_inc(v_rchild_1728_);
lean_dec_ref_known(v_x_1710_, 4);
v___x_1729_ = lean_apply_8(v_h__3_1713_, v_lchild_1721_, v_key_1722_, v_val_1723_, v_rchild_1724_, v_lchild_1725_, v_key_1726_, v_val_1727_, v_rchild_1728_);
return v___x_1729_;
}
else
{
lean_object* v_lchild_1730_; lean_object* v_key_1731_; lean_object* v_val_1732_; lean_object* v_rchild_1733_; lean_object* v___x_1734_; 
lean_dec(v_h__3_1713_);
v_lchild_1730_ = lean_ctor_get(v_x_1710_, 0);
lean_inc(v_lchild_1730_);
v_key_1731_ = lean_ctor_get(v_x_1710_, 1);
lean_inc(v_key_1731_);
v_val_1732_ = lean_ctor_get(v_x_1710_, 2);
lean_inc(v_val_1732_);
v_rchild_1733_ = lean_ctor_get(v_x_1710_, 3);
lean_inc(v_rchild_1733_);
lean_dec_ref_known(v_x_1710_, 4);
v___x_1734_ = lean_apply_7(v_h__5_1715_, v_x_1709_, v_lchild_1730_, v_key_1731_, v_val_1732_, v_rchild_1733_, lean_box(0), lean_box(0));
return v___x_1734_;
}
}
else
{
uint8_t v_color_1735_; 
lean_dec(v_h__5_1715_);
lean_dec(v_h__3_1713_);
v_color_1735_ = lean_ctor_get_uint8(v_x_1709_, sizeof(void*)*4);
if (v_color_1735_ == 0)
{
lean_object* v_lchild_1736_; lean_object* v_key_1737_; lean_object* v_val_1738_; lean_object* v_rchild_1739_; lean_object* v___x_1740_; 
lean_dec(v_h__4_1714_);
v_lchild_1736_ = lean_ctor_get(v_x_1709_, 0);
lean_inc(v_lchild_1736_);
v_key_1737_ = lean_ctor_get(v_x_1709_, 1);
lean_inc(v_key_1737_);
v_val_1738_ = lean_ctor_get(v_x_1709_, 2);
lean_inc(v_val_1738_);
v_rchild_1739_ = lean_ctor_get(v_x_1709_, 3);
lean_inc(v_rchild_1739_);
lean_dec_ref_known(v_x_1709_, 4);
v___x_1740_ = lean_apply_7(v_h__6_1716_, v_lchild_1736_, v_key_1737_, v_val_1738_, v_rchild_1739_, v_x_1710_, lean_box(0), lean_box(0));
return v___x_1740_;
}
else
{
lean_object* v_lchild_1741_; lean_object* v_key_1742_; lean_object* v_val_1743_; lean_object* v_rchild_1744_; lean_object* v_lchild_1745_; lean_object* v_key_1746_; lean_object* v_val_1747_; lean_object* v_rchild_1748_; lean_object* v___x_1749_; 
lean_dec(v_h__6_1716_);
v_lchild_1741_ = lean_ctor_get(v_x_1709_, 0);
lean_inc(v_lchild_1741_);
v_key_1742_ = lean_ctor_get(v_x_1709_, 1);
lean_inc(v_key_1742_);
v_val_1743_ = lean_ctor_get(v_x_1709_, 2);
lean_inc(v_val_1743_);
v_rchild_1744_ = lean_ctor_get(v_x_1709_, 3);
lean_inc(v_rchild_1744_);
lean_dec_ref_known(v_x_1709_, 4);
v_lchild_1745_ = lean_ctor_get(v_x_1710_, 0);
lean_inc(v_lchild_1745_);
v_key_1746_ = lean_ctor_get(v_x_1710_, 1);
lean_inc(v_key_1746_);
v_val_1747_ = lean_ctor_get(v_x_1710_, 2);
lean_inc(v_val_1747_);
v_rchild_1748_ = lean_ctor_get(v_x_1710_, 3);
lean_inc(v_rchild_1748_);
lean_dec_ref_known(v_x_1710_, 4);
v___x_1749_ = lean_apply_8(v_h__4_1714_, v_lchild_1741_, v_key_1742_, v_val_1743_, v_rchild_1744_, v_lchild_1745_, v_key_1746_, v_val_1747_, v_rchild_1748_);
return v___x_1749_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_appendTrees_match__1_splitter(lean_object* v_00_u03b1_1750_, lean_object* v_00_u03b2_1751_, lean_object* v_motive_1752_, lean_object* v_x_1753_, lean_object* v_x_1754_, lean_object* v_h__1_1755_, lean_object* v_h__2_1756_, lean_object* v_h__3_1757_, lean_object* v_h__4_1758_, lean_object* v_h__5_1759_, lean_object* v_h__6_1760_){
_start:
{
if (lean_obj_tag(v_x_1753_) == 0)
{
lean_object* v___x_1761_; 
lean_dec(v_h__6_1760_);
lean_dec(v_h__5_1759_);
lean_dec(v_h__4_1758_);
lean_dec(v_h__3_1757_);
lean_dec(v_h__2_1756_);
v___x_1761_ = lean_apply_1(v_h__1_1755_, v_x_1754_);
return v___x_1761_;
}
else
{
lean_dec(v_h__1_1755_);
if (lean_obj_tag(v_x_1754_) == 0)
{
lean_object* v___x_1762_; 
lean_dec(v_h__6_1760_);
lean_dec(v_h__5_1759_);
lean_dec(v_h__4_1758_);
lean_dec(v_h__3_1757_);
v___x_1762_ = lean_apply_2(v_h__2_1756_, v_x_1753_, lean_box(0));
return v___x_1762_;
}
else
{
uint8_t v_color_1763_; 
lean_dec(v_h__2_1756_);
v_color_1763_ = lean_ctor_get_uint8(v_x_1754_, sizeof(void*)*4);
if (v_color_1763_ == 0)
{
uint8_t v_color_1764_; 
lean_dec(v_h__6_1760_);
lean_dec(v_h__4_1758_);
v_color_1764_ = lean_ctor_get_uint8(v_x_1753_, sizeof(void*)*4);
if (v_color_1764_ == 0)
{
lean_object* v_lchild_1765_; lean_object* v_key_1766_; lean_object* v_val_1767_; lean_object* v_rchild_1768_; lean_object* v_lchild_1769_; lean_object* v_key_1770_; lean_object* v_val_1771_; lean_object* v_rchild_1772_; lean_object* v___x_1773_; 
lean_dec(v_h__5_1759_);
v_lchild_1765_ = lean_ctor_get(v_x_1753_, 0);
lean_inc(v_lchild_1765_);
v_key_1766_ = lean_ctor_get(v_x_1753_, 1);
lean_inc(v_key_1766_);
v_val_1767_ = lean_ctor_get(v_x_1753_, 2);
lean_inc(v_val_1767_);
v_rchild_1768_ = lean_ctor_get(v_x_1753_, 3);
lean_inc(v_rchild_1768_);
lean_dec_ref_known(v_x_1753_, 4);
v_lchild_1769_ = lean_ctor_get(v_x_1754_, 0);
lean_inc(v_lchild_1769_);
v_key_1770_ = lean_ctor_get(v_x_1754_, 1);
lean_inc(v_key_1770_);
v_val_1771_ = lean_ctor_get(v_x_1754_, 2);
lean_inc(v_val_1771_);
v_rchild_1772_ = lean_ctor_get(v_x_1754_, 3);
lean_inc(v_rchild_1772_);
lean_dec_ref_known(v_x_1754_, 4);
v___x_1773_ = lean_apply_8(v_h__3_1757_, v_lchild_1765_, v_key_1766_, v_val_1767_, v_rchild_1768_, v_lchild_1769_, v_key_1770_, v_val_1771_, v_rchild_1772_);
return v___x_1773_;
}
else
{
lean_object* v_lchild_1774_; lean_object* v_key_1775_; lean_object* v_val_1776_; lean_object* v_rchild_1777_; lean_object* v___x_1778_; 
lean_dec(v_h__3_1757_);
v_lchild_1774_ = lean_ctor_get(v_x_1754_, 0);
lean_inc(v_lchild_1774_);
v_key_1775_ = lean_ctor_get(v_x_1754_, 1);
lean_inc(v_key_1775_);
v_val_1776_ = lean_ctor_get(v_x_1754_, 2);
lean_inc(v_val_1776_);
v_rchild_1777_ = lean_ctor_get(v_x_1754_, 3);
lean_inc(v_rchild_1777_);
lean_dec_ref_known(v_x_1754_, 4);
v___x_1778_ = lean_apply_7(v_h__5_1759_, v_x_1753_, v_lchild_1774_, v_key_1775_, v_val_1776_, v_rchild_1777_, lean_box(0), lean_box(0));
return v___x_1778_;
}
}
else
{
uint8_t v_color_1779_; 
lean_dec(v_h__5_1759_);
lean_dec(v_h__3_1757_);
v_color_1779_ = lean_ctor_get_uint8(v_x_1753_, sizeof(void*)*4);
if (v_color_1779_ == 0)
{
lean_object* v_lchild_1780_; lean_object* v_key_1781_; lean_object* v_val_1782_; lean_object* v_rchild_1783_; lean_object* v___x_1784_; 
lean_dec(v_h__4_1758_);
v_lchild_1780_ = lean_ctor_get(v_x_1753_, 0);
lean_inc(v_lchild_1780_);
v_key_1781_ = lean_ctor_get(v_x_1753_, 1);
lean_inc(v_key_1781_);
v_val_1782_ = lean_ctor_get(v_x_1753_, 2);
lean_inc(v_val_1782_);
v_rchild_1783_ = lean_ctor_get(v_x_1753_, 3);
lean_inc(v_rchild_1783_);
lean_dec_ref_known(v_x_1753_, 4);
v___x_1784_ = lean_apply_7(v_h__6_1760_, v_lchild_1780_, v_key_1781_, v_val_1782_, v_rchild_1783_, v_x_1754_, lean_box(0), lean_box(0));
return v___x_1784_;
}
else
{
lean_object* v_lchild_1785_; lean_object* v_key_1786_; lean_object* v_val_1787_; lean_object* v_rchild_1788_; lean_object* v_lchild_1789_; lean_object* v_key_1790_; lean_object* v_val_1791_; lean_object* v_rchild_1792_; lean_object* v___x_1793_; 
lean_dec(v_h__6_1760_);
v_lchild_1785_ = lean_ctor_get(v_x_1753_, 0);
lean_inc(v_lchild_1785_);
v_key_1786_ = lean_ctor_get(v_x_1753_, 1);
lean_inc(v_key_1786_);
v_val_1787_ = lean_ctor_get(v_x_1753_, 2);
lean_inc(v_val_1787_);
v_rchild_1788_ = lean_ctor_get(v_x_1753_, 3);
lean_inc(v_rchild_1788_);
lean_dec_ref_known(v_x_1753_, 4);
v_lchild_1789_ = lean_ctor_get(v_x_1754_, 0);
lean_inc(v_lchild_1789_);
v_key_1790_ = lean_ctor_get(v_x_1754_, 1);
lean_inc(v_key_1790_);
v_val_1791_ = lean_ctor_get(v_x_1754_, 2);
lean_inc(v_val_1791_);
v_rchild_1792_ = lean_ctor_get(v_x_1754_, 3);
lean_inc(v_rchild_1792_);
lean_dec_ref_known(v_x_1754_, 4);
v___x_1793_ = lean_apply_8(v_h__4_1758_, v_lchild_1785_, v_key_1786_, v_val_1787_, v_rchild_1788_, v_lchild_1789_, v_key_1790_, v_val_1791_, v_rchild_1792_);
return v___x_1793_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_isRed_match__1_splitter___redArg(lean_object* v_x_1794_, lean_object* v_h__1_1795_, lean_object* v_h__2_1796_){
_start:
{
if (lean_obj_tag(v_x_1794_) == 0)
{
lean_object* v___x_1797_; 
lean_dec(v_h__1_1795_);
v___x_1797_ = lean_apply_2(v_h__2_1796_, v_x_1794_, lean_box(0));
return v___x_1797_;
}
else
{
uint8_t v_color_1798_; 
v_color_1798_ = lean_ctor_get_uint8(v_x_1794_, sizeof(void*)*4);
if (v_color_1798_ == 0)
{
lean_object* v_lchild_1799_; lean_object* v_key_1800_; lean_object* v_val_1801_; lean_object* v_rchild_1802_; lean_object* v___x_1803_; 
lean_dec(v_h__2_1796_);
v_lchild_1799_ = lean_ctor_get(v_x_1794_, 0);
lean_inc(v_lchild_1799_);
v_key_1800_ = lean_ctor_get(v_x_1794_, 1);
lean_inc(v_key_1800_);
v_val_1801_ = lean_ctor_get(v_x_1794_, 2);
lean_inc(v_val_1801_);
v_rchild_1802_ = lean_ctor_get(v_x_1794_, 3);
lean_inc(v_rchild_1802_);
lean_dec_ref_known(v_x_1794_, 4);
v___x_1803_ = lean_apply_4(v_h__1_1795_, v_lchild_1799_, v_key_1800_, v_val_1801_, v_rchild_1802_);
return v___x_1803_;
}
else
{
lean_object* v___x_1804_; 
lean_dec(v_h__1_1795_);
v___x_1804_ = lean_apply_2(v_h__2_1796_, v_x_1794_, lean_box(0));
return v___x_1804_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_isRed_match__1_splitter(lean_object* v_00_u03b1_1805_, lean_object* v_00_u03b2_1806_, lean_object* v_motive_1807_, lean_object* v_x_1808_, lean_object* v_h__1_1809_, lean_object* v_h__2_1810_){
_start:
{
if (lean_obj_tag(v_x_1808_) == 0)
{
lean_object* v___x_1811_; 
lean_dec(v_h__1_1809_);
v___x_1811_ = lean_apply_2(v_h__2_1810_, v_x_1808_, lean_box(0));
return v___x_1811_;
}
else
{
uint8_t v_color_1812_; 
v_color_1812_ = lean_ctor_get_uint8(v_x_1808_, sizeof(void*)*4);
if (v_color_1812_ == 0)
{
lean_object* v_lchild_1813_; lean_object* v_key_1814_; lean_object* v_val_1815_; lean_object* v_rchild_1816_; lean_object* v___x_1817_; 
lean_dec(v_h__2_1810_);
v_lchild_1813_ = lean_ctor_get(v_x_1808_, 0);
lean_inc(v_lchild_1813_);
v_key_1814_ = lean_ctor_get(v_x_1808_, 1);
lean_inc(v_key_1814_);
v_val_1815_ = lean_ctor_get(v_x_1808_, 2);
lean_inc(v_val_1815_);
v_rchild_1816_ = lean_ctor_get(v_x_1808_, 3);
lean_inc(v_rchild_1816_);
lean_dec_ref_known(v_x_1808_, 4);
v___x_1817_ = lean_apply_4(v_h__1_1809_, v_lchild_1813_, v_key_1814_, v_val_1815_, v_rchild_1816_);
return v___x_1817_;
}
else
{
lean_object* v___x_1818_; 
lean_dec(v_h__1_1809_);
v___x_1818_ = lean_apply_2(v_h__2_1810_, v_x_1808_, lean_box(0));
return v___x_1818_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_del___redArg(lean_object* v_cmp_1819_, lean_object* v_x_1820_, lean_object* v_x_1821_){
_start:
{
if (lean_obj_tag(v_x_1821_) == 0)
{
lean_dec(v_x_1820_);
lean_dec_ref(v_cmp_1819_);
return v_x_1821_;
}
else
{
lean_object* v_lchild_1822_; lean_object* v_key_1823_; lean_object* v_val_1824_; lean_object* v_rchild_1825_; lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1848_; 
v_lchild_1822_ = lean_ctor_get(v_x_1821_, 0);
v_key_1823_ = lean_ctor_get(v_x_1821_, 1);
v_val_1824_ = lean_ctor_get(v_x_1821_, 2);
v_rchild_1825_ = lean_ctor_get(v_x_1821_, 3);
v_isSharedCheck_1848_ = !lean_is_exclusive(v_x_1821_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1827_ = v_x_1821_;
v_isShared_1828_ = v_isSharedCheck_1848_;
goto v_resetjp_1826_;
}
else
{
lean_inc(v_rchild_1825_);
lean_inc(v_val_1824_);
lean_inc(v_key_1823_);
lean_inc(v_lchild_1822_);
lean_dec(v_x_1821_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1848_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1829_; uint8_t v___x_1830_; 
lean_inc_ref(v_cmp_1819_);
lean_inc(v_key_1823_);
lean_inc(v_x_1820_);
v___x_1829_ = lean_apply_2(v_cmp_1819_, v_x_1820_, v_key_1823_);
v___x_1830_ = lean_unbox(v___x_1829_);
switch(v___x_1830_)
{
case 0:
{
uint8_t v___x_1831_; 
v___x_1831_ = l_Lean_RBNode_isBlack___redArg(v_lchild_1822_);
if (v___x_1831_ == 0)
{
uint8_t v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1835_; 
v___x_1832_ = 0;
v___x_1833_ = l_Lean_RBNode_del___redArg(v_cmp_1819_, v_x_1820_, v_lchild_1822_);
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 0, v___x_1833_);
v___x_1835_ = v___x_1827_;
goto v_reusejp_1834_;
}
else
{
lean_object* v_reuseFailAlloc_1836_; 
v_reuseFailAlloc_1836_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1836_, 0, v___x_1833_);
lean_ctor_set(v_reuseFailAlloc_1836_, 1, v_key_1823_);
lean_ctor_set(v_reuseFailAlloc_1836_, 2, v_val_1824_);
lean_ctor_set(v_reuseFailAlloc_1836_, 3, v_rchild_1825_);
v___x_1835_ = v_reuseFailAlloc_1836_;
goto v_reusejp_1834_;
}
v_reusejp_1834_:
{
lean_ctor_set_uint8(v___x_1835_, sizeof(void*)*4, v___x_1832_);
return v___x_1835_;
}
}
else
{
lean_object* v___x_1837_; lean_object* v___x_1838_; 
lean_del_object(v___x_1827_);
v___x_1837_ = l_Lean_RBNode_del___redArg(v_cmp_1819_, v_x_1820_, v_lchild_1822_);
v___x_1838_ = l_Lean_RBNode_balLeft___redArg(v___x_1837_, v_key_1823_, v_val_1824_, v_rchild_1825_);
return v___x_1838_;
}
}
case 1:
{
lean_object* v___x_1839_; 
lean_del_object(v___x_1827_);
lean_dec(v_val_1824_);
lean_dec(v_key_1823_);
lean_dec(v_x_1820_);
lean_dec_ref(v_cmp_1819_);
v___x_1839_ = l_Lean_RBNode_appendTrees___redArg(v_lchild_1822_, v_rchild_1825_);
return v___x_1839_;
}
default: 
{
uint8_t v___x_1840_; 
v___x_1840_ = l_Lean_RBNode_isBlack___redArg(v_rchild_1825_);
if (v___x_1840_ == 0)
{
uint8_t v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1844_; 
v___x_1841_ = 0;
v___x_1842_ = l_Lean_RBNode_del___redArg(v_cmp_1819_, v_x_1820_, v_rchild_1825_);
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 3, v___x_1842_);
v___x_1844_ = v___x_1827_;
goto v_reusejp_1843_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_lchild_1822_);
lean_ctor_set(v_reuseFailAlloc_1845_, 1, v_key_1823_);
lean_ctor_set(v_reuseFailAlloc_1845_, 2, v_val_1824_);
lean_ctor_set(v_reuseFailAlloc_1845_, 3, v___x_1842_);
v___x_1844_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1843_;
}
v_reusejp_1843_:
{
lean_ctor_set_uint8(v___x_1844_, sizeof(void*)*4, v___x_1841_);
return v___x_1844_;
}
}
else
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
lean_del_object(v___x_1827_);
v___x_1846_ = l_Lean_RBNode_del___redArg(v_cmp_1819_, v_x_1820_, v_rchild_1825_);
v___x_1847_ = l_Lean_RBNode_balRight___redArg(v_lchild_1822_, v_key_1823_, v_val_1824_, v___x_1846_);
return v___x_1847_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_del(lean_object* v_00_u03b1_1849_, lean_object* v_00_u03b2_1850_, lean_object* v_cmp_1851_, lean_object* v_x_1852_, lean_object* v_x_1853_){
_start:
{
lean_object* v___x_1854_; 
v___x_1854_ = l_Lean_RBNode_del___redArg(v_cmp_1851_, v_x_1852_, v_x_1853_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_erase___redArg(lean_object* v_cmp_1855_, lean_object* v_x_1856_, lean_object* v_t_1857_){
_start:
{
lean_object* v_t_1858_; lean_object* v___x_1859_; 
v_t_1858_ = l_Lean_RBNode_del___redArg(v_cmp_1855_, v_x_1856_, v_t_1857_);
v___x_1859_ = l_Lean_RBNode_setBlack___redArg(v_t_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_erase(lean_object* v_00_u03b1_1860_, lean_object* v_00_u03b2_1861_, lean_object* v_cmp_1862_, lean_object* v_x_1863_, lean_object* v_t_1864_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l_Lean_RBNode_erase___redArg(v_cmp_1862_, v_x_1863_, v_t_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore___redArg(lean_object* v_cmp_1866_, lean_object* v_x_1867_, lean_object* v_x_1868_){
_start:
{
if (lean_obj_tag(v_x_1867_) == 0)
{
lean_object* v___x_1869_; 
lean_dec(v_x_1868_);
lean_dec_ref(v_cmp_1866_);
v___x_1869_ = lean_box(0);
return v___x_1869_;
}
else
{
lean_object* v_lchild_1870_; lean_object* v_key_1871_; lean_object* v_val_1872_; lean_object* v_rchild_1873_; lean_object* v___x_1874_; uint8_t v___x_1875_; 
v_lchild_1870_ = lean_ctor_get(v_x_1867_, 0);
lean_inc(v_lchild_1870_);
v_key_1871_ = lean_ctor_get(v_x_1867_, 1);
lean_inc_n(v_key_1871_, 2);
v_val_1872_ = lean_ctor_get(v_x_1867_, 2);
lean_inc(v_val_1872_);
v_rchild_1873_ = lean_ctor_get(v_x_1867_, 3);
lean_inc(v_rchild_1873_);
lean_dec_ref_known(v_x_1867_, 4);
lean_inc_ref(v_cmp_1866_);
lean_inc(v_x_1868_);
v___x_1874_ = lean_apply_2(v_cmp_1866_, v_x_1868_, v_key_1871_);
v___x_1875_ = lean_unbox(v___x_1874_);
switch(v___x_1875_)
{
case 0:
{
lean_dec(v_rchild_1873_);
lean_dec(v_val_1872_);
lean_dec(v_key_1871_);
v_x_1867_ = v_lchild_1870_;
goto _start;
}
case 1:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; 
lean_dec(v_rchild_1873_);
lean_dec(v_lchild_1870_);
lean_dec(v_x_1868_);
lean_dec_ref(v_cmp_1866_);
v___x_1877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1877_, 0, v_key_1871_);
lean_ctor_set(v___x_1877_, 1, v_val_1872_);
v___x_1878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
return v___x_1878_;
}
default: 
{
lean_dec(v_val_1872_);
lean_dec(v_key_1871_);
lean_dec(v_lchild_1870_);
v_x_1867_ = v_rchild_1873_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore(lean_object* v_00_u03b1_1880_, lean_object* v_00_u03b2_1881_, lean_object* v_cmp_1882_, lean_object* v_x_1883_, lean_object* v_x_1884_){
_start:
{
lean_object* v___x_1885_; 
v___x_1885_ = l_Lean_RBNode_findCore___redArg(v_cmp_1882_, v_x_1883_, v_x_1884_);
return v___x_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_find___redArg(lean_object* v_cmp_1886_, lean_object* v_x_1887_, lean_object* v_x_1888_){
_start:
{
if (lean_obj_tag(v_x_1887_) == 0)
{
lean_object* v___x_1889_; 
lean_dec(v_x_1888_);
lean_dec_ref(v_cmp_1886_);
v___x_1889_ = lean_box(0);
return v___x_1889_;
}
else
{
lean_object* v_lchild_1890_; lean_object* v_key_1891_; lean_object* v_val_1892_; lean_object* v_rchild_1893_; lean_object* v___x_1894_; uint8_t v___x_1895_; 
v_lchild_1890_ = lean_ctor_get(v_x_1887_, 0);
lean_inc(v_lchild_1890_);
v_key_1891_ = lean_ctor_get(v_x_1887_, 1);
lean_inc(v_key_1891_);
v_val_1892_ = lean_ctor_get(v_x_1887_, 2);
lean_inc(v_val_1892_);
v_rchild_1893_ = lean_ctor_get(v_x_1887_, 3);
lean_inc(v_rchild_1893_);
lean_dec_ref_known(v_x_1887_, 4);
lean_inc_ref(v_cmp_1886_);
lean_inc(v_x_1888_);
v___x_1894_ = lean_apply_2(v_cmp_1886_, v_x_1888_, v_key_1891_);
v___x_1895_ = lean_unbox(v___x_1894_);
switch(v___x_1895_)
{
case 0:
{
lean_dec(v_rchild_1893_);
lean_dec(v_val_1892_);
v_x_1887_ = v_lchild_1890_;
goto _start;
}
case 1:
{
lean_object* v___x_1897_; 
lean_dec(v_rchild_1893_);
lean_dec(v_lchild_1890_);
lean_dec(v_x_1888_);
lean_dec_ref(v_cmp_1886_);
v___x_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1897_, 0, v_val_1892_);
return v___x_1897_;
}
default: 
{
lean_dec(v_val_1892_);
lean_dec(v_lchild_1890_);
v_x_1887_ = v_rchild_1893_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_find(lean_object* v_00_u03b1_1899_, lean_object* v_cmp_1900_, lean_object* v_00_u03b2_1901_, lean_object* v_x_1902_, lean_object* v_x_1903_){
_start:
{
lean_object* v___x_1904_; 
v___x_1904_ = l_Lean_RBNode_find___redArg(v_cmp_1900_, v_x_1902_, v_x_1903_);
return v___x_1904_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_lowerBound___redArg(lean_object* v_cmp_1905_, lean_object* v_x_1906_, lean_object* v_x_1907_, lean_object* v_x_1908_){
_start:
{
if (lean_obj_tag(v_x_1906_) == 0)
{
lean_dec(v_x_1907_);
lean_dec_ref(v_cmp_1905_);
return v_x_1908_;
}
else
{
lean_object* v_lchild_1909_; lean_object* v_key_1910_; lean_object* v_val_1911_; lean_object* v_rchild_1912_; lean_object* v___x_1913_; uint8_t v___x_1914_; 
v_lchild_1909_ = lean_ctor_get(v_x_1906_, 0);
lean_inc(v_lchild_1909_);
v_key_1910_ = lean_ctor_get(v_x_1906_, 1);
lean_inc_n(v_key_1910_, 2);
v_val_1911_ = lean_ctor_get(v_x_1906_, 2);
lean_inc(v_val_1911_);
v_rchild_1912_ = lean_ctor_get(v_x_1906_, 3);
lean_inc(v_rchild_1912_);
lean_dec_ref_known(v_x_1906_, 4);
lean_inc_ref(v_cmp_1905_);
lean_inc(v_x_1907_);
v___x_1913_ = lean_apply_2(v_cmp_1905_, v_x_1907_, v_key_1910_);
v___x_1914_ = lean_unbox(v___x_1913_);
switch(v___x_1914_)
{
case 0:
{
lean_dec(v_rchild_1912_);
lean_dec(v_val_1911_);
lean_dec(v_key_1910_);
v_x_1906_ = v_lchild_1909_;
goto _start;
}
case 1:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; 
lean_dec(v_rchild_1912_);
lean_dec(v_lchild_1909_);
lean_dec(v_x_1908_);
lean_dec(v_x_1907_);
lean_dec_ref(v_cmp_1905_);
v___x_1916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1916_, 0, v_key_1910_);
lean_ctor_set(v___x_1916_, 1, v_val_1911_);
v___x_1917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1916_);
return v___x_1917_;
}
default: 
{
lean_object* v___x_1918_; lean_object* v___x_1919_; 
lean_dec(v_lchild_1909_);
lean_dec(v_x_1908_);
v___x_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1918_, 0, v_key_1910_);
lean_ctor_set(v___x_1918_, 1, v_val_1911_);
v___x_1919_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1918_);
v_x_1906_ = v_rchild_1912_;
v_x_1908_ = v___x_1919_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_lowerBound(lean_object* v_00_u03b1_1921_, lean_object* v_00_u03b2_1922_, lean_object* v_cmp_1923_, lean_object* v_x_1924_, lean_object* v_x_1925_, lean_object* v_x_1926_){
_start:
{
lean_object* v___x_1927_; 
v___x_1927_ = l_Lean_RBNode_lowerBound___redArg(v_cmp_1923_, v_x_1924_, v_x_1925_, v_x_1926_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__3(uint8_t v_color_1928_, lean_object* v_key_1929_, lean_object* v_x1_1930_, lean_object* v_x2_1931_, lean_object* v_x3_1932_){
_start:
{
lean_object* v___x_1933_; 
v___x_1933_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_1933_, 0, v_x1_1930_);
lean_ctor_set(v___x_1933_, 1, v_key_1929_);
lean_ctor_set(v___x_1933_, 2, v_x2_1931_);
lean_ctor_set(v___x_1933_, 3, v_x3_1932_);
lean_ctor_set_uint8(v___x_1933_, sizeof(void*)*4, v_color_1928_);
return v___x_1933_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__3___boxed(lean_object* v_color_1934_, lean_object* v_key_1935_, lean_object* v_x1_1936_, lean_object* v_x2_1937_, lean_object* v_x3_1938_){
_start:
{
uint8_t v_color_88__boxed_1939_; lean_object* v_res_1940_; 
v_color_88__boxed_1939_ = lean_unbox(v_color_1934_);
v_res_1940_ = l_Lean_RBNode_mapM___redArg___lam__3(v_color_88__boxed_1939_, v_key_1935_, v_x1_1936_, v_x2_1937_, v_x3_1938_);
return v_res_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__1(lean_object* v_f_1941_, lean_object* v_key_1942_, lean_object* v_val_1943_, lean_object* v_x_1944_){
_start:
{
lean_object* v___x_1945_; 
v___x_1945_ = lean_apply_2(v_f_1941_, v_key_1942_, v_val_1943_);
return v___x_1945_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__2(lean_object* v_inst_1946_, lean_object* v_f_1947_, lean_object* v_lchild_1948_, lean_object* v_x_1949_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = l_Lean_RBNode_mapM___redArg(v_inst_1946_, v_f_1947_, v_lchild_1948_);
return v___x_1950_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg(lean_object* v_inst_1951_, lean_object* v_f_1952_, lean_object* v_x_1953_){
_start:
{
if (lean_obj_tag(v_x_1953_) == 0)
{
lean_object* v_toPure_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; 
lean_dec(v_f_1952_);
v_toPure_1954_ = lean_ctor_get(v_inst_1951_, 1);
lean_inc(v_toPure_1954_);
lean_dec_ref(v_inst_1951_);
v___x_1955_ = lean_box(0);
v___x_1956_ = lean_apply_2(v_toPure_1954_, lean_box(0), v___x_1955_);
return v___x_1956_;
}
else
{
lean_object* v_toPure_1957_; lean_object* v_toSeq_1958_; uint8_t v_color_1959_; lean_object* v_lchild_1960_; lean_object* v_key_1961_; lean_object* v_val_1962_; lean_object* v_rchild_1963_; lean_object* v___f_1964_; lean_object* v___f_1965_; lean_object* v___f_1966_; lean_object* v___x_1967_; lean_object* v___f_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v_toPure_1957_ = lean_ctor_get(v_inst_1951_, 1);
lean_inc(v_toPure_1957_);
v_toSeq_1958_ = lean_ctor_get(v_inst_1951_, 2);
lean_inc_n(v_toSeq_1958_, 3);
v_color_1959_ = lean_ctor_get_uint8(v_x_1953_, sizeof(void*)*4);
v_lchild_1960_ = lean_ctor_get(v_x_1953_, 0);
lean_inc(v_lchild_1960_);
v_key_1961_ = lean_ctor_get(v_x_1953_, 1);
lean_inc_n(v_key_1961_, 2);
v_val_1962_ = lean_ctor_get(v_x_1953_, 2);
lean_inc(v_val_1962_);
v_rchild_1963_ = lean_ctor_get(v_x_1953_, 3);
lean_inc(v_rchild_1963_);
lean_dec_ref_known(v_x_1953_, 4);
lean_inc_n(v_f_1952_, 2);
lean_inc_ref(v_inst_1951_);
v___f_1964_ = lean_alloc_closure((void*)(l_Lean_RBNode_mapM___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1964_, 0, v_inst_1951_);
lean_closure_set(v___f_1964_, 1, v_f_1952_);
lean_closure_set(v___f_1964_, 2, v_rchild_1963_);
v___f_1965_ = lean_alloc_closure((void*)(l_Lean_RBNode_mapM___redArg___lam__1), 4, 3);
lean_closure_set(v___f_1965_, 0, v_f_1952_);
lean_closure_set(v___f_1965_, 1, v_key_1961_);
lean_closure_set(v___f_1965_, 2, v_val_1962_);
v___f_1966_ = lean_alloc_closure((void*)(l_Lean_RBNode_mapM___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1966_, 0, v_inst_1951_);
lean_closure_set(v___f_1966_, 1, v_f_1952_);
lean_closure_set(v___f_1966_, 2, v_lchild_1960_);
v___x_1967_ = lean_box(v_color_1959_);
v___f_1968_ = lean_alloc_closure((void*)(l_Lean_RBNode_mapM___redArg___lam__3___boxed), 5, 2);
lean_closure_set(v___f_1968_, 0, v___x_1967_);
lean_closure_set(v___f_1968_, 1, v_key_1961_);
v___x_1969_ = lean_apply_2(v_toPure_1957_, lean_box(0), v___f_1968_);
v___x_1970_ = lean_apply_4(v_toSeq_1958_, lean_box(0), lean_box(0), v___x_1969_, v___f_1966_);
v___x_1971_ = lean_apply_4(v_toSeq_1958_, lean_box(0), lean_box(0), v___x_1970_, v___f_1965_);
v___x_1972_ = lean_apply_4(v_toSeq_1958_, lean_box(0), lean_box(0), v___x_1971_, v___f_1964_);
return v___x_1972_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM___redArg___lam__0(lean_object* v_inst_1973_, lean_object* v_f_1974_, lean_object* v_rchild_1975_, lean_object* v_x_1976_){
_start:
{
lean_object* v___x_1977_; 
v___x_1977_ = l_Lean_RBNode_mapM___redArg(v_inst_1973_, v_f_1974_, v_rchild_1975_);
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_mapM(lean_object* v_00_u03b1_1978_, lean_object* v_00_u03b2_1979_, lean_object* v_00_u03b3_1980_, lean_object* v_M_1981_, lean_object* v_inst_1982_, lean_object* v_f_1983_, lean_object* v_x_1984_){
_start:
{
lean_object* v___x_1985_; 
v___x_1985_ = l_Lean_RBNode_mapM___redArg(v_inst_1982_, v_f_1983_, v_x_1984_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_map___redArg(lean_object* v_f_1986_, lean_object* v_x_1987_){
_start:
{
if (lean_obj_tag(v_x_1987_) == 0)
{
lean_object* v___x_1988_; 
lean_dec(v_f_1986_);
v___x_1988_ = lean_box(0);
return v___x_1988_;
}
else
{
uint8_t v_color_1989_; lean_object* v_lchild_1990_; lean_object* v_key_1991_; lean_object* v_val_1992_; lean_object* v_rchild_1993_; lean_object* v___x_1995_; uint8_t v_isShared_1996_; uint8_t v_isSharedCheck_2003_; 
v_color_1989_ = lean_ctor_get_uint8(v_x_1987_, sizeof(void*)*4);
v_lchild_1990_ = lean_ctor_get(v_x_1987_, 0);
v_key_1991_ = lean_ctor_get(v_x_1987_, 1);
v_val_1992_ = lean_ctor_get(v_x_1987_, 2);
v_rchild_1993_ = lean_ctor_get(v_x_1987_, 3);
v_isSharedCheck_2003_ = !lean_is_exclusive(v_x_1987_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1995_ = v_x_1987_;
v_isShared_1996_ = v_isSharedCheck_2003_;
goto v_resetjp_1994_;
}
else
{
lean_inc(v_rchild_1993_);
lean_inc(v_val_1992_);
lean_inc(v_key_1991_);
lean_inc(v_lchild_1990_);
lean_dec(v_x_1987_);
v___x_1995_ = lean_box(0);
v_isShared_1996_ = v_isSharedCheck_2003_;
goto v_resetjp_1994_;
}
v_resetjp_1994_:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2001_; 
lean_inc_n(v_f_1986_, 2);
v___x_1997_ = l_Lean_RBNode_map___redArg(v_f_1986_, v_lchild_1990_);
lean_inc(v_key_1991_);
v___x_1998_ = lean_apply_2(v_f_1986_, v_key_1991_, v_val_1992_);
v___x_1999_ = l_Lean_RBNode_map___redArg(v_f_1986_, v_rchild_1993_);
if (v_isShared_1996_ == 0)
{
lean_ctor_set(v___x_1995_, 3, v___x_1999_);
lean_ctor_set(v___x_1995_, 2, v___x_1998_);
lean_ctor_set(v___x_1995_, 0, v___x_1997_);
v___x_2001_ = v___x_1995_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v___x_1997_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v_key_1991_);
lean_ctor_set(v_reuseFailAlloc_2002_, 2, v___x_1998_);
lean_ctor_set(v_reuseFailAlloc_2002_, 3, v___x_1999_);
lean_ctor_set_uint8(v_reuseFailAlloc_2002_, sizeof(void*)*4, v_color_1989_);
v___x_2001_ = v_reuseFailAlloc_2002_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
return v___x_2001_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_map(lean_object* v_00_u03b1_2004_, lean_object* v_00_u03b2_2005_, lean_object* v_00_u03b3_2006_, lean_object* v_f_2007_, lean_object* v_x_2008_){
_start:
{
lean_object* v___x_2009_; 
v___x_2009_ = l_Lean_RBNode_map___redArg(v_f_2007_, v_x_2008_);
return v___x_2009_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg(lean_object* v_x_2010_, lean_object* v_x_2011_){
_start:
{
if (lean_obj_tag(v_x_2011_) == 0)
{
return v_x_2010_;
}
else
{
lean_object* v_lchild_2012_; lean_object* v_key_2013_; lean_object* v_val_2014_; lean_object* v_rchild_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; 
v_lchild_2012_ = lean_ctor_get(v_x_2011_, 0);
v_key_2013_ = lean_ctor_get(v_x_2011_, 1);
v_val_2014_ = lean_ctor_get(v_x_2011_, 2);
v_rchild_2015_ = lean_ctor_get(v_x_2011_, 3);
v___x_2016_ = l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg(v_x_2010_, v_lchild_2012_);
lean_inc(v_val_2014_);
lean_inc(v_key_2013_);
v___x_2017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2017_, 0, v_key_2013_);
lean_ctor_set(v___x_2017_, 1, v_val_2014_);
v___x_2018_ = lean_array_push(v___x_2016_, v___x_2017_);
v_x_2010_ = v___x_2018_;
v_x_2011_ = v_rchild_2015_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg___boxed(lean_object* v_x_2020_, lean_object* v_x_2021_){
_start:
{
lean_object* v_res_2022_; 
v_res_2022_ = l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg(v_x_2020_, v_x_2021_);
lean_dec(v_x_2021_);
return v_res_2022_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray___redArg(lean_object* v_n_2025_){
_start:
{
lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2026_ = ((lean_object*)(l_Lean_RBNode_toArray___redArg___closed__0));
v___x_2027_ = l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg(v___x_2026_, v_n_2025_);
return v___x_2027_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray___redArg___boxed(lean_object* v_n_2028_){
_start:
{
lean_object* v_res_2029_; 
v_res_2029_ = l_Lean_RBNode_toArray___redArg(v_n_2028_);
lean_dec(v_n_2028_);
return v_res_2029_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray(lean_object* v_00_u03b1_2030_, lean_object* v_00_u03b2_2031_, lean_object* v_n_2032_){
_start:
{
lean_object* v___x_2033_; 
v___x_2033_ = l_Lean_RBNode_toArray___redArg(v_n_2032_);
return v___x_2033_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_toArray___boxed(lean_object* v_00_u03b1_2034_, lean_object* v_00_u03b2_2035_, lean_object* v_n_2036_){
_start:
{
lean_object* v_res_2037_; 
v_res_2037_ = l_Lean_RBNode_toArray(v_00_u03b1_2034_, v_00_u03b2_2035_, v_n_2036_);
lean_dec(v_n_2036_);
return v_res_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0(lean_object* v_00_u03b1_2038_, lean_object* v_00_u03b2_2039_, lean_object* v_x_2040_, lean_object* v_x_2041_){
_start:
{
lean_object* v___x_2042_; 
v___x_2042_ = l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___redArg(v_x_2040_, v_x_2041_);
return v___x_2042_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0___boxed(lean_object* v_00_u03b1_2043_, lean_object* v_00_u03b2_2044_, lean_object* v_x_2045_, lean_object* v_x_2046_){
_start:
{
lean_object* v_res_2047_; 
v_res_2047_ = l_Lean_RBNode_fold___at___00Lean_RBNode_toArray_spec__0(v_00_u03b1_2043_, v_00_u03b2_2044_, v_x_2045_, v_x_2046_);
lean_dec(v_x_2046_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_2049_; 
v___x_2049_ = lean_box(0);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_instEmptyCollection___redArg___boxed(lean_object* v___dummy_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_Lean_RBNode_instEmptyCollection___redArg();
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_instEmptyCollection(lean_object* v_00_u03b1_2052_, lean_object* v_00_u03b2_2053_){
_start:
{
lean_object* v___x_2054_; 
v___x_2054_ = lean_box(0);
return v___x_2054_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBMap___redArg(){
_start:
{
lean_object* v___x_2056_; 
v___x_2056_ = lean_box(0);
return v___x_2056_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBMap___redArg___boxed(lean_object* v___dummy_2057_){
_start:
{
lean_object* v_res_2058_; 
v_res_2058_ = l_Lean_mkRBMap___redArg();
return v_res_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBMap(lean_object* v_00_u03b1_2059_, lean_object* v_00_u03b2_2060_, lean_object* v_cmp_2061_){
_start:
{
lean_object* v___x_2062_; 
v___x_2062_ = lean_box(0);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBMap___boxed(lean_object* v_00_u03b1_2063_, lean_object* v_00_u03b2_2064_, lean_object* v_cmp_2065_){
_start:
{
lean_object* v_res_2066_; 
v_res_2066_ = l_Lean_mkRBMap(v_00_u03b1_2063_, v_00_u03b2_2064_, v_cmp_2065_);
lean_dec_ref(v_cmp_2065_);
return v_res_2066_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_empty___redArg(){
_start:
{
lean_object* v___x_2068_; 
v___x_2068_ = lean_box(0);
return v___x_2068_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_empty___redArg___boxed(lean_object* v___dummy_2069_){
_start:
{
lean_object* v_res_2070_; 
v_res_2070_ = l_Lean_RBMap_empty___redArg();
return v_res_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_empty(lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
lean_object* v___x_2074_; 
v___x_2074_ = lean_box(0);
return v___x_2074_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_empty___boxed(lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
lean_object* v_res_2078_; 
v_res_2078_ = l_Lean_RBMap_empty(v___y_2075_, v___y_2076_, v___y_2077_);
lean_dec_ref(v___y_2077_);
return v_res_2078_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap___redArg(){
_start:
{
lean_object* v___x_2080_; 
v___x_2080_ = lean_box(0);
return v___x_2080_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap___redArg___boxed(lean_object* v___dummy_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l_Lean_instEmptyCollectionRBMap___redArg();
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap(lean_object* v_00_u03b1_2083_, lean_object* v_00_u03b2_2084_, lean_object* v_cmp_2085_){
_start:
{
lean_object* v___x_2086_; 
v___x_2086_ = lean_box(0);
return v___x_2086_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBMap___boxed(lean_object* v_00_u03b1_2087_, lean_object* v_00_u03b2_2088_, lean_object* v_cmp_2089_){
_start:
{
lean_object* v_res_2090_; 
v_res_2090_ = l_Lean_instEmptyCollectionRBMap(v_00_u03b1_2087_, v_00_u03b2_2088_, v_cmp_2089_);
lean_dec_ref(v_cmp_2089_);
return v_res_2090_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap___redArg(){
_start:
{
lean_object* v___x_2092_; 
v___x_2092_ = lean_box(0);
return v___x_2092_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap___redArg___boxed(lean_object* v___dummy_2093_){
_start:
{
lean_object* v_res_2094_; 
v_res_2094_ = l_Lean_instInhabitedRBMap___redArg();
return v_res_2094_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap(lean_object* v_00_u03b1_2095_, lean_object* v_00_u03b2_2096_, lean_object* v_cmp_2097_){
_start:
{
lean_object* v___x_2098_; 
v___x_2098_ = lean_box(0);
return v___x_2098_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBMap___boxed(lean_object* v_00_u03b1_2099_, lean_object* v_00_u03b2_2100_, lean_object* v_cmp_2101_){
_start:
{
lean_object* v_res_2102_; 
v_res_2102_ = l_Lean_instInhabitedRBMap(v_00_u03b1_2099_, v_00_u03b2_2100_, v_cmp_2101_);
lean_dec_ref(v_cmp_2101_);
return v_res_2102_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_depth___redArg(lean_object* v_f_2103_, lean_object* v_t_2104_){
_start:
{
lean_object* v___x_2105_; 
v___x_2105_ = l_Lean_RBNode_depth___redArg(v_f_2103_, v_t_2104_);
return v___x_2105_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_depth___redArg___boxed(lean_object* v_f_2106_, lean_object* v_t_2107_){
_start:
{
lean_object* v_res_2108_; 
v_res_2108_ = l_Lean_RBMap_depth___redArg(v_f_2106_, v_t_2107_);
lean_dec(v_t_2107_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_depth(lean_object* v_00_u03b1_2109_, lean_object* v_00_u03b2_2110_, lean_object* v_cmp_2111_, lean_object* v_f_2112_, lean_object* v_t_2113_){
_start:
{
lean_object* v___x_2114_; 
v___x_2114_ = l_Lean_RBNode_depth___redArg(v_f_2112_, v_t_2113_);
return v___x_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_depth___boxed(lean_object* v_00_u03b1_2115_, lean_object* v_00_u03b2_2116_, lean_object* v_cmp_2117_, lean_object* v_f_2118_, lean_object* v_t_2119_){
_start:
{
lean_object* v_res_2120_; 
v_res_2120_ = l_Lean_RBMap_depth(v_00_u03b1_2115_, v_00_u03b2_2116_, v_cmp_2117_, v_f_2118_, v_t_2119_);
lean_dec(v_t_2119_);
lean_dec_ref(v_cmp_2117_);
return v_res_2120_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_isSingleton___redArg(lean_object* v_t_2121_){
_start:
{
uint8_t v___x_2122_; 
v___x_2122_ = l_Lean_RBNode_isSingleton___redArg(v_t_2121_);
return v___x_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_isSingleton___redArg___boxed(lean_object* v_t_2123_){
_start:
{
uint8_t v_res_2124_; lean_object* v_r_2125_; 
v_res_2124_ = l_Lean_RBMap_isSingleton___redArg(v_t_2123_);
lean_dec(v_t_2123_);
v_r_2125_ = lean_box(v_res_2124_);
return v_r_2125_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_isSingleton(lean_object* v_00_u03b1_2126_, lean_object* v_00_u03b2_2127_, lean_object* v_cmp_2128_, lean_object* v_t_2129_){
_start:
{
uint8_t v___x_2130_; 
v___x_2130_ = l_Lean_RBNode_isSingleton___redArg(v_t_2129_);
return v___x_2130_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_isSingleton___boxed(lean_object* v_00_u03b1_2131_, lean_object* v_00_u03b2_2132_, lean_object* v_cmp_2133_, lean_object* v_t_2134_){
_start:
{
uint8_t v_res_2135_; lean_object* v_r_2136_; 
v_res_2135_ = l_Lean_RBMap_isSingleton(v_00_u03b1_2131_, v_00_u03b2_2132_, v_cmp_2133_, v_t_2134_);
lean_dec(v_t_2134_);
lean_dec_ref(v_cmp_2133_);
v_r_2136_ = lean_box(v_res_2135_);
return v_r_2136_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fold___redArg(lean_object* v_f_2137_, lean_object* v_x_2138_, lean_object* v_x_2139_){
_start:
{
lean_object* v___x_2140_; 
v___x_2140_ = l_Lean_RBNode_fold___redArg(v_f_2137_, v_x_2138_, v_x_2139_);
return v___x_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fold(lean_object* v_00_u03b1_2141_, lean_object* v_00_u03b2_2142_, lean_object* v_00_u03c3_2143_, lean_object* v_cmp_2144_, lean_object* v_f_2145_, lean_object* v_x_2146_, lean_object* v_x_2147_){
_start:
{
lean_object* v___x_2148_; 
v___x_2148_ = l_Lean_RBNode_fold___redArg(v_f_2145_, v_x_2146_, v_x_2147_);
return v___x_2148_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fold___boxed(lean_object* v_00_u03b1_2149_, lean_object* v_00_u03b2_2150_, lean_object* v_00_u03c3_2151_, lean_object* v_cmp_2152_, lean_object* v_f_2153_, lean_object* v_x_2154_, lean_object* v_x_2155_){
_start:
{
lean_object* v_res_2156_; 
v_res_2156_ = l_Lean_RBMap_fold(v_00_u03b1_2149_, v_00_u03b2_2150_, v_00_u03c3_2151_, v_cmp_2152_, v_f_2153_, v_x_2154_, v_x_2155_);
lean_dec_ref(v_cmp_2152_);
return v_res_2156_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_revFold___redArg(lean_object* v_f_2157_, lean_object* v_x_2158_, lean_object* v_x_2159_){
_start:
{
lean_object* v___x_2160_; 
v___x_2160_ = l_Lean_RBNode_revFold___redArg(v_f_2157_, v_x_2158_, v_x_2159_);
return v___x_2160_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_revFold(lean_object* v_00_u03b1_2161_, lean_object* v_00_u03b2_2162_, lean_object* v_00_u03c3_2163_, lean_object* v_cmp_2164_, lean_object* v_f_2165_, lean_object* v_x_2166_, lean_object* v_x_2167_){
_start:
{
lean_object* v___x_2168_; 
v___x_2168_ = l_Lean_RBNode_revFold___redArg(v_f_2165_, v_x_2166_, v_x_2167_);
return v___x_2168_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_revFold___boxed(lean_object* v_00_u03b1_2169_, lean_object* v_00_u03b2_2170_, lean_object* v_00_u03c3_2171_, lean_object* v_cmp_2172_, lean_object* v_f_2173_, lean_object* v_x_2174_, lean_object* v_x_2175_){
_start:
{
lean_object* v_res_2176_; 
v_res_2176_ = l_Lean_RBMap_revFold(v_00_u03b1_2169_, v_00_u03b2_2170_, v_00_u03c3_2171_, v_cmp_2172_, v_f_2173_, v_x_2174_, v_x_2175_);
lean_dec_ref(v_cmp_2172_);
return v_res_2176_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_foldM___redArg(lean_object* v_inst_2177_, lean_object* v_f_2178_, lean_object* v_x_2179_, lean_object* v_x_2180_){
_start:
{
lean_object* v___x_2181_; 
v___x_2181_ = l_Lean_RBNode_foldM___redArg(v_inst_2177_, v_f_2178_, v_x_2179_, v_x_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_foldM(lean_object* v_00_u03b1_2182_, lean_object* v_00_u03b2_2183_, lean_object* v_00_u03c3_2184_, lean_object* v_cmp_2185_, lean_object* v_m_2186_, lean_object* v_inst_2187_, lean_object* v_f_2188_, lean_object* v_x_2189_, lean_object* v_x_2190_){
_start:
{
lean_object* v___x_2191_; 
v___x_2191_ = l_Lean_RBNode_foldM___redArg(v_inst_2187_, v_f_2188_, v_x_2189_, v_x_2190_);
return v___x_2191_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_foldM___boxed(lean_object* v_00_u03b1_2192_, lean_object* v_00_u03b2_2193_, lean_object* v_00_u03c3_2194_, lean_object* v_cmp_2195_, lean_object* v_m_2196_, lean_object* v_inst_2197_, lean_object* v_f_2198_, lean_object* v_x_2199_, lean_object* v_x_2200_){
_start:
{
lean_object* v_res_2201_; 
v_res_2201_ = l_Lean_RBMap_foldM(v_00_u03b1_2192_, v_00_u03b2_2193_, v_00_u03c3_2194_, v_cmp_2195_, v_m_2196_, v_inst_2197_, v_f_2198_, v_x_2199_, v_x_2200_);
lean_dec_ref(v_cmp_2195_);
return v_res_2201_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forM___redArg___lam__0(lean_object* v_f_2202_, lean_object* v_x_2203_, lean_object* v_k_2204_, lean_object* v_v_2205_){
_start:
{
lean_object* v___x_2206_; 
v___x_2206_ = lean_apply_2(v_f_2202_, v_k_2204_, v_v_2205_);
return v___x_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forM___redArg(lean_object* v_inst_2207_, lean_object* v_f_2208_, lean_object* v_t_2209_){
_start:
{
lean_object* v___f_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___f_2210_ = lean_alloc_closure((void*)(l_Lean_RBMap_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2210_, 0, v_f_2208_);
v___x_2211_ = lean_box(0);
v___x_2212_ = l_Lean_RBNode_foldM___redArg(v_inst_2207_, v___f_2210_, v___x_2211_, v_t_2209_);
return v___x_2212_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forM(lean_object* v_00_u03b1_2213_, lean_object* v_00_u03b2_2214_, lean_object* v_cmp_2215_, lean_object* v_m_2216_, lean_object* v_inst_2217_, lean_object* v_f_2218_, lean_object* v_t_2219_){
_start:
{
lean_object* v___f_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___f_2220_ = lean_alloc_closure((void*)(l_Lean_RBMap_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2220_, 0, v_f_2218_);
v___x_2221_ = lean_box(0);
v___x_2222_ = l_Lean_RBNode_foldM___redArg(v_inst_2217_, v___f_2220_, v___x_2221_, v_t_2219_);
return v___x_2222_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forM___boxed(lean_object* v_00_u03b1_2223_, lean_object* v_00_u03b2_2224_, lean_object* v_cmp_2225_, lean_object* v_m_2226_, lean_object* v_inst_2227_, lean_object* v_f_2228_, lean_object* v_t_2229_){
_start:
{
lean_object* v_res_2230_; 
v_res_2230_ = l_Lean_RBMap_forM(v_00_u03b1_2223_, v_00_u03b2_2224_, v_cmp_2225_, v_m_2226_, v_inst_2227_, v_f_2228_, v_t_2229_);
lean_dec_ref(v_cmp_2225_);
return v_res_2230_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn___redArg___lam__0(lean_object* v_f_2231_, lean_object* v_a_2232_, lean_object* v_b_2233_, lean_object* v_acc_2234_){
_start:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2235_, 0, v_a_2232_);
lean_ctor_set(v___x_2235_, 1, v_b_2233_);
v___x_2236_ = lean_apply_2(v_f_2231_, v___x_2235_, v_acc_2234_);
return v___x_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn___redArg(lean_object* v_inst_2237_, lean_object* v_t_2238_, lean_object* v_init_2239_, lean_object* v_f_2240_){
_start:
{
lean_object* v_toApplicative_2241_; lean_object* v_toBind_2242_; lean_object* v_toPure_2243_; lean_object* v___f_2244_; lean_object* v___x_2245_; lean_object* v___f_2246_; lean_object* v___x_2247_; 
v_toApplicative_2241_ = lean_ctor_get(v_inst_2237_, 0);
v_toBind_2242_ = lean_ctor_get(v_inst_2237_, 1);
lean_inc(v_toBind_2242_);
v_toPure_2243_ = lean_ctor_get(v_toApplicative_2241_, 1);
lean_inc(v_toPure_2243_);
v___f_2244_ = lean_alloc_closure((void*)(l_Lean_RBMap_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2244_, 0, v_f_2240_);
v___x_2245_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_2237_, v___f_2244_, v_t_2238_, v_init_2239_);
v___f_2246_ = lean_alloc_closure((void*)(l_Lean_RBNode_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2246_, 0, v_toPure_2243_);
v___x_2247_ = lean_apply_4(v_toBind_2242_, lean_box(0), lean_box(0), v___x_2245_, v___f_2246_);
return v___x_2247_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn(lean_object* v_00_u03b1_2248_, lean_object* v_00_u03b2_2249_, lean_object* v_00_u03c3_2250_, lean_object* v_cmp_2251_, lean_object* v_m_2252_, lean_object* v_inst_2253_, lean_object* v_t_2254_, lean_object* v_init_2255_, lean_object* v_f_2256_){
_start:
{
lean_object* v_toApplicative_2257_; lean_object* v_toBind_2258_; lean_object* v_toPure_2259_; lean_object* v___f_2260_; lean_object* v___x_2261_; lean_object* v___f_2262_; lean_object* v___x_2263_; 
v_toApplicative_2257_ = lean_ctor_get(v_inst_2253_, 0);
v_toBind_2258_ = lean_ctor_get(v_inst_2253_, 1);
lean_inc(v_toBind_2258_);
v_toPure_2259_ = lean_ctor_get(v_toApplicative_2257_, 1);
lean_inc(v_toPure_2259_);
v___f_2260_ = lean_alloc_closure((void*)(l_Lean_RBMap_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2260_, 0, v_f_2256_);
v___x_2261_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_2253_, v___f_2260_, v_t_2254_, v_init_2255_);
v___f_2262_ = lean_alloc_closure((void*)(l_Lean_RBNode_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2262_, 0, v_toPure_2259_);
v___x_2263_ = lean_apply_4(v_toBind_2258_, lean_box(0), lean_box(0), v___x_2261_, v___f_2262_);
return v___x_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_forIn___boxed(lean_object* v_00_u03b1_2264_, lean_object* v_00_u03b2_2265_, lean_object* v_00_u03c3_2266_, lean_object* v_cmp_2267_, lean_object* v_m_2268_, lean_object* v_inst_2269_, lean_object* v_t_2270_, lean_object* v_init_2271_, lean_object* v_f_2272_){
_start:
{
lean_object* v_res_2273_; 
v_res_2273_ = l_Lean_RBMap_forIn(v_00_u03b1_2264_, v_00_u03b2_2265_, v_00_u03c3_2266_, v_cmp_2267_, v_m_2268_, v_inst_2269_, v_t_2270_, v_init_2271_, v_f_2272_);
lean_dec_ref(v_cmp_2267_);
return v_res_2273_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___redArg___lam__0(lean_object* v___y_2274_, lean_object* v_a_2275_, lean_object* v_b_2276_, lean_object* v_acc_2277_){
_start:
{
lean_object* v___x_2278_; lean_object* v___x_2279_; 
v___x_2278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2278_, 0, v_a_2275_);
lean_ctor_set(v___x_2278_, 1, v_b_2276_);
v___x_2279_ = lean_apply_2(v___y_2274_, v___x_2278_, v_acc_2277_);
return v___x_2279_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___redArg___lam__2(lean_object* v_inst_2280_, lean_object* v_00_u03b2_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_){
_start:
{
lean_object* v_toApplicative_2285_; lean_object* v_toBind_2286_; lean_object* v_toPure_2287_; lean_object* v___f_2288_; lean_object* v___x_2289_; lean_object* v___f_2290_; lean_object* v___x_2291_; 
v_toApplicative_2285_ = lean_ctor_get(v_inst_2280_, 0);
v_toBind_2286_ = lean_ctor_get(v_inst_2280_, 1);
lean_inc(v_toBind_2286_);
v_toPure_2287_ = lean_ctor_get(v_toApplicative_2285_, 1);
lean_inc(v_toPure_2287_);
v___f_2288_ = lean_alloc_closure((void*)(l_Lean_RBMap_instForInProdOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_2288_, 0, v___y_2284_);
v___x_2289_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit___redArg(v_inst_2280_, v___f_2288_, v___y_2282_, v___y_2283_);
v___f_2290_ = lean_alloc_closure((void*)(l_Lean_RBNode_forIn___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2290_, 0, v_toPure_2287_);
v___x_2291_ = lean_apply_4(v_toBind_2286_, lean_box(0), lean_box(0), v___x_2289_, v___f_2290_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___redArg(lean_object* v_inst_2292_){
_start:
{
lean_object* v___f_2293_; 
v___f_2293_ = lean_alloc_closure((void*)(l_Lean_RBMap_instForInProdOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2293_, 0, v_inst_2292_);
return v___f_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad(lean_object* v_00_u03b1_2294_, lean_object* v_00_u03b2_2295_, lean_object* v_cmp_2296_, lean_object* v_m_2297_, lean_object* v_inst_2298_){
_start:
{
lean_object* v___f_2299_; 
v___f_2299_ = lean_alloc_closure((void*)(l_Lean_RBMap_instForInProdOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2299_, 0, v_inst_2298_);
return v___f_2299_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instForInProdOfMonad___boxed(lean_object* v_00_u03b1_2300_, lean_object* v_00_u03b2_2301_, lean_object* v_cmp_2302_, lean_object* v_m_2303_, lean_object* v_inst_2304_){
_start:
{
lean_object* v_res_2305_; 
v_res_2305_ = l_Lean_RBMap_instForInProdOfMonad(v_00_u03b1_2300_, v_00_u03b2_2301_, v_cmp_2302_, v_m_2303_, v_inst_2304_);
lean_dec_ref(v_cmp_2302_);
return v_res_2305_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_isEmpty___redArg(lean_object* v_x_2306_){
_start:
{
if (lean_obj_tag(v_x_2306_) == 0)
{
uint8_t v___x_2307_; 
v___x_2307_ = 1;
return v___x_2307_;
}
else
{
uint8_t v___x_2308_; 
v___x_2308_ = 0;
return v___x_2308_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_isEmpty___redArg___boxed(lean_object* v_x_2309_){
_start:
{
uint8_t v_res_2310_; lean_object* v_r_2311_; 
v_res_2310_ = l_Lean_RBMap_isEmpty___redArg(v_x_2309_);
lean_dec(v_x_2309_);
v_r_2311_ = lean_box(v_res_2310_);
return v_r_2311_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_isEmpty(lean_object* v_00_u03b1_2312_, lean_object* v_00_u03b2_2313_, lean_object* v_cmp_2314_, lean_object* v_x_2315_){
_start:
{
if (lean_obj_tag(v_x_2315_) == 0)
{
uint8_t v___x_2316_; 
v___x_2316_ = 1;
return v___x_2316_;
}
else
{
uint8_t v___x_2317_; 
v___x_2317_ = 0;
return v___x_2317_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_isEmpty___boxed(lean_object* v_00_u03b1_2318_, lean_object* v_00_u03b2_2319_, lean_object* v_cmp_2320_, lean_object* v_x_2321_){
_start:
{
uint8_t v_res_2322_; lean_object* v_r_2323_; 
v_res_2322_ = l_Lean_RBMap_isEmpty(v_00_u03b1_2318_, v_00_u03b2_2319_, v_cmp_2320_, v_x_2321_);
lean_dec(v_x_2321_);
lean_dec_ref(v_cmp_2320_);
v_r_2323_ = lean_box(v_res_2322_);
return v_r_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toList___redArg___lam__0(lean_object* v_ps_2324_, lean_object* v_k_2325_, lean_object* v_v_2326_){
_start:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2327_, 0, v_k_2325_);
lean_ctor_set(v___x_2327_, 1, v_v_2326_);
v___x_2328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2328_, 0, v___x_2327_);
lean_ctor_set(v___x_2328_, 1, v_ps_2324_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toList___redArg(lean_object* v_x_2330_){
_start:
{
lean_object* v___f_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; 
v___f_2331_ = ((lean_object*)(l_Lean_RBMap_toList___redArg___closed__0));
v___x_2332_ = lean_box(0);
v___x_2333_ = l_Lean_RBNode_revFold___redArg(v___f_2331_, v___x_2332_, v_x_2330_);
return v___x_2333_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toList(lean_object* v_00_u03b1_2334_, lean_object* v_00_u03b2_2335_, lean_object* v_cmp_2336_, lean_object* v_x_2337_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l_Lean_RBMap_toList___redArg(v_x_2337_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toList___boxed(lean_object* v_00_u03b1_2339_, lean_object* v_00_u03b2_2340_, lean_object* v_cmp_2341_, lean_object* v_x_2342_){
_start:
{
lean_object* v_res_2343_; 
v_res_2343_ = l_Lean_RBMap_toList(v_00_u03b1_2339_, v_00_u03b2_2340_, v_cmp_2341_, v_x_2342_);
lean_dec_ref(v_cmp_2341_);
return v_res_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray___redArg___lam__0(lean_object* v_ps_2344_, lean_object* v_k_2345_, lean_object* v_v_2346_){
_start:
{
lean_object* v___x_2347_; lean_object* v___x_2348_; 
v___x_2347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2347_, 0, v_k_2345_);
lean_ctor_set(v___x_2347_, 1, v_v_2346_);
v___x_2348_ = lean_array_push(v_ps_2344_, v___x_2347_);
return v___x_2348_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray___redArg(lean_object* v_x_2352_){
_start:
{
lean_object* v___f_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; 
v___f_2353_ = ((lean_object*)(l_Lean_RBMap_toArray___redArg___closed__0));
v___x_2354_ = ((lean_object*)(l_Lean_RBMap_toArray___redArg___closed__1));
v___x_2355_ = l_Lean_RBNode_fold___redArg(v___f_2353_, v___x_2354_, v_x_2352_);
return v___x_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray(lean_object* v_00_u03b1_2356_, lean_object* v_00_u03b2_2357_, lean_object* v_cmp_2358_, lean_object* v_x_2359_){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l_Lean_RBMap_toArray___redArg(v_x_2359_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_toArray___boxed(lean_object* v_00_u03b1_2361_, lean_object* v_00_u03b2_2362_, lean_object* v_cmp_2363_, lean_object* v_x_2364_){
_start:
{
lean_object* v_res_2365_; 
v_res_2365_ = l_Lean_RBMap_toArray(v_00_u03b1_2361_, v_00_u03b2_2362_, v_cmp_2363_, v_x_2364_);
lean_dec_ref(v_cmp_2363_);
return v_res_2365_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min___redArg(lean_object* v_x_2366_){
_start:
{
lean_object* v___x_2367_; 
v___x_2367_ = l_Lean_RBNode_min___redArg(v_x_2366_);
if (lean_obj_tag(v___x_2367_) == 0)
{
lean_object* v___x_2368_; 
v___x_2368_ = lean_box(0);
return v___x_2368_;
}
else
{
lean_object* v_val_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2385_; 
v_val_2369_ = lean_ctor_get(v___x_2367_, 0);
v_isSharedCheck_2385_ = !lean_is_exclusive(v___x_2367_);
if (v_isSharedCheck_2385_ == 0)
{
v___x_2371_ = v___x_2367_;
v_isShared_2372_ = v_isSharedCheck_2385_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_val_2369_);
lean_dec(v___x_2367_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2385_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v_fst_2373_; lean_object* v_snd_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2384_; 
v_fst_2373_ = lean_ctor_get(v_val_2369_, 0);
v_snd_2374_ = lean_ctor_get(v_val_2369_, 1);
v_isSharedCheck_2384_ = !lean_is_exclusive(v_val_2369_);
if (v_isSharedCheck_2384_ == 0)
{
v___x_2376_ = v_val_2369_;
v_isShared_2377_ = v_isSharedCheck_2384_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_snd_2374_);
lean_inc(v_fst_2373_);
lean_dec(v_val_2369_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2384_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v___x_2379_; 
if (v_isShared_2377_ == 0)
{
v___x_2379_ = v___x_2376_;
goto v_reusejp_2378_;
}
else
{
lean_object* v_reuseFailAlloc_2383_; 
v_reuseFailAlloc_2383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2383_, 0, v_fst_2373_);
lean_ctor_set(v_reuseFailAlloc_2383_, 1, v_snd_2374_);
v___x_2379_ = v_reuseFailAlloc_2383_;
goto v_reusejp_2378_;
}
v_reusejp_2378_:
{
lean_object* v___x_2381_; 
if (v_isShared_2372_ == 0)
{
lean_ctor_set(v___x_2371_, 0, v___x_2379_);
v___x_2381_ = v___x_2371_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___x_2379_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min___redArg___boxed(lean_object* v_x_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l_Lean_RBMap_min___redArg(v_x_2386_);
lean_dec(v_x_2386_);
return v_res_2387_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min(lean_object* v_00_u03b1_2388_, lean_object* v_00_u03b2_2389_, lean_object* v_cmp_2390_, lean_object* v_x_2391_){
_start:
{
lean_object* v___x_2392_; 
v___x_2392_ = l_Lean_RBNode_min___redArg(v_x_2391_);
if (lean_obj_tag(v___x_2392_) == 0)
{
lean_object* v___x_2393_; 
v___x_2393_ = lean_box(0);
return v___x_2393_;
}
else
{
lean_object* v_val_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2410_; 
v_val_2394_ = lean_ctor_get(v___x_2392_, 0);
v_isSharedCheck_2410_ = !lean_is_exclusive(v___x_2392_);
if (v_isSharedCheck_2410_ == 0)
{
v___x_2396_ = v___x_2392_;
v_isShared_2397_ = v_isSharedCheck_2410_;
goto v_resetjp_2395_;
}
else
{
lean_inc(v_val_2394_);
lean_dec(v___x_2392_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2410_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
lean_object* v_fst_2398_; lean_object* v_snd_2399_; lean_object* v___x_2401_; uint8_t v_isShared_2402_; uint8_t v_isSharedCheck_2409_; 
v_fst_2398_ = lean_ctor_get(v_val_2394_, 0);
v_snd_2399_ = lean_ctor_get(v_val_2394_, 1);
v_isSharedCheck_2409_ = !lean_is_exclusive(v_val_2394_);
if (v_isSharedCheck_2409_ == 0)
{
v___x_2401_ = v_val_2394_;
v_isShared_2402_ = v_isSharedCheck_2409_;
goto v_resetjp_2400_;
}
else
{
lean_inc(v_snd_2399_);
lean_inc(v_fst_2398_);
lean_dec(v_val_2394_);
v___x_2401_ = lean_box(0);
v_isShared_2402_ = v_isSharedCheck_2409_;
goto v_resetjp_2400_;
}
v_resetjp_2400_:
{
lean_object* v___x_2404_; 
if (v_isShared_2402_ == 0)
{
v___x_2404_ = v___x_2401_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2408_; 
v_reuseFailAlloc_2408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2408_, 0, v_fst_2398_);
lean_ctor_set(v_reuseFailAlloc_2408_, 1, v_snd_2399_);
v___x_2404_ = v_reuseFailAlloc_2408_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
lean_object* v___x_2406_; 
if (v_isShared_2397_ == 0)
{
lean_ctor_set(v___x_2396_, 0, v___x_2404_);
v___x_2406_ = v___x_2396_;
goto v_reusejp_2405_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v___x_2404_);
v___x_2406_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2405_;
}
v_reusejp_2405_:
{
return v___x_2406_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min___boxed(lean_object* v_00_u03b1_2411_, lean_object* v_00_u03b2_2412_, lean_object* v_cmp_2413_, lean_object* v_x_2414_){
_start:
{
lean_object* v_res_2415_; 
v_res_2415_ = l_Lean_RBMap_min(v_00_u03b1_2411_, v_00_u03b2_2412_, v_cmp_2413_, v_x_2414_);
lean_dec(v_x_2414_);
lean_dec_ref(v_cmp_2413_);
return v_res_2415_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max___redArg(lean_object* v_x_2416_){
_start:
{
lean_object* v___x_2417_; 
v___x_2417_ = l_Lean_RBNode_max___redArg(v_x_2416_);
if (lean_obj_tag(v___x_2417_) == 0)
{
lean_object* v___x_2418_; 
v___x_2418_ = lean_box(0);
return v___x_2418_;
}
else
{
lean_object* v_val_2419_; lean_object* v___x_2421_; uint8_t v_isShared_2422_; uint8_t v_isSharedCheck_2435_; 
v_val_2419_ = lean_ctor_get(v___x_2417_, 0);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2417_);
if (v_isSharedCheck_2435_ == 0)
{
v___x_2421_ = v___x_2417_;
v_isShared_2422_ = v_isSharedCheck_2435_;
goto v_resetjp_2420_;
}
else
{
lean_inc(v_val_2419_);
lean_dec(v___x_2417_);
v___x_2421_ = lean_box(0);
v_isShared_2422_ = v_isSharedCheck_2435_;
goto v_resetjp_2420_;
}
v_resetjp_2420_:
{
lean_object* v_fst_2423_; lean_object* v_snd_2424_; lean_object* v___x_2426_; uint8_t v_isShared_2427_; uint8_t v_isSharedCheck_2434_; 
v_fst_2423_ = lean_ctor_get(v_val_2419_, 0);
v_snd_2424_ = lean_ctor_get(v_val_2419_, 1);
v_isSharedCheck_2434_ = !lean_is_exclusive(v_val_2419_);
if (v_isSharedCheck_2434_ == 0)
{
v___x_2426_ = v_val_2419_;
v_isShared_2427_ = v_isSharedCheck_2434_;
goto v_resetjp_2425_;
}
else
{
lean_inc(v_snd_2424_);
lean_inc(v_fst_2423_);
lean_dec(v_val_2419_);
v___x_2426_ = lean_box(0);
v_isShared_2427_ = v_isSharedCheck_2434_;
goto v_resetjp_2425_;
}
v_resetjp_2425_:
{
lean_object* v___x_2429_; 
if (v_isShared_2427_ == 0)
{
v___x_2429_ = v___x_2426_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2433_; 
v_reuseFailAlloc_2433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2433_, 0, v_fst_2423_);
lean_ctor_set(v_reuseFailAlloc_2433_, 1, v_snd_2424_);
v___x_2429_ = v_reuseFailAlloc_2433_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2431_; 
if (v_isShared_2422_ == 0)
{
lean_ctor_set(v___x_2421_, 0, v___x_2429_);
v___x_2431_ = v___x_2421_;
goto v_reusejp_2430_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v___x_2429_);
v___x_2431_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2430_;
}
v_reusejp_2430_:
{
return v___x_2431_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max___redArg___boxed(lean_object* v_x_2436_){
_start:
{
lean_object* v_res_2437_; 
v_res_2437_ = l_Lean_RBMap_max___redArg(v_x_2436_);
lean_dec(v_x_2436_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max(lean_object* v_00_u03b1_2438_, lean_object* v_00_u03b2_2439_, lean_object* v_cmp_2440_, lean_object* v_x_2441_){
_start:
{
lean_object* v___x_2442_; 
v___x_2442_ = l_Lean_RBNode_max___redArg(v_x_2441_);
if (lean_obj_tag(v___x_2442_) == 0)
{
lean_object* v___x_2443_; 
v___x_2443_ = lean_box(0);
return v___x_2443_;
}
else
{
lean_object* v_val_2444_; lean_object* v___x_2446_; uint8_t v_isShared_2447_; uint8_t v_isSharedCheck_2460_; 
v_val_2444_ = lean_ctor_get(v___x_2442_, 0);
v_isSharedCheck_2460_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2460_ == 0)
{
v___x_2446_ = v___x_2442_;
v_isShared_2447_ = v_isSharedCheck_2460_;
goto v_resetjp_2445_;
}
else
{
lean_inc(v_val_2444_);
lean_dec(v___x_2442_);
v___x_2446_ = lean_box(0);
v_isShared_2447_ = v_isSharedCheck_2460_;
goto v_resetjp_2445_;
}
v_resetjp_2445_:
{
lean_object* v_fst_2448_; lean_object* v_snd_2449_; lean_object* v___x_2451_; uint8_t v_isShared_2452_; uint8_t v_isSharedCheck_2459_; 
v_fst_2448_ = lean_ctor_get(v_val_2444_, 0);
v_snd_2449_ = lean_ctor_get(v_val_2444_, 1);
v_isSharedCheck_2459_ = !lean_is_exclusive(v_val_2444_);
if (v_isSharedCheck_2459_ == 0)
{
v___x_2451_ = v_val_2444_;
v_isShared_2452_ = v_isSharedCheck_2459_;
goto v_resetjp_2450_;
}
else
{
lean_inc(v_snd_2449_);
lean_inc(v_fst_2448_);
lean_dec(v_val_2444_);
v___x_2451_ = lean_box(0);
v_isShared_2452_ = v_isSharedCheck_2459_;
goto v_resetjp_2450_;
}
v_resetjp_2450_:
{
lean_object* v___x_2454_; 
if (v_isShared_2452_ == 0)
{
v___x_2454_ = v___x_2451_;
goto v_reusejp_2453_;
}
else
{
lean_object* v_reuseFailAlloc_2458_; 
v_reuseFailAlloc_2458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2458_, 0, v_fst_2448_);
lean_ctor_set(v_reuseFailAlloc_2458_, 1, v_snd_2449_);
v___x_2454_ = v_reuseFailAlloc_2458_;
goto v_reusejp_2453_;
}
v_reusejp_2453_:
{
lean_object* v___x_2456_; 
if (v_isShared_2447_ == 0)
{
lean_ctor_set(v___x_2446_, 0, v___x_2454_);
v___x_2456_ = v___x_2446_;
goto v_reusejp_2455_;
}
else
{
lean_object* v_reuseFailAlloc_2457_; 
v_reuseFailAlloc_2457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2457_, 0, v___x_2454_);
v___x_2456_ = v_reuseFailAlloc_2457_;
goto v_reusejp_2455_;
}
v_reusejp_2455_:
{
return v___x_2456_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max___boxed(lean_object* v_00_u03b1_2461_, lean_object* v_00_u03b2_2462_, lean_object* v_cmp_2463_, lean_object* v_x_2464_){
_start:
{
lean_object* v_res_2465_; 
v_res_2465_ = l_Lean_RBMap_max(v_00_u03b1_2461_, v_00_u03b2_2462_, v_cmp_2463_, v_x_2464_);
lean_dec(v_x_2464_);
lean_dec_ref(v_cmp_2463_);
return v_res_2465_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___redArg___lam__0(lean_object* v___x_2469_, lean_object* v_m_2470_, lean_object* v_prec_2471_){
_start:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2472_ = ((lean_object*)(l_Lean_RBMap_instRepr___redArg___lam__0___closed__1));
v___x_2473_ = l_Lean_RBMap_toList___redArg(v_m_2470_);
v___x_2474_ = l_List_repr___redArg(v___x_2469_, v___x_2473_);
v___x_2475_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2472_);
lean_ctor_set(v___x_2475_, 1, v___x_2474_);
v___x_2476_ = l_Repr_addAppParen(v___x_2475_, v_prec_2471_);
return v___x_2476_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___redArg___lam__0___boxed(lean_object* v___x_2477_, lean_object* v_m_2478_, lean_object* v_prec_2479_){
_start:
{
lean_object* v_res_2480_; 
v_res_2480_ = l_Lean_RBMap_instRepr___redArg___lam__0(v___x_2477_, v_m_2478_, v_prec_2479_);
lean_dec(v_prec_2479_);
return v_res_2480_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___redArg(lean_object* v_inst_2481_, lean_object* v_inst_2482_){
_start:
{
lean_object* v___f_2483_; lean_object* v___x_2484_; lean_object* v___f_2485_; 
v___f_2483_ = lean_alloc_closure((void*)(l_instReprTupleOfRepr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2483_, 0, v_inst_2482_);
v___x_2484_ = lean_alloc_closure((void*)(l_Prod_repr___boxed), 6, 4);
lean_closure_set(v___x_2484_, 0, lean_box(0));
lean_closure_set(v___x_2484_, 1, lean_box(0));
lean_closure_set(v___x_2484_, 2, v_inst_2481_);
lean_closure_set(v___x_2484_, 3, v___f_2483_);
v___f_2485_ = lean_alloc_closure((void*)(l_Lean_RBMap_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2485_, 0, v___x_2484_);
return v___f_2485_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr(lean_object* v_00_u03b1_2486_, lean_object* v_00_u03b2_2487_, lean_object* v_cmp_2488_, lean_object* v_inst_2489_, lean_object* v_inst_2490_){
_start:
{
lean_object* v___x_2491_; 
v___x_2491_ = l_Lean_RBMap_instRepr___redArg(v_inst_2489_, v_inst_2490_);
return v___x_2491_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_instRepr___boxed(lean_object* v_00_u03b1_2492_, lean_object* v_00_u03b2_2493_, lean_object* v_cmp_2494_, lean_object* v_inst_2495_, lean_object* v_inst_2496_){
_start:
{
lean_object* v_res_2497_; 
v_res_2497_ = l_Lean_RBMap_instRepr(v_00_u03b1_2492_, v_00_u03b2_2493_, v_cmp_2494_, v_inst_2495_, v_inst_2496_);
lean_dec_ref(v_cmp_2494_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_insert___redArg(lean_object* v_cmp_2498_, lean_object* v_x_2499_, lean_object* v_x_2500_, lean_object* v_x_2501_){
_start:
{
lean_object* v___x_2502_; 
v___x_2502_ = l_Lean_RBNode_insert___redArg(v_cmp_2498_, v_x_2499_, v_x_2500_, v_x_2501_);
return v___x_2502_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_insert(lean_object* v_00_u03b1_2503_, lean_object* v_00_u03b2_2504_, lean_object* v_cmp_2505_, lean_object* v_x_2506_, lean_object* v_x_2507_, lean_object* v_x_2508_){
_start:
{
lean_object* v___x_2509_; 
v___x_2509_ = l_Lean_RBNode_insert___redArg(v_cmp_2505_, v_x_2506_, v_x_2507_, v_x_2508_);
return v___x_2509_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_erase___redArg(lean_object* v_cmp_2510_, lean_object* v_x_2511_, lean_object* v_x_2512_){
_start:
{
lean_object* v___x_2513_; 
v___x_2513_ = l_Lean_RBNode_erase___redArg(v_cmp_2510_, v_x_2512_, v_x_2511_);
return v___x_2513_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_erase(lean_object* v_00_u03b1_2514_, lean_object* v_00_u03b2_2515_, lean_object* v_cmp_2516_, lean_object* v_x_2517_, lean_object* v_x_2518_){
_start:
{
lean_object* v___x_2519_; 
v___x_2519_ = l_Lean_RBNode_erase___redArg(v_cmp_2516_, v_x_2518_, v_x_2517_);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_ofList___redArg(lean_object* v_cmp_2520_, lean_object* v_x_2521_){
_start:
{
if (lean_obj_tag(v_x_2521_) == 0)
{
lean_object* v___x_2522_; 
lean_dec_ref(v_cmp_2520_);
v___x_2522_ = lean_box(0);
return v___x_2522_;
}
else
{
lean_object* v_head_2523_; lean_object* v_tail_2524_; lean_object* v_fst_2525_; lean_object* v_snd_2526_; lean_object* v_val_2527_; lean_object* v___x_2528_; 
v_head_2523_ = lean_ctor_get(v_x_2521_, 0);
lean_inc(v_head_2523_);
v_tail_2524_ = lean_ctor_get(v_x_2521_, 1);
lean_inc(v_tail_2524_);
lean_dec_ref_known(v_x_2521_, 2);
v_fst_2525_ = lean_ctor_get(v_head_2523_, 0);
lean_inc(v_fst_2525_);
v_snd_2526_ = lean_ctor_get(v_head_2523_, 1);
lean_inc(v_snd_2526_);
lean_dec(v_head_2523_);
lean_inc_ref(v_cmp_2520_);
v_val_2527_ = l_Lean_RBMap_ofList___redArg(v_cmp_2520_, v_tail_2524_);
v___x_2528_ = l_Lean_RBNode_insert___redArg(v_cmp_2520_, v_val_2527_, v_fst_2525_, v_snd_2526_);
return v___x_2528_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_ofList(lean_object* v_00_u03b1_2529_, lean_object* v_00_u03b2_2530_, lean_object* v_cmp_2531_, lean_object* v_x_2532_){
_start:
{
lean_object* v___x_2533_; 
v___x_2533_ = l_Lean_RBMap_ofList___redArg(v_cmp_2531_, v_x_2532_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_findCore_x3f___redArg(lean_object* v_cmp_2534_, lean_object* v_x_2535_, lean_object* v_x_2536_){
_start:
{
lean_object* v___x_2537_; 
v___x_2537_ = l_Lean_RBNode_findCore___redArg(v_cmp_2534_, v_x_2535_, v_x_2536_);
return v___x_2537_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_findCore_x3f(lean_object* v_00_u03b1_2538_, lean_object* v_00_u03b2_2539_, lean_object* v_cmp_2540_, lean_object* v_x_2541_, lean_object* v_x_2542_){
_start:
{
lean_object* v___x_2543_; 
v___x_2543_ = l_Lean_RBNode_findCore___redArg(v_cmp_2540_, v_x_2541_, v_x_2542_);
return v___x_2543_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x3f___redArg(lean_object* v_cmp_2544_, lean_object* v_x_2545_, lean_object* v_x_2546_){
_start:
{
lean_object* v___x_2547_; 
v___x_2547_ = l_Lean_RBNode_find___redArg(v_cmp_2544_, v_x_2545_, v_x_2546_);
return v___x_2547_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x3f(lean_object* v_00_u03b1_2548_, lean_object* v_00_u03b2_2549_, lean_object* v_cmp_2550_, lean_object* v_x_2551_, lean_object* v_x_2552_){
_start:
{
lean_object* v___x_2553_; 
v___x_2553_ = l_Lean_RBNode_find___redArg(v_cmp_2550_, v_x_2551_, v_x_2552_);
return v___x_2553_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_findD___redArg(lean_object* v_cmp_2554_, lean_object* v_t_2555_, lean_object* v_k_2556_, lean_object* v_v_u2080_2557_){
_start:
{
lean_object* v___x_2558_; 
v___x_2558_ = l_Lean_RBNode_find___redArg(v_cmp_2554_, v_t_2555_, v_k_2556_);
if (lean_obj_tag(v___x_2558_) == 0)
{
lean_inc(v_v_u2080_2557_);
return v_v_u2080_2557_;
}
else
{
lean_object* v_val_2559_; 
v_val_2559_ = lean_ctor_get(v___x_2558_, 0);
lean_inc(v_val_2559_);
lean_dec_ref_known(v___x_2558_, 1);
return v_val_2559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_findD___redArg___boxed(lean_object* v_cmp_2560_, lean_object* v_t_2561_, lean_object* v_k_2562_, lean_object* v_v_u2080_2563_){
_start:
{
lean_object* v_res_2564_; 
v_res_2564_ = l_Lean_RBMap_findD___redArg(v_cmp_2560_, v_t_2561_, v_k_2562_, v_v_u2080_2563_);
lean_dec(v_v_u2080_2563_);
return v_res_2564_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_findD(lean_object* v_00_u03b1_2565_, lean_object* v_00_u03b2_2566_, lean_object* v_cmp_2567_, lean_object* v_t_2568_, lean_object* v_k_2569_, lean_object* v_v_u2080_2570_){
_start:
{
lean_object* v___x_2571_; 
v___x_2571_ = l_Lean_RBNode_find___redArg(v_cmp_2567_, v_t_2568_, v_k_2569_);
if (lean_obj_tag(v___x_2571_) == 0)
{
lean_inc(v_v_u2080_2570_);
return v_v_u2080_2570_;
}
else
{
lean_object* v_val_2572_; 
v_val_2572_ = lean_ctor_get(v___x_2571_, 0);
lean_inc(v_val_2572_);
lean_dec_ref_known(v___x_2571_, 1);
return v_val_2572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_findD___boxed(lean_object* v_00_u03b1_2573_, lean_object* v_00_u03b2_2574_, lean_object* v_cmp_2575_, lean_object* v_t_2576_, lean_object* v_k_2577_, lean_object* v_v_u2080_2578_){
_start:
{
lean_object* v_res_2579_; 
v_res_2579_ = l_Lean_RBMap_findD(v_00_u03b1_2573_, v_00_u03b2_2574_, v_cmp_2575_, v_t_2576_, v_k_2577_, v_v_u2080_2578_);
lean_dec(v_v_u2080_2578_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_lowerBound___redArg(lean_object* v_cmp_2580_, lean_object* v_x_2581_, lean_object* v_x_2582_){
_start:
{
lean_object* v___x_2583_; lean_object* v___x_2584_; 
v___x_2583_ = lean_box(0);
v___x_2584_ = l_Lean_RBNode_lowerBound___redArg(v_cmp_2580_, v_x_2581_, v_x_2582_, v___x_2583_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_lowerBound(lean_object* v_00_u03b1_2585_, lean_object* v_00_u03b2_2586_, lean_object* v_cmp_2587_, lean_object* v_x_2588_, lean_object* v_x_2589_){
_start:
{
lean_object* v___x_2590_; lean_object* v___x_2591_; 
v___x_2590_ = lean_box(0);
v___x_2591_ = l_Lean_RBNode_lowerBound___redArg(v_cmp_2587_, v_x_2588_, v_x_2589_, v___x_2590_);
return v___x_2591_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_contains___redArg(lean_object* v_cmp_2592_, lean_object* v_t_2593_, lean_object* v_a_2594_){
_start:
{
lean_object* v___x_2595_; 
v___x_2595_ = l_Lean_RBNode_find___redArg(v_cmp_2592_, v_t_2593_, v_a_2594_);
if (lean_obj_tag(v___x_2595_) == 0)
{
uint8_t v___x_2596_; 
v___x_2596_ = 0;
return v___x_2596_;
}
else
{
uint8_t v___x_2597_; 
lean_dec_ref_known(v___x_2595_, 1);
v___x_2597_ = 1;
return v___x_2597_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_contains___redArg___boxed(lean_object* v_cmp_2598_, lean_object* v_t_2599_, lean_object* v_a_2600_){
_start:
{
uint8_t v_res_2601_; lean_object* v_r_2602_; 
v_res_2601_ = l_Lean_RBMap_contains___redArg(v_cmp_2598_, v_t_2599_, v_a_2600_);
v_r_2602_ = lean_box(v_res_2601_);
return v_r_2602_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_contains(lean_object* v_00_u03b1_2603_, lean_object* v_00_u03b2_2604_, lean_object* v_cmp_2605_, lean_object* v_t_2606_, lean_object* v_a_2607_){
_start:
{
lean_object* v___x_2608_; 
v___x_2608_ = l_Lean_RBNode_find___redArg(v_cmp_2605_, v_t_2606_, v_a_2607_);
if (lean_obj_tag(v___x_2608_) == 0)
{
uint8_t v___x_2609_; 
v___x_2609_ = 0;
return v___x_2609_;
}
else
{
uint8_t v___x_2610_; 
lean_dec_ref_known(v___x_2608_, 1);
v___x_2610_ = 1;
return v___x_2610_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_contains___boxed(lean_object* v_00_u03b1_2611_, lean_object* v_00_u03b2_2612_, lean_object* v_cmp_2613_, lean_object* v_t_2614_, lean_object* v_a_2615_){
_start:
{
uint8_t v_res_2616_; lean_object* v_r_2617_; 
v_res_2616_ = l_Lean_RBMap_contains(v_00_u03b1_2611_, v_00_u03b2_2612_, v_cmp_2613_, v_t_2614_, v_a_2615_);
v_r_2617_ = lean_box(v_res_2616_);
return v_r_2617_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fromList___redArg___lam__0(lean_object* v_cmp_2618_, lean_object* v_r_2619_, lean_object* v_p_2620_){
_start:
{
lean_object* v_fst_2621_; lean_object* v_snd_2622_; lean_object* v___x_2623_; 
v_fst_2621_ = lean_ctor_get(v_p_2620_, 0);
lean_inc(v_fst_2621_);
v_snd_2622_ = lean_ctor_get(v_p_2620_, 1);
lean_inc(v_snd_2622_);
lean_dec_ref(v_p_2620_);
v___x_2623_ = l_Lean_RBNode_insert___redArg(v_cmp_2618_, v_r_2619_, v_fst_2621_, v_snd_2622_);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fromList___redArg(lean_object* v_l_2624_, lean_object* v_cmp_2625_){
_start:
{
lean_object* v___f_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___f_2626_ = lean_alloc_closure((void*)(l_Lean_RBMap_fromList___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2626_, 0, v_cmp_2625_);
v___x_2627_ = lean_box(0);
v___x_2628_ = l_List_foldl___redArg(v___f_2626_, v___x_2627_, v_l_2624_);
return v___x_2628_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fromList(lean_object* v_00_u03b1_2629_, lean_object* v_00_u03b2_2630_, lean_object* v_l_2631_, lean_object* v_cmp_2632_){
_start:
{
lean_object* v___f_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___f_2633_ = lean_alloc_closure((void*)(l_Lean_RBMap_fromList___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2633_, 0, v_cmp_2632_);
v___x_2634_ = lean_box(0);
v___x_2635_ = l_List_foldl___redArg(v___f_2633_, v___x_2634_, v_l_2631_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fromArray___redArg___lam__0(lean_object* v_cmp_2636_, lean_object* v_x1_2637_, lean_object* v_x2_2638_){
_start:
{
lean_object* v_fst_2639_; lean_object* v_snd_2640_; lean_object* v___x_2641_; 
v_fst_2639_ = lean_ctor_get(v_x2_2638_, 0);
lean_inc(v_fst_2639_);
v_snd_2640_ = lean_ctor_get(v_x2_2638_, 1);
lean_inc(v_snd_2640_);
lean_dec_ref(v_x2_2638_);
v___x_2641_ = l_Lean_RBNode_insert___redArg(v_cmp_2636_, v_x1_2637_, v_fst_2639_, v_snd_2640_);
return v___x_2641_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fromArray___redArg(lean_object* v_l_2661_, lean_object* v_cmp_2662_){
_start:
{
lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; uint8_t v___x_2667_; 
v___x_2663_ = lean_box(0);
v___x_2664_ = lean_unsigned_to_nat(0u);
v___x_2665_ = lean_array_get_size(v_l_2661_);
v___x_2666_ = ((lean_object*)(l_Lean_RBMap_fromArray___redArg___closed__9));
v___x_2667_ = lean_nat_dec_lt(v___x_2664_, v___x_2665_);
if (v___x_2667_ == 0)
{
lean_dec_ref(v_cmp_2662_);
lean_dec_ref(v_l_2661_);
return v___x_2663_;
}
else
{
lean_object* v___f_2668_; size_t v___x_2669_; size_t v___x_2670_; lean_object* v___x_2671_; 
v___f_2668_ = lean_alloc_closure((void*)(l_Lean_RBMap_fromArray___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2668_, 0, v_cmp_2662_);
v___x_2669_ = ((size_t)0ULL);
v___x_2670_ = lean_usize_of_nat(v___x_2665_);
v___x_2671_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2666_, v___f_2668_, v_l_2661_, v___x_2669_, v___x_2670_, v___x_2663_);
return v___x_2671_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_fromArray(lean_object* v_00_u03b1_2672_, lean_object* v_00_u03b2_2673_, lean_object* v_l_2674_, lean_object* v_cmp_2675_){
_start:
{
lean_object* v___x_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; uint8_t v___x_2680_; 
v___x_2676_ = lean_box(0);
v___x_2677_ = lean_unsigned_to_nat(0u);
v___x_2678_ = lean_array_get_size(v_l_2674_);
v___x_2679_ = ((lean_object*)(l_Lean_RBMap_fromArray___redArg___closed__9));
v___x_2680_ = lean_nat_dec_lt(v___x_2677_, v___x_2678_);
if (v___x_2680_ == 0)
{
lean_dec_ref(v_cmp_2675_);
lean_dec_ref(v_l_2674_);
return v___x_2676_;
}
else
{
lean_object* v___f_2681_; size_t v___x_2682_; size_t v___x_2683_; lean_object* v___x_2684_; 
v___f_2681_ = lean_alloc_closure((void*)(l_Lean_RBMap_fromArray___redArg___lam__0), 3, 1);
lean_closure_set(v___f_2681_, 0, v_cmp_2675_);
v___x_2682_ = ((size_t)0ULL);
v___x_2683_ = lean_usize_of_nat(v___x_2678_);
v___x_2684_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2679_, v___f_2681_, v_l_2674_, v___x_2682_, v___x_2683_, v___x_2676_);
return v___x_2684_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_all___redArg(lean_object* v_x_2685_, lean_object* v_x_2686_){
_start:
{
uint8_t v___x_2687_; 
v___x_2687_ = l_Lean_RBNode_all___redArg(v_x_2686_, v_x_2685_);
return v___x_2687_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_all___redArg___boxed(lean_object* v_x_2688_, lean_object* v_x_2689_){
_start:
{
uint8_t v_res_2690_; lean_object* v_r_2691_; 
v_res_2690_ = l_Lean_RBMap_all___redArg(v_x_2688_, v_x_2689_);
v_r_2691_ = lean_box(v_res_2690_);
return v_r_2691_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_all(lean_object* v_00_u03b1_2692_, lean_object* v_00_u03b2_2693_, lean_object* v_cmp_2694_, lean_object* v_x_2695_, lean_object* v_x_2696_){
_start:
{
uint8_t v___x_2697_; 
v___x_2697_ = l_Lean_RBNode_all___redArg(v_x_2696_, v_x_2695_);
return v___x_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_all___boxed(lean_object* v_00_u03b1_2698_, lean_object* v_00_u03b2_2699_, lean_object* v_cmp_2700_, lean_object* v_x_2701_, lean_object* v_x_2702_){
_start:
{
uint8_t v_res_2703_; lean_object* v_r_2704_; 
v_res_2703_ = l_Lean_RBMap_all(v_00_u03b1_2698_, v_00_u03b2_2699_, v_cmp_2700_, v_x_2701_, v_x_2702_);
lean_dec_ref(v_cmp_2700_);
v_r_2704_ = lean_box(v_res_2703_);
return v_r_2704_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_any___redArg(lean_object* v_x_2705_, lean_object* v_x_2706_){
_start:
{
uint8_t v___x_2707_; 
v___x_2707_ = l_Lean_RBNode_any___redArg(v_x_2706_, v_x_2705_);
return v___x_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_any___redArg___boxed(lean_object* v_x_2708_, lean_object* v_x_2709_){
_start:
{
uint8_t v_res_2710_; lean_object* v_r_2711_; 
v_res_2710_ = l_Lean_RBMap_any___redArg(v_x_2708_, v_x_2709_);
v_r_2711_ = lean_box(v_res_2710_);
return v_r_2711_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBMap_any(lean_object* v_00_u03b1_2712_, lean_object* v_00_u03b2_2713_, lean_object* v_cmp_2714_, lean_object* v_x_2715_, lean_object* v_x_2716_){
_start:
{
uint8_t v___x_2717_; 
v___x_2717_ = l_Lean_RBNode_any___redArg(v_x_2716_, v_x_2715_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_any___boxed(lean_object* v_00_u03b1_2718_, lean_object* v_00_u03b2_2719_, lean_object* v_cmp_2720_, lean_object* v_x_2721_, lean_object* v_x_2722_){
_start:
{
uint8_t v_res_2723_; lean_object* v_r_2724_; 
v_res_2723_ = l_Lean_RBMap_any(v_00_u03b1_2718_, v_00_u03b2_2719_, v_cmp_2720_, v_x_2721_, v_x_2722_);
lean_dec_ref(v_cmp_2720_);
v_r_2724_ = lean_box(v_res_2723_);
return v_r_2724_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg(lean_object* v_x_2725_, lean_object* v_x_2726_){
_start:
{
if (lean_obj_tag(v_x_2726_) == 0)
{
return v_x_2725_;
}
else
{
lean_object* v_lchild_2727_; lean_object* v_rchild_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v_lchild_2727_ = lean_ctor_get(v_x_2726_, 0);
v_rchild_2728_ = lean_ctor_get(v_x_2726_, 3);
v___x_2729_ = l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg(v_x_2725_, v_lchild_2727_);
v___x_2730_ = lean_unsigned_to_nat(1u);
v___x_2731_ = lean_nat_add(v___x_2729_, v___x_2730_);
lean_dec(v___x_2729_);
v_x_2725_ = v___x_2731_;
v_x_2726_ = v_rchild_2728_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg___boxed(lean_object* v_x_2733_, lean_object* v_x_2734_){
_start:
{
lean_object* v_res_2735_; 
v_res_2735_ = l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg(v_x_2733_, v_x_2734_);
lean_dec(v_x_2734_);
return v_res_2735_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_size___redArg(lean_object* v_m_2736_){
_start:
{
lean_object* v___x_2737_; lean_object* v___x_2738_; 
v___x_2737_ = lean_unsigned_to_nat(0u);
v___x_2738_ = l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg(v___x_2737_, v_m_2736_);
return v___x_2738_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_size___redArg___boxed(lean_object* v_m_2739_){
_start:
{
lean_object* v_res_2740_; 
v_res_2740_ = l_Lean_RBMap_size___redArg(v_m_2739_);
lean_dec(v_m_2739_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_size(lean_object* v_00_u03b1_2741_, lean_object* v_00_u03b2_2742_, lean_object* v_cmp_2743_, lean_object* v_m_2744_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = l_Lean_RBMap_size___redArg(v_m_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_size___boxed(lean_object* v_00_u03b1_2746_, lean_object* v_00_u03b2_2747_, lean_object* v_cmp_2748_, lean_object* v_m_2749_){
_start:
{
lean_object* v_res_2750_; 
v_res_2750_ = l_Lean_RBMap_size(v_00_u03b1_2746_, v_00_u03b2_2747_, v_cmp_2748_, v_m_2749_);
lean_dec(v_m_2749_);
lean_dec_ref(v_cmp_2748_);
return v_res_2750_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0(lean_object* v_00_u03b1_2751_, lean_object* v_00_u03b2_2752_, lean_object* v_x_2753_, lean_object* v_x_2754_){
_start:
{
lean_object* v___x_2755_; 
v___x_2755_ = l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___redArg(v_x_2753_, v_x_2754_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0___boxed(lean_object* v_00_u03b1_2756_, lean_object* v_00_u03b2_2757_, lean_object* v_x_2758_, lean_object* v_x_2759_){
_start:
{
lean_object* v_res_2760_; 
v_res_2760_ = l_Lean_RBNode_fold___at___00Lean_RBMap_size_spec__0(v_00_u03b1_2756_, v_00_u03b2_2757_, v_x_2758_, v_x_2759_);
lean_dec(v_x_2759_);
return v_res_2760_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg___lam__0(lean_object* v___y_2761_, lean_object* v___y_2762_){
_start:
{
uint8_t v___x_2763_; 
v___x_2763_ = lean_nat_dec_le(v___y_2761_, v___y_2762_);
if (v___x_2763_ == 0)
{
lean_inc(v___y_2761_);
return v___y_2761_;
}
else
{
lean_inc(v___y_2762_);
return v___y_2762_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg___lam__0___boxed(lean_object* v___y_2764_, lean_object* v___y_2765_){
_start:
{
lean_object* v_res_2766_; 
v_res_2766_ = l_Lean_RBMap_maxDepth___redArg___lam__0(v___y_2764_, v___y_2765_);
lean_dec(v___y_2765_);
lean_dec(v___y_2764_);
return v_res_2766_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg(lean_object* v_t_2768_){
_start:
{
lean_object* v___f_2769_; lean_object* v___x_2770_; 
v___f_2769_ = ((lean_object*)(l_Lean_RBMap_maxDepth___redArg___closed__0));
v___x_2770_ = l_Lean_RBNode_depth___redArg(v___f_2769_, v_t_2768_);
return v___x_2770_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___redArg___boxed(lean_object* v_t_2771_){
_start:
{
lean_object* v_res_2772_; 
v_res_2772_ = l_Lean_RBMap_maxDepth___redArg(v_t_2771_);
lean_dec(v_t_2771_);
return v_res_2772_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth(lean_object* v_00_u03b1_2773_, lean_object* v_00_u03b2_2774_, lean_object* v_cmp_2775_, lean_object* v_t_2776_){
_start:
{
lean_object* v___x_2777_; 
v___x_2777_ = l_Lean_RBMap_maxDepth___redArg(v_t_2776_);
return v___x_2777_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_maxDepth___boxed(lean_object* v_00_u03b1_2778_, lean_object* v_00_u03b2_2779_, lean_object* v_cmp_2780_, lean_object* v_t_2781_){
_start:
{
lean_object* v_res_2782_; 
v_res_2782_ = l_Lean_RBMap_maxDepth(v_00_u03b1_2778_, v_00_u03b2_2779_, v_cmp_2780_, v_t_2781_);
lean_dec(v_t_2781_);
lean_dec_ref(v_cmp_2780_);
return v_res_2782_;
}
}
static lean_object* _init_l_Lean_RBMap_min_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; 
v___x_2786_ = ((lean_object*)(l_Lean_RBMap_min_x21___redArg___closed__2));
v___x_2787_ = lean_unsigned_to_nat(14u);
v___x_2788_ = lean_unsigned_to_nat(386u);
v___x_2789_ = ((lean_object*)(l_Lean_RBMap_min_x21___redArg___closed__1));
v___x_2790_ = ((lean_object*)(l_Lean_RBMap_min_x21___redArg___closed__0));
v___x_2791_ = l_mkPanicMessageWithDecl(v___x_2790_, v___x_2789_, v___x_2788_, v___x_2787_, v___x_2786_);
return v___x_2791_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21___redArg(lean_object* v_inst_2792_, lean_object* v_inst_2793_, lean_object* v_t_2794_){
_start:
{
lean_object* v___x_2795_; 
v___x_2795_ = l_Lean_RBNode_min___redArg(v_t_2794_);
if (lean_obj_tag(v___x_2795_) == 0)
{
lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; 
v___x_2796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2796_, 0, v_inst_2792_);
lean_ctor_set(v___x_2796_, 1, v_inst_2793_);
v___x_2797_ = lean_obj_once(&l_Lean_RBMap_min_x21___redArg___closed__3, &l_Lean_RBMap_min_x21___redArg___closed__3_once, _init_l_Lean_RBMap_min_x21___redArg___closed__3);
v___x_2798_ = l_panic___redArg(v___x_2796_, v___x_2797_);
lean_dec_ref_known(v___x_2796_, 2);
return v___x_2798_;
}
else
{
lean_object* v_val_2799_; lean_object* v_fst_2800_; lean_object* v_snd_2801_; lean_object* v___x_2803_; uint8_t v_isShared_2804_; uint8_t v_isSharedCheck_2808_; 
lean_dec(v_inst_2793_);
lean_dec(v_inst_2792_);
v_val_2799_ = lean_ctor_get(v___x_2795_, 0);
lean_inc(v_val_2799_);
lean_dec_ref_known(v___x_2795_, 1);
v_fst_2800_ = lean_ctor_get(v_val_2799_, 0);
v_snd_2801_ = lean_ctor_get(v_val_2799_, 1);
v_isSharedCheck_2808_ = !lean_is_exclusive(v_val_2799_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2803_ = v_val_2799_;
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
else
{
lean_inc(v_snd_2801_);
lean_inc(v_fst_2800_);
lean_dec(v_val_2799_);
v___x_2803_ = lean_box(0);
v_isShared_2804_ = v_isSharedCheck_2808_;
goto v_resetjp_2802_;
}
v_resetjp_2802_:
{
lean_object* v___x_2806_; 
if (v_isShared_2804_ == 0)
{
v___x_2806_ = v___x_2803_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v_fst_2800_);
lean_ctor_set(v_reuseFailAlloc_2807_, 1, v_snd_2801_);
v___x_2806_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
return v___x_2806_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21___redArg___boxed(lean_object* v_inst_2809_, lean_object* v_inst_2810_, lean_object* v_t_2811_){
_start:
{
lean_object* v_res_2812_; 
v_res_2812_ = l_Lean_RBMap_min_x21___redArg(v_inst_2809_, v_inst_2810_, v_t_2811_);
lean_dec(v_t_2811_);
return v_res_2812_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21(lean_object* v_00_u03b1_2813_, lean_object* v_00_u03b2_2814_, lean_object* v_cmp_2815_, lean_object* v_inst_2816_, lean_object* v_inst_2817_, lean_object* v_t_2818_){
_start:
{
lean_object* v___x_2819_; 
v___x_2819_ = l_Lean_RBNode_min___redArg(v_t_2818_);
if (lean_obj_tag(v___x_2819_) == 0)
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; 
v___x_2820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2820_, 0, v_inst_2816_);
lean_ctor_set(v___x_2820_, 1, v_inst_2817_);
v___x_2821_ = lean_obj_once(&l_Lean_RBMap_min_x21___redArg___closed__3, &l_Lean_RBMap_min_x21___redArg___closed__3_once, _init_l_Lean_RBMap_min_x21___redArg___closed__3);
v___x_2822_ = l_panic___redArg(v___x_2820_, v___x_2821_);
lean_dec_ref_known(v___x_2820_, 2);
return v___x_2822_;
}
else
{
lean_object* v_val_2823_; lean_object* v_fst_2824_; lean_object* v_snd_2825_; lean_object* v___x_2827_; uint8_t v_isShared_2828_; uint8_t v_isSharedCheck_2832_; 
lean_dec(v_inst_2817_);
lean_dec(v_inst_2816_);
v_val_2823_ = lean_ctor_get(v___x_2819_, 0);
lean_inc(v_val_2823_);
lean_dec_ref_known(v___x_2819_, 1);
v_fst_2824_ = lean_ctor_get(v_val_2823_, 0);
v_snd_2825_ = lean_ctor_get(v_val_2823_, 1);
v_isSharedCheck_2832_ = !lean_is_exclusive(v_val_2823_);
if (v_isSharedCheck_2832_ == 0)
{
v___x_2827_ = v_val_2823_;
v_isShared_2828_ = v_isSharedCheck_2832_;
goto v_resetjp_2826_;
}
else
{
lean_inc(v_snd_2825_);
lean_inc(v_fst_2824_);
lean_dec(v_val_2823_);
v___x_2827_ = lean_box(0);
v_isShared_2828_ = v_isSharedCheck_2832_;
goto v_resetjp_2826_;
}
v_resetjp_2826_:
{
lean_object* v___x_2830_; 
if (v_isShared_2828_ == 0)
{
v___x_2830_ = v___x_2827_;
goto v_reusejp_2829_;
}
else
{
lean_object* v_reuseFailAlloc_2831_; 
v_reuseFailAlloc_2831_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2831_, 0, v_fst_2824_);
lean_ctor_set(v_reuseFailAlloc_2831_, 1, v_snd_2825_);
v___x_2830_ = v_reuseFailAlloc_2831_;
goto v_reusejp_2829_;
}
v_reusejp_2829_:
{
return v___x_2830_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_min_x21___boxed(lean_object* v_00_u03b1_2833_, lean_object* v_00_u03b2_2834_, lean_object* v_cmp_2835_, lean_object* v_inst_2836_, lean_object* v_inst_2837_, lean_object* v_t_2838_){
_start:
{
lean_object* v_res_2839_; 
v_res_2839_ = l_Lean_RBMap_min_x21(v_00_u03b1_2833_, v_00_u03b2_2834_, v_cmp_2835_, v_inst_2836_, v_inst_2837_, v_t_2838_);
lean_dec(v_t_2838_);
lean_dec_ref(v_cmp_2835_);
return v_res_2839_;
}
}
static lean_object* _init_l_Lean_RBMap_max_x21___redArg___closed__1(void){
_start:
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2841_ = ((lean_object*)(l_Lean_RBMap_min_x21___redArg___closed__2));
v___x_2842_ = lean_unsigned_to_nat(14u);
v___x_2843_ = lean_unsigned_to_nat(391u);
v___x_2844_ = ((lean_object*)(l_Lean_RBMap_max_x21___redArg___closed__0));
v___x_2845_ = ((lean_object*)(l_Lean_RBMap_min_x21___redArg___closed__0));
v___x_2846_ = l_mkPanicMessageWithDecl(v___x_2845_, v___x_2844_, v___x_2843_, v___x_2842_, v___x_2841_);
return v___x_2846_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21___redArg(lean_object* v_inst_2847_, lean_object* v_inst_2848_, lean_object* v_t_2849_){
_start:
{
lean_object* v___x_2850_; 
v___x_2850_ = l_Lean_RBNode_max___redArg(v_t_2849_);
if (lean_obj_tag(v___x_2850_) == 0)
{
lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; 
v___x_2851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2851_, 0, v_inst_2847_);
lean_ctor_set(v___x_2851_, 1, v_inst_2848_);
v___x_2852_ = lean_obj_once(&l_Lean_RBMap_max_x21___redArg___closed__1, &l_Lean_RBMap_max_x21___redArg___closed__1_once, _init_l_Lean_RBMap_max_x21___redArg___closed__1);
v___x_2853_ = l_panic___redArg(v___x_2851_, v___x_2852_);
lean_dec_ref_known(v___x_2851_, 2);
return v___x_2853_;
}
else
{
lean_object* v_val_2854_; lean_object* v_fst_2855_; lean_object* v_snd_2856_; lean_object* v___x_2858_; uint8_t v_isShared_2859_; uint8_t v_isSharedCheck_2863_; 
lean_dec(v_inst_2848_);
lean_dec(v_inst_2847_);
v_val_2854_ = lean_ctor_get(v___x_2850_, 0);
lean_inc(v_val_2854_);
lean_dec_ref_known(v___x_2850_, 1);
v_fst_2855_ = lean_ctor_get(v_val_2854_, 0);
v_snd_2856_ = lean_ctor_get(v_val_2854_, 1);
v_isSharedCheck_2863_ = !lean_is_exclusive(v_val_2854_);
if (v_isSharedCheck_2863_ == 0)
{
v___x_2858_ = v_val_2854_;
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
else
{
lean_inc(v_snd_2856_);
lean_inc(v_fst_2855_);
lean_dec(v_val_2854_);
v___x_2858_ = lean_box(0);
v_isShared_2859_ = v_isSharedCheck_2863_;
goto v_resetjp_2857_;
}
v_resetjp_2857_:
{
lean_object* v___x_2861_; 
if (v_isShared_2859_ == 0)
{
v___x_2861_ = v___x_2858_;
goto v_reusejp_2860_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_fst_2855_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v_snd_2856_);
v___x_2861_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2860_;
}
v_reusejp_2860_:
{
return v___x_2861_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21___redArg___boxed(lean_object* v_inst_2864_, lean_object* v_inst_2865_, lean_object* v_t_2866_){
_start:
{
lean_object* v_res_2867_; 
v_res_2867_ = l_Lean_RBMap_max_x21___redArg(v_inst_2864_, v_inst_2865_, v_t_2866_);
lean_dec(v_t_2866_);
return v_res_2867_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21(lean_object* v_00_u03b1_2868_, lean_object* v_00_u03b2_2869_, lean_object* v_cmp_2870_, lean_object* v_inst_2871_, lean_object* v_inst_2872_, lean_object* v_t_2873_){
_start:
{
lean_object* v___x_2874_; 
v___x_2874_ = l_Lean_RBNode_max___redArg(v_t_2873_);
if (lean_obj_tag(v___x_2874_) == 0)
{
lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; 
v___x_2875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2875_, 0, v_inst_2871_);
lean_ctor_set(v___x_2875_, 1, v_inst_2872_);
v___x_2876_ = lean_obj_once(&l_Lean_RBMap_max_x21___redArg___closed__1, &l_Lean_RBMap_max_x21___redArg___closed__1_once, _init_l_Lean_RBMap_max_x21___redArg___closed__1);
v___x_2877_ = l_panic___redArg(v___x_2875_, v___x_2876_);
lean_dec_ref_known(v___x_2875_, 2);
return v___x_2877_;
}
else
{
lean_object* v_val_2878_; lean_object* v_fst_2879_; lean_object* v_snd_2880_; lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2887_; 
lean_dec(v_inst_2872_);
lean_dec(v_inst_2871_);
v_val_2878_ = lean_ctor_get(v___x_2874_, 0);
lean_inc(v_val_2878_);
lean_dec_ref_known(v___x_2874_, 1);
v_fst_2879_ = lean_ctor_get(v_val_2878_, 0);
v_snd_2880_ = lean_ctor_get(v_val_2878_, 1);
v_isSharedCheck_2887_ = !lean_is_exclusive(v_val_2878_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2882_ = v_val_2878_;
v_isShared_2883_ = v_isSharedCheck_2887_;
goto v_resetjp_2881_;
}
else
{
lean_inc(v_snd_2880_);
lean_inc(v_fst_2879_);
lean_dec(v_val_2878_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2887_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___x_2885_; 
if (v_isShared_2883_ == 0)
{
v___x_2885_ = v___x_2882_;
goto v_reusejp_2884_;
}
else
{
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_fst_2879_);
lean_ctor_set(v_reuseFailAlloc_2886_, 1, v_snd_2880_);
v___x_2885_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
return v___x_2885_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_max_x21___boxed(lean_object* v_00_u03b1_2888_, lean_object* v_00_u03b2_2889_, lean_object* v_cmp_2890_, lean_object* v_inst_2891_, lean_object* v_inst_2892_, lean_object* v_t_2893_){
_start:
{
lean_object* v_res_2894_; 
v_res_2894_ = l_Lean_RBMap_max_x21(v_00_u03b1_2888_, v_00_u03b2_2889_, v_cmp_2890_, v_inst_2891_, v_inst_2892_, v_t_2893_);
lean_dec(v_t_2893_);
lean_dec_ref(v_cmp_2890_);
return v_res_2894_;
}
}
static lean_object* _init_l_Lean_RBMap_find_x21___redArg___closed__2(void){
_start:
{
lean_object* v___x_2897_; lean_object* v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2897_ = ((lean_object*)(l_Lean_RBMap_find_x21___redArg___closed__1));
v___x_2898_ = lean_unsigned_to_nat(14u);
v___x_2899_ = lean_unsigned_to_nat(397u);
v___x_2900_ = ((lean_object*)(l_Lean_RBMap_find_x21___redArg___closed__0));
v___x_2901_ = ((lean_object*)(l_Lean_RBMap_min_x21___redArg___closed__0));
v___x_2902_ = l_mkPanicMessageWithDecl(v___x_2901_, v___x_2900_, v___x_2899_, v___x_2898_, v___x_2897_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21___redArg(lean_object* v_cmp_2903_, lean_object* v_inst_2904_, lean_object* v_t_2905_, lean_object* v_k_2906_){
_start:
{
lean_object* v___x_2907_; 
v___x_2907_ = l_Lean_RBNode_find___redArg(v_cmp_2903_, v_t_2905_, v_k_2906_);
if (lean_obj_tag(v___x_2907_) == 0)
{
lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2908_ = lean_obj_once(&l_Lean_RBMap_find_x21___redArg___closed__2, &l_Lean_RBMap_find_x21___redArg___closed__2_once, _init_l_Lean_RBMap_find_x21___redArg___closed__2);
v___x_2909_ = l_panic___redArg(v_inst_2904_, v___x_2908_);
return v___x_2909_;
}
else
{
lean_object* v_val_2910_; 
v_val_2910_ = lean_ctor_get(v___x_2907_, 0);
lean_inc(v_val_2910_);
lean_dec_ref_known(v___x_2907_, 1);
return v_val_2910_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21___redArg___boxed(lean_object* v_cmp_2911_, lean_object* v_inst_2912_, lean_object* v_t_2913_, lean_object* v_k_2914_){
_start:
{
lean_object* v_res_2915_; 
v_res_2915_ = l_Lean_RBMap_find_x21___redArg(v_cmp_2911_, v_inst_2912_, v_t_2913_, v_k_2914_);
lean_dec(v_inst_2912_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21(lean_object* v_00_u03b1_2916_, lean_object* v_00_u03b2_2917_, lean_object* v_cmp_2918_, lean_object* v_inst_2919_, lean_object* v_t_2920_, lean_object* v_k_2921_){
_start:
{
lean_object* v___x_2922_; 
v___x_2922_ = l_Lean_RBNode_find___redArg(v_cmp_2918_, v_t_2920_, v_k_2921_);
if (lean_obj_tag(v___x_2922_) == 0)
{
lean_object* v___x_2923_; lean_object* v___x_2924_; 
v___x_2923_ = lean_obj_once(&l_Lean_RBMap_find_x21___redArg___closed__2, &l_Lean_RBMap_find_x21___redArg___closed__2_once, _init_l_Lean_RBMap_find_x21___redArg___closed__2);
v___x_2924_ = l_panic___redArg(v_inst_2919_, v___x_2923_);
return v___x_2924_;
}
else
{
lean_object* v_val_2925_; 
v_val_2925_ = lean_ctor_get(v___x_2922_, 0);
lean_inc(v_val_2925_);
lean_dec_ref_known(v___x_2922_, 1);
return v_val_2925_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_find_x21___boxed(lean_object* v_00_u03b1_2926_, lean_object* v_00_u03b2_2927_, lean_object* v_cmp_2928_, lean_object* v_inst_2929_, lean_object* v_t_2930_, lean_object* v_k_2931_){
_start:
{
lean_object* v_res_2932_; 
v_res_2932_ = l_Lean_RBMap_find_x21(v_00_u03b1_2926_, v_00_u03b2_2927_, v_cmp_2928_, v_inst_2929_, v_t_2930_, v_k_2931_);
lean_dec(v_inst_2929_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(lean_object* v_cmp_2933_, lean_object* v_x_2934_, lean_object* v_x_2935_, lean_object* v_x_2936_){
_start:
{
if (lean_obj_tag(v_x_2934_) == 0)
{
uint8_t v___x_2937_; lean_object* v___x_2938_; 
lean_dec_ref(v_cmp_2933_);
v___x_2937_ = 0;
v___x_2938_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_2938_, 0, v_x_2934_);
lean_ctor_set(v___x_2938_, 1, v_x_2935_);
lean_ctor_set(v___x_2938_, 2, v_x_2936_);
lean_ctor_set(v___x_2938_, 3, v_x_2934_);
lean_ctor_set_uint8(v___x_2938_, sizeof(void*)*4, v___x_2937_);
return v___x_2938_;
}
else
{
uint8_t v_color_2939_; 
v_color_2939_ = lean_ctor_get_uint8(v_x_2934_, sizeof(void*)*4);
if (v_color_2939_ == 0)
{
lean_object* v_lchild_2940_; lean_object* v_key_2941_; lean_object* v_val_2942_; lean_object* v_rchild_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2960_; 
v_lchild_2940_ = lean_ctor_get(v_x_2934_, 0);
v_key_2941_ = lean_ctor_get(v_x_2934_, 1);
v_val_2942_ = lean_ctor_get(v_x_2934_, 2);
v_rchild_2943_ = lean_ctor_get(v_x_2934_, 3);
v_isSharedCheck_2960_ = !lean_is_exclusive(v_x_2934_);
if (v_isSharedCheck_2960_ == 0)
{
v___x_2945_ = v_x_2934_;
v_isShared_2946_ = v_isSharedCheck_2960_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_rchild_2943_);
lean_inc(v_val_2942_);
lean_inc(v_key_2941_);
lean_inc(v_lchild_2940_);
lean_dec(v_x_2934_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2960_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2947_; uint8_t v___x_2948_; 
lean_inc_ref(v_cmp_2933_);
lean_inc(v_key_2941_);
lean_inc(v_x_2935_);
v___x_2947_ = lean_apply_2(v_cmp_2933_, v_x_2935_, v_key_2941_);
v___x_2948_ = lean_unbox(v___x_2947_);
switch(v___x_2948_)
{
case 0:
{
lean_object* v___x_2949_; lean_object* v___x_2951_; 
v___x_2949_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(v_cmp_2933_, v_lchild_2940_, v_x_2935_, v_x_2936_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 0, v___x_2949_);
v___x_2951_ = v___x_2945_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2952_; 
v_reuseFailAlloc_2952_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2952_, 0, v___x_2949_);
lean_ctor_set(v_reuseFailAlloc_2952_, 1, v_key_2941_);
lean_ctor_set(v_reuseFailAlloc_2952_, 2, v_val_2942_);
lean_ctor_set(v_reuseFailAlloc_2952_, 3, v_rchild_2943_);
lean_ctor_set_uint8(v_reuseFailAlloc_2952_, sizeof(void*)*4, v_color_2939_);
v___x_2951_ = v_reuseFailAlloc_2952_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
return v___x_2951_;
}
}
case 1:
{
lean_object* v___x_2954_; 
lean_dec(v_val_2942_);
lean_dec(v_key_2941_);
lean_dec_ref(v_cmp_2933_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 2, v_x_2936_);
lean_ctor_set(v___x_2945_, 1, v_x_2935_);
v___x_2954_ = v___x_2945_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2955_; 
v_reuseFailAlloc_2955_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2955_, 0, v_lchild_2940_);
lean_ctor_set(v_reuseFailAlloc_2955_, 1, v_x_2935_);
lean_ctor_set(v_reuseFailAlloc_2955_, 2, v_x_2936_);
lean_ctor_set(v_reuseFailAlloc_2955_, 3, v_rchild_2943_);
lean_ctor_set_uint8(v_reuseFailAlloc_2955_, sizeof(void*)*4, v_color_2939_);
v___x_2954_ = v_reuseFailAlloc_2955_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
return v___x_2954_;
}
}
default: 
{
lean_object* v___x_2956_; lean_object* v___x_2958_; 
v___x_2956_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(v_cmp_2933_, v_rchild_2943_, v_x_2935_, v_x_2936_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 3, v___x_2956_);
v___x_2958_ = v___x_2945_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2959_; 
v_reuseFailAlloc_2959_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2959_, 0, v_lchild_2940_);
lean_ctor_set(v_reuseFailAlloc_2959_, 1, v_key_2941_);
lean_ctor_set(v_reuseFailAlloc_2959_, 2, v_val_2942_);
lean_ctor_set(v_reuseFailAlloc_2959_, 3, v___x_2956_);
lean_ctor_set_uint8(v_reuseFailAlloc_2959_, sizeof(void*)*4, v_color_2939_);
v___x_2958_ = v_reuseFailAlloc_2959_;
goto v_reusejp_2957_;
}
v_reusejp_2957_:
{
return v___x_2958_;
}
}
}
}
}
else
{
lean_object* v_lchild_2961_; lean_object* v_key_2962_; lean_object* v_val_2963_; lean_object* v_rchild_2964_; lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_3163_; 
v_lchild_2961_ = lean_ctor_get(v_x_2934_, 0);
v_key_2962_ = lean_ctor_get(v_x_2934_, 1);
v_val_2963_ = lean_ctor_get(v_x_2934_, 2);
v_rchild_2964_ = lean_ctor_get(v_x_2934_, 3);
v_isSharedCheck_3163_ = !lean_is_exclusive(v_x_2934_);
if (v_isSharedCheck_3163_ == 0)
{
v___x_2966_ = v_x_2934_;
v_isShared_2967_ = v_isSharedCheck_3163_;
goto v_resetjp_2965_;
}
else
{
lean_inc(v_rchild_2964_);
lean_inc(v_val_2963_);
lean_inc(v_key_2962_);
lean_inc(v_lchild_2961_);
lean_dec(v_x_2934_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_3163_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
lean_object* v___x_2968_; uint8_t v___x_2969_; 
lean_inc_ref(v_cmp_2933_);
lean_inc(v_key_2962_);
lean_inc(v_x_2935_);
v___x_2968_ = lean_apply_2(v_cmp_2933_, v_x_2935_, v_key_2962_);
v___x_2969_ = lean_unbox(v___x_2968_);
switch(v___x_2969_)
{
case 0:
{
lean_object* v___x_2970_; uint8_t v_color_2971_; lean_object* v_lchild_2972_; lean_object* v_key_2973_; lean_object* v_val_2974_; lean_object* v_rchild_2975_; lean_object* v_a_2977_; lean_object* v_kx_2978_; lean_object* v_vx_2979_; lean_object* v_b_2980_; lean_object* v_ky_2981_; lean_object* v_vy_2982_; lean_object* v_c_2983_; lean_object* v_kz_2984_; lean_object* v_vz_2985_; lean_object* v_d_2986_; 
v___x_2970_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(v_cmp_2933_, v_lchild_2961_, v_x_2935_, v_x_2936_);
v_color_2971_ = lean_ctor_get_uint8(v___x_2970_, sizeof(void*)*4);
v_lchild_2972_ = lean_ctor_get(v___x_2970_, 0);
lean_inc(v_lchild_2972_);
v_key_2973_ = lean_ctor_get(v___x_2970_, 1);
v_val_2974_ = lean_ctor_get(v___x_2970_, 2);
v_rchild_2975_ = lean_ctor_get(v___x_2970_, 3);
lean_inc(v_rchild_2975_);
if (v_color_2971_ == 0)
{
if (lean_obj_tag(v_lchild_2972_) == 0)
{
if (lean_obj_tag(v_rchild_2975_) == 0)
{
lean_object* v___x_2993_; uint8_t v_isShared_2994_; uint8_t v_isSharedCheck_2999_; 
lean_inc(v_val_2974_);
lean_inc(v_key_2973_);
lean_del_object(v___x_2966_);
v_isSharedCheck_2999_ = !lean_is_exclusive(v___x_2970_);
if (v_isSharedCheck_2999_ == 0)
{
lean_object* v_unused_3000_; lean_object* v_unused_3001_; lean_object* v_unused_3002_; lean_object* v_unused_3003_; 
v_unused_3000_ = lean_ctor_get(v___x_2970_, 3);
lean_dec(v_unused_3000_);
v_unused_3001_ = lean_ctor_get(v___x_2970_, 2);
lean_dec(v_unused_3001_);
v_unused_3002_ = lean_ctor_get(v___x_2970_, 1);
lean_dec(v_unused_3002_);
v_unused_3003_ = lean_ctor_get(v___x_2970_, 0);
lean_dec(v_unused_3003_);
v___x_2993_ = v___x_2970_;
v_isShared_2994_ = v_isSharedCheck_2999_;
goto v_resetjp_2992_;
}
else
{
lean_dec(v___x_2970_);
v___x_2993_ = lean_box(0);
v_isShared_2994_ = v_isSharedCheck_2999_;
goto v_resetjp_2992_;
}
v_resetjp_2992_:
{
lean_object* v___x_2996_; 
if (v_isShared_2994_ == 0)
{
lean_ctor_set(v___x_2993_, 0, v_rchild_2975_);
v___x_2996_ = v___x_2993_;
goto v_reusejp_2995_;
}
else
{
lean_object* v_reuseFailAlloc_2998_; 
v_reuseFailAlloc_2998_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2998_, 0, v_rchild_2975_);
lean_ctor_set(v_reuseFailAlloc_2998_, 1, v_key_2973_);
lean_ctor_set(v_reuseFailAlloc_2998_, 2, v_val_2974_);
lean_ctor_set(v_reuseFailAlloc_2998_, 3, v_rchild_2975_);
lean_ctor_set_uint8(v_reuseFailAlloc_2998_, sizeof(void*)*4, v_color_2971_);
v___x_2996_ = v_reuseFailAlloc_2998_;
goto v_reusejp_2995_;
}
v_reusejp_2995_:
{
lean_object* v___x_2997_; 
v___x_2997_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_2997_, 0, v___x_2996_);
lean_ctor_set(v___x_2997_, 1, v_key_2962_);
lean_ctor_set(v___x_2997_, 2, v_val_2963_);
lean_ctor_set(v___x_2997_, 3, v_rchild_2964_);
lean_ctor_set_uint8(v___x_2997_, sizeof(void*)*4, v_color_2939_);
return v___x_2997_;
}
}
}
else
{
uint8_t v_color_3004_; 
v_color_3004_ = lean_ctor_get_uint8(v_rchild_2975_, sizeof(void*)*4);
if (v_color_3004_ == 0)
{
lean_object* v_lchild_3005_; lean_object* v_key_3006_; lean_object* v_val_3007_; lean_object* v_rchild_3008_; 
lean_inc(v_val_2974_);
lean_inc(v_key_2973_);
lean_dec(v___x_2970_);
v_lchild_3005_ = lean_ctor_get(v_rchild_2975_, 0);
lean_inc(v_lchild_3005_);
v_key_3006_ = lean_ctor_get(v_rchild_2975_, 1);
lean_inc(v_key_3006_);
v_val_3007_ = lean_ctor_get(v_rchild_2975_, 2);
lean_inc(v_val_3007_);
v_rchild_3008_ = lean_ctor_get(v_rchild_2975_, 3);
lean_inc(v_rchild_3008_);
lean_dec_ref_known(v_rchild_2975_, 4);
v_a_2977_ = v_lchild_2972_;
v_kx_2978_ = v_key_2973_;
v_vx_2979_ = v_val_2974_;
v_b_2980_ = v_lchild_3005_;
v_ky_2981_ = v_key_3006_;
v_vy_2982_ = v_val_3007_;
v_c_2983_ = v_rchild_3008_;
v_kz_2984_ = v_key_2962_;
v_vz_2985_ = v_val_2963_;
v_d_2986_ = v_rchild_2964_;
goto v___jp_2976_;
}
else
{
lean_object* v___x_3010_; uint8_t v_isShared_3011_; uint8_t v_isSharedCheck_3015_; 
lean_del_object(v___x_2966_);
v_isSharedCheck_3015_ = !lean_is_exclusive(v_rchild_2975_);
if (v_isSharedCheck_3015_ == 0)
{
lean_object* v_unused_3016_; lean_object* v_unused_3017_; lean_object* v_unused_3018_; lean_object* v_unused_3019_; 
v_unused_3016_ = lean_ctor_get(v_rchild_2975_, 3);
lean_dec(v_unused_3016_);
v_unused_3017_ = lean_ctor_get(v_rchild_2975_, 2);
lean_dec(v_unused_3017_);
v_unused_3018_ = lean_ctor_get(v_rchild_2975_, 1);
lean_dec(v_unused_3018_);
v_unused_3019_ = lean_ctor_get(v_rchild_2975_, 0);
lean_dec(v_unused_3019_);
v___x_3010_ = v_rchild_2975_;
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
else
{
lean_dec(v_rchild_2975_);
v___x_3010_ = lean_box(0);
v_isShared_3011_ = v_isSharedCheck_3015_;
goto v_resetjp_3009_;
}
v_resetjp_3009_:
{
lean_object* v___x_3013_; 
if (v_isShared_3011_ == 0)
{
lean_ctor_set(v___x_3010_, 3, v_rchild_2964_);
lean_ctor_set(v___x_3010_, 2, v_val_2963_);
lean_ctor_set(v___x_3010_, 1, v_key_2962_);
lean_ctor_set(v___x_3010_, 0, v___x_2970_);
v___x_3013_ = v___x_3010_;
goto v_reusejp_3012_;
}
else
{
lean_object* v_reuseFailAlloc_3014_; 
v_reuseFailAlloc_3014_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3014_, 0, v___x_2970_);
lean_ctor_set(v_reuseFailAlloc_3014_, 1, v_key_2962_);
lean_ctor_set(v_reuseFailAlloc_3014_, 2, v_val_2963_);
lean_ctor_set(v_reuseFailAlloc_3014_, 3, v_rchild_2964_);
v___x_3013_ = v_reuseFailAlloc_3014_;
goto v_reusejp_3012_;
}
v_reusejp_3012_:
{
lean_ctor_set_uint8(v___x_3013_, sizeof(void*)*4, v_color_2939_);
return v___x_3013_;
}
}
}
}
}
else
{
uint8_t v_color_3020_; 
v_color_3020_ = lean_ctor_get_uint8(v_lchild_2972_, sizeof(void*)*4);
if (v_color_3020_ == 0)
{
lean_object* v_lchild_3021_; lean_object* v_key_3022_; lean_object* v_val_3023_; lean_object* v_rchild_3024_; 
lean_inc(v_val_2974_);
lean_inc(v_key_2973_);
lean_dec(v___x_2970_);
v_lchild_3021_ = lean_ctor_get(v_lchild_2972_, 0);
lean_inc(v_lchild_3021_);
v_key_3022_ = lean_ctor_get(v_lchild_2972_, 1);
lean_inc(v_key_3022_);
v_val_3023_ = lean_ctor_get(v_lchild_2972_, 2);
lean_inc(v_val_3023_);
v_rchild_3024_ = lean_ctor_get(v_lchild_2972_, 3);
lean_inc(v_rchild_3024_);
lean_dec_ref_known(v_lchild_2972_, 4);
v_a_2977_ = v_lchild_3021_;
v_kx_2978_ = v_key_3022_;
v_vx_2979_ = v_val_3023_;
v_b_2980_ = v_rchild_3024_;
v_ky_2981_ = v_key_2973_;
v_vy_2982_ = v_val_2974_;
v_c_2983_ = v_rchild_2975_;
v_kz_2984_ = v_key_2962_;
v_vz_2985_ = v_val_2963_;
v_d_2986_ = v_rchild_2964_;
goto v___jp_2976_;
}
else
{
if (lean_obj_tag(v_rchild_2975_) == 0)
{
lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3031_; 
lean_del_object(v___x_2966_);
v_isSharedCheck_3031_ = !lean_is_exclusive(v_lchild_2972_);
if (v_isSharedCheck_3031_ == 0)
{
lean_object* v_unused_3032_; lean_object* v_unused_3033_; lean_object* v_unused_3034_; lean_object* v_unused_3035_; 
v_unused_3032_ = lean_ctor_get(v_lchild_2972_, 3);
lean_dec(v_unused_3032_);
v_unused_3033_ = lean_ctor_get(v_lchild_2972_, 2);
lean_dec(v_unused_3033_);
v_unused_3034_ = lean_ctor_get(v_lchild_2972_, 1);
lean_dec(v_unused_3034_);
v_unused_3035_ = lean_ctor_get(v_lchild_2972_, 0);
lean_dec(v_unused_3035_);
v___x_3026_ = v_lchild_2972_;
v_isShared_3027_ = v_isSharedCheck_3031_;
goto v_resetjp_3025_;
}
else
{
lean_dec(v_lchild_2972_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3031_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
lean_object* v___x_3029_; 
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 3, v_rchild_2964_);
lean_ctor_set(v___x_3026_, 2, v_val_2963_);
lean_ctor_set(v___x_3026_, 1, v_key_2962_);
lean_ctor_set(v___x_3026_, 0, v___x_2970_);
v___x_3029_ = v___x_3026_;
goto v_reusejp_3028_;
}
else
{
lean_object* v_reuseFailAlloc_3030_; 
v_reuseFailAlloc_3030_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3030_, 0, v___x_2970_);
lean_ctor_set(v_reuseFailAlloc_3030_, 1, v_key_2962_);
lean_ctor_set(v_reuseFailAlloc_3030_, 2, v_val_2963_);
lean_ctor_set(v_reuseFailAlloc_3030_, 3, v_rchild_2964_);
v___x_3029_ = v_reuseFailAlloc_3030_;
goto v_reusejp_3028_;
}
v_reusejp_3028_:
{
lean_ctor_set_uint8(v___x_3029_, sizeof(void*)*4, v_color_2939_);
return v___x_3029_;
}
}
}
else
{
lean_object* v___x_3037_; uint8_t v_isShared_3038_; uint8_t v_isSharedCheck_3059_; 
lean_inc(v_val_2974_);
lean_inc(v_key_2973_);
v_isSharedCheck_3059_ = !lean_is_exclusive(v___x_2970_);
if (v_isSharedCheck_3059_ == 0)
{
lean_object* v_unused_3060_; lean_object* v_unused_3061_; lean_object* v_unused_3062_; lean_object* v_unused_3063_; 
v_unused_3060_ = lean_ctor_get(v___x_2970_, 3);
lean_dec(v_unused_3060_);
v_unused_3061_ = lean_ctor_get(v___x_2970_, 2);
lean_dec(v_unused_3061_);
v_unused_3062_ = lean_ctor_get(v___x_2970_, 1);
lean_dec(v_unused_3062_);
v_unused_3063_ = lean_ctor_get(v___x_2970_, 0);
lean_dec(v_unused_3063_);
v___x_3037_ = v___x_2970_;
v_isShared_3038_ = v_isSharedCheck_3059_;
goto v_resetjp_3036_;
}
else
{
lean_dec(v___x_2970_);
v___x_3037_ = lean_box(0);
v_isShared_3038_ = v_isSharedCheck_3059_;
goto v_resetjp_3036_;
}
v_resetjp_3036_:
{
uint8_t v_color_3039_; 
v_color_3039_ = lean_ctor_get_uint8(v_rchild_2975_, sizeof(void*)*4);
if (v_color_3039_ == 0)
{
lean_object* v_lchild_3040_; lean_object* v_key_3041_; lean_object* v_val_3042_; lean_object* v_rchild_3043_; 
lean_del_object(v___x_3037_);
v_lchild_3040_ = lean_ctor_get(v_rchild_2975_, 0);
lean_inc(v_lchild_3040_);
v_key_3041_ = lean_ctor_get(v_rchild_2975_, 1);
lean_inc(v_key_3041_);
v_val_3042_ = lean_ctor_get(v_rchild_2975_, 2);
lean_inc(v_val_3042_);
v_rchild_3043_ = lean_ctor_get(v_rchild_2975_, 3);
lean_inc(v_rchild_3043_);
lean_dec_ref_known(v_rchild_2975_, 4);
v_a_2977_ = v_lchild_2972_;
v_kx_2978_ = v_key_2973_;
v_vx_2979_ = v_val_2974_;
v_b_2980_ = v_lchild_3040_;
v_ky_2981_ = v_key_3041_;
v_vy_2982_ = v_val_3042_;
v_c_2983_ = v_rchild_3043_;
v_kz_2984_ = v_key_2962_;
v_vz_2985_ = v_val_2963_;
v_d_2986_ = v_rchild_2964_;
goto v___jp_2976_;
}
else
{
lean_object* v_lchild_3044_; lean_object* v_key_3045_; lean_object* v_val_3046_; lean_object* v_rchild_3047_; lean_object* v___x_3049_; uint8_t v_isShared_3050_; uint8_t v_isSharedCheck_3058_; 
lean_del_object(v___x_2966_);
v_lchild_3044_ = lean_ctor_get(v_lchild_2972_, 0);
v_key_3045_ = lean_ctor_get(v_lchild_2972_, 1);
v_val_3046_ = lean_ctor_get(v_lchild_2972_, 2);
v_rchild_3047_ = lean_ctor_get(v_lchild_2972_, 3);
v_isSharedCheck_3058_ = !lean_is_exclusive(v_lchild_2972_);
if (v_isSharedCheck_3058_ == 0)
{
v___x_3049_ = v_lchild_2972_;
v_isShared_3050_ = v_isSharedCheck_3058_;
goto v_resetjp_3048_;
}
else
{
lean_inc(v_rchild_3047_);
lean_inc(v_val_3046_);
lean_inc(v_key_3045_);
lean_inc(v_lchild_3044_);
lean_dec(v_lchild_2972_);
v___x_3049_ = lean_box(0);
v_isShared_3050_ = v_isSharedCheck_3058_;
goto v_resetjp_3048_;
}
v_resetjp_3048_:
{
lean_object* v___x_3052_; 
if (v_isShared_3050_ == 0)
{
v___x_3052_ = v___x_3049_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3057_; 
v_reuseFailAlloc_3057_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3057_, 0, v_lchild_3044_);
lean_ctor_set(v_reuseFailAlloc_3057_, 1, v_key_3045_);
lean_ctor_set(v_reuseFailAlloc_3057_, 2, v_val_3046_);
lean_ctor_set(v_reuseFailAlloc_3057_, 3, v_rchild_3047_);
v___x_3052_ = v_reuseFailAlloc_3057_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
lean_object* v___x_3054_; 
lean_ctor_set_uint8(v___x_3052_, sizeof(void*)*4, v_color_3039_);
if (v_isShared_3038_ == 0)
{
lean_ctor_set(v___x_3037_, 0, v___x_3052_);
v___x_3054_ = v___x_3037_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3056_; 
v_reuseFailAlloc_3056_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3056_, 0, v___x_3052_);
lean_ctor_set(v_reuseFailAlloc_3056_, 1, v_key_2973_);
lean_ctor_set(v_reuseFailAlloc_3056_, 2, v_val_2974_);
lean_ctor_set(v_reuseFailAlloc_3056_, 3, v_rchild_2975_);
lean_ctor_set_uint8(v_reuseFailAlloc_3056_, sizeof(void*)*4, v_color_2971_);
v___x_3054_ = v_reuseFailAlloc_3056_;
goto v_reusejp_3053_;
}
v_reusejp_3053_:
{
lean_object* v___x_3055_; 
v___x_3055_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_3055_, 0, v___x_3054_);
lean_ctor_set(v___x_3055_, 1, v_key_2962_);
lean_ctor_set(v___x_3055_, 2, v_val_2963_);
lean_ctor_set(v___x_3055_, 3, v_rchild_2964_);
lean_ctor_set_uint8(v___x_3055_, sizeof(void*)*4, v_color_2939_);
return v___x_3055_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_3064_; 
lean_dec(v_rchild_2975_);
lean_dec(v_lchild_2972_);
lean_del_object(v___x_2966_);
v___x_3064_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_3064_, 0, v___x_2970_);
lean_ctor_set(v___x_3064_, 1, v_key_2962_);
lean_ctor_set(v___x_3064_, 2, v_val_2963_);
lean_ctor_set(v___x_3064_, 3, v_rchild_2964_);
lean_ctor_set_uint8(v___x_3064_, sizeof(void*)*4, v_color_2939_);
return v___x_3064_;
}
v___jp_2976_:
{
lean_object* v___x_2988_; 
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 3, v_b_2980_);
lean_ctor_set(v___x_2966_, 2, v_vx_2979_);
lean_ctor_set(v___x_2966_, 1, v_kx_2978_);
lean_ctor_set(v___x_2966_, 0, v_a_2977_);
v___x_2988_ = v___x_2966_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v_a_2977_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_kx_2978_);
lean_ctor_set(v_reuseFailAlloc_2991_, 2, v_vx_2979_);
lean_ctor_set(v_reuseFailAlloc_2991_, 3, v_b_2980_);
lean_ctor_set_uint8(v_reuseFailAlloc_2991_, sizeof(void*)*4, v_color_2939_);
v___x_2988_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
lean_object* v___x_2989_; lean_object* v___x_2990_; 
v___x_2989_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_2989_, 0, v_c_2983_);
lean_ctor_set(v___x_2989_, 1, v_kz_2984_);
lean_ctor_set(v___x_2989_, 2, v_vz_2985_);
lean_ctor_set(v___x_2989_, 3, v_d_2986_);
lean_ctor_set_uint8(v___x_2989_, sizeof(void*)*4, v_color_2939_);
v___x_2990_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_2990_, 0, v___x_2988_);
lean_ctor_set(v___x_2990_, 1, v_ky_2981_);
lean_ctor_set(v___x_2990_, 2, v_vy_2982_);
lean_ctor_set(v___x_2990_, 3, v___x_2989_);
lean_ctor_set_uint8(v___x_2990_, sizeof(void*)*4, v_color_2971_);
return v___x_2990_;
}
}
}
case 1:
{
lean_object* v___x_3066_; 
lean_dec(v_val_2963_);
lean_dec(v_key_2962_);
lean_dec_ref(v_cmp_2933_);
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 2, v_x_2936_);
lean_ctor_set(v___x_2966_, 1, v_x_2935_);
v___x_3066_ = v___x_2966_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_lchild_2961_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v_x_2935_);
lean_ctor_set(v_reuseFailAlloc_3067_, 2, v_x_2936_);
lean_ctor_set(v_reuseFailAlloc_3067_, 3, v_rchild_2964_);
lean_ctor_set_uint8(v_reuseFailAlloc_3067_, sizeof(void*)*4, v_color_2939_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
default: 
{
lean_object* v___x_3068_; uint8_t v_color_3069_; lean_object* v_lchild_3070_; lean_object* v_key_3071_; lean_object* v_val_3072_; lean_object* v_rchild_3073_; lean_object* v_a_3075_; lean_object* v_kx_3076_; lean_object* v_vx_3077_; lean_object* v_b_3078_; lean_object* v_ky_3079_; lean_object* v_vy_3080_; lean_object* v_c_3081_; lean_object* v_kz_3082_; lean_object* v_vz_3083_; lean_object* v_d_3084_; 
v___x_3068_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(v_cmp_2933_, v_rchild_2964_, v_x_2935_, v_x_2936_);
v_color_3069_ = lean_ctor_get_uint8(v___x_3068_, sizeof(void*)*4);
v_lchild_3070_ = lean_ctor_get(v___x_3068_, 0);
lean_inc(v_lchild_3070_);
v_key_3071_ = lean_ctor_get(v___x_3068_, 1);
v_val_3072_ = lean_ctor_get(v___x_3068_, 2);
v_rchild_3073_ = lean_ctor_get(v___x_3068_, 3);
lean_inc(v_rchild_3073_);
if (v_color_3069_ == 0)
{
if (lean_obj_tag(v_lchild_3070_) == 0)
{
if (lean_obj_tag(v_rchild_3073_) == 0)
{
lean_object* v___x_3091_; uint8_t v_isShared_3092_; uint8_t v_isSharedCheck_3097_; 
lean_inc(v_val_3072_);
lean_inc(v_key_3071_);
lean_del_object(v___x_2966_);
v_isSharedCheck_3097_ = !lean_is_exclusive(v___x_3068_);
if (v_isSharedCheck_3097_ == 0)
{
lean_object* v_unused_3098_; lean_object* v_unused_3099_; lean_object* v_unused_3100_; lean_object* v_unused_3101_; 
v_unused_3098_ = lean_ctor_get(v___x_3068_, 3);
lean_dec(v_unused_3098_);
v_unused_3099_ = lean_ctor_get(v___x_3068_, 2);
lean_dec(v_unused_3099_);
v_unused_3100_ = lean_ctor_get(v___x_3068_, 1);
lean_dec(v_unused_3100_);
v_unused_3101_ = lean_ctor_get(v___x_3068_, 0);
lean_dec(v_unused_3101_);
v___x_3091_ = v___x_3068_;
v_isShared_3092_ = v_isSharedCheck_3097_;
goto v_resetjp_3090_;
}
else
{
lean_dec(v___x_3068_);
v___x_3091_ = lean_box(0);
v_isShared_3092_ = v_isSharedCheck_3097_;
goto v_resetjp_3090_;
}
v_resetjp_3090_:
{
lean_object* v___x_3094_; 
if (v_isShared_3092_ == 0)
{
lean_ctor_set(v___x_3091_, 0, v_rchild_3073_);
v___x_3094_ = v___x_3091_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v_rchild_3073_);
lean_ctor_set(v_reuseFailAlloc_3096_, 1, v_key_3071_);
lean_ctor_set(v_reuseFailAlloc_3096_, 2, v_val_3072_);
lean_ctor_set(v_reuseFailAlloc_3096_, 3, v_rchild_3073_);
lean_ctor_set_uint8(v_reuseFailAlloc_3096_, sizeof(void*)*4, v_color_3069_);
v___x_3094_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
lean_object* v___x_3095_; 
v___x_3095_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_3095_, 0, v_lchild_2961_);
lean_ctor_set(v___x_3095_, 1, v_key_2962_);
lean_ctor_set(v___x_3095_, 2, v_val_2963_);
lean_ctor_set(v___x_3095_, 3, v___x_3094_);
lean_ctor_set_uint8(v___x_3095_, sizeof(void*)*4, v_color_2939_);
return v___x_3095_;
}
}
}
else
{
uint8_t v_color_3102_; 
v_color_3102_ = lean_ctor_get_uint8(v_rchild_3073_, sizeof(void*)*4);
if (v_color_3102_ == 0)
{
lean_object* v_lchild_3103_; lean_object* v_key_3104_; lean_object* v_val_3105_; lean_object* v_rchild_3106_; 
lean_inc(v_val_3072_);
lean_inc(v_key_3071_);
lean_dec(v___x_3068_);
v_lchild_3103_ = lean_ctor_get(v_rchild_3073_, 0);
lean_inc(v_lchild_3103_);
v_key_3104_ = lean_ctor_get(v_rchild_3073_, 1);
lean_inc(v_key_3104_);
v_val_3105_ = lean_ctor_get(v_rchild_3073_, 2);
lean_inc(v_val_3105_);
v_rchild_3106_ = lean_ctor_get(v_rchild_3073_, 3);
lean_inc(v_rchild_3106_);
lean_dec_ref_known(v_rchild_3073_, 4);
v_a_3075_ = v_lchild_2961_;
v_kx_3076_ = v_key_2962_;
v_vx_3077_ = v_val_2963_;
v_b_3078_ = v_lchild_3070_;
v_ky_3079_ = v_key_3071_;
v_vy_3080_ = v_val_3072_;
v_c_3081_ = v_lchild_3103_;
v_kz_3082_ = v_key_3104_;
v_vz_3083_ = v_val_3105_;
v_d_3084_ = v_rchild_3106_;
goto v___jp_3074_;
}
else
{
lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3113_; 
lean_del_object(v___x_2966_);
v_isSharedCheck_3113_ = !lean_is_exclusive(v_rchild_3073_);
if (v_isSharedCheck_3113_ == 0)
{
lean_object* v_unused_3114_; lean_object* v_unused_3115_; lean_object* v_unused_3116_; lean_object* v_unused_3117_; 
v_unused_3114_ = lean_ctor_get(v_rchild_3073_, 3);
lean_dec(v_unused_3114_);
v_unused_3115_ = lean_ctor_get(v_rchild_3073_, 2);
lean_dec(v_unused_3115_);
v_unused_3116_ = lean_ctor_get(v_rchild_3073_, 1);
lean_dec(v_unused_3116_);
v_unused_3117_ = lean_ctor_get(v_rchild_3073_, 0);
lean_dec(v_unused_3117_);
v___x_3108_ = v_rchild_3073_;
v_isShared_3109_ = v_isSharedCheck_3113_;
goto v_resetjp_3107_;
}
else
{
lean_dec(v_rchild_3073_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3113_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v___x_3111_; 
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 3, v___x_3068_);
lean_ctor_set(v___x_3108_, 2, v_val_2963_);
lean_ctor_set(v___x_3108_, 1, v_key_2962_);
lean_ctor_set(v___x_3108_, 0, v_lchild_2961_);
v___x_3111_ = v___x_3108_;
goto v_reusejp_3110_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v_lchild_2961_);
lean_ctor_set(v_reuseFailAlloc_3112_, 1, v_key_2962_);
lean_ctor_set(v_reuseFailAlloc_3112_, 2, v_val_2963_);
lean_ctor_set(v_reuseFailAlloc_3112_, 3, v___x_3068_);
v___x_3111_ = v_reuseFailAlloc_3112_;
goto v_reusejp_3110_;
}
v_reusejp_3110_:
{
lean_ctor_set_uint8(v___x_3111_, sizeof(void*)*4, v_color_2939_);
return v___x_3111_;
}
}
}
}
}
else
{
uint8_t v_color_3118_; 
v_color_3118_ = lean_ctor_get_uint8(v_lchild_3070_, sizeof(void*)*4);
if (v_color_3118_ == 0)
{
lean_object* v_lchild_3119_; lean_object* v_key_3120_; lean_object* v_val_3121_; lean_object* v_rchild_3122_; 
lean_inc(v_val_3072_);
lean_inc(v_key_3071_);
lean_dec(v___x_3068_);
v_lchild_3119_ = lean_ctor_get(v_lchild_3070_, 0);
lean_inc(v_lchild_3119_);
v_key_3120_ = lean_ctor_get(v_lchild_3070_, 1);
lean_inc(v_key_3120_);
v_val_3121_ = lean_ctor_get(v_lchild_3070_, 2);
lean_inc(v_val_3121_);
v_rchild_3122_ = lean_ctor_get(v_lchild_3070_, 3);
lean_inc(v_rchild_3122_);
lean_dec_ref_known(v_lchild_3070_, 4);
v_a_3075_ = v_lchild_2961_;
v_kx_3076_ = v_key_2962_;
v_vx_3077_ = v_val_2963_;
v_b_3078_ = v_lchild_3119_;
v_ky_3079_ = v_key_3120_;
v_vy_3080_ = v_val_3121_;
v_c_3081_ = v_rchild_3122_;
v_kz_3082_ = v_key_3071_;
v_vz_3083_ = v_val_3072_;
v_d_3084_ = v_rchild_3073_;
goto v___jp_3074_;
}
else
{
if (lean_obj_tag(v_rchild_3073_) == 0)
{
lean_object* v___x_3124_; uint8_t v_isShared_3125_; uint8_t v_isSharedCheck_3129_; 
lean_del_object(v___x_2966_);
v_isSharedCheck_3129_ = !lean_is_exclusive(v_lchild_3070_);
if (v_isSharedCheck_3129_ == 0)
{
lean_object* v_unused_3130_; lean_object* v_unused_3131_; lean_object* v_unused_3132_; lean_object* v_unused_3133_; 
v_unused_3130_ = lean_ctor_get(v_lchild_3070_, 3);
lean_dec(v_unused_3130_);
v_unused_3131_ = lean_ctor_get(v_lchild_3070_, 2);
lean_dec(v_unused_3131_);
v_unused_3132_ = lean_ctor_get(v_lchild_3070_, 1);
lean_dec(v_unused_3132_);
v_unused_3133_ = lean_ctor_get(v_lchild_3070_, 0);
lean_dec(v_unused_3133_);
v___x_3124_ = v_lchild_3070_;
v_isShared_3125_ = v_isSharedCheck_3129_;
goto v_resetjp_3123_;
}
else
{
lean_dec(v_lchild_3070_);
v___x_3124_ = lean_box(0);
v_isShared_3125_ = v_isSharedCheck_3129_;
goto v_resetjp_3123_;
}
v_resetjp_3123_:
{
lean_object* v___x_3127_; 
if (v_isShared_3125_ == 0)
{
lean_ctor_set(v___x_3124_, 3, v___x_3068_);
lean_ctor_set(v___x_3124_, 2, v_val_2963_);
lean_ctor_set(v___x_3124_, 1, v_key_2962_);
lean_ctor_set(v___x_3124_, 0, v_lchild_2961_);
v___x_3127_ = v___x_3124_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v_lchild_2961_);
lean_ctor_set(v_reuseFailAlloc_3128_, 1, v_key_2962_);
lean_ctor_set(v_reuseFailAlloc_3128_, 2, v_val_2963_);
lean_ctor_set(v_reuseFailAlloc_3128_, 3, v___x_3068_);
v___x_3127_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
lean_ctor_set_uint8(v___x_3127_, sizeof(void*)*4, v_color_2939_);
return v___x_3127_;
}
}
}
else
{
lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3157_; 
lean_inc(v_val_3072_);
lean_inc(v_key_3071_);
v_isSharedCheck_3157_ = !lean_is_exclusive(v___x_3068_);
if (v_isSharedCheck_3157_ == 0)
{
lean_object* v_unused_3158_; lean_object* v_unused_3159_; lean_object* v_unused_3160_; lean_object* v_unused_3161_; 
v_unused_3158_ = lean_ctor_get(v___x_3068_, 3);
lean_dec(v_unused_3158_);
v_unused_3159_ = lean_ctor_get(v___x_3068_, 2);
lean_dec(v_unused_3159_);
v_unused_3160_ = lean_ctor_get(v___x_3068_, 1);
lean_dec(v_unused_3160_);
v_unused_3161_ = lean_ctor_get(v___x_3068_, 0);
lean_dec(v_unused_3161_);
v___x_3135_ = v___x_3068_;
v_isShared_3136_ = v_isSharedCheck_3157_;
goto v_resetjp_3134_;
}
else
{
lean_dec(v___x_3068_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3157_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
uint8_t v_color_3137_; 
v_color_3137_ = lean_ctor_get_uint8(v_rchild_3073_, sizeof(void*)*4);
if (v_color_3137_ == 0)
{
lean_object* v_lchild_3138_; lean_object* v_key_3139_; lean_object* v_val_3140_; lean_object* v_rchild_3141_; 
lean_del_object(v___x_3135_);
v_lchild_3138_ = lean_ctor_get(v_rchild_3073_, 0);
lean_inc(v_lchild_3138_);
v_key_3139_ = lean_ctor_get(v_rchild_3073_, 1);
lean_inc(v_key_3139_);
v_val_3140_ = lean_ctor_get(v_rchild_3073_, 2);
lean_inc(v_val_3140_);
v_rchild_3141_ = lean_ctor_get(v_rchild_3073_, 3);
lean_inc(v_rchild_3141_);
lean_dec_ref_known(v_rchild_3073_, 4);
v_a_3075_ = v_lchild_2961_;
v_kx_3076_ = v_key_2962_;
v_vx_3077_ = v_val_2963_;
v_b_3078_ = v_lchild_3070_;
v_ky_3079_ = v_key_3071_;
v_vy_3080_ = v_val_3072_;
v_c_3081_ = v_lchild_3138_;
v_kz_3082_ = v_key_3139_;
v_vz_3083_ = v_val_3140_;
v_d_3084_ = v_rchild_3141_;
goto v___jp_3074_;
}
else
{
lean_object* v_lchild_3142_; lean_object* v_key_3143_; lean_object* v_val_3144_; lean_object* v_rchild_3145_; lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3156_; 
lean_del_object(v___x_2966_);
v_lchild_3142_ = lean_ctor_get(v_lchild_3070_, 0);
v_key_3143_ = lean_ctor_get(v_lchild_3070_, 1);
v_val_3144_ = lean_ctor_get(v_lchild_3070_, 2);
v_rchild_3145_ = lean_ctor_get(v_lchild_3070_, 3);
v_isSharedCheck_3156_ = !lean_is_exclusive(v_lchild_3070_);
if (v_isSharedCheck_3156_ == 0)
{
v___x_3147_ = v_lchild_3070_;
v_isShared_3148_ = v_isSharedCheck_3156_;
goto v_resetjp_3146_;
}
else
{
lean_inc(v_rchild_3145_);
lean_inc(v_val_3144_);
lean_inc(v_key_3143_);
lean_inc(v_lchild_3142_);
lean_dec(v_lchild_3070_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3156_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v___x_3150_; 
if (v_isShared_3148_ == 0)
{
v___x_3150_ = v___x_3147_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v_lchild_3142_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_key_3143_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v_val_3144_);
lean_ctor_set(v_reuseFailAlloc_3155_, 3, v_rchild_3145_);
v___x_3150_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3152_; 
lean_ctor_set_uint8(v___x_3150_, sizeof(void*)*4, v_color_3137_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 0, v___x_3150_);
v___x_3152_ = v___x_3135_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v___x_3150_);
lean_ctor_set(v_reuseFailAlloc_3154_, 1, v_key_3071_);
lean_ctor_set(v_reuseFailAlloc_3154_, 2, v_val_3072_);
lean_ctor_set(v_reuseFailAlloc_3154_, 3, v_rchild_3073_);
lean_ctor_set_uint8(v_reuseFailAlloc_3154_, sizeof(void*)*4, v_color_3069_);
v___x_3152_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
lean_object* v___x_3153_; 
v___x_3153_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_3153_, 0, v_lchild_2961_);
lean_ctor_set(v___x_3153_, 1, v_key_2962_);
lean_ctor_set(v___x_3153_, 2, v_val_2963_);
lean_ctor_set(v___x_3153_, 3, v___x_3152_);
lean_ctor_set_uint8(v___x_3153_, sizeof(void*)*4, v_color_2939_);
return v___x_3153_;
}
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_3162_; 
lean_dec(v_rchild_3073_);
lean_dec(v_lchild_3070_);
lean_del_object(v___x_2966_);
v___x_3162_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_3162_, 0, v_lchild_2961_);
lean_ctor_set(v___x_3162_, 1, v_key_2962_);
lean_ctor_set(v___x_3162_, 2, v_val_2963_);
lean_ctor_set(v___x_3162_, 3, v___x_3068_);
lean_ctor_set_uint8(v___x_3162_, sizeof(void*)*4, v_color_2939_);
return v___x_3162_;
}
v___jp_3074_:
{
lean_object* v___x_3086_; 
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 3, v_b_3078_);
lean_ctor_set(v___x_2966_, 2, v_vx_3077_);
lean_ctor_set(v___x_2966_, 1, v_kx_3076_);
lean_ctor_set(v___x_2966_, 0, v_a_3075_);
v___x_3086_ = v___x_2966_;
goto v_reusejp_3085_;
}
else
{
lean_object* v_reuseFailAlloc_3089_; 
v_reuseFailAlloc_3089_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_3089_, 0, v_a_3075_);
lean_ctor_set(v_reuseFailAlloc_3089_, 1, v_kx_3076_);
lean_ctor_set(v_reuseFailAlloc_3089_, 2, v_vx_3077_);
lean_ctor_set(v_reuseFailAlloc_3089_, 3, v_b_3078_);
lean_ctor_set_uint8(v_reuseFailAlloc_3089_, sizeof(void*)*4, v_color_2939_);
v___x_3086_ = v_reuseFailAlloc_3089_;
goto v_reusejp_3085_;
}
v_reusejp_3085_:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; 
v___x_3087_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_3087_, 0, v_c_3081_);
lean_ctor_set(v___x_3087_, 1, v_kz_3082_);
lean_ctor_set(v___x_3087_, 2, v_vz_3083_);
lean_ctor_set(v___x_3087_, 3, v_d_3084_);
lean_ctor_set_uint8(v___x_3087_, sizeof(void*)*4, v_color_2939_);
v___x_3088_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_3088_, 0, v___x_3086_);
lean_ctor_set(v___x_3088_, 1, v_ky_3079_);
lean_ctor_set(v___x_3088_, 2, v_vy_3080_);
lean_ctor_set(v___x_3088_, 3, v___x_3087_);
lean_ctor_set_uint8(v___x_3088_, sizeof(void*)*4, v_color_3069_);
return v___x_3088_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(lean_object* v_cmp_3164_, lean_object* v_t_3165_, lean_object* v_k_3166_, lean_object* v_v_3167_){
_start:
{
uint8_t v___x_3168_; 
v___x_3168_ = l_Lean_RBNode_isRed___redArg(v_t_3165_);
if (v___x_3168_ == 0)
{
lean_object* v___x_3169_; 
v___x_3169_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(v_cmp_3164_, v_t_3165_, v_k_3166_, v_v_3167_);
return v___x_3169_;
}
else
{
lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3170_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(v_cmp_3164_, v_t_3165_, v_k_3166_, v_v_3167_);
v___x_3171_ = l_Lean_RBNode_setBlack___redArg(v___x_3170_);
return v___x_3171_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_find___at___00Lean_RBMap_mergeBy_spec__1___redArg(lean_object* v_cmp_3172_, lean_object* v_x_3173_, lean_object* v_x_3174_){
_start:
{
if (lean_obj_tag(v_x_3173_) == 0)
{
lean_object* v___x_3175_; 
lean_dec(v_x_3174_);
lean_dec_ref(v_cmp_3172_);
v___x_3175_ = lean_box(0);
return v___x_3175_;
}
else
{
lean_object* v_lchild_3176_; lean_object* v_key_3177_; lean_object* v_val_3178_; lean_object* v_rchild_3179_; lean_object* v___x_3180_; uint8_t v___x_3181_; 
v_lchild_3176_ = lean_ctor_get(v_x_3173_, 0);
lean_inc(v_lchild_3176_);
v_key_3177_ = lean_ctor_get(v_x_3173_, 1);
lean_inc(v_key_3177_);
v_val_3178_ = lean_ctor_get(v_x_3173_, 2);
lean_inc(v_val_3178_);
v_rchild_3179_ = lean_ctor_get(v_x_3173_, 3);
lean_inc(v_rchild_3179_);
lean_dec_ref_known(v_x_3173_, 4);
lean_inc_ref(v_cmp_3172_);
lean_inc(v_x_3174_);
v___x_3180_ = lean_apply_2(v_cmp_3172_, v_x_3174_, v_key_3177_);
v___x_3181_ = lean_unbox(v___x_3180_);
switch(v___x_3181_)
{
case 0:
{
lean_dec(v_rchild_3179_);
lean_dec(v_val_3178_);
v_x_3173_ = v_lchild_3176_;
goto _start;
}
case 1:
{
lean_object* v___x_3183_; 
lean_dec(v_rchild_3179_);
lean_dec(v_lchild_3176_);
lean_dec(v_x_3174_);
lean_dec_ref(v_cmp_3172_);
v___x_3183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3183_, 0, v_val_3178_);
return v___x_3183_;
}
default: 
{
lean_dec(v_val_3178_);
lean_dec(v_lchild_3176_);
v_x_3173_ = v_rchild_3179_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2___redArg(lean_object* v_cmp_3185_, lean_object* v_mergeFn_3186_, lean_object* v_x_3187_, lean_object* v_x_3188_){
_start:
{
if (lean_obj_tag(v_x_3188_) == 0)
{
lean_dec(v_mergeFn_3186_);
lean_dec_ref(v_cmp_3185_);
return v_x_3187_;
}
else
{
lean_object* v_lchild_3189_; lean_object* v_key_3190_; lean_object* v_val_3191_; lean_object* v_rchild_3192_; lean_object* v_val_3193_; lean_object* v___y_3195_; lean_object* v___x_3198_; 
v_lchild_3189_ = lean_ctor_get(v_x_3188_, 0);
lean_inc(v_lchild_3189_);
v_key_3190_ = lean_ctor_get(v_x_3188_, 1);
lean_inc_n(v_key_3190_, 2);
v_val_3191_ = lean_ctor_get(v_x_3188_, 2);
lean_inc(v_val_3191_);
v_rchild_3192_ = lean_ctor_get(v_x_3188_, 3);
lean_inc(v_rchild_3192_);
lean_dec_ref_known(v_x_3188_, 4);
lean_inc(v_mergeFn_3186_);
lean_inc_ref_n(v_cmp_3185_, 2);
v_val_3193_ = l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2___redArg(v_cmp_3185_, v_mergeFn_3186_, v_x_3187_, v_lchild_3189_);
lean_inc(v_val_3193_);
v___x_3198_ = l_Lean_RBNode_find___at___00Lean_RBMap_mergeBy_spec__1___redArg(v_cmp_3185_, v_val_3193_, v_key_3190_);
if (lean_obj_tag(v___x_3198_) == 0)
{
v___y_3195_ = v_val_3191_;
goto v___jp_3194_;
}
else
{
lean_object* v_val_3199_; lean_object* v___x_3200_; 
v_val_3199_ = lean_ctor_get(v___x_3198_, 0);
lean_inc(v_val_3199_);
lean_dec_ref_known(v___x_3198_, 1);
lean_inc(v_mergeFn_3186_);
lean_inc(v_key_3190_);
v___x_3200_ = lean_apply_3(v_mergeFn_3186_, v_key_3190_, v_val_3199_, v_val_3191_);
v___y_3195_ = v___x_3200_;
goto v___jp_3194_;
}
v___jp_3194_:
{
lean_object* v___x_3196_; 
lean_inc_ref(v_cmp_3185_);
v___x_3196_ = l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(v_cmp_3185_, v_val_3193_, v_key_3190_, v___y_3195_);
v_x_3187_ = v___x_3196_;
v_x_3188_ = v_rchild_3192_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_mergeBy___redArg(lean_object* v_cmp_3201_, lean_object* v_mergeFn_3202_, lean_object* v_t_u2081_3203_, lean_object* v_t_u2082_3204_){
_start:
{
lean_object* v___x_3205_; 
v___x_3205_ = l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2___redArg(v_cmp_3201_, v_mergeFn_3202_, v_t_u2081_3203_, v_t_u2082_3204_);
return v___x_3205_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_mergeBy(lean_object* v_00_u03b1_3206_, lean_object* v_00_u03b2_3207_, lean_object* v_cmp_3208_, lean_object* v_mergeFn_3209_, lean_object* v_t_u2081_3210_, lean_object* v_t_u2082_3211_){
_start:
{
lean_object* v___x_3212_; 
v___x_3212_ = l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2___redArg(v_cmp_3208_, v_mergeFn_3209_, v_t_u2081_3210_, v_t_u2082_3211_);
return v___x_3212_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0(lean_object* v_00_u03b1_3213_, lean_object* v_cmp_3214_, lean_object* v_00_u03b2_3215_, lean_object* v_t_3216_, lean_object* v_k_3217_, lean_object* v_v_3218_){
_start:
{
lean_object* v___x_3219_; 
v___x_3219_ = l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(v_cmp_3214_, v_t_3216_, v_k_3217_, v_v_3218_);
return v___x_3219_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_find___at___00Lean_RBMap_mergeBy_spec__1(lean_object* v_00_u03b1_3220_, lean_object* v_cmp_3221_, lean_object* v_00_u03b2_3222_, lean_object* v_x_3223_, lean_object* v_x_3224_){
_start:
{
lean_object* v___x_3225_; 
v___x_3225_ = l_Lean_RBNode_find___at___00Lean_RBMap_mergeBy_spec__1___redArg(v_cmp_3221_, v_x_3223_, v_x_3224_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2(lean_object* v_00_u03b1_3226_, lean_object* v_00_u03b2_3227_, lean_object* v_cmp_3228_, lean_object* v_mergeFn_3229_, lean_object* v_x_3230_, lean_object* v_x_3231_){
_start:
{
lean_object* v___x_3232_; 
v___x_3232_ = l_Lean_RBNode_fold___at___00Lean_RBMap_mergeBy_spec__2___redArg(v_cmp_3228_, v_mergeFn_3229_, v_x_3230_, v_x_3231_);
return v___x_3232_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0(lean_object* v_00_u03b1_3233_, lean_object* v_cmp_3234_, lean_object* v_00_u03b2_3235_, lean_object* v_x_3236_, lean_object* v_x_3237_, lean_object* v_x_3238_){
_start:
{
lean_object* v___x_3239_; 
v___x_3239_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0_spec__0___redArg(v_cmp_3234_, v_x_3236_, v_x_3237_, v_x_3238_);
return v___x_3239_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_intersectBy_spec__0___redArg(lean_object* v_t_u2082_3240_, lean_object* v_cmp_3241_, lean_object* v_mergeFn_3242_, lean_object* v_x_3243_, lean_object* v_x_3244_){
_start:
{
if (lean_obj_tag(v_x_3244_) == 0)
{
lean_dec(v_mergeFn_3242_);
lean_dec_ref(v_cmp_3241_);
lean_dec(v_t_u2082_3240_);
return v_x_3243_;
}
else
{
lean_object* v_lchild_3245_; lean_object* v_key_3246_; lean_object* v_val_3247_; lean_object* v_rchild_3248_; lean_object* v_val_3249_; lean_object* v___x_3250_; 
v_lchild_3245_ = lean_ctor_get(v_x_3244_, 0);
lean_inc(v_lchild_3245_);
v_key_3246_ = lean_ctor_get(v_x_3244_, 1);
lean_inc_n(v_key_3246_, 2);
v_val_3247_ = lean_ctor_get(v_x_3244_, 2);
lean_inc(v_val_3247_);
v_rchild_3248_ = lean_ctor_get(v_x_3244_, 3);
lean_inc(v_rchild_3248_);
lean_dec_ref_known(v_x_3244_, 4);
lean_inc(v_mergeFn_3242_);
lean_inc_ref_n(v_cmp_3241_, 2);
lean_inc_n(v_t_u2082_3240_, 2);
v_val_3249_ = l_Lean_RBNode_fold___at___00Lean_RBMap_intersectBy_spec__0___redArg(v_t_u2082_3240_, v_cmp_3241_, v_mergeFn_3242_, v_x_3243_, v_lchild_3245_);
v___x_3250_ = l_Lean_RBNode_find___at___00Lean_RBMap_mergeBy_spec__1___redArg(v_cmp_3241_, v_t_u2082_3240_, v_key_3246_);
if (lean_obj_tag(v___x_3250_) == 0)
{
lean_dec(v_val_3247_);
lean_dec(v_key_3246_);
v_x_3243_ = v_val_3249_;
v_x_3244_ = v_rchild_3248_;
goto _start;
}
else
{
lean_object* v_val_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
v_val_3252_ = lean_ctor_get(v___x_3250_, 0);
lean_inc(v_val_3252_);
lean_dec_ref_known(v___x_3250_, 1);
lean_inc(v_mergeFn_3242_);
lean_inc(v_key_3246_);
v___x_3253_ = lean_apply_3(v_mergeFn_3242_, v_key_3246_, v_val_3247_, v_val_3252_);
lean_inc_ref(v_cmp_3241_);
v___x_3254_ = l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(v_cmp_3241_, v_val_3249_, v_key_3246_, v___x_3253_);
v_x_3243_ = v___x_3254_;
v_x_3244_ = v_rchild_3248_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_intersectBy___redArg(lean_object* v_cmp_3256_, lean_object* v_mergeFn_3257_, lean_object* v_t_u2081_3258_, lean_object* v_t_u2082_3259_){
_start:
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3260_ = lean_box(0);
v___x_3261_ = l_Lean_RBNode_fold___at___00Lean_RBMap_intersectBy_spec__0___redArg(v_t_u2082_3259_, v_cmp_3256_, v_mergeFn_3257_, v___x_3260_, v_t_u2081_3258_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_intersectBy(lean_object* v_00_u03b1_3262_, lean_object* v_00_u03b2_3263_, lean_object* v_cmp_3264_, lean_object* v_00_u03b3_3265_, lean_object* v_00_u03b4_3266_, lean_object* v_mergeFn_3267_, lean_object* v_t_u2081_3268_, lean_object* v_t_u2082_3269_){
_start:
{
lean_object* v___x_3270_; 
v___x_3270_ = l_Lean_RBMap_intersectBy___redArg(v_cmp_3264_, v_mergeFn_3267_, v_t_u2081_3268_, v_t_u2082_3269_);
return v___x_3270_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_intersectBy_spec__0(lean_object* v_00_u03b1_3271_, lean_object* v_00_u03b2_3272_, lean_object* v_00_u03b4_3273_, lean_object* v_00_u03b3_3274_, lean_object* v_t_u2082_3275_, lean_object* v_cmp_3276_, lean_object* v_mergeFn_3277_, lean_object* v_x_3278_, lean_object* v_x_3279_){
_start:
{
lean_object* v___x_3280_; 
v___x_3280_ = l_Lean_RBNode_fold___at___00Lean_RBMap_intersectBy_spec__0___redArg(v_t_u2082_3275_, v_cmp_3276_, v_mergeFn_3277_, v_x_3278_, v_x_3279_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filter_spec__0___redArg(lean_object* v_f_3281_, lean_object* v_cmp_3282_, lean_object* v_x_3283_, lean_object* v_x_3284_){
_start:
{
if (lean_obj_tag(v_x_3284_) == 0)
{
lean_dec_ref(v_cmp_3282_);
lean_dec_ref(v_f_3281_);
return v_x_3283_;
}
else
{
lean_object* v_lchild_3285_; lean_object* v_key_3286_; lean_object* v_val_3287_; lean_object* v_rchild_3288_; lean_object* v_val_3289_; lean_object* v___x_3290_; uint8_t v___x_3291_; 
v_lchild_3285_ = lean_ctor_get(v_x_3284_, 0);
lean_inc(v_lchild_3285_);
v_key_3286_ = lean_ctor_get(v_x_3284_, 1);
lean_inc_n(v_key_3286_, 2);
v_val_3287_ = lean_ctor_get(v_x_3284_, 2);
lean_inc_n(v_val_3287_, 2);
v_rchild_3288_ = lean_ctor_get(v_x_3284_, 3);
lean_inc(v_rchild_3288_);
lean_dec_ref_known(v_x_3284_, 4);
lean_inc_ref(v_cmp_3282_);
lean_inc_ref_n(v_f_3281_, 2);
v_val_3289_ = l_Lean_RBNode_fold___at___00Lean_RBMap_filter_spec__0___redArg(v_f_3281_, v_cmp_3282_, v_x_3283_, v_lchild_3285_);
v___x_3290_ = lean_apply_2(v_f_3281_, v_key_3286_, v_val_3287_);
v___x_3291_ = lean_unbox(v___x_3290_);
if (v___x_3291_ == 0)
{
lean_dec(v_val_3287_);
lean_dec(v_key_3286_);
v_x_3283_ = v_val_3289_;
v_x_3284_ = v_rchild_3288_;
goto _start;
}
else
{
lean_object* v___x_3293_; 
lean_inc_ref(v_cmp_3282_);
v___x_3293_ = l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(v_cmp_3282_, v_val_3289_, v_key_3286_, v_val_3287_);
v_x_3283_ = v___x_3293_;
v_x_3284_ = v_rchild_3288_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_filter___redArg(lean_object* v_cmp_3295_, lean_object* v_f_3296_, lean_object* v_m_3297_){
_start:
{
lean_object* v___x_3298_; lean_object* v___x_3299_; 
v___x_3298_ = lean_box(0);
v___x_3299_ = l_Lean_RBNode_fold___at___00Lean_RBMap_filter_spec__0___redArg(v_f_3296_, v_cmp_3295_, v___x_3298_, v_m_3297_);
return v___x_3299_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_filter(lean_object* v_00_u03b1_3300_, lean_object* v_00_u03b2_3301_, lean_object* v_cmp_3302_, lean_object* v_f_3303_, lean_object* v_m_3304_){
_start:
{
lean_object* v___x_3305_; 
v___x_3305_ = l_Lean_RBMap_filter___redArg(v_cmp_3302_, v_f_3303_, v_m_3304_);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filter_spec__0(lean_object* v_00_u03b1_3306_, lean_object* v_00_u03b2_3307_, lean_object* v_f_3308_, lean_object* v_cmp_3309_, lean_object* v_x_3310_, lean_object* v_x_3311_){
_start:
{
lean_object* v___x_3312_; 
v___x_3312_ = l_Lean_RBNode_fold___at___00Lean_RBMap_filter_spec__0___redArg(v_f_3308_, v_cmp_3309_, v_x_3310_, v_x_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filterMap_spec__0___redArg(lean_object* v_f_3313_, lean_object* v_cmp_3314_, lean_object* v_x_3315_, lean_object* v_x_3316_){
_start:
{
if (lean_obj_tag(v_x_3316_) == 0)
{
lean_dec_ref(v_cmp_3314_);
lean_dec_ref(v_f_3313_);
return v_x_3315_;
}
else
{
lean_object* v_lchild_3317_; lean_object* v_key_3318_; lean_object* v_val_3319_; lean_object* v_rchild_3320_; lean_object* v_val_3321_; lean_object* v___x_3322_; 
v_lchild_3317_ = lean_ctor_get(v_x_3316_, 0);
lean_inc(v_lchild_3317_);
v_key_3318_ = lean_ctor_get(v_x_3316_, 1);
lean_inc_n(v_key_3318_, 2);
v_val_3319_ = lean_ctor_get(v_x_3316_, 2);
lean_inc(v_val_3319_);
v_rchild_3320_ = lean_ctor_get(v_x_3316_, 3);
lean_inc(v_rchild_3320_);
lean_dec_ref_known(v_x_3316_, 4);
lean_inc_ref(v_cmp_3314_);
lean_inc_ref_n(v_f_3313_, 2);
v_val_3321_ = l_Lean_RBNode_fold___at___00Lean_RBMap_filterMap_spec__0___redArg(v_f_3313_, v_cmp_3314_, v_x_3315_, v_lchild_3317_);
v___x_3322_ = lean_apply_2(v_f_3313_, v_key_3318_, v_val_3319_);
if (lean_obj_tag(v___x_3322_) == 0)
{
lean_dec(v_key_3318_);
v_x_3315_ = v_val_3321_;
v_x_3316_ = v_rchild_3320_;
goto _start;
}
else
{
lean_object* v_val_3324_; lean_object* v___x_3325_; 
v_val_3324_ = lean_ctor_get(v___x_3322_, 0);
lean_inc(v_val_3324_);
lean_dec_ref_known(v___x_3322_, 1);
lean_inc_ref(v_cmp_3314_);
v___x_3325_ = l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(v_cmp_3314_, v_val_3321_, v_key_3318_, v_val_3324_);
v_x_3315_ = v___x_3325_;
v_x_3316_ = v_rchild_3320_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_filterMap___redArg(lean_object* v_cmp_3327_, lean_object* v_f_3328_, lean_object* v_m_3329_){
_start:
{
lean_object* v___x_3330_; lean_object* v___x_3331_; 
v___x_3330_ = lean_box(0);
v___x_3331_ = l_Lean_RBNode_fold___at___00Lean_RBMap_filterMap_spec__0___redArg(v_f_3328_, v_cmp_3327_, v___x_3330_, v_m_3329_);
return v___x_3331_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBMap_filterMap(lean_object* v_00_u03b1_3332_, lean_object* v_00_u03b2_3333_, lean_object* v_cmp_3334_, lean_object* v_00_u03b3_3335_, lean_object* v_f_3336_, lean_object* v_m_3337_){
_start:
{
lean_object* v___x_3338_; 
v___x_3338_ = l_Lean_RBMap_filterMap___redArg(v_cmp_3334_, v_f_3336_, v_m_3337_);
return v___x_3338_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBMap_filterMap_spec__0(lean_object* v_00_u03b1_3339_, lean_object* v_00_u03b2_3340_, lean_object* v_00_u03b3_3341_, lean_object* v_f_3342_, lean_object* v_cmp_3343_, lean_object* v_x_3344_, lean_object* v_x_3345_){
_start:
{
lean_object* v___x_3346_; 
v___x_3346_ = l_Lean_RBNode_fold___at___00Lean_RBMap_filterMap_spec__0___redArg(v_f_3342_, v_cmp_3343_, v_x_3344_, v_x_3345_);
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_rbmapOf_spec__0___redArg(lean_object* v_cmp_3347_, lean_object* v_x_3348_, lean_object* v_x_3349_){
_start:
{
if (lean_obj_tag(v_x_3349_) == 0)
{
lean_dec_ref(v_cmp_3347_);
return v_x_3348_;
}
else
{
lean_object* v_head_3350_; lean_object* v_tail_3351_; lean_object* v_fst_3352_; lean_object* v_snd_3353_; lean_object* v___x_3354_; 
v_head_3350_ = lean_ctor_get(v_x_3349_, 0);
lean_inc(v_head_3350_);
v_tail_3351_ = lean_ctor_get(v_x_3349_, 1);
lean_inc(v_tail_3351_);
lean_dec_ref_known(v_x_3349_, 2);
v_fst_3352_ = lean_ctor_get(v_head_3350_, 0);
lean_inc(v_fst_3352_);
v_snd_3353_ = lean_ctor_get(v_head_3350_, 1);
lean_inc(v_snd_3353_);
lean_dec(v_head_3350_);
lean_inc_ref(v_cmp_3347_);
v___x_3354_ = l_Lean_RBNode_insert___at___00Lean_RBMap_mergeBy_spec__0___redArg(v_cmp_3347_, v_x_3348_, v_fst_3352_, v_snd_3353_);
v_x_3348_ = v___x_3354_;
v_x_3349_ = v_tail_3351_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_rbmapOf___redArg(lean_object* v_l_3356_, lean_object* v_cmp_3357_){
_start:
{
lean_object* v___x_3358_; lean_object* v___x_3359_; 
v___x_3358_ = lean_box(0);
v___x_3359_ = l_List_foldl___at___00Lean_rbmapOf_spec__0___redArg(v_cmp_3357_, v___x_3358_, v_l_3356_);
return v___x_3359_;
}
}
LEAN_EXPORT lean_object* l_Lean_rbmapOf(lean_object* v_00_u03b1_3360_, lean_object* v_00_u03b2_3361_, lean_object* v_l_3362_, lean_object* v_cmp_3363_){
_start:
{
lean_object* v___x_3364_; 
v___x_3364_ = l_Lean_rbmapOf___redArg(v_l_3362_, v_cmp_3363_);
return v___x_3364_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_rbmapOf_spec__0(lean_object* v_00_u03b1_3365_, lean_object* v_00_u03b2_3366_, lean_object* v_cmp_3367_, lean_object* v_x_3368_, lean_object* v_x_3369_){
_start:
{
lean_object* v___x_3370_; 
v___x_3370_ = l_List_foldl___at___00Lean_rbmapOf_spec__0___redArg(v_cmp_3367_, v_x_3368_, v_x_3369_);
return v___x_3370_;
}
}
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_WFTactics(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_RBMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_RBMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_WFTactics(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_RBMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_WFTactics(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_RBMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_RBMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_RBMap(builtin);
}
#ifdef __cplusplus
}
#endif
