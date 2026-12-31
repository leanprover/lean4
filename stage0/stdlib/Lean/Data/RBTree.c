// Lean compiler output
// Module: Lean.Data.RBTree
// Imports: public import Lean.Data.RBMap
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
lean_object* l_Lean_RBNode_findCore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RBNode_min___redArg(lean_object*);
lean_object* l_Lean_RBNode_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_RBNode_isRed___redArg(lean_object*);
lean_object* l_Lean_RBNode_setBlack___redArg(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_RBNode_revFold___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_repr___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t l_Lean_RBNode_any___redArg(lean_object*, lean_object*);
lean_object* l_Lean_RBNode_depth___redArg(lean_object*, lean_object*);
lean_object* l_Lean_RBNode_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RBNode_erase___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RBNode_fold___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_RBNode_isBlack___redArg(lean_object*);
lean_object* l_Lean_RBNode_balLeft___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RBNode_appendTrees___redArg(lean_object*, lean_object*);
lean_object* l_Lean_RBNode_balRight___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RBMap_filter___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_RBNode_all___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_RBNode_max___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRBTree___redArg();
LEAN_EXPORT lean_object* l_Lean_mkRBTree___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRBTree(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRBTree___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_RBTree_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_empty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_empty___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_depth___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_depth___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_depth(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_depth___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fold___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_revFold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_revFold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_revFold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_foldM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_isEmpty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_isEmpty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_toList___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_RBTree_toList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_RBTree_toList___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBTree_toList___redArg___closed__0 = (const lean_object*)&l_Lean_RBTree_toList___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_RBTree_toList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_toList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_toList___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_RBTree_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_RBTree_toArray___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_RBTree_toArray___redArg___closed__0 = (const lean_object*)&l_Lean_RBTree_toArray___redArg___closed__0_value;
static const lean_array_object l_Lean_RBTree_toArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_RBTree_toArray___redArg___closed__1 = (const lean_object*)&l_Lean_RBTree_toArray___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_min___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_min___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_min(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_min___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_max___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_max___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_max(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_max___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_RBTree_instRepr___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.rbtreeOf "};
static const lean_object* l_Lean_RBTree_instRepr___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_RBTree_instRepr___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_RBTree_instRepr___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_RBTree_instRepr___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_RBTree_instRepr___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_RBTree_instRepr___redArg___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_erase___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_erase(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_ofList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_ofList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_find_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_find_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_contains___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_contains___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_contains(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_contains___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_RBTree_fromList_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fromList___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fromList(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_RBTree_fromList_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_all___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_all___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_all___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_all___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_all(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_all___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_any___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_any___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_any(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_any___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore___at___00Lean_RBTree_subset_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_subset___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_subset___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_subset(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_subset___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore___at___00Lean_RBTree_subset_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_seteq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_seteq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_seteq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_seteq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_union_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_union___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_union(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_union_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_diff___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_diff(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_RBTree_filter___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_filter___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_filter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RBTree_filter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_rbtreeOf___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_rbtreeOf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_instInhabitedRBTree___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree(lean_object* v_00_u03b1_5_, lean_object* v_p_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_box(0);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedRBTree___boxed(lean_object* v_00_u03b1_8_, lean_object* v_p_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_instInhabitedRBTree(v_00_u03b1_8_, v_p_9_);
lean_dec_ref(v_p_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBTree___redArg(){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = lean_box(0);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBTree___redArg___boxed(lean_object* v___dummy_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Lean_mkRBTree___redArg();
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBTree(lean_object* v_00_u03b1_15_, lean_object* v_cmp_16_){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = lean_box(0);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRBTree___boxed(lean_object* v_00_u03b1_18_, lean_object* v_cmp_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_mkRBTree(v_00_u03b1_18_, v_cmp_19_);
lean_dec_ref(v_cmp_19_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree___redArg(){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = lean_box(0);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree___redArg___boxed(lean_object* v___dummy_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_instEmptyCollectionRBTree___redArg();
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree(lean_object* v_00_u03b1_25_, lean_object* v_cmp_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = lean_box(0);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionRBTree___boxed(lean_object* v_00_u03b1_28_, lean_object* v_cmp_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_instEmptyCollectionRBTree(v_00_u03b1_28_, v_cmp_29_);
lean_dec_ref(v_cmp_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_empty___redArg(){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = lean_box(0);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_empty___redArg___boxed(lean_object* v___dummy_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lean_RBTree_empty___redArg();
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_empty(lean_object* v_00_u03b1_35_, lean_object* v_cmp_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_box(0);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_empty___boxed(lean_object* v_00_u03b1_38_, lean_object* v_cmp_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_RBTree_empty(v_00_u03b1_38_, v_cmp_39_);
lean_dec_ref(v_cmp_39_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_depth___redArg(lean_object* v_f_41_, lean_object* v_t_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_RBNode_depth___redArg(v_f_41_, v_t_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_depth___redArg___boxed(lean_object* v_f_44_, lean_object* v_t_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lean_RBTree_depth___redArg(v_f_44_, v_t_45_);
lean_dec(v_t_45_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_depth(lean_object* v_00_u03b1_47_, lean_object* v_cmp_48_, lean_object* v_f_49_, lean_object* v_t_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lean_RBNode_depth___redArg(v_f_49_, v_t_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_depth___boxed(lean_object* v_00_u03b1_52_, lean_object* v_cmp_53_, lean_object* v_f_54_, lean_object* v_t_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Lean_RBTree_depth(v_00_u03b1_52_, v_cmp_53_, v_f_54_, v_t_55_);
lean_dec(v_t_55_);
lean_dec_ref(v_cmp_53_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fold___redArg___lam__0(lean_object* v_f_57_, lean_object* v_r_58_, lean_object* v_a_59_, lean_object* v_x_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = lean_apply_2(v_f_57_, v_r_58_, v_a_59_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fold___redArg(lean_object* v_f_62_, lean_object* v_init_63_, lean_object* v_t_64_){
_start:
{
lean_object* v___f_65_; lean_object* v___x_66_; 
v___f_65_ = lean_alloc_closure((void*)(l_Lean_RBTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_65_, 0, v_f_62_);
v___x_66_ = l_Lean_RBNode_fold___redArg(v___f_65_, v_init_63_, v_t_64_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fold(lean_object* v_00_u03b1_67_, lean_object* v_00_u03b2_68_, lean_object* v_cmp_69_, lean_object* v_f_70_, lean_object* v_init_71_, lean_object* v_t_72_){
_start:
{
lean_object* v___f_73_; lean_object* v___x_74_; 
v___f_73_ = lean_alloc_closure((void*)(l_Lean_RBTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_73_, 0, v_f_70_);
v___x_74_ = l_Lean_RBNode_fold___redArg(v___f_73_, v_init_71_, v_t_72_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fold___boxed(lean_object* v_00_u03b1_75_, lean_object* v_00_u03b2_76_, lean_object* v_cmp_77_, lean_object* v_f_78_, lean_object* v_init_79_, lean_object* v_t_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Lean_RBTree_fold(v_00_u03b1_75_, v_00_u03b2_76_, v_cmp_77_, v_f_78_, v_init_79_, v_t_80_);
lean_dec_ref(v_cmp_77_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_revFold___redArg(lean_object* v_f_82_, lean_object* v_init_83_, lean_object* v_t_84_){
_start:
{
lean_object* v___f_85_; lean_object* v___x_86_; 
v___f_85_ = lean_alloc_closure((void*)(l_Lean_RBTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_85_, 0, v_f_82_);
v___x_86_ = l_Lean_RBNode_revFold___redArg(v___f_85_, v_init_83_, v_t_84_);
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_revFold(lean_object* v_00_u03b1_87_, lean_object* v_00_u03b2_88_, lean_object* v_cmp_89_, lean_object* v_f_90_, lean_object* v_init_91_, lean_object* v_t_92_){
_start:
{
lean_object* v___f_93_; lean_object* v___x_94_; 
v___f_93_ = lean_alloc_closure((void*)(l_Lean_RBTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_93_, 0, v_f_90_);
v___x_94_ = l_Lean_RBNode_revFold___redArg(v___f_93_, v_init_91_, v_t_92_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_revFold___boxed(lean_object* v_00_u03b1_95_, lean_object* v_00_u03b2_96_, lean_object* v_cmp_97_, lean_object* v_f_98_, lean_object* v_init_99_, lean_object* v_t_100_){
_start:
{
lean_object* v_res_101_; 
v_res_101_ = l_Lean_RBTree_revFold(v_00_u03b1_95_, v_00_u03b2_96_, v_cmp_97_, v_f_98_, v_init_99_, v_t_100_);
lean_dec_ref(v_cmp_97_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_foldM___redArg(lean_object* v_inst_102_, lean_object* v_f_103_, lean_object* v_init_104_, lean_object* v_t_105_){
_start:
{
lean_object* v___f_106_; lean_object* v___x_107_; 
v___f_106_ = lean_alloc_closure((void*)(l_Lean_RBTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_106_, 0, v_f_103_);
v___x_107_ = l_Lean_RBNode_foldM___redArg(v_inst_102_, v___f_106_, v_init_104_, v_t_105_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_foldM(lean_object* v_00_u03b1_108_, lean_object* v_00_u03b2_109_, lean_object* v_cmp_110_, lean_object* v_m_111_, lean_object* v_inst_112_, lean_object* v_f_113_, lean_object* v_init_114_, lean_object* v_t_115_){
_start:
{
lean_object* v___f_116_; lean_object* v___x_117_; 
v___f_116_ = lean_alloc_closure((void*)(l_Lean_RBTree_fold___redArg___lam__0), 4, 1);
lean_closure_set(v___f_116_, 0, v_f_113_);
v___x_117_ = l_Lean_RBNode_foldM___redArg(v_inst_112_, v___f_116_, v_init_114_, v_t_115_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_foldM___boxed(lean_object* v_00_u03b1_118_, lean_object* v_00_u03b2_119_, lean_object* v_cmp_120_, lean_object* v_m_121_, lean_object* v_inst_122_, lean_object* v_f_123_, lean_object* v_init_124_, lean_object* v_t_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Lean_RBTree_foldM(v_00_u03b1_118_, v_00_u03b2_119_, v_cmp_120_, v_m_121_, v_inst_122_, v_f_123_, v_init_124_, v_t_125_);
lean_dec_ref(v_cmp_120_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forM___redArg___lam__0(lean_object* v_f_127_, lean_object* v_r_128_, lean_object* v_a_129_, lean_object* v_x_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = lean_apply_1(v_f_127_, v_a_129_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forM___redArg(lean_object* v_inst_132_, lean_object* v_f_133_, lean_object* v_t_134_){
_start:
{
lean_object* v___f_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v___f_135_ = lean_alloc_closure((void*)(l_Lean_RBTree_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_135_, 0, v_f_133_);
v___x_136_ = lean_box(0);
v___x_137_ = l_Lean_RBNode_foldM___redArg(v_inst_132_, v___f_135_, v___x_136_, v_t_134_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forM(lean_object* v_00_u03b1_138_, lean_object* v_cmp_139_, lean_object* v_m_140_, lean_object* v_inst_141_, lean_object* v_f_142_, lean_object* v_t_143_){
_start:
{
lean_object* v___f_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___f_144_ = lean_alloc_closure((void*)(l_Lean_RBTree_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_144_, 0, v_f_142_);
v___x_145_ = lean_box(0);
v___x_146_ = l_Lean_RBNode_foldM___redArg(v_inst_141_, v___f_144_, v___x_145_, v_t_143_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forM___boxed(lean_object* v_00_u03b1_147_, lean_object* v_cmp_148_, lean_object* v_m_149_, lean_object* v_inst_150_, lean_object* v_f_151_, lean_object* v_t_152_){
_start:
{
lean_object* v_res_153_; 
v_res_153_ = l_Lean_RBTree_forM(v_00_u03b1_147_, v_cmp_148_, v_m_149_, v_inst_150_, v_f_151_, v_t_152_);
lean_dec_ref(v_cmp_148_);
return v_res_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___redArg___lam__0(lean_object* v_f_154_, lean_object* v_a_155_, lean_object* v_x_156_, lean_object* v_acc_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = lean_apply_2(v_f_154_, v_a_155_, v_acc_157_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___redArg___lam__1(lean_object* v_toPure_159_, lean_object* v_____do__lift_160_){
_start:
{
lean_object* v_a_161_; lean_object* v___x_162_; 
v_a_161_ = lean_ctor_get(v_____do__lift_160_, 0);
lean_inc(v_a_161_);
lean_dec_ref(v_____do__lift_160_);
v___x_162_ = lean_apply_2(v_toPure_159_, lean_box(0), v_a_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___redArg(lean_object* v_inst_163_, lean_object* v_t_164_, lean_object* v_init_165_, lean_object* v_f_166_){
_start:
{
lean_object* v_toApplicative_167_; lean_object* v_toBind_168_; lean_object* v_toPure_169_; lean_object* v___f_170_; lean_object* v___x_171_; lean_object* v___f_172_; lean_object* v___x_173_; 
v_toApplicative_167_ = lean_ctor_get(v_inst_163_, 0);
v_toBind_168_ = lean_ctor_get(v_inst_163_, 1);
lean_inc(v_toBind_168_);
v_toPure_169_ = lean_ctor_get(v_toApplicative_167_, 1);
lean_inc(v_toPure_169_);
v___f_170_ = lean_alloc_closure((void*)(l_Lean_RBTree_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_170_, 0, v_f_166_);
v___x_171_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_163_, v___f_170_, v_t_164_, v_init_165_);
v___f_172_ = lean_alloc_closure((void*)(l_Lean_RBTree_forIn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_172_, 0, v_toPure_169_);
v___x_173_ = lean_apply_4(v_toBind_168_, lean_box(0), lean_box(0), v___x_171_, v___f_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn(lean_object* v_00_u03b1_174_, lean_object* v_cmp_175_, lean_object* v_m_176_, lean_object* v_00_u03c3_177_, lean_object* v_inst_178_, lean_object* v_t_179_, lean_object* v_init_180_, lean_object* v_f_181_){
_start:
{
lean_object* v_toApplicative_182_; lean_object* v_toBind_183_; lean_object* v_toPure_184_; lean_object* v___f_185_; lean_object* v___x_186_; lean_object* v___f_187_; lean_object* v___x_188_; 
v_toApplicative_182_ = lean_ctor_get(v_inst_178_, 0);
v_toBind_183_ = lean_ctor_get(v_inst_178_, 1);
lean_inc(v_toBind_183_);
v_toPure_184_ = lean_ctor_get(v_toApplicative_182_, 1);
lean_inc(v_toPure_184_);
v___f_185_ = lean_alloc_closure((void*)(l_Lean_RBTree_forIn___redArg___lam__0), 4, 1);
lean_closure_set(v___f_185_, 0, v_f_181_);
v___x_186_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_178_, v___f_185_, v_t_179_, v_init_180_);
v___f_187_ = lean_alloc_closure((void*)(l_Lean_RBTree_forIn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_187_, 0, v_toPure_184_);
v___x_188_ = lean_apply_4(v_toBind_183_, lean_box(0), lean_box(0), v___x_186_, v___f_187_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_forIn___boxed(lean_object* v_00_u03b1_189_, lean_object* v_cmp_190_, lean_object* v_m_191_, lean_object* v_00_u03c3_192_, lean_object* v_inst_193_, lean_object* v_t_194_, lean_object* v_init_195_, lean_object* v_f_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_RBTree_forIn(v_00_u03b1_189_, v_cmp_190_, v_m_191_, v_00_u03c3_192_, v_inst_193_, v_t_194_, v_init_195_, v_f_196_);
lean_dec_ref(v_cmp_190_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___redArg___lam__0(lean_object* v___y_198_, lean_object* v_a_199_, lean_object* v_x_200_, lean_object* v_acc_201_){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = lean_apply_2(v___y_198_, v_a_199_, v_acc_201_);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___redArg___lam__2(lean_object* v_inst_203_, lean_object* v_00_u03b2_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_toApplicative_208_; lean_object* v_toBind_209_; lean_object* v_toPure_210_; lean_object* v___f_211_; lean_object* v___x_212_; lean_object* v___f_213_; lean_object* v___x_214_; 
v_toApplicative_208_ = lean_ctor_get(v_inst_203_, 0);
v_toBind_209_ = lean_ctor_get(v_inst_203_, 1);
lean_inc(v_toBind_209_);
v_toPure_210_ = lean_ctor_get(v_toApplicative_208_, 1);
lean_inc(v_toPure_210_);
v___f_211_ = lean_alloc_closure((void*)(l_Lean_RBTree_instForInOfMonad___redArg___lam__0), 4, 1);
lean_closure_set(v___f_211_, 0, v___y_207_);
v___x_212_ = l___private_Lean_Data_RBMap_0__Lean_RBNode_forIn_visit(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_203_, v___f_211_, v___y_205_, v___y_206_);
v___f_213_ = lean_alloc_closure((void*)(l_Lean_RBTree_forIn___redArg___lam__1), 2, 1);
lean_closure_set(v___f_213_, 0, v_toPure_210_);
v___x_214_ = lean_apply_4(v_toBind_209_, lean_box(0), lean_box(0), v___x_212_, v___f_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___redArg(lean_object* v_inst_215_){
_start:
{
lean_object* v___f_216_; 
v___f_216_ = lean_alloc_closure((void*)(l_Lean_RBTree_instForInOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_216_, 0, v_inst_215_);
return v___f_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad(lean_object* v_00_u03b1_217_, lean_object* v_cmp_218_, lean_object* v_m_219_, lean_object* v_inst_220_){
_start:
{
lean_object* v___f_221_; 
v___f_221_ = lean_alloc_closure((void*)(l_Lean_RBTree_instForInOfMonad___redArg___lam__2), 5, 1);
lean_closure_set(v___f_221_, 0, v_inst_220_);
return v___f_221_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instForInOfMonad___boxed(lean_object* v_00_u03b1_222_, lean_object* v_cmp_223_, lean_object* v_m_224_, lean_object* v_inst_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Lean_RBTree_instForInOfMonad(v_00_u03b1_222_, v_cmp_223_, v_m_224_, v_inst_225_);
lean_dec_ref(v_cmp_223_);
return v_res_226_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_isEmpty___redArg(lean_object* v_t_227_){
_start:
{
if (!lean_is_scalar(v_t_227_))
{
uint8_t v___x_229_; 
v___x_229_ = 0;
return v___x_229_;
}
else
{
uint8_t v___x_228_; 
v___x_228_ = 1;
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_isEmpty___redArg___boxed(lean_object* v_t_230_){
_start:
{
uint8_t v_res_231_; lean_object* v_r_232_; 
v_res_231_ = l_Lean_RBTree_isEmpty___redArg(v_t_230_);
lean_dec(v_t_230_);
v_r_232_ = lean_box(v_res_231_);
return v_r_232_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_isEmpty(lean_object* v_00_u03b1_233_, lean_object* v_cmp_234_, lean_object* v_t_235_){
_start:
{
if (!lean_is_scalar(v_t_235_))
{
uint8_t v___x_237_; 
v___x_237_ = 0;
return v___x_237_;
}
else
{
uint8_t v___x_236_; 
v___x_236_ = 1;
return v___x_236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_isEmpty___boxed(lean_object* v_00_u03b1_238_, lean_object* v_cmp_239_, lean_object* v_t_240_){
_start:
{
uint8_t v_res_241_; lean_object* v_r_242_; 
v_res_241_ = l_Lean_RBTree_isEmpty(v_00_u03b1_238_, v_cmp_239_, v_t_240_);
lean_dec(v_t_240_);
lean_dec_ref(v_cmp_239_);
v_r_242_ = lean_box(v_res_241_);
return v_r_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toList___redArg___lam__0(lean_object* v_r_243_, lean_object* v_a_244_, lean_object* v_x_245_){
_start:
{
lean_object* v___x_246_; 
v___x_246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_246_, 0, v_a_244_);
lean_ctor_set(v___x_246_, 1, v_r_243_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toList___redArg(lean_object* v_t_248_){
_start:
{
lean_object* v___f_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v___f_249_ = ((lean_object*)(l_Lean_RBTree_toList___redArg___closed__0));
v___x_250_ = lean_box(0);
v___x_251_ = l_Lean_RBNode_revFold___redArg(v___f_249_, v___x_250_, v_t_248_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toList(lean_object* v_00_u03b1_252_, lean_object* v_cmp_253_, lean_object* v_t_254_){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = l_Lean_RBTree_toList___redArg(v_t_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toList___boxed(lean_object* v_00_u03b1_256_, lean_object* v_cmp_257_, lean_object* v_t_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_RBTree_toList(v_00_u03b1_256_, v_cmp_257_, v_t_258_);
lean_dec_ref(v_cmp_257_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray___redArg___lam__0(lean_object* v_r_260_, lean_object* v_a_261_, lean_object* v_x_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = lean_array_push(v_r_260_, v_a_261_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray___redArg(lean_object* v_t_267_){
_start:
{
lean_object* v___f_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___f_268_ = ((lean_object*)(l_Lean_RBTree_toArray___redArg___closed__0));
v___x_269_ = ((lean_object*)(l_Lean_RBTree_toArray___redArg___closed__1));
v___x_270_ = l_Lean_RBNode_fold___redArg(v___f_268_, v___x_269_, v_t_267_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray(lean_object* v_00_u03b1_271_, lean_object* v_cmp_272_, lean_object* v_t_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l_Lean_RBTree_toArray___redArg(v_t_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_toArray___boxed(lean_object* v_00_u03b1_275_, lean_object* v_cmp_276_, lean_object* v_t_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Lean_RBTree_toArray(v_00_u03b1_275_, v_cmp_276_, v_t_277_);
lean_dec_ref(v_cmp_276_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_min___redArg(lean_object* v_t_279_){
_start:
{
lean_object* v___x_280_; 
v___x_280_ = l_Lean_RBNode_min___redArg(v_t_279_);
if (!lean_is_scalar(v___x_280_))
{
lean_object* v_val_282_; lean_object* v___x_284_; uint8_t v_isShared_285_; uint8_t v_isSharedCheck_290_; 
v_val_282_ = lean_ctor_get(v___x_280_, 0);
v_isSharedCheck_290_ = !lean_is_exclusive(v___x_280_);
if (v_isSharedCheck_290_ == 0)
{
v___x_284_ = v___x_280_;
v_isShared_285_ = v_isSharedCheck_290_;
goto v_resetjp_283_;
}
else
{
lean_inc(v_val_282_);
lean_dec(v___x_280_);
v___x_284_ = lean_box(0);
v_isShared_285_ = v_isSharedCheck_290_;
goto v_resetjp_283_;
}
v_resetjp_283_:
{
lean_object* v_fst_286_; lean_object* v___x_288_; 
v_fst_286_ = lean_ctor_get(v_val_282_, 0);
lean_inc(v_fst_286_);
lean_dec(v_val_282_);
if (v_isShared_285_ == 0)
{
lean_ctor_set(v___x_284_, 0, v_fst_286_);
v___x_288_ = v___x_284_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v_fst_286_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
return v___x_288_;
}
}
}
else
{
lean_object* v___x_281_; 
v___x_281_ = lean_box(0);
return v___x_281_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_min___redArg___boxed(lean_object* v_t_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_Lean_RBTree_min___redArg(v_t_291_);
lean_dec(v_t_291_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_min(lean_object* v_00_u03b1_293_, lean_object* v_cmp_294_, lean_object* v_t_295_){
_start:
{
lean_object* v___x_296_; 
v___x_296_ = l_Lean_RBNode_min___redArg(v_t_295_);
if (!lean_is_scalar(v___x_296_))
{
lean_object* v_val_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_306_; 
v_val_298_ = lean_ctor_get(v___x_296_, 0);
v_isSharedCheck_306_ = !lean_is_exclusive(v___x_296_);
if (v_isSharedCheck_306_ == 0)
{
v___x_300_ = v___x_296_;
v_isShared_301_ = v_isSharedCheck_306_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_val_298_);
lean_dec(v___x_296_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_306_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v_fst_302_; lean_object* v___x_304_; 
v_fst_302_ = lean_ctor_get(v_val_298_, 0);
lean_inc(v_fst_302_);
lean_dec(v_val_298_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 0, v_fst_302_);
v___x_304_ = v___x_300_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_fst_302_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
return v___x_304_;
}
}
}
else
{
lean_object* v___x_297_; 
v___x_297_ = lean_box(0);
return v___x_297_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_min___boxed(lean_object* v_00_u03b1_307_, lean_object* v_cmp_308_, lean_object* v_t_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l_Lean_RBTree_min(v_00_u03b1_307_, v_cmp_308_, v_t_309_);
lean_dec(v_t_309_);
lean_dec_ref(v_cmp_308_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_max___redArg(lean_object* v_t_311_){
_start:
{
lean_object* v___x_312_; 
v___x_312_ = l_Lean_RBNode_max___redArg(v_t_311_);
if (!lean_is_scalar(v___x_312_))
{
lean_object* v_val_314_; lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_322_; 
v_val_314_ = lean_ctor_get(v___x_312_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v___x_312_);
if (v_isSharedCheck_322_ == 0)
{
v___x_316_ = v___x_312_;
v_isShared_317_ = v_isSharedCheck_322_;
goto v_resetjp_315_;
}
else
{
lean_inc(v_val_314_);
lean_dec(v___x_312_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_322_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v_fst_318_; lean_object* v___x_320_; 
v_fst_318_ = lean_ctor_get(v_val_314_, 0);
lean_inc(v_fst_318_);
lean_dec(v_val_314_);
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 0, v_fst_318_);
v___x_320_ = v___x_316_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_fst_318_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
else
{
lean_object* v___x_313_; 
v___x_313_ = lean_box(0);
return v___x_313_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_max___redArg___boxed(lean_object* v_t_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Lean_RBTree_max___redArg(v_t_323_);
lean_dec(v_t_323_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_max(lean_object* v_00_u03b1_325_, lean_object* v_cmp_326_, lean_object* v_t_327_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l_Lean_RBNode_max___redArg(v_t_327_);
if (!lean_is_scalar(v___x_328_))
{
lean_object* v_val_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_338_; 
v_val_330_ = lean_ctor_get(v___x_328_, 0);
v_isSharedCheck_338_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_338_ == 0)
{
v___x_332_ = v___x_328_;
v_isShared_333_ = v_isSharedCheck_338_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_val_330_);
lean_dec(v___x_328_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_338_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v_fst_334_; lean_object* v___x_336_; 
v_fst_334_ = lean_ctor_get(v_val_330_, 0);
lean_inc(v_fst_334_);
lean_dec(v_val_330_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 0, v_fst_334_);
v___x_336_ = v___x_332_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v_fst_334_);
v___x_336_ = v_reuseFailAlloc_337_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
return v___x_336_;
}
}
}
else
{
lean_object* v___x_329_; 
v___x_329_ = lean_box(0);
return v___x_329_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_max___boxed(lean_object* v_00_u03b1_339_, lean_object* v_cmp_340_, lean_object* v_t_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l_Lean_RBTree_max(v_00_u03b1_339_, v_cmp_340_, v_t_341_);
lean_dec(v_t_341_);
lean_dec_ref(v_cmp_340_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___redArg___lam__0(lean_object* v_inst_346_, lean_object* v_t_347_, lean_object* v_prec_348_){
_start:
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_349_ = ((lean_object*)(l_Lean_RBTree_instRepr___redArg___lam__0___closed__1));
v___x_350_ = l_Lean_RBTree_toList___redArg(v_t_347_);
v___x_351_ = l_List_repr___redArg(v_inst_346_, v___x_350_);
v___x_352_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_349_);
lean_ctor_set(v___x_352_, 1, v___x_351_);
v___x_353_ = l_Repr_addAppParen(v___x_352_, v_prec_348_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___redArg___lam__0___boxed(lean_object* v_inst_354_, lean_object* v_t_355_, lean_object* v_prec_356_){
_start:
{
lean_object* v_res_357_; 
v_res_357_ = l_Lean_RBTree_instRepr___redArg___lam__0(v_inst_354_, v_t_355_, v_prec_356_);
lean_dec(v_prec_356_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___redArg(lean_object* v_inst_358_){
_start:
{
lean_object* v___f_359_; 
v___f_359_ = lean_alloc_closure((void*)(l_Lean_RBTree_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_359_, 0, v_inst_358_);
return v___f_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr(lean_object* v_00_u03b1_360_, lean_object* v_cmp_361_, lean_object* v_inst_362_){
_start:
{
lean_object* v___f_363_; 
v___f_363_ = lean_alloc_closure((void*)(l_Lean_RBTree_instRepr___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_363_, 0, v_inst_362_);
return v___f_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_instRepr___boxed(lean_object* v_00_u03b1_364_, lean_object* v_cmp_365_, lean_object* v_inst_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_RBTree_instRepr(v_00_u03b1_364_, v_cmp_365_, v_inst_366_);
lean_dec_ref(v_cmp_365_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_insert___redArg(lean_object* v_cmp_368_, lean_object* v_t_369_, lean_object* v_a_370_){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = lean_box(0);
v___x_372_ = l_Lean_RBNode_insert___redArg(v_cmp_368_, v_t_369_, v_a_370_, v___x_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_insert(lean_object* v_00_u03b1_373_, lean_object* v_cmp_374_, lean_object* v_t_375_, lean_object* v_a_376_){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = lean_box(0);
v___x_378_ = l_Lean_RBNode_insert___redArg(v_cmp_374_, v_t_375_, v_a_376_, v___x_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_erase___redArg(lean_object* v_cmp_379_, lean_object* v_t_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Lean_RBNode_erase___redArg(v_cmp_379_, v_a_381_, v_t_380_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_erase(lean_object* v_00_u03b1_383_, lean_object* v_cmp_384_, lean_object* v_t_385_, lean_object* v_a_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = l_Lean_RBNode_erase___redArg(v_cmp_384_, v_a_386_, v_t_385_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_ofList___redArg(lean_object* v_cmp_388_, lean_object* v_x_389_){
_start:
{
if (!lean_is_scalar(v_x_389_))
{
lean_object* v_head_391_; lean_object* v_tail_392_; lean_object* v_val_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v_head_391_ = lean_ctor_get(v_x_389_, 0);
lean_inc(v_head_391_);
v_tail_392_ = lean_ctor_get(v_x_389_, 1);
lean_inc(v_tail_392_);
lean_dec_ref_known(v_x_389_, 2);
lean_inc_ref(v_cmp_388_);
v_val_393_ = l_Lean_RBTree_ofList___redArg(v_cmp_388_, v_tail_392_);
v___x_394_ = lean_box(0);
v___x_395_ = l_Lean_RBNode_insert___redArg(v_cmp_388_, v_val_393_, v_head_391_, v___x_394_);
return v___x_395_;
}
else
{
lean_object* v___x_390_; 
lean_dec_ref(v_cmp_388_);
v___x_390_ = lean_box(0);
return v___x_390_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_ofList(lean_object* v_00_u03b1_396_, lean_object* v_cmp_397_, lean_object* v_x_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l_Lean_RBTree_ofList___redArg(v_cmp_397_, v_x_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_find_x3f___redArg(lean_object* v_cmp_400_, lean_object* v_t_401_, lean_object* v_a_402_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_Lean_RBNode_findCore___redArg(v_cmp_400_, v_t_401_, v_a_402_);
if (!lean_is_scalar(v___x_403_))
{
lean_object* v_val_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_413_; 
v_val_405_ = lean_ctor_get(v___x_403_, 0);
v_isSharedCheck_413_ = !lean_is_exclusive(v___x_403_);
if (v_isSharedCheck_413_ == 0)
{
v___x_407_ = v___x_403_;
v_isShared_408_ = v_isSharedCheck_413_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_val_405_);
lean_dec(v___x_403_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_413_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v_fst_409_; lean_object* v___x_411_; 
v_fst_409_ = lean_ctor_get(v_val_405_, 0);
lean_inc(v_fst_409_);
lean_dec(v_val_405_);
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 0, v_fst_409_);
v___x_411_ = v___x_407_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v_fst_409_);
v___x_411_ = v_reuseFailAlloc_412_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
return v___x_411_;
}
}
}
else
{
lean_object* v___x_404_; 
v___x_404_ = lean_box(0);
return v___x_404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_find_x3f(lean_object* v_00_u03b1_414_, lean_object* v_cmp_415_, lean_object* v_t_416_, lean_object* v_a_417_){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = l_Lean_RBNode_findCore___redArg(v_cmp_415_, v_t_416_, v_a_417_);
if (!lean_is_scalar(v___x_418_))
{
lean_object* v_val_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_428_; 
v_val_420_ = lean_ctor_get(v___x_418_, 0);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_418_);
if (v_isSharedCheck_428_ == 0)
{
v___x_422_ = v___x_418_;
v_isShared_423_ = v_isSharedCheck_428_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_val_420_);
lean_dec(v___x_418_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_428_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v_fst_424_; lean_object* v___x_426_; 
v_fst_424_ = lean_ctor_get(v_val_420_, 0);
lean_inc(v_fst_424_);
lean_dec(v_val_420_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v_fst_424_);
v___x_426_ = v___x_422_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_fst_424_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
}
else
{
lean_object* v___x_419_; 
v___x_419_ = lean_box(0);
return v___x_419_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_contains___redArg(lean_object* v_cmp_429_, lean_object* v_t_430_, lean_object* v_a_431_){
_start:
{
lean_object* v___x_432_; 
v___x_432_ = l_Lean_RBNode_findCore___redArg(v_cmp_429_, v_t_430_, v_a_431_);
if (!lean_is_scalar(v___x_432_))
{
uint8_t v___x_434_; 
lean_dec_ref_known(v___x_432_, 1);
v___x_434_ = 1;
return v___x_434_;
}
else
{
uint8_t v___x_433_; 
v___x_433_ = 0;
return v___x_433_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_contains___redArg___boxed(lean_object* v_cmp_435_, lean_object* v_t_436_, lean_object* v_a_437_){
_start:
{
uint8_t v_res_438_; lean_object* v_r_439_; 
v_res_438_ = l_Lean_RBTree_contains___redArg(v_cmp_435_, v_t_436_, v_a_437_);
v_r_439_ = lean_box(v_res_438_);
return v_r_439_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_contains(lean_object* v_00_u03b1_440_, lean_object* v_cmp_441_, lean_object* v_t_442_, lean_object* v_a_443_){
_start:
{
lean_object* v___x_444_; 
v___x_444_ = l_Lean_RBNode_findCore___redArg(v_cmp_441_, v_t_442_, v_a_443_);
if (!lean_is_scalar(v___x_444_))
{
uint8_t v___x_446_; 
lean_dec_ref_known(v___x_444_, 1);
v___x_446_ = 1;
return v___x_446_;
}
else
{
uint8_t v___x_445_; 
v___x_445_ = 0;
return v___x_445_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_contains___boxed(lean_object* v_00_u03b1_447_, lean_object* v_cmp_448_, lean_object* v_t_449_, lean_object* v_a_450_){
_start:
{
uint8_t v_res_451_; lean_object* v_r_452_; 
v_res_451_ = l_Lean_RBTree_contains(v_00_u03b1_447_, v_cmp_448_, v_t_449_, v_a_450_);
v_r_452_ = lean_box(v_res_451_);
return v_r_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(lean_object* v_cmp_453_, lean_object* v_x_454_, lean_object* v_x_455_, lean_object* v_x_456_){
_start:
{
if (!lean_is_scalar(v_x_454_))
{
uint8_t v_color_459_; 
v_color_459_ = lean_ctor_get_uint8(v_x_454_, sizeof(void*)*4);
if (v_color_459_ == 0)
{
lean_object* v_lchild_460_; lean_object* v_key_461_; lean_object* v_val_462_; lean_object* v_rchild_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_480_; 
v_lchild_460_ = lean_ctor_get(v_x_454_, 0);
v_key_461_ = lean_ctor_get(v_x_454_, 1);
v_val_462_ = lean_ctor_get(v_x_454_, 2);
v_rchild_463_ = lean_ctor_get(v_x_454_, 3);
v_isSharedCheck_480_ = !lean_is_exclusive(v_x_454_);
if (v_isSharedCheck_480_ == 0)
{
v___x_465_ = v_x_454_;
v_isShared_466_ = v_isSharedCheck_480_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_rchild_463_);
lean_inc(v_val_462_);
lean_inc(v_key_461_);
lean_inc(v_lchild_460_);
lean_dec(v_x_454_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_480_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___x_467_; uint8_t v___x_468_; 
lean_inc_ref(v_cmp_453_);
lean_inc(v_key_461_);
lean_inc(v_x_455_);
v___x_467_ = lean_apply_2(v_cmp_453_, v_x_455_, v_key_461_);
v___x_468_ = lean_unbox(v___x_467_);
switch(v___x_468_)
{
case 0:
{
lean_object* v___x_469_; lean_object* v___x_471_; 
v___x_469_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(v_cmp_453_, v_lchild_460_, v_x_455_, v_x_456_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 0, v___x_469_);
v___x_471_ = v___x_465_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v_key_461_);
lean_ctor_set(v_reuseFailAlloc_472_, 2, v_val_462_);
lean_ctor_set(v_reuseFailAlloc_472_, 3, v_rchild_463_);
lean_ctor_set_uint8(v_reuseFailAlloc_472_, sizeof(void*)*4, v_color_459_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
case 1:
{
lean_object* v___x_474_; 
lean_dec(v_val_462_);
lean_dec(v_key_461_);
lean_dec_ref(v_cmp_453_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 2, v_x_456_);
lean_ctor_set(v___x_465_, 1, v_x_455_);
v___x_474_ = v___x_465_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_lchild_460_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_x_455_);
lean_ctor_set(v_reuseFailAlloc_475_, 2, v_x_456_);
lean_ctor_set(v_reuseFailAlloc_475_, 3, v_rchild_463_);
lean_ctor_set_uint8(v_reuseFailAlloc_475_, sizeof(void*)*4, v_color_459_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
case 2:
{
lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_476_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(v_cmp_453_, v_rchild_463_, v_x_455_, v_x_456_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 3, v___x_476_);
v___x_478_ = v___x_465_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_lchild_460_);
lean_ctor_set(v_reuseFailAlloc_479_, 1, v_key_461_);
lean_ctor_set(v_reuseFailAlloc_479_, 2, v_val_462_);
lean_ctor_set(v_reuseFailAlloc_479_, 3, v___x_476_);
lean_ctor_set_uint8(v_reuseFailAlloc_479_, sizeof(void*)*4, v_color_459_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
return v___x_478_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v_lchild_481_; lean_object* v_key_482_; lean_object* v_val_483_; lean_object* v_rchild_484_; lean_object* v___x_486_; uint8_t v_isShared_487_; uint8_t v_isSharedCheck_683_; 
v_lchild_481_ = lean_ctor_get(v_x_454_, 0);
v_key_482_ = lean_ctor_get(v_x_454_, 1);
v_val_483_ = lean_ctor_get(v_x_454_, 2);
v_rchild_484_ = lean_ctor_get(v_x_454_, 3);
v_isSharedCheck_683_ = !lean_is_exclusive(v_x_454_);
if (v_isSharedCheck_683_ == 0)
{
v___x_486_ = v_x_454_;
v_isShared_487_ = v_isSharedCheck_683_;
goto v_resetjp_485_;
}
else
{
lean_inc(v_rchild_484_);
lean_inc(v_val_483_);
lean_inc(v_key_482_);
lean_inc(v_lchild_481_);
lean_dec(v_x_454_);
v___x_486_ = lean_box(0);
v_isShared_487_ = v_isSharedCheck_683_;
goto v_resetjp_485_;
}
v_resetjp_485_:
{
lean_object* v___x_488_; uint8_t v___x_489_; 
lean_inc_ref(v_cmp_453_);
lean_inc(v_key_482_);
lean_inc(v_x_455_);
v___x_488_ = lean_apply_2(v_cmp_453_, v_x_455_, v_key_482_);
v___x_489_ = lean_unbox(v___x_488_);
switch(v___x_489_)
{
case 0:
{
lean_object* v___x_490_; uint8_t v_color_491_; lean_object* v_lchild_492_; lean_object* v_key_493_; lean_object* v_val_494_; lean_object* v_rchild_495_; lean_object* v_a_497_; lean_object* v_kx_498_; lean_object* v_vx_499_; lean_object* v_b_500_; lean_object* v_ky_501_; lean_object* v_vy_502_; lean_object* v_c_503_; lean_object* v_kz_504_; lean_object* v_vz_505_; lean_object* v_d_506_; 
v___x_490_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(v_cmp_453_, v_lchild_481_, v_x_455_, v_x_456_);
v_color_491_ = lean_ctor_get_uint8(v___x_490_, sizeof(void*)*4);
v_lchild_492_ = lean_ctor_get(v___x_490_, 0);
lean_inc(v_lchild_492_);
v_key_493_ = lean_ctor_get(v___x_490_, 1);
v_val_494_ = lean_ctor_get(v___x_490_, 2);
v_rchild_495_ = lean_ctor_get(v___x_490_, 3);
lean_inc(v_rchild_495_);
if (v_color_491_ == 0)
{
if (!lean_is_scalar(v_lchild_492_))
{
uint8_t v_color_540_; 
v_color_540_ = lean_ctor_get_uint8(v_lchild_492_, sizeof(void*)*4);
if (v_color_540_ == 0)
{
lean_object* v_lchild_541_; lean_object* v_key_542_; lean_object* v_val_543_; lean_object* v_rchild_544_; 
lean_inc(v_val_494_);
lean_inc(v_key_493_);
lean_dec(v___x_490_);
v_lchild_541_ = lean_ctor_get(v_lchild_492_, 0);
lean_inc(v_lchild_541_);
v_key_542_ = lean_ctor_get(v_lchild_492_, 1);
lean_inc(v_key_542_);
v_val_543_ = lean_ctor_get(v_lchild_492_, 2);
lean_inc(v_val_543_);
v_rchild_544_ = lean_ctor_get(v_lchild_492_, 3);
lean_inc(v_rchild_544_);
lean_dec_ref_known(v_lchild_492_, 4);
v_a_497_ = v_lchild_541_;
v_kx_498_ = v_key_542_;
v_vx_499_ = v_val_543_;
v_b_500_ = v_rchild_544_;
v_ky_501_ = v_key_493_;
v_vy_502_ = v_val_494_;
v_c_503_ = v_rchild_495_;
v_kz_504_ = v_key_482_;
v_vz_505_ = v_val_483_;
v_d_506_ = v_rchild_484_;
goto v___jp_496_;
}
else
{
if (!lean_is_scalar(v_rchild_495_))
{
lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_579_; 
lean_inc(v_val_494_);
lean_inc(v_key_493_);
v_isSharedCheck_579_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_579_ == 0)
{
lean_object* v_unused_580_; lean_object* v_unused_581_; lean_object* v_unused_582_; lean_object* v_unused_583_; 
v_unused_580_ = lean_ctor_get(v___x_490_, 3);
lean_dec(v_unused_580_);
v_unused_581_ = lean_ctor_get(v___x_490_, 2);
lean_dec(v_unused_581_);
v_unused_582_ = lean_ctor_get(v___x_490_, 1);
lean_dec(v_unused_582_);
v_unused_583_ = lean_ctor_get(v___x_490_, 0);
lean_dec(v_unused_583_);
v___x_557_ = v___x_490_;
v_isShared_558_ = v_isSharedCheck_579_;
goto v_resetjp_556_;
}
else
{
lean_dec(v___x_490_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_579_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
uint8_t v_color_559_; 
v_color_559_ = lean_ctor_get_uint8(v_rchild_495_, sizeof(void*)*4);
if (v_color_559_ == 0)
{
lean_object* v_lchild_560_; lean_object* v_key_561_; lean_object* v_val_562_; lean_object* v_rchild_563_; 
lean_del_object(v___x_557_);
v_lchild_560_ = lean_ctor_get(v_rchild_495_, 0);
lean_inc(v_lchild_560_);
v_key_561_ = lean_ctor_get(v_rchild_495_, 1);
lean_inc(v_key_561_);
v_val_562_ = lean_ctor_get(v_rchild_495_, 2);
lean_inc(v_val_562_);
v_rchild_563_ = lean_ctor_get(v_rchild_495_, 3);
lean_inc(v_rchild_563_);
lean_dec_ref_known(v_rchild_495_, 4);
v_a_497_ = v_lchild_492_;
v_kx_498_ = v_key_493_;
v_vx_499_ = v_val_494_;
v_b_500_ = v_lchild_560_;
v_ky_501_ = v_key_561_;
v_vy_502_ = v_val_562_;
v_c_503_ = v_rchild_563_;
v_kz_504_ = v_key_482_;
v_vz_505_ = v_val_483_;
v_d_506_ = v_rchild_484_;
goto v___jp_496_;
}
else
{
lean_object* v_lchild_564_; lean_object* v_key_565_; lean_object* v_val_566_; lean_object* v_rchild_567_; lean_object* v___x_569_; uint8_t v_isShared_570_; uint8_t v_isSharedCheck_578_; 
lean_del_object(v___x_486_);
v_lchild_564_ = lean_ctor_get(v_lchild_492_, 0);
v_key_565_ = lean_ctor_get(v_lchild_492_, 1);
v_val_566_ = lean_ctor_get(v_lchild_492_, 2);
v_rchild_567_ = lean_ctor_get(v_lchild_492_, 3);
v_isSharedCheck_578_ = !lean_is_exclusive(v_lchild_492_);
if (v_isSharedCheck_578_ == 0)
{
v___x_569_ = v_lchild_492_;
v_isShared_570_ = v_isSharedCheck_578_;
goto v_resetjp_568_;
}
else
{
lean_inc(v_rchild_567_);
lean_inc(v_val_566_);
lean_inc(v_key_565_);
lean_inc(v_lchild_564_);
lean_dec(v_lchild_492_);
v___x_569_ = lean_box(0);
v_isShared_570_ = v_isSharedCheck_578_;
goto v_resetjp_568_;
}
v_resetjp_568_:
{
lean_object* v___x_572_; 
if (v_isShared_570_ == 0)
{
v___x_572_ = v___x_569_;
goto v_reusejp_571_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v_lchild_564_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_key_565_);
lean_ctor_set(v_reuseFailAlloc_577_, 2, v_val_566_);
lean_ctor_set(v_reuseFailAlloc_577_, 3, v_rchild_567_);
v___x_572_ = v_reuseFailAlloc_577_;
goto v_reusejp_571_;
}
v_reusejp_571_:
{
lean_object* v___x_574_; 
lean_ctor_set_uint8(v___x_572_, sizeof(void*)*4, v_color_559_);
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 0, v___x_572_);
v___x_574_ = v___x_557_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_572_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_key_493_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_val_494_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v_rchild_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_576_, sizeof(void*)*4, v_color_491_);
v___x_574_ = v_reuseFailAlloc_576_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
lean_object* v___x_575_; 
v___x_575_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_575_, 0, v___x_574_);
lean_ctor_set(v___x_575_, 1, v_key_482_);
lean_ctor_set(v___x_575_, 2, v_val_483_);
lean_ctor_set(v___x_575_, 3, v_rchild_484_);
lean_ctor_set_uint8(v___x_575_, sizeof(void*)*4, v_color_459_);
return v___x_575_;
}
}
}
}
}
}
else
{
lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_551_; 
lean_del_object(v___x_486_);
v_isSharedCheck_551_ = !lean_is_exclusive(v_lchild_492_);
if (v_isSharedCheck_551_ == 0)
{
lean_object* v_unused_552_; lean_object* v_unused_553_; lean_object* v_unused_554_; lean_object* v_unused_555_; 
v_unused_552_ = lean_ctor_get(v_lchild_492_, 3);
lean_dec(v_unused_552_);
v_unused_553_ = lean_ctor_get(v_lchild_492_, 2);
lean_dec(v_unused_553_);
v_unused_554_ = lean_ctor_get(v_lchild_492_, 1);
lean_dec(v_unused_554_);
v_unused_555_ = lean_ctor_get(v_lchild_492_, 0);
lean_dec(v_unused_555_);
v___x_546_ = v_lchild_492_;
v_isShared_547_ = v_isSharedCheck_551_;
goto v_resetjp_545_;
}
else
{
lean_dec(v_lchild_492_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_551_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_549_; 
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 3, v_rchild_484_);
lean_ctor_set(v___x_546_, 2, v_val_483_);
lean_ctor_set(v___x_546_, 1, v_key_482_);
lean_ctor_set(v___x_546_, 0, v___x_490_);
v___x_549_ = v___x_546_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_key_482_);
lean_ctor_set(v_reuseFailAlloc_550_, 2, v_val_483_);
lean_ctor_set(v_reuseFailAlloc_550_, 3, v_rchild_484_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
lean_ctor_set_uint8(v___x_549_, sizeof(void*)*4, v_color_459_);
return v___x_549_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_rchild_495_))
{
uint8_t v_color_524_; 
v_color_524_ = lean_ctor_get_uint8(v_rchild_495_, sizeof(void*)*4);
if (v_color_524_ == 0)
{
lean_object* v_lchild_525_; lean_object* v_key_526_; lean_object* v_val_527_; lean_object* v_rchild_528_; 
lean_inc(v_val_494_);
lean_inc(v_key_493_);
lean_dec(v___x_490_);
v_lchild_525_ = lean_ctor_get(v_rchild_495_, 0);
lean_inc(v_lchild_525_);
v_key_526_ = lean_ctor_get(v_rchild_495_, 1);
lean_inc(v_key_526_);
v_val_527_ = lean_ctor_get(v_rchild_495_, 2);
lean_inc(v_val_527_);
v_rchild_528_ = lean_ctor_get(v_rchild_495_, 3);
lean_inc(v_rchild_528_);
lean_dec_ref_known(v_rchild_495_, 4);
v_a_497_ = v_lchild_492_;
v_kx_498_ = v_key_493_;
v_vx_499_ = v_val_494_;
v_b_500_ = v_lchild_525_;
v_ky_501_ = v_key_526_;
v_vy_502_ = v_val_527_;
v_c_503_ = v_rchild_528_;
v_kz_504_ = v_key_482_;
v_vz_505_ = v_val_483_;
v_d_506_ = v_rchild_484_;
goto v___jp_496_;
}
else
{
lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_535_; 
lean_del_object(v___x_486_);
v_isSharedCheck_535_ = !lean_is_exclusive(v_rchild_495_);
if (v_isSharedCheck_535_ == 0)
{
lean_object* v_unused_536_; lean_object* v_unused_537_; lean_object* v_unused_538_; lean_object* v_unused_539_; 
v_unused_536_ = lean_ctor_get(v_rchild_495_, 3);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_rchild_495_, 2);
lean_dec(v_unused_537_);
v_unused_538_ = lean_ctor_get(v_rchild_495_, 1);
lean_dec(v_unused_538_);
v_unused_539_ = lean_ctor_get(v_rchild_495_, 0);
lean_dec(v_unused_539_);
v___x_530_ = v_rchild_495_;
v_isShared_531_ = v_isSharedCheck_535_;
goto v_resetjp_529_;
}
else
{
lean_dec(v_rchild_495_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_535_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_533_; 
if (v_isShared_531_ == 0)
{
lean_ctor_set(v___x_530_, 3, v_rchild_484_);
lean_ctor_set(v___x_530_, 2, v_val_483_);
lean_ctor_set(v___x_530_, 1, v_key_482_);
lean_ctor_set(v___x_530_, 0, v___x_490_);
v___x_533_ = v___x_530_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_key_482_);
lean_ctor_set(v_reuseFailAlloc_534_, 2, v_val_483_);
lean_ctor_set(v_reuseFailAlloc_534_, 3, v_rchild_484_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*4, v_color_459_);
return v___x_533_;
}
}
}
}
else
{
lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_519_; 
lean_inc(v_val_494_);
lean_inc(v_key_493_);
lean_del_object(v___x_486_);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_519_ == 0)
{
lean_object* v_unused_520_; lean_object* v_unused_521_; lean_object* v_unused_522_; lean_object* v_unused_523_; 
v_unused_520_ = lean_ctor_get(v___x_490_, 3);
lean_dec(v_unused_520_);
v_unused_521_ = lean_ctor_get(v___x_490_, 2);
lean_dec(v_unused_521_);
v_unused_522_ = lean_ctor_get(v___x_490_, 1);
lean_dec(v_unused_522_);
v_unused_523_ = lean_ctor_get(v___x_490_, 0);
lean_dec(v_unused_523_);
v___x_513_ = v___x_490_;
v_isShared_514_ = v_isSharedCheck_519_;
goto v_resetjp_512_;
}
else
{
lean_dec(v___x_490_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_519_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_516_; 
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 0, v_rchild_495_);
v___x_516_ = v___x_513_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_rchild_495_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_key_493_);
lean_ctor_set(v_reuseFailAlloc_518_, 2, v_val_494_);
lean_ctor_set(v_reuseFailAlloc_518_, 3, v_rchild_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_518_, sizeof(void*)*4, v_color_491_);
v___x_516_ = v_reuseFailAlloc_518_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
lean_object* v___x_517_; 
v___x_517_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_517_, 0, v___x_516_);
lean_ctor_set(v___x_517_, 1, v_key_482_);
lean_ctor_set(v___x_517_, 2, v_val_483_);
lean_ctor_set(v___x_517_, 3, v_rchild_484_);
lean_ctor_set_uint8(v___x_517_, sizeof(void*)*4, v_color_459_);
return v___x_517_;
}
}
}
}
}
else
{
lean_object* v___x_584_; 
lean_dec(v_rchild_495_);
lean_dec(v_lchild_492_);
lean_del_object(v___x_486_);
v___x_584_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_584_, 0, v___x_490_);
lean_ctor_set(v___x_584_, 1, v_key_482_);
lean_ctor_set(v___x_584_, 2, v_val_483_);
lean_ctor_set(v___x_584_, 3, v_rchild_484_);
lean_ctor_set_uint8(v___x_584_, sizeof(void*)*4, v_color_459_);
return v___x_584_;
}
v___jp_496_:
{
lean_object* v___x_508_; 
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 3, v_b_500_);
lean_ctor_set(v___x_486_, 2, v_vx_499_);
lean_ctor_set(v___x_486_, 1, v_kx_498_);
lean_ctor_set(v___x_486_, 0, v_a_497_);
v___x_508_ = v___x_486_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_a_497_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_kx_498_);
lean_ctor_set(v_reuseFailAlloc_511_, 2, v_vx_499_);
lean_ctor_set(v_reuseFailAlloc_511_, 3, v_b_500_);
lean_ctor_set_uint8(v_reuseFailAlloc_511_, sizeof(void*)*4, v_color_459_);
v___x_508_ = v_reuseFailAlloc_511_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_509_, 0, v_c_503_);
lean_ctor_set(v___x_509_, 1, v_kz_504_);
lean_ctor_set(v___x_509_, 2, v_vz_505_);
lean_ctor_set(v___x_509_, 3, v_d_506_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*4, v_color_459_);
v___x_510_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_510_, 0, v___x_508_);
lean_ctor_set(v___x_510_, 1, v_ky_501_);
lean_ctor_set(v___x_510_, 2, v_vy_502_);
lean_ctor_set(v___x_510_, 3, v___x_509_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*4, v_color_491_);
return v___x_510_;
}
}
}
case 1:
{
lean_object* v___x_586_; 
lean_dec(v_val_483_);
lean_dec(v_key_482_);
lean_dec_ref(v_cmp_453_);
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 2, v_x_456_);
lean_ctor_set(v___x_486_, 1, v_x_455_);
v___x_586_ = v___x_486_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_lchild_481_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_x_455_);
lean_ctor_set(v_reuseFailAlloc_587_, 2, v_x_456_);
lean_ctor_set(v_reuseFailAlloc_587_, 3, v_rchild_484_);
lean_ctor_set_uint8(v_reuseFailAlloc_587_, sizeof(void*)*4, v_color_459_);
v___x_586_ = v_reuseFailAlloc_587_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
return v___x_586_;
}
}
case 2:
{
lean_object* v___x_588_; uint8_t v_color_589_; lean_object* v_lchild_590_; lean_object* v_key_591_; lean_object* v_val_592_; lean_object* v_rchild_593_; lean_object* v_a_595_; lean_object* v_kx_596_; lean_object* v_vx_597_; lean_object* v_b_598_; lean_object* v_ky_599_; lean_object* v_vy_600_; lean_object* v_c_601_; lean_object* v_kz_602_; lean_object* v_vz_603_; lean_object* v_d_604_; 
v___x_588_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(v_cmp_453_, v_rchild_484_, v_x_455_, v_x_456_);
v_color_589_ = lean_ctor_get_uint8(v___x_588_, sizeof(void*)*4);
v_lchild_590_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_lchild_590_);
v_key_591_ = lean_ctor_get(v___x_588_, 1);
v_val_592_ = lean_ctor_get(v___x_588_, 2);
v_rchild_593_ = lean_ctor_get(v___x_588_, 3);
lean_inc(v_rchild_593_);
if (v_color_589_ == 0)
{
if (!lean_is_scalar(v_lchild_590_))
{
uint8_t v_color_638_; 
v_color_638_ = lean_ctor_get_uint8(v_lchild_590_, sizeof(void*)*4);
if (v_color_638_ == 0)
{
lean_object* v_lchild_639_; lean_object* v_key_640_; lean_object* v_val_641_; lean_object* v_rchild_642_; 
lean_inc(v_val_592_);
lean_inc(v_key_591_);
lean_dec(v___x_588_);
v_lchild_639_ = lean_ctor_get(v_lchild_590_, 0);
lean_inc(v_lchild_639_);
v_key_640_ = lean_ctor_get(v_lchild_590_, 1);
lean_inc(v_key_640_);
v_val_641_ = lean_ctor_get(v_lchild_590_, 2);
lean_inc(v_val_641_);
v_rchild_642_ = lean_ctor_get(v_lchild_590_, 3);
lean_inc(v_rchild_642_);
lean_dec_ref_known(v_lchild_590_, 4);
v_a_595_ = v_lchild_481_;
v_kx_596_ = v_key_482_;
v_vx_597_ = v_val_483_;
v_b_598_ = v_lchild_639_;
v_ky_599_ = v_key_640_;
v_vy_600_ = v_val_641_;
v_c_601_ = v_rchild_642_;
v_kz_602_ = v_key_591_;
v_vz_603_ = v_val_592_;
v_d_604_ = v_rchild_593_;
goto v___jp_594_;
}
else
{
if (!lean_is_scalar(v_rchild_593_))
{
lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_677_; 
lean_inc(v_val_592_);
lean_inc(v_key_591_);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_588_);
if (v_isSharedCheck_677_ == 0)
{
lean_object* v_unused_678_; lean_object* v_unused_679_; lean_object* v_unused_680_; lean_object* v_unused_681_; 
v_unused_678_ = lean_ctor_get(v___x_588_, 3);
lean_dec(v_unused_678_);
v_unused_679_ = lean_ctor_get(v___x_588_, 2);
lean_dec(v_unused_679_);
v_unused_680_ = lean_ctor_get(v___x_588_, 1);
lean_dec(v_unused_680_);
v_unused_681_ = lean_ctor_get(v___x_588_, 0);
lean_dec(v_unused_681_);
v___x_655_ = v___x_588_;
v_isShared_656_ = v_isSharedCheck_677_;
goto v_resetjp_654_;
}
else
{
lean_dec(v___x_588_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_677_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
uint8_t v_color_657_; 
v_color_657_ = lean_ctor_get_uint8(v_rchild_593_, sizeof(void*)*4);
if (v_color_657_ == 0)
{
lean_object* v_lchild_658_; lean_object* v_key_659_; lean_object* v_val_660_; lean_object* v_rchild_661_; 
lean_del_object(v___x_655_);
v_lchild_658_ = lean_ctor_get(v_rchild_593_, 0);
lean_inc(v_lchild_658_);
v_key_659_ = lean_ctor_get(v_rchild_593_, 1);
lean_inc(v_key_659_);
v_val_660_ = lean_ctor_get(v_rchild_593_, 2);
lean_inc(v_val_660_);
v_rchild_661_ = lean_ctor_get(v_rchild_593_, 3);
lean_inc(v_rchild_661_);
lean_dec_ref_known(v_rchild_593_, 4);
v_a_595_ = v_lchild_481_;
v_kx_596_ = v_key_482_;
v_vx_597_ = v_val_483_;
v_b_598_ = v_lchild_590_;
v_ky_599_ = v_key_591_;
v_vy_600_ = v_val_592_;
v_c_601_ = v_lchild_658_;
v_kz_602_ = v_key_659_;
v_vz_603_ = v_val_660_;
v_d_604_ = v_rchild_661_;
goto v___jp_594_;
}
else
{
lean_object* v_lchild_662_; lean_object* v_key_663_; lean_object* v_val_664_; lean_object* v_rchild_665_; lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_676_; 
lean_del_object(v___x_486_);
v_lchild_662_ = lean_ctor_get(v_lchild_590_, 0);
v_key_663_ = lean_ctor_get(v_lchild_590_, 1);
v_val_664_ = lean_ctor_get(v_lchild_590_, 2);
v_rchild_665_ = lean_ctor_get(v_lchild_590_, 3);
v_isSharedCheck_676_ = !lean_is_exclusive(v_lchild_590_);
if (v_isSharedCheck_676_ == 0)
{
v___x_667_ = v_lchild_590_;
v_isShared_668_ = v_isSharedCheck_676_;
goto v_resetjp_666_;
}
else
{
lean_inc(v_rchild_665_);
lean_inc(v_val_664_);
lean_inc(v_key_663_);
lean_inc(v_lchild_662_);
lean_dec(v_lchild_590_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_676_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_670_; 
if (v_isShared_668_ == 0)
{
v___x_670_ = v___x_667_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_675_; 
v_reuseFailAlloc_675_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_675_, 0, v_lchild_662_);
lean_ctor_set(v_reuseFailAlloc_675_, 1, v_key_663_);
lean_ctor_set(v_reuseFailAlloc_675_, 2, v_val_664_);
lean_ctor_set(v_reuseFailAlloc_675_, 3, v_rchild_665_);
v___x_670_ = v_reuseFailAlloc_675_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
lean_object* v___x_672_; 
lean_ctor_set_uint8(v___x_670_, sizeof(void*)*4, v_color_657_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v___x_670_);
v___x_672_ = v___x_655_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_670_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_key_591_);
lean_ctor_set(v_reuseFailAlloc_674_, 2, v_val_592_);
lean_ctor_set(v_reuseFailAlloc_674_, 3, v_rchild_593_);
lean_ctor_set_uint8(v_reuseFailAlloc_674_, sizeof(void*)*4, v_color_589_);
v___x_672_ = v_reuseFailAlloc_674_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_673_; 
v___x_673_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_673_, 0, v_lchild_481_);
lean_ctor_set(v___x_673_, 1, v_key_482_);
lean_ctor_set(v___x_673_, 2, v_val_483_);
lean_ctor_set(v___x_673_, 3, v___x_672_);
lean_ctor_set_uint8(v___x_673_, sizeof(void*)*4, v_color_459_);
return v___x_673_;
}
}
}
}
}
}
else
{
lean_object* v___x_644_; uint8_t v_isShared_645_; uint8_t v_isSharedCheck_649_; 
lean_del_object(v___x_486_);
v_isSharedCheck_649_ = !lean_is_exclusive(v_lchild_590_);
if (v_isSharedCheck_649_ == 0)
{
lean_object* v_unused_650_; lean_object* v_unused_651_; lean_object* v_unused_652_; lean_object* v_unused_653_; 
v_unused_650_ = lean_ctor_get(v_lchild_590_, 3);
lean_dec(v_unused_650_);
v_unused_651_ = lean_ctor_get(v_lchild_590_, 2);
lean_dec(v_unused_651_);
v_unused_652_ = lean_ctor_get(v_lchild_590_, 1);
lean_dec(v_unused_652_);
v_unused_653_ = lean_ctor_get(v_lchild_590_, 0);
lean_dec(v_unused_653_);
v___x_644_ = v_lchild_590_;
v_isShared_645_ = v_isSharedCheck_649_;
goto v_resetjp_643_;
}
else
{
lean_dec(v_lchild_590_);
v___x_644_ = lean_box(0);
v_isShared_645_ = v_isSharedCheck_649_;
goto v_resetjp_643_;
}
v_resetjp_643_:
{
lean_object* v___x_647_; 
if (v_isShared_645_ == 0)
{
lean_ctor_set(v___x_644_, 3, v___x_588_);
lean_ctor_set(v___x_644_, 2, v_val_483_);
lean_ctor_set(v___x_644_, 1, v_key_482_);
lean_ctor_set(v___x_644_, 0, v_lchild_481_);
v___x_647_ = v___x_644_;
goto v_reusejp_646_;
}
else
{
lean_object* v_reuseFailAlloc_648_; 
v_reuseFailAlloc_648_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_648_, 0, v_lchild_481_);
lean_ctor_set(v_reuseFailAlloc_648_, 1, v_key_482_);
lean_ctor_set(v_reuseFailAlloc_648_, 2, v_val_483_);
lean_ctor_set(v_reuseFailAlloc_648_, 3, v___x_588_);
v___x_647_ = v_reuseFailAlloc_648_;
goto v_reusejp_646_;
}
v_reusejp_646_:
{
lean_ctor_set_uint8(v___x_647_, sizeof(void*)*4, v_color_459_);
return v___x_647_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_rchild_593_))
{
uint8_t v_color_622_; 
v_color_622_ = lean_ctor_get_uint8(v_rchild_593_, sizeof(void*)*4);
if (v_color_622_ == 0)
{
lean_object* v_lchild_623_; lean_object* v_key_624_; lean_object* v_val_625_; lean_object* v_rchild_626_; 
lean_inc(v_val_592_);
lean_inc(v_key_591_);
lean_dec(v___x_588_);
v_lchild_623_ = lean_ctor_get(v_rchild_593_, 0);
lean_inc(v_lchild_623_);
v_key_624_ = lean_ctor_get(v_rchild_593_, 1);
lean_inc(v_key_624_);
v_val_625_ = lean_ctor_get(v_rchild_593_, 2);
lean_inc(v_val_625_);
v_rchild_626_ = lean_ctor_get(v_rchild_593_, 3);
lean_inc(v_rchild_626_);
lean_dec_ref_known(v_rchild_593_, 4);
v_a_595_ = v_lchild_481_;
v_kx_596_ = v_key_482_;
v_vx_597_ = v_val_483_;
v_b_598_ = v_lchild_590_;
v_ky_599_ = v_key_591_;
v_vy_600_ = v_val_592_;
v_c_601_ = v_lchild_623_;
v_kz_602_ = v_key_624_;
v_vz_603_ = v_val_625_;
v_d_604_ = v_rchild_626_;
goto v___jp_594_;
}
else
{
lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_633_; 
lean_del_object(v___x_486_);
v_isSharedCheck_633_ = !lean_is_exclusive(v_rchild_593_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; lean_object* v_unused_635_; lean_object* v_unused_636_; lean_object* v_unused_637_; 
v_unused_634_ = lean_ctor_get(v_rchild_593_, 3);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_rchild_593_, 2);
lean_dec(v_unused_635_);
v_unused_636_ = lean_ctor_get(v_rchild_593_, 1);
lean_dec(v_unused_636_);
v_unused_637_ = lean_ctor_get(v_rchild_593_, 0);
lean_dec(v_unused_637_);
v___x_628_ = v_rchild_593_;
v_isShared_629_ = v_isSharedCheck_633_;
goto v_resetjp_627_;
}
else
{
lean_dec(v_rchild_593_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_633_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_631_; 
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 3, v___x_588_);
lean_ctor_set(v___x_628_, 2, v_val_483_);
lean_ctor_set(v___x_628_, 1, v_key_482_);
lean_ctor_set(v___x_628_, 0, v_lchild_481_);
v___x_631_ = v___x_628_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_lchild_481_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_key_482_);
lean_ctor_set(v_reuseFailAlloc_632_, 2, v_val_483_);
lean_ctor_set(v_reuseFailAlloc_632_, 3, v___x_588_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
lean_ctor_set_uint8(v___x_631_, sizeof(void*)*4, v_color_459_);
return v___x_631_;
}
}
}
}
else
{
lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_617_; 
lean_inc(v_val_592_);
lean_inc(v_key_591_);
lean_del_object(v___x_486_);
v_isSharedCheck_617_ = !lean_is_exclusive(v___x_588_);
if (v_isSharedCheck_617_ == 0)
{
lean_object* v_unused_618_; lean_object* v_unused_619_; lean_object* v_unused_620_; lean_object* v_unused_621_; 
v_unused_618_ = lean_ctor_get(v___x_588_, 3);
lean_dec(v_unused_618_);
v_unused_619_ = lean_ctor_get(v___x_588_, 2);
lean_dec(v_unused_619_);
v_unused_620_ = lean_ctor_get(v___x_588_, 1);
lean_dec(v_unused_620_);
v_unused_621_ = lean_ctor_get(v___x_588_, 0);
lean_dec(v_unused_621_);
v___x_611_ = v___x_588_;
v_isShared_612_ = v_isSharedCheck_617_;
goto v_resetjp_610_;
}
else
{
lean_dec(v___x_588_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_617_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v___x_614_; 
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 0, v_rchild_593_);
v___x_614_ = v___x_611_;
goto v_reusejp_613_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v_rchild_593_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v_key_591_);
lean_ctor_set(v_reuseFailAlloc_616_, 2, v_val_592_);
lean_ctor_set(v_reuseFailAlloc_616_, 3, v_rchild_593_);
lean_ctor_set_uint8(v_reuseFailAlloc_616_, sizeof(void*)*4, v_color_589_);
v___x_614_ = v_reuseFailAlloc_616_;
goto v_reusejp_613_;
}
v_reusejp_613_:
{
lean_object* v___x_615_; 
v___x_615_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_615_, 0, v_lchild_481_);
lean_ctor_set(v___x_615_, 1, v_key_482_);
lean_ctor_set(v___x_615_, 2, v_val_483_);
lean_ctor_set(v___x_615_, 3, v___x_614_);
lean_ctor_set_uint8(v___x_615_, sizeof(void*)*4, v_color_459_);
return v___x_615_;
}
}
}
}
}
else
{
lean_object* v___x_682_; 
lean_dec(v_rchild_593_);
lean_dec(v_lchild_590_);
lean_del_object(v___x_486_);
v___x_682_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_682_, 0, v_lchild_481_);
lean_ctor_set(v___x_682_, 1, v_key_482_);
lean_ctor_set(v___x_682_, 2, v_val_483_);
lean_ctor_set(v___x_682_, 3, v___x_588_);
lean_ctor_set_uint8(v___x_682_, sizeof(void*)*4, v_color_459_);
return v___x_682_;
}
v___jp_594_:
{
lean_object* v___x_606_; 
if (v_isShared_487_ == 0)
{
lean_ctor_set(v___x_486_, 3, v_b_598_);
lean_ctor_set(v___x_486_, 2, v_vx_597_);
lean_ctor_set(v___x_486_, 1, v_kx_596_);
lean_ctor_set(v___x_486_, 0, v_a_595_);
v___x_606_ = v___x_486_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v_a_595_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_kx_596_);
lean_ctor_set(v_reuseFailAlloc_609_, 2, v_vx_597_);
lean_ctor_set(v_reuseFailAlloc_609_, 3, v_b_598_);
lean_ctor_set_uint8(v_reuseFailAlloc_609_, sizeof(void*)*4, v_color_459_);
v___x_606_ = v_reuseFailAlloc_609_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_607_, 0, v_c_601_);
lean_ctor_set(v___x_607_, 1, v_kz_602_);
lean_ctor_set(v___x_607_, 2, v_vz_603_);
lean_ctor_set(v___x_607_, 3, v_d_604_);
lean_ctor_set_uint8(v___x_607_, sizeof(void*)*4, v_color_459_);
v___x_608_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_608_, 0, v___x_606_);
lean_ctor_set(v___x_608_, 1, v_ky_599_);
lean_ctor_set(v___x_608_, 2, v_vy_600_);
lean_ctor_set(v___x_608_, 3, v___x_607_);
lean_ctor_set_uint8(v___x_608_, sizeof(void*)*4, v_color_589_);
return v___x_608_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
else
{
uint8_t v___x_457_; lean_object* v___x_458_; 
lean_dec_ref(v_cmp_453_);
v___x_457_ = 0;
v___x_458_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v___x_458_, 0, v_x_454_);
lean_ctor_set(v___x_458_, 1, v_x_455_);
lean_ctor_set(v___x_458_, 2, v_x_456_);
lean_ctor_set(v___x_458_, 3, v_x_454_);
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*4, v___x_457_);
return v___x_458_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0___redArg(lean_object* v_cmp_684_, lean_object* v_t_685_, lean_object* v_k_686_, lean_object* v_v_687_){
_start:
{
uint8_t v___x_688_; 
v___x_688_ = l_Lean_RBNode_isRed___redArg(v_t_685_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; 
v___x_689_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(v_cmp_684_, v_t_685_, v_k_686_, v_v_687_);
return v___x_689_;
}
else
{
lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_690_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(v_cmp_684_, v_t_685_, v_k_686_, v_v_687_);
v___x_691_ = l_Lean_RBNode_setBlack___redArg(v___x_690_);
return v___x_691_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_RBTree_fromList_spec__1___redArg(lean_object* v_cmp_692_, lean_object* v_x_693_, lean_object* v_x_694_){
_start:
{
if (!lean_is_scalar(v_x_694_))
{
lean_object* v_head_695_; lean_object* v_tail_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v_head_695_ = lean_ctor_get(v_x_694_, 0);
lean_inc(v_head_695_);
v_tail_696_ = lean_ctor_get(v_x_694_, 1);
lean_inc(v_tail_696_);
lean_dec_ref_known(v_x_694_, 2);
v___x_697_ = lean_box(0);
lean_inc_ref(v_cmp_692_);
v___x_698_ = l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0___redArg(v_cmp_692_, v_x_693_, v_head_695_, v___x_697_);
v_x_693_ = v___x_698_;
v_x_694_ = v_tail_696_;
goto _start;
}
else
{
lean_dec_ref(v_cmp_692_);
return v_x_693_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fromList___redArg(lean_object* v_l_700_, lean_object* v_cmp_701_){
_start:
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = lean_box(0);
v___x_703_ = l_List_foldl___at___00Lean_RBTree_fromList_spec__1___redArg(v_cmp_701_, v___x_702_, v_l_700_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fromList(lean_object* v_00_u03b1_704_, lean_object* v_l_705_, lean_object* v_cmp_706_){
_start:
{
lean_object* v___x_707_; 
v___x_707_ = l_Lean_RBTree_fromList___redArg(v_l_705_, v_cmp_706_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0(lean_object* v_00_u03b1_708_, lean_object* v_cmp_709_, lean_object* v_00_u03b2_710_, lean_object* v_t_711_, lean_object* v_k_712_, lean_object* v_v_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0___redArg(v_cmp_709_, v_t_711_, v_k_712_, v_v_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_RBTree_fromList_spec__1(lean_object* v_00_u03b1_715_, lean_object* v_cmp_716_, lean_object* v_x_717_, lean_object* v_x_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l_List_foldl___at___00Lean_RBTree_fromList_spec__1___redArg(v_cmp_716_, v_x_717_, v_x_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0(lean_object* v_00_u03b1_720_, lean_object* v_cmp_721_, lean_object* v_00_u03b2_722_, lean_object* v_x_723_, lean_object* v_x_724_, lean_object* v_x_725_){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = l_Lean_RBNode_ins___at___00Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0_spec__0___redArg(v_cmp_721_, v_x_723_, v_x_724_, v_x_725_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___redArg(lean_object* v_cmp_727_, lean_object* v_as_728_, size_t v_i_729_, size_t v_stop_730_, lean_object* v_b_731_){
_start:
{
uint8_t v___x_732_; 
v___x_732_ = lean_usize_dec_eq(v_i_729_, v_stop_730_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; size_t v___x_736_; size_t v___x_737_; 
v___x_733_ = lean_array_uget_borrowed(v_as_728_, v_i_729_);
v___x_734_ = lean_box(0);
lean_inc(v___x_733_);
lean_inc_ref(v_cmp_727_);
v___x_735_ = l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0___redArg(v_cmp_727_, v_b_731_, v___x_733_, v___x_734_);
v___x_736_ = ((size_t)1ULL);
v___x_737_ = lean_usize_add(v_i_729_, v___x_736_);
v_i_729_ = v___x_737_;
v_b_731_ = v___x_735_;
goto _start;
}
else
{
lean_dec_ref(v_cmp_727_);
return v_b_731_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___redArg___boxed(lean_object* v_cmp_739_, lean_object* v_as_740_, lean_object* v_i_741_, lean_object* v_stop_742_, lean_object* v_b_743_){
_start:
{
size_t v_i_boxed_744_; size_t v_stop_boxed_745_; lean_object* v_res_746_; 
v_i_boxed_744_ = lean_unbox_usize(v_i_741_);
lean_dec(v_i_741_);
v_stop_boxed_745_ = lean_unbox_usize(v_stop_742_);
lean_dec(v_stop_742_);
v_res_746_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___redArg(v_cmp_739_, v_as_740_, v_i_boxed_744_, v_stop_boxed_745_, v_b_743_);
lean_dec_ref(v_as_740_);
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray___redArg(lean_object* v_l_747_, lean_object* v_cmp_748_){
_start:
{
lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; uint8_t v___x_752_; 
v___x_749_ = lean_box(0);
v___x_750_ = lean_unsigned_to_nat(0u);
v___x_751_ = lean_array_get_size(v_l_747_);
v___x_752_ = lean_nat_dec_lt(v___x_750_, v___x_751_);
if (v___x_752_ == 0)
{
lean_dec_ref(v_cmp_748_);
return v___x_749_;
}
else
{
size_t v___x_753_; size_t v___x_754_; lean_object* v___x_755_; 
v___x_753_ = ((size_t)0ULL);
v___x_754_ = lean_usize_of_nat(v___x_751_);
v___x_755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___redArg(v_cmp_748_, v_l_747_, v___x_753_, v___x_754_, v___x_749_);
return v___x_755_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray___redArg___boxed(lean_object* v_l_756_, lean_object* v_cmp_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l_Lean_RBTree_fromArray___redArg(v_l_756_, v_cmp_757_);
lean_dec_ref(v_l_756_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray(lean_object* v_00_u03b1_759_, lean_object* v_l_760_, lean_object* v_cmp_761_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l_Lean_RBTree_fromArray___redArg(v_l_760_, v_cmp_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_fromArray___boxed(lean_object* v_00_u03b1_763_, lean_object* v_l_764_, lean_object* v_cmp_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Lean_RBTree_fromArray(v_00_u03b1_763_, v_l_764_, v_cmp_765_);
lean_dec_ref(v_l_764_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0(lean_object* v_00_u03b1_767_, lean_object* v_cmp_768_, lean_object* v_as_769_, size_t v_i_770_, size_t v_stop_771_, lean_object* v_b_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___redArg(v_cmp_768_, v_as_769_, v_i_770_, v_stop_771_, v_b_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0___boxed(lean_object* v_00_u03b1_774_, lean_object* v_cmp_775_, lean_object* v_as_776_, lean_object* v_i_777_, lean_object* v_stop_778_, lean_object* v_b_779_){
_start:
{
size_t v_i_boxed_780_; size_t v_stop_boxed_781_; lean_object* v_res_782_; 
v_i_boxed_780_ = lean_unbox_usize(v_i_777_);
lean_dec(v_i_777_);
v_stop_boxed_781_ = lean_unbox_usize(v_stop_778_);
lean_dec(v_stop_778_);
v_res_782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_RBTree_fromArray_spec__0(v_00_u03b1_774_, v_cmp_775_, v_as_776_, v_i_boxed_780_, v_stop_boxed_781_, v_b_779_);
lean_dec_ref(v_as_776_);
return v_res_782_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_all___redArg___lam__0(lean_object* v_p_783_, lean_object* v_a_784_, lean_object* v_x_785_){
_start:
{
lean_object* v___x_786_; uint8_t v___x_787_; 
v___x_786_ = lean_apply_1(v_p_783_, v_a_784_);
v___x_787_ = lean_unbox(v___x_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_all___redArg___lam__0___boxed(lean_object* v_p_788_, lean_object* v_a_789_, lean_object* v_x_790_){
_start:
{
uint8_t v_res_791_; lean_object* v_r_792_; 
v_res_791_ = l_Lean_RBTree_all___redArg___lam__0(v_p_788_, v_a_789_, v_x_790_);
v_r_792_ = lean_box(v_res_791_);
return v_r_792_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_all___redArg(lean_object* v_t_793_, lean_object* v_p_794_){
_start:
{
lean_object* v___f_795_; uint8_t v___x_796_; 
v___f_795_ = lean_alloc_closure((void*)(l_Lean_RBTree_all___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_795_, 0, v_p_794_);
v___x_796_ = l_Lean_RBNode_all___redArg(v___f_795_, v_t_793_);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_all___redArg___boxed(lean_object* v_t_797_, lean_object* v_p_798_){
_start:
{
uint8_t v_res_799_; lean_object* v_r_800_; 
v_res_799_ = l_Lean_RBTree_all___redArg(v_t_797_, v_p_798_);
v_r_800_ = lean_box(v_res_799_);
return v_r_800_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_all(lean_object* v_00_u03b1_801_, lean_object* v_cmp_802_, lean_object* v_t_803_, lean_object* v_p_804_){
_start:
{
lean_object* v___f_805_; uint8_t v___x_806_; 
v___f_805_ = lean_alloc_closure((void*)(l_Lean_RBTree_all___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_805_, 0, v_p_804_);
v___x_806_ = l_Lean_RBNode_all___redArg(v___f_805_, v_t_803_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_all___boxed(lean_object* v_00_u03b1_807_, lean_object* v_cmp_808_, lean_object* v_t_809_, lean_object* v_p_810_){
_start:
{
uint8_t v_res_811_; lean_object* v_r_812_; 
v_res_811_ = l_Lean_RBTree_all(v_00_u03b1_807_, v_cmp_808_, v_t_809_, v_p_810_);
lean_dec_ref(v_cmp_808_);
v_r_812_ = lean_box(v_res_811_);
return v_r_812_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_any___redArg(lean_object* v_t_813_, lean_object* v_p_814_){
_start:
{
lean_object* v___f_815_; uint8_t v___x_816_; 
v___f_815_ = lean_alloc_closure((void*)(l_Lean_RBTree_all___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_815_, 0, v_p_814_);
v___x_816_ = l_Lean_RBNode_any___redArg(v___f_815_, v_t_813_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_any___redArg___boxed(lean_object* v_t_817_, lean_object* v_p_818_){
_start:
{
uint8_t v_res_819_; lean_object* v_r_820_; 
v_res_819_ = l_Lean_RBTree_any___redArg(v_t_817_, v_p_818_);
v_r_820_ = lean_box(v_res_819_);
return v_r_820_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_any(lean_object* v_00_u03b1_821_, lean_object* v_cmp_822_, lean_object* v_t_823_, lean_object* v_p_824_){
_start:
{
lean_object* v___f_825_; uint8_t v___x_826_; 
v___f_825_ = lean_alloc_closure((void*)(l_Lean_RBTree_all___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_825_, 0, v_p_824_);
v___x_826_ = l_Lean_RBNode_any___redArg(v___f_825_, v_t_823_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_any___boxed(lean_object* v_00_u03b1_827_, lean_object* v_cmp_828_, lean_object* v_t_829_, lean_object* v_p_830_){
_start:
{
uint8_t v_res_831_; lean_object* v_r_832_; 
v_res_831_ = l_Lean_RBTree_any(v_00_u03b1_827_, v_cmp_828_, v_t_829_, v_p_830_);
lean_dec_ref(v_cmp_828_);
v_r_832_ = lean_box(v_res_831_);
return v_r_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore___at___00Lean_RBTree_subset_spec__0___redArg(lean_object* v_cmp_833_, lean_object* v_x_834_, lean_object* v_x_835_){
_start:
{
if (!lean_is_scalar(v_x_834_))
{
lean_object* v_lchild_837_; lean_object* v_key_838_; lean_object* v_val_839_; lean_object* v_rchild_840_; lean_object* v___x_841_; uint8_t v___x_842_; 
v_lchild_837_ = lean_ctor_get(v_x_834_, 0);
lean_inc(v_lchild_837_);
v_key_838_ = lean_ctor_get(v_x_834_, 1);
lean_inc_n(v_key_838_, 2);
v_val_839_ = lean_ctor_get(v_x_834_, 2);
lean_inc(v_val_839_);
v_rchild_840_ = lean_ctor_get(v_x_834_, 3);
lean_inc(v_rchild_840_);
lean_dec_ref_known(v_x_834_, 4);
lean_inc_ref(v_cmp_833_);
lean_inc(v_x_835_);
v___x_841_ = lean_apply_2(v_cmp_833_, v_x_835_, v_key_838_);
v___x_842_ = lean_unbox(v___x_841_);
switch(v___x_842_)
{
case 0:
{
lean_dec(v_rchild_840_);
lean_dec(v_val_839_);
lean_dec(v_key_838_);
v_x_834_ = v_lchild_837_;
goto _start;
}
case 1:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
lean_dec(v_rchild_840_);
lean_dec(v_lchild_837_);
lean_dec(v_x_835_);
lean_dec_ref(v_cmp_833_);
v___x_844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_844_, 0, v_key_838_);
lean_ctor_set(v___x_844_, 1, v_val_839_);
v___x_845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_845_, 0, v___x_844_);
return v___x_845_;
}
case 2:
{
lean_dec(v_val_839_);
lean_dec(v_key_838_);
lean_dec(v_lchild_837_);
v_x_834_ = v_rchild_840_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_836_; 
lean_dec(v_x_835_);
lean_dec_ref(v_cmp_833_);
v___x_836_ = lean_box(0);
return v___x_836_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(lean_object* v_t_u2082_847_, lean_object* v_cmp_848_, lean_object* v_x_849_){
_start:
{
if (!lean_is_scalar(v_x_849_))
{
lean_object* v_lchild_851_; lean_object* v_key_852_; lean_object* v_rchild_853_; lean_object* v___x_854_; 
v_lchild_851_ = lean_ctor_get(v_x_849_, 0);
lean_inc(v_lchild_851_);
v_key_852_ = lean_ctor_get(v_x_849_, 1);
lean_inc(v_key_852_);
v_rchild_853_ = lean_ctor_get(v_x_849_, 3);
lean_inc(v_rchild_853_);
lean_dec_ref_known(v_x_849_, 4);
lean_inc(v_t_u2082_847_);
lean_inc_ref(v_cmp_848_);
v___x_854_ = l_Lean_RBNode_findCore___at___00Lean_RBTree_subset_spec__0___redArg(v_cmp_848_, v_t_u2082_847_, v_key_852_);
if (!lean_is_scalar(v___x_854_))
{
uint8_t v___x_856_; 
lean_dec_ref_known(v___x_854_, 1);
lean_inc_ref(v_cmp_848_);
lean_inc(v_t_u2082_847_);
v___x_856_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(v_t_u2082_847_, v_cmp_848_, v_lchild_851_);
if (v___x_856_ == 0)
{
lean_dec(v_rchild_853_);
lean_dec_ref(v_cmp_848_);
lean_dec(v_t_u2082_847_);
return v___x_856_;
}
else
{
v_x_849_ = v_rchild_853_;
goto _start;
}
}
else
{
uint8_t v___x_855_; 
lean_dec(v_rchild_853_);
lean_dec(v_lchild_851_);
lean_dec_ref(v_cmp_848_);
lean_dec(v_t_u2082_847_);
v___x_855_ = 0;
return v___x_855_;
}
}
else
{
uint8_t v___x_850_; 
lean_dec_ref(v_cmp_848_);
lean_dec(v_t_u2082_847_);
v___x_850_ = 1;
return v___x_850_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg___boxed(lean_object* v_t_u2082_858_, lean_object* v_cmp_859_, lean_object* v_x_860_){
_start:
{
uint8_t v_res_861_; lean_object* v_r_862_; 
v_res_861_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(v_t_u2082_858_, v_cmp_859_, v_x_860_);
v_r_862_ = lean_box(v_res_861_);
return v_r_862_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_subset___redArg(lean_object* v_cmp_863_, lean_object* v_t_u2081_864_, lean_object* v_t_u2082_865_){
_start:
{
uint8_t v___x_866_; 
v___x_866_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(v_t_u2082_865_, v_cmp_863_, v_t_u2081_864_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_subset___redArg___boxed(lean_object* v_cmp_867_, lean_object* v_t_u2081_868_, lean_object* v_t_u2082_869_){
_start:
{
uint8_t v_res_870_; lean_object* v_r_871_; 
v_res_870_ = l_Lean_RBTree_subset___redArg(v_cmp_867_, v_t_u2081_868_, v_t_u2082_869_);
v_r_871_ = lean_box(v_res_870_);
return v_r_871_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_subset(lean_object* v_00_u03b1_872_, lean_object* v_cmp_873_, lean_object* v_t_u2081_874_, lean_object* v_t_u2082_875_){
_start:
{
uint8_t v___x_876_; 
v___x_876_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(v_t_u2082_875_, v_cmp_873_, v_t_u2081_874_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_subset___boxed(lean_object* v_00_u03b1_877_, lean_object* v_cmp_878_, lean_object* v_t_u2081_879_, lean_object* v_t_u2082_880_){
_start:
{
uint8_t v_res_881_; lean_object* v_r_882_; 
v_res_881_ = l_Lean_RBTree_subset(v_00_u03b1_877_, v_cmp_878_, v_t_u2081_879_, v_t_u2082_880_);
v_r_882_ = lean_box(v_res_881_);
return v_r_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_findCore___at___00Lean_RBTree_subset_spec__0(lean_object* v_00_u03b1_883_, lean_object* v_cmp_884_, lean_object* v_00_u03b2_885_, lean_object* v_x_886_, lean_object* v_x_887_){
_start:
{
lean_object* v___x_888_; 
v___x_888_ = l_Lean_RBNode_findCore___at___00Lean_RBTree_subset_spec__0___redArg(v_cmp_884_, v_x_886_, v_x_887_);
return v___x_888_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1(lean_object* v_00_u03b1_889_, lean_object* v_t_u2082_890_, lean_object* v_cmp_891_, lean_object* v_x_892_){
_start:
{
uint8_t v___x_893_; 
v___x_893_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(v_t_u2082_890_, v_cmp_891_, v_x_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___boxed(lean_object* v_00_u03b1_894_, lean_object* v_t_u2082_895_, lean_object* v_cmp_896_, lean_object* v_x_897_){
_start:
{
uint8_t v_res_898_; lean_object* v_r_899_; 
v_res_898_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1(v_00_u03b1_894_, v_t_u2082_895_, v_cmp_896_, v_x_897_);
v_r_899_ = lean_box(v_res_898_);
return v_r_899_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_seteq___redArg(lean_object* v_cmp_900_, lean_object* v_t_u2081_901_, lean_object* v_t_u2082_902_){
_start:
{
uint8_t v___x_903_; 
lean_inc(v_t_u2081_901_);
lean_inc_ref(v_cmp_900_);
lean_inc(v_t_u2082_902_);
v___x_903_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(v_t_u2082_902_, v_cmp_900_, v_t_u2081_901_);
if (v___x_903_ == 0)
{
lean_dec(v_t_u2082_902_);
lean_dec(v_t_u2081_901_);
lean_dec_ref(v_cmp_900_);
return v___x_903_;
}
else
{
uint8_t v___x_904_; 
v___x_904_ = l_Lean_RBNode_all___at___00Lean_RBTree_subset_spec__1___redArg(v_t_u2081_901_, v_cmp_900_, v_t_u2082_902_);
return v___x_904_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_seteq___redArg___boxed(lean_object* v_cmp_905_, lean_object* v_t_u2081_906_, lean_object* v_t_u2082_907_){
_start:
{
uint8_t v_res_908_; lean_object* v_r_909_; 
v_res_908_ = l_Lean_RBTree_seteq___redArg(v_cmp_905_, v_t_u2081_906_, v_t_u2082_907_);
v_r_909_ = lean_box(v_res_908_);
return v_r_909_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_seteq(lean_object* v_00_u03b1_910_, lean_object* v_cmp_911_, lean_object* v_t_u2081_912_, lean_object* v_t_u2082_913_){
_start:
{
uint8_t v___x_914_; 
v___x_914_ = l_Lean_RBTree_seteq___redArg(v_cmp_911_, v_t_u2081_912_, v_t_u2082_913_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_seteq___boxed(lean_object* v_00_u03b1_915_, lean_object* v_cmp_916_, lean_object* v_t_u2081_917_, lean_object* v_t_u2082_918_){
_start:
{
uint8_t v_res_919_; lean_object* v_r_920_; 
v_res_919_ = l_Lean_RBTree_seteq(v_00_u03b1_915_, v_cmp_916_, v_t_u2081_917_, v_t_u2082_918_);
v_r_920_ = lean_box(v_res_919_);
return v_r_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_union_spec__0___redArg(lean_object* v_cmp_921_, lean_object* v_x_922_, lean_object* v_x_923_){
_start:
{
if (!lean_is_scalar(v_x_923_))
{
lean_object* v_lchild_924_; lean_object* v_key_925_; lean_object* v_rchild_926_; lean_object* v_val_927_; lean_object* v___x_928_; lean_object* v___x_929_; 
v_lchild_924_ = lean_ctor_get(v_x_923_, 0);
lean_inc(v_lchild_924_);
v_key_925_ = lean_ctor_get(v_x_923_, 1);
lean_inc(v_key_925_);
v_rchild_926_ = lean_ctor_get(v_x_923_, 3);
lean_inc(v_rchild_926_);
lean_dec_ref_known(v_x_923_, 4);
lean_inc_ref_n(v_cmp_921_, 2);
v_val_927_ = l_Lean_RBNode_fold___at___00Lean_RBTree_union_spec__0___redArg(v_cmp_921_, v_x_922_, v_lchild_924_);
v___x_928_ = lean_box(0);
v___x_929_ = l_Lean_RBNode_insert___at___00Lean_RBTree_fromList_spec__0___redArg(v_cmp_921_, v_val_927_, v_key_925_, v___x_928_);
v_x_922_ = v___x_929_;
v_x_923_ = v_rchild_926_;
goto _start;
}
else
{
lean_dec_ref(v_cmp_921_);
return v_x_922_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_union___redArg(lean_object* v_cmp_931_, lean_object* v_t_u2081_932_, lean_object* v_t_u2082_933_){
_start:
{
if (!lean_is_scalar(v_t_u2081_932_))
{
lean_object* v___x_934_; 
v___x_934_ = l_Lean_RBNode_fold___at___00Lean_RBTree_union_spec__0___redArg(v_cmp_931_, v_t_u2081_932_, v_t_u2082_933_);
return v___x_934_;
}
else
{
lean_dec_ref(v_cmp_931_);
return v_t_u2082_933_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_union(lean_object* v_00_u03b1_935_, lean_object* v_cmp_936_, lean_object* v_t_u2081_937_, lean_object* v_t_u2082_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_Lean_RBTree_union___redArg(v_cmp_936_, v_t_u2081_937_, v_t_u2082_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_union_spec__0(lean_object* v_00_u03b1_940_, lean_object* v_cmp_941_, lean_object* v_x_942_, lean_object* v_x_943_){
_start:
{
lean_object* v___x_944_; 
v___x_944_ = l_Lean_RBNode_fold___at___00Lean_RBTree_union_spec__0___redArg(v_cmp_941_, v_x_942_, v_x_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(lean_object* v_cmp_945_, lean_object* v_x_946_, lean_object* v_x_947_){
_start:
{
if (!lean_is_scalar(v_x_947_))
{
lean_object* v_lchild_948_; lean_object* v_key_949_; lean_object* v_val_950_; lean_object* v_rchild_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_974_; 
v_lchild_948_ = lean_ctor_get(v_x_947_, 0);
v_key_949_ = lean_ctor_get(v_x_947_, 1);
v_val_950_ = lean_ctor_get(v_x_947_, 2);
v_rchild_951_ = lean_ctor_get(v_x_947_, 3);
v_isSharedCheck_974_ = !lean_is_exclusive(v_x_947_);
if (v_isSharedCheck_974_ == 0)
{
v___x_953_ = v_x_947_;
v_isShared_954_ = v_isSharedCheck_974_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_rchild_951_);
lean_inc(v_val_950_);
lean_inc(v_key_949_);
lean_inc(v_lchild_948_);
lean_dec(v_x_947_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_974_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_955_; uint8_t v___x_956_; 
lean_inc_ref(v_cmp_945_);
lean_inc(v_key_949_);
lean_inc(v_x_946_);
v___x_955_ = lean_apply_2(v_cmp_945_, v_x_946_, v_key_949_);
v___x_956_ = lean_unbox(v___x_955_);
switch(v___x_956_)
{
case 0:
{
uint8_t v___x_957_; 
v___x_957_ = l_Lean_RBNode_isBlack___redArg(v_lchild_948_);
if (v___x_957_ == 0)
{
uint8_t v___x_958_; lean_object* v___x_959_; lean_object* v___x_961_; 
v___x_958_ = 0;
v___x_959_ = l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(v_cmp_945_, v_x_946_, v_lchild_948_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v___x_959_);
v___x_961_ = v___x_953_;
goto v_reusejp_960_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v___x_959_);
lean_ctor_set(v_reuseFailAlloc_962_, 1, v_key_949_);
lean_ctor_set(v_reuseFailAlloc_962_, 2, v_val_950_);
lean_ctor_set(v_reuseFailAlloc_962_, 3, v_rchild_951_);
v___x_961_ = v_reuseFailAlloc_962_;
goto v_reusejp_960_;
}
v_reusejp_960_:
{
lean_ctor_set_uint8(v___x_961_, sizeof(void*)*4, v___x_958_);
return v___x_961_;
}
}
else
{
lean_object* v___x_963_; lean_object* v___x_964_; 
lean_del_object(v___x_953_);
v___x_963_ = l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(v_cmp_945_, v_x_946_, v_lchild_948_);
v___x_964_ = l_Lean_RBNode_balLeft___redArg(v___x_963_, v_key_949_, v_val_950_, v_rchild_951_);
return v___x_964_;
}
}
case 1:
{
lean_object* v___x_965_; 
lean_del_object(v___x_953_);
lean_dec(v_val_950_);
lean_dec(v_key_949_);
lean_dec(v_x_946_);
lean_dec_ref(v_cmp_945_);
v___x_965_ = l_Lean_RBNode_appendTrees___redArg(v_lchild_948_, v_rchild_951_);
return v___x_965_;
}
case 2:
{
uint8_t v___x_966_; 
v___x_966_ = l_Lean_RBNode_isBlack___redArg(v_rchild_951_);
if (v___x_966_ == 0)
{
uint8_t v___x_967_; lean_object* v___x_968_; lean_object* v___x_970_; 
v___x_967_ = 0;
v___x_968_ = l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(v_cmp_945_, v_x_946_, v_rchild_951_);
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 3, v___x_968_);
v___x_970_ = v___x_953_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(1, 4, 1);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v_lchild_948_);
lean_ctor_set(v_reuseFailAlloc_971_, 1, v_key_949_);
lean_ctor_set(v_reuseFailAlloc_971_, 2, v_val_950_);
lean_ctor_set(v_reuseFailAlloc_971_, 3, v___x_968_);
v___x_970_ = v_reuseFailAlloc_971_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_ctor_set_uint8(v___x_970_, sizeof(void*)*4, v___x_967_);
return v___x_970_;
}
}
else
{
lean_object* v___x_972_; lean_object* v___x_973_; 
lean_del_object(v___x_953_);
v___x_972_ = l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(v_cmp_945_, v_x_946_, v_rchild_951_);
v___x_973_ = l_Lean_RBNode_balRight___redArg(v_lchild_948_, v_key_949_, v_val_950_, v___x_972_);
return v___x_973_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_dec(v_x_946_);
lean_dec_ref(v_cmp_945_);
return v_x_947_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0___redArg(lean_object* v_cmp_975_, lean_object* v_x_976_, lean_object* v_t_977_){
_start:
{
lean_object* v_t_978_; lean_object* v___x_979_; 
v_t_978_ = l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(v_cmp_975_, v_x_976_, v_t_977_);
v___x_979_ = l_Lean_RBNode_setBlack___redArg(v_t_978_);
return v___x_979_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1___redArg(lean_object* v_cmp_980_, lean_object* v_x_981_, lean_object* v_x_982_){
_start:
{
if (!lean_is_scalar(v_x_982_))
{
lean_object* v_lchild_983_; lean_object* v_key_984_; lean_object* v_rchild_985_; lean_object* v_val_986_; lean_object* v___x_987_; 
v_lchild_983_ = lean_ctor_get(v_x_982_, 0);
lean_inc(v_lchild_983_);
v_key_984_ = lean_ctor_get(v_x_982_, 1);
lean_inc(v_key_984_);
v_rchild_985_ = lean_ctor_get(v_x_982_, 3);
lean_inc(v_rchild_985_);
lean_dec_ref_known(v_x_982_, 4);
lean_inc_ref_n(v_cmp_980_, 2);
v_val_986_ = l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1___redArg(v_cmp_980_, v_x_981_, v_lchild_983_);
v___x_987_ = l_Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0___redArg(v_cmp_980_, v_key_984_, v_val_986_);
v_x_981_ = v___x_987_;
v_x_982_ = v_rchild_985_;
goto _start;
}
else
{
lean_dec_ref(v_cmp_980_);
return v_x_981_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_diff___redArg(lean_object* v_cmp_989_, lean_object* v_t_u2081_990_, lean_object* v_t_u2082_991_){
_start:
{
lean_object* v___x_992_; 
v___x_992_ = l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1___redArg(v_cmp_989_, v_t_u2081_990_, v_t_u2082_991_);
return v___x_992_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_diff(lean_object* v_00_u03b1_993_, lean_object* v_cmp_994_, lean_object* v_t_u2081_995_, lean_object* v_t_u2082_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1___redArg(v_cmp_994_, v_t_u2081_995_, v_t_u2082_996_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0(lean_object* v_00_u03b1_998_, lean_object* v_cmp_999_, lean_object* v_00_u03b2_1000_, lean_object* v_x_1001_, lean_object* v_t_1002_){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0___redArg(v_cmp_999_, v_x_1001_, v_t_1002_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1(lean_object* v_00_u03b1_1004_, lean_object* v_cmp_1005_, lean_object* v_x_1006_, lean_object* v_x_1007_){
_start:
{
lean_object* v___x_1008_; 
v___x_1008_ = l_Lean_RBNode_fold___at___00Lean_RBTree_diff_spec__1___redArg(v_cmp_1005_, v_x_1006_, v_x_1007_);
return v___x_1008_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0(lean_object* v_00_u03b1_1009_, lean_object* v_cmp_1010_, lean_object* v_00_u03b2_1011_, lean_object* v_x_1012_, lean_object* v_x_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_RBNode_del___at___00Lean_RBNode_erase___at___00Lean_RBTree_diff_spec__0_spec__0___redArg(v_cmp_1010_, v_x_1012_, v_x_1013_);
return v___x_1014_;
}
}
LEAN_EXPORT uint8_t l_Lean_RBTree_filter___redArg___lam__0(lean_object* v_f_1015_, lean_object* v_a_1016_, lean_object* v_x_1017_){
_start:
{
lean_object* v___x_1018_; uint8_t v___x_1019_; 
v___x_1018_ = lean_apply_1(v_f_1015_, v_a_1016_);
v___x_1019_ = lean_unbox(v___x_1018_);
return v___x_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_filter___redArg___lam__0___boxed(lean_object* v_f_1020_, lean_object* v_a_1021_, lean_object* v_x_1022_){
_start:
{
uint8_t v_res_1023_; lean_object* v_r_1024_; 
v_res_1023_ = l_Lean_RBTree_filter___redArg___lam__0(v_f_1020_, v_a_1021_, v_x_1022_);
v_r_1024_ = lean_box(v_res_1023_);
return v_r_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_filter___redArg(lean_object* v_cmp_1025_, lean_object* v_f_1026_, lean_object* v_m_1027_){
_start:
{
lean_object* v___f_1028_; lean_object* v___x_1029_; 
v___f_1028_ = lean_alloc_closure((void*)(l_Lean_RBTree_filter___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1028_, 0, v_f_1026_);
v___x_1029_ = l_Lean_RBMap_filter___redArg(v_cmp_1025_, v___f_1028_, v_m_1027_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_RBTree_filter(lean_object* v_00_u03b1_1030_, lean_object* v_cmp_1031_, lean_object* v_f_1032_, lean_object* v_m_1033_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Lean_RBTree_filter___redArg(v_cmp_1031_, v_f_1032_, v_m_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_rbtreeOf___redArg(lean_object* v_l_1035_, lean_object* v_cmp_1036_){
_start:
{
lean_object* v___x_1037_; 
v___x_1037_ = l_Lean_RBTree_fromList___redArg(v_l_1035_, v_cmp_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Lean_rbtreeOf(lean_object* v_00_u03b1_1038_, lean_object* v_l_1039_, lean_object* v_cmp_1040_){
_start:
{
lean_object* v___x_1041_; 
v___x_1041_ = l_Lean_RBTree_fromList___redArg(v_l_1039_, v_cmp_1040_);
return v___x_1041_;
}
}
lean_object* runtime_initialize_Lean_Data_RBMap(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_RBTree(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_RBMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_RBTree(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_RBMap(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_RBTree(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_RBMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_RBTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_RBTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_RBTree(builtin);
}
#ifdef __cplusplus
}
#endif
