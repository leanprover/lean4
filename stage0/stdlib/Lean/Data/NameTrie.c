// Lean compiler output
// Module: Lean.Data.NameTrie
// Imports: public import Lean.Data.PrefixTree import Init.Data.Ord.String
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
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_string_compare(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_findLongestPrefix_x3f_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_PrefixTreeNode_empty___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_str_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_str_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_num_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_num_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqNamePart_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqNamePart_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqNamePart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqNamePart_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqNamePart___closed__0 = (const lean_object*)&l_Lean_instBEqNamePart___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqNamePart = (const lean_object*)&l_Lean_instBEqNamePart___closed__0_value;
static const lean_string_object l_Lean_instInhabitedNamePart_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_instInhabitedNamePart_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedNamePart_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedNamePart_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_instInhabitedNamePart_default___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedNamePart_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedNamePart_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedNamePart_default = (const lean_object*)&l_Lean_instInhabitedNamePart_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_instInhabitedNamePart = (const lean_object*)&l_Lean_instInhabitedNamePart_default___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instToStringNamePart___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instToStringNamePart___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_instToStringNamePart___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToStringNamePart___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instToStringNamePart___closed__0 = (const lean_object*)&l_Lean_instToStringNamePart___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instToStringNamePart = (const lean_object*)&l_Lean_instToStringNamePart___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_NamePart_cmp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_cmp___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_NamePart_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey_loop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey_loop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.Data.DTreeMap.Internal.Balancing"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceL!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceL! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DTreeMap.Internal.Impl.balanceR!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "balanceR! input was not balanced"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_NameTrie_empty___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_NameTrie_empty___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie___redArg();
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NamePart_cmp___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_NameTrie_foldM___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_NameTrie_foldM___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_NameTrie_matchingToArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_NameTrie_matchingToArray___redArg___closed__0 = (const lean_object*)&l_Lean_NameTrie_matchingToArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameTrie_toArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_NamePart_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_ptr_tag(v_t_5_) == 0)
{
lean_object* v_s_7_; lean_object* v___x_8_; 
v_s_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_s_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_s_7_);
return v___x_8_;
}
else
{
lean_object* v_n_9_; lean_object* v___x_10_; 
v_n_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_n_9_);
lean_dec_ref_known(v_t_5_, 1);
v___x_10_ = lean_apply_1(v_k_6_, v_n_9_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorElim(lean_object* v_motive_11_, lean_object* v_ctorIdx_12_, lean_object* v_t_13_, lean_object* v_h_14_, lean_object* v_k_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l_Lean_NamePart_ctorElim___redArg(v_t_13_, v_k_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_ctorElim___boxed(lean_object* v_motive_17_, lean_object* v_ctorIdx_18_, lean_object* v_t_19_, lean_object* v_h_20_, lean_object* v_k_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_NamePart_ctorElim(v_motive_17_, v_ctorIdx_18_, v_t_19_, v_h_20_, v_k_21_);
lean_dec(v_ctorIdx_18_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_str_elim___redArg(lean_object* v_t_23_, lean_object* v_str_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_NamePart_ctorElim___redArg(v_t_23_, v_str_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_str_elim(lean_object* v_motive_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_str_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l_Lean_NamePart_ctorElim___redArg(v_t_27_, v_str_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_num_elim___redArg(lean_object* v_t_31_, lean_object* v_num_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_NamePart_ctorElim___redArg(v_t_31_, v_num_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_num_elim(lean_object* v_motive_34_, lean_object* v_t_35_, lean_object* v_h_36_, lean_object* v_num_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_NamePart_ctorElim___redArg(v_t_35_, v_num_37_);
return v___x_38_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqNamePart_beq(lean_object* v_x_39_, lean_object* v_x_40_){
_start:
{
if (lean_ptr_tag(v_x_39_) == 0)
{
if (lean_ptr_tag(v_x_40_) == 0)
{
lean_object* v_s_41_; lean_object* v_s_42_; uint8_t v___x_43_; 
v_s_41_ = lean_ctor_get(v_x_39_, 0);
v_s_42_ = lean_ctor_get(v_x_40_, 0);
v___x_43_ = lean_string_dec_eq(v_s_41_, v_s_42_);
return v___x_43_;
}
else
{
uint8_t v___x_44_; 
v___x_44_ = 0;
return v___x_44_;
}
}
else
{
if (lean_ptr_tag(v_x_40_) == 0)
{
uint8_t v___x_45_; 
v___x_45_ = 0;
return v___x_45_;
}
else
{
lean_object* v_n_46_; lean_object* v_n_47_; uint8_t v___x_48_; 
v_n_46_ = lean_ctor_get(v_x_39_, 0);
v_n_47_ = lean_ctor_get(v_x_40_, 0);
v___x_48_ = lean_nat_dec_eq(v_n_46_, v_n_47_);
return v___x_48_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqNamePart_beq___boxed(lean_object* v_x_49_, lean_object* v_x_50_){
_start:
{
uint8_t v_res_51_; lean_object* v_r_52_; 
v_res_51_ = l_Lean_instBEqNamePart_beq(v_x_49_, v_x_50_);
lean_dec_ref(v_x_50_);
lean_dec_ref(v_x_49_);
v_r_52_ = lean_box(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_instToStringNamePart___lam__0(lean_object* v_x_60_){
_start:
{
if (lean_ptr_tag(v_x_60_) == 0)
{
lean_object* v_s_61_; 
v_s_61_ = lean_ctor_get(v_x_60_, 0);
lean_inc_ref(v_s_61_);
return v_s_61_;
}
else
{
lean_object* v_n_62_; lean_object* v___x_63_; 
v_n_62_ = lean_ctor_get(v_x_60_, 0);
v___x_63_ = l_Nat_reprFast(v_n_62_);
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instToStringNamePart___lam__0___boxed(lean_object* v_x_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_instToStringNamePart___lam__0(v_x_64_);
lean_dec_ref(v_x_64_);
return v_res_65_;
}
}
LEAN_EXPORT uint8_t l_Lean_NamePart_cmp(lean_object* v_x_68_, lean_object* v_x_69_){
_start:
{
if (lean_ptr_tag(v_x_68_) == 0)
{
if (lean_ptr_tag(v_x_69_) == 0)
{
lean_object* v_s_70_; lean_object* v_s_71_; uint8_t v___x_72_; 
v_s_70_ = lean_ctor_get(v_x_68_, 0);
v_s_71_ = lean_ctor_get(v_x_69_, 0);
v___x_72_ = lean_string_compare(v_s_70_, v_s_71_);
return v___x_72_;
}
else
{
uint8_t v___x_73_; 
v___x_73_ = 2;
return v___x_73_;
}
}
else
{
if (lean_ptr_tag(v_x_69_) == 0)
{
uint8_t v___x_74_; 
v___x_74_ = 0;
return v___x_74_;
}
else
{
lean_object* v_n_75_; lean_object* v_n_76_; uint8_t v___x_77_; 
v_n_75_ = lean_ctor_get(v_x_68_, 0);
v_n_76_ = lean_ctor_get(v_x_69_, 0);
v___x_77_ = lean_nat_dec_lt(v_n_75_, v_n_76_);
if (v___x_77_ == 0)
{
uint8_t v___x_78_; 
v___x_78_ = lean_nat_dec_eq(v_n_75_, v_n_76_);
if (v___x_78_ == 0)
{
uint8_t v___x_79_; 
v___x_79_ = 2;
return v___x_79_;
}
else
{
uint8_t v___x_80_; 
v___x_80_ = 1;
return v___x_80_;
}
}
else
{
uint8_t v___x_81_; 
v___x_81_ = 0;
return v___x_81_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_cmp___boxed(lean_object* v_x_82_, lean_object* v_x_83_){
_start:
{
uint8_t v_res_84_; lean_object* v_r_85_; 
v_res_84_ = l_Lean_NamePart_cmp(v_x_82_, v_x_83_);
lean_dec_ref(v_x_83_);
lean_dec_ref(v_x_82_);
v_r_85_ = lean_box(v_res_84_);
return v_r_85_;
}
}
LEAN_EXPORT uint8_t l_Lean_NamePart_lt(lean_object* v_x_86_, lean_object* v_x_87_){
_start:
{
if (lean_ptr_tag(v_x_86_) == 0)
{
if (lean_ptr_tag(v_x_87_) == 0)
{
lean_object* v_s_88_; lean_object* v_s_89_; uint8_t v___x_90_; 
v_s_88_ = lean_ctor_get(v_x_86_, 0);
v_s_89_ = lean_ctor_get(v_x_87_, 0);
v___x_90_ = lean_string_dec_lt(v_s_88_, v_s_89_);
return v___x_90_;
}
else
{
uint8_t v___x_91_; 
v___x_91_ = 0;
return v___x_91_;
}
}
else
{
if (lean_ptr_tag(v_x_87_) == 0)
{
uint8_t v___x_92_; 
v___x_92_ = 1;
return v___x_92_;
}
else
{
lean_object* v_n_93_; lean_object* v_n_94_; uint8_t v___x_95_; 
v_n_93_ = lean_ctor_get(v_x_86_, 0);
v_n_94_ = lean_ctor_get(v_x_87_, 0);
v___x_95_ = lean_nat_dec_lt(v_n_93_, v_n_94_);
return v___x_95_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NamePart_lt___boxed(lean_object* v_x_96_, lean_object* v_x_97_){
_start:
{
uint8_t v_res_98_; lean_object* v_r_99_; 
v_res_98_ = l_Lean_NamePart_lt(v_x_96_, v_x_97_);
lean_dec_ref(v_x_97_);
lean_dec_ref(v_x_96_);
v_r_99_ = lean_box(v_res_98_);
return v_r_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey_loop(lean_object* v_x_100_, lean_object* v_x_101_){
_start:
{
switch(lean_obj_tag(v_x_100_))
{
case 0:
{
return v_x_101_;
}
case 1:
{
lean_object* v_pre_102_; lean_object* v_str_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v_pre_102_ = lean_ctor_get(v_x_100_, 0);
v_str_103_ = lean_ctor_get(v_x_100_, 1);
lean_inc_ref(v_str_103_);
v___x_104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_104_, 0, v_str_103_);
v___x_105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_ctor_set(v___x_105_, 1, v_x_101_);
v_x_100_ = v_pre_102_;
v_x_101_ = v___x_105_;
goto _start;
}
case 2:
{
lean_object* v_pre_107_; lean_object* v_i_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v_pre_107_ = lean_ctor_get(v_x_100_, 0);
v_i_108_ = lean_ctor_get(v_x_100_, 1);
lean_inc(v_i_108_);
v___x_109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_109_, 0, v_i_108_);
v___x_110_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
lean_ctor_set(v___x_110_, 1, v_x_101_);
v_x_100_ = v_pre_107_;
v_x_101_ = v___x_110_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey_loop___boxed(lean_object* v_x_112_, lean_object* v_x_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l___private_Lean_Data_NameTrie_0__Lean_toKey_loop(v_x_112_, v_x_113_);
lean_dec(v_x_112_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey(lean_object* v_n_115_){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = lean_box(0);
v___x_117_ = l___private_Lean_Data_NameTrie_0__Lean_toKey_loop(v_n_115_, v___x_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_NameTrie_0__Lean_toKey___boxed(lean_object* v_n_118_){
_start:
{
lean_object* v_res_119_; 
v_res_119_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_n_118_);
lean_dec(v_n_118_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(lean_object* v_t_120_, lean_object* v_k_121_){
_start:
{
if (!lean_is_scalar(v_t_120_))
{
lean_object* v_k_122_; lean_object* v_v_123_; lean_object* v_l_124_; lean_object* v_r_125_; uint8_t v___x_126_; 
v_k_122_ = lean_ctor_get(v_t_120_, 1);
v_v_123_ = lean_ctor_get(v_t_120_, 2);
v_l_124_ = lean_ctor_get(v_t_120_, 3);
v_r_125_ = lean_ctor_get(v_t_120_, 4);
v___x_126_ = l_Lean_NamePart_cmp(v_k_121_, v_k_122_);
switch(v___x_126_)
{
case 0:
{
v_t_120_ = v_l_124_;
goto _start;
}
case 1:
{
lean_object* v___x_128_; 
lean_inc(v_v_123_);
v___x_128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_128_, 0, v_v_123_);
return v___x_128_;
}
case 2:
{
v_t_120_ = v_r_125_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_130_; 
v___x_130_ = lean_box(0);
return v___x_130_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg___boxed(lean_object* v_t_131_, lean_object* v_k_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_t_131_, v_k_132_);
lean_dec_ref(v_k_132_);
lean_dec(v_t_131_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(lean_object* v_msg_134_){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = lean_box(1);
v___x_136_ = lean_panic_fn_borrowed(v___x_135_, v_msg_134_);
return v___x_136_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_140_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__2));
v___x_141_ = lean_unsigned_to_nat(35u);
v___x_142_ = lean_unsigned_to_nat(182u);
v___x_143_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__1));
v___x_144_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__0));
v___x_145_ = l_mkPanicMessageWithDecl(v___x_144_, v___x_143_, v___x_142_, v___x_141_, v___x_140_);
return v___x_145_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_146_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__2));
v___x_147_ = lean_unsigned_to_nat(21u);
v___x_148_ = lean_unsigned_to_nat(183u);
v___x_149_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__1));
v___x_150_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__0));
v___x_151_ = l_mkPanicMessageWithDecl(v___x_150_, v___x_149_, v___x_148_, v___x_147_, v___x_146_);
return v___x_151_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_154_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__6));
v___x_155_ = lean_unsigned_to_nat(35u);
v___x_156_ = lean_unsigned_to_nat(276u);
v___x_157_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__5));
v___x_158_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__0));
v___x_159_ = l_mkPanicMessageWithDecl(v___x_158_, v___x_157_, v___x_156_, v___x_155_, v___x_154_);
return v___x_159_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_160_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__6));
v___x_161_ = lean_unsigned_to_nat(21u);
v___x_162_ = lean_unsigned_to_nat(277u);
v___x_163_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__5));
v___x_164_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__0));
v___x_165_ = l_mkPanicMessageWithDecl(v___x_164_, v___x_163_, v___x_162_, v___x_161_, v___x_160_);
return v___x_165_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(lean_object* v_k_166_, lean_object* v_v_167_, lean_object* v_t_168_){
_start:
{
if (!lean_is_scalar(v_t_168_))
{
lean_object* v_size_169_; lean_object* v_k_170_; lean_object* v_v_171_; lean_object* v_l_172_; lean_object* v_r_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_511_; 
v_size_169_ = lean_ctor_get(v_t_168_, 0);
v_k_170_ = lean_ctor_get(v_t_168_, 1);
v_v_171_ = lean_ctor_get(v_t_168_, 2);
v_l_172_ = lean_ctor_get(v_t_168_, 3);
v_r_173_ = lean_ctor_get(v_t_168_, 4);
v_isSharedCheck_511_ = !lean_is_exclusive(v_t_168_);
if (v_isSharedCheck_511_ == 0)
{
v___x_175_ = v_t_168_;
v_isShared_176_ = v_isSharedCheck_511_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_r_173_);
lean_inc(v_l_172_);
lean_inc(v_v_171_);
lean_inc(v_k_170_);
lean_inc(v_size_169_);
lean_dec(v_t_168_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_511_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
uint8_t v___x_177_; 
v___x_177_ = l_Lean_NamePart_cmp(v_k_166_, v_k_170_);
switch(v___x_177_)
{
case 0:
{
lean_object* v___x_178_; 
lean_dec(v_size_169_);
v___x_178_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_k_166_, v_v_167_, v_l_172_);
if (!lean_is_scalar(v_r_173_))
{
if (!lean_is_scalar(v___x_178_))
{
lean_object* v_size_179_; lean_object* v_size_180_; lean_object* v_k_181_; lean_object* v_v_182_; lean_object* v_l_183_; lean_object* v_r_184_; lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v_size_179_ = lean_ctor_get(v_r_173_, 0);
v_size_180_ = lean_ctor_get(v___x_178_, 0);
v_k_181_ = lean_ctor_get(v___x_178_, 1);
v_v_182_ = lean_ctor_get(v___x_178_, 2);
v_l_183_ = lean_ctor_get(v___x_178_, 3);
v_r_184_ = lean_ctor_get(v___x_178_, 4);
lean_inc(v_r_184_);
v___x_185_ = lean_unsigned_to_nat(3u);
v___x_186_ = lean_nat_mul(v___x_185_, v_size_179_);
v___x_187_ = lean_nat_dec_lt(v___x_186_, v_size_180_);
lean_dec(v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_192_; 
lean_dec(v_r_184_);
v___x_188_ = lean_unsigned_to_nat(1u);
v___x_189_ = lean_nat_add(v___x_188_, v_size_180_);
v___x_190_ = lean_nat_add(v___x_189_, v_size_179_);
lean_dec(v___x_189_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 3, v___x_178_);
lean_ctor_set(v___x_175_, 0, v___x_190_);
v___x_192_ = v___x_175_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_190_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_193_, 3, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_193_, 4, v_r_173_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
else
{
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_256_; 
lean_inc(v_l_183_);
lean_inc(v_v_182_);
lean_inc(v_k_181_);
lean_inc(v_size_180_);
v_isSharedCheck_256_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; lean_object* v_unused_258_; lean_object* v_unused_259_; lean_object* v_unused_260_; lean_object* v_unused_261_; 
v_unused_257_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_258_);
v_unused_259_ = lean_ctor_get(v___x_178_, 2);
lean_dec(v_unused_259_);
v_unused_260_ = lean_ctor_get(v___x_178_, 1);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v___x_178_, 0);
lean_dec(v_unused_261_);
v___x_195_ = v___x_178_;
v_isShared_196_ = v_isSharedCheck_256_;
goto v_resetjp_194_;
}
else
{
lean_dec(v___x_178_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_256_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
if (!lean_is_scalar(v_l_183_))
{
if (!lean_is_scalar(v_r_184_))
{
lean_object* v_size_197_; lean_object* v_size_198_; lean_object* v_k_199_; lean_object* v_v_200_; lean_object* v_l_201_; lean_object* v_r_202_; lean_object* v___x_203_; lean_object* v___x_204_; uint8_t v___x_205_; 
v_size_197_ = lean_ctor_get(v_l_183_, 0);
v_size_198_ = lean_ctor_get(v_r_184_, 0);
v_k_199_ = lean_ctor_get(v_r_184_, 1);
v_v_200_ = lean_ctor_get(v_r_184_, 2);
v_l_201_ = lean_ctor_get(v_r_184_, 3);
v_r_202_ = lean_ctor_get(v_r_184_, 4);
v___x_203_ = lean_unsigned_to_nat(2u);
v___x_204_ = lean_nat_mul(v___x_203_, v_size_197_);
v___x_205_ = lean_nat_dec_lt(v_size_198_, v___x_204_);
lean_dec(v___x_204_);
if (v___x_205_ == 0)
{
lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_235_; 
lean_inc(v_r_202_);
lean_inc(v_l_201_);
lean_inc(v_v_200_);
lean_inc(v_k_199_);
v_isSharedCheck_235_ = !lean_is_exclusive(v_r_184_);
if (v_isSharedCheck_235_ == 0)
{
lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; lean_object* v_unused_239_; lean_object* v_unused_240_; 
v_unused_236_ = lean_ctor_get(v_r_184_, 4);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_r_184_, 3);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_r_184_, 2);
lean_dec(v_unused_238_);
v_unused_239_ = lean_ctor_get(v_r_184_, 1);
lean_dec(v_unused_239_);
v_unused_240_ = lean_ctor_get(v_r_184_, 0);
lean_dec(v_unused_240_);
v___x_207_ = v_r_184_;
v_isShared_208_ = v_isSharedCheck_235_;
goto v_resetjp_206_;
}
else
{
lean_dec(v_r_184_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_235_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___y_213_; lean_object* v___y_214_; lean_object* v___y_215_; lean_object* v___x_223_; lean_object* v___y_225_; 
v___x_209_ = lean_unsigned_to_nat(1u);
v___x_210_ = lean_nat_add(v___x_209_, v_size_180_);
lean_dec(v_size_180_);
v___x_211_ = lean_nat_add(v___x_210_, v_size_179_);
lean_dec(v___x_210_);
v___x_223_ = lean_nat_add(v___x_209_, v_size_197_);
if (!lean_is_scalar(v_l_201_))
{
lean_object* v_size_233_; 
v_size_233_ = lean_ctor_get(v_l_201_, 0);
lean_inc(v_size_233_);
v___y_225_ = v_size_233_;
goto v___jp_224_;
}
else
{
lean_object* v___x_234_; 
v___x_234_ = lean_unsigned_to_nat(0u);
v___y_225_ = v___x_234_;
goto v___jp_224_;
}
v___jp_212_:
{
lean_object* v___x_216_; lean_object* v___x_218_; 
v___x_216_ = lean_nat_add(v___y_214_, v___y_215_);
lean_dec(v___y_215_);
lean_dec(v___y_214_);
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 4, v_r_173_);
lean_ctor_set(v___x_207_, 3, v_r_202_);
lean_ctor_set(v___x_207_, 2, v_v_171_);
lean_ctor_set(v___x_207_, 1, v_k_170_);
lean_ctor_set(v___x_207_, 0, v___x_216_);
v___x_218_ = v___x_207_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_216_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_222_, 3, v_r_202_);
lean_ctor_set(v_reuseFailAlloc_222_, 4, v_r_173_);
v___x_218_ = v_reuseFailAlloc_222_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_object* v___x_220_; 
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v___x_218_);
lean_ctor_set(v___x_195_, 3, v___y_213_);
lean_ctor_set(v___x_195_, 2, v_v_200_);
lean_ctor_set(v___x_195_, 1, v_k_199_);
lean_ctor_set(v___x_195_, 0, v___x_211_);
v___x_220_ = v___x_195_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_k_199_);
lean_ctor_set(v_reuseFailAlloc_221_, 2, v_v_200_);
lean_ctor_set(v_reuseFailAlloc_221_, 3, v___y_213_);
lean_ctor_set(v_reuseFailAlloc_221_, 4, v___x_218_);
v___x_220_ = v_reuseFailAlloc_221_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
return v___x_220_;
}
}
}
v___jp_224_:
{
lean_object* v___x_226_; lean_object* v___x_228_; 
v___x_226_ = lean_nat_add(v___x_223_, v___y_225_);
lean_dec(v___y_225_);
lean_dec(v___x_223_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_l_201_);
lean_ctor_set(v___x_175_, 3, v_l_183_);
lean_ctor_set(v___x_175_, 2, v_v_182_);
lean_ctor_set(v___x_175_, 1, v_k_181_);
lean_ctor_set(v___x_175_, 0, v___x_226_);
v___x_228_ = v___x_175_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_k_181_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_v_182_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v_l_183_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v_l_201_);
v___x_228_ = v_reuseFailAlloc_232_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_229_; 
v___x_229_ = lean_nat_add(v___x_209_, v_size_179_);
if (!lean_is_scalar(v_r_202_))
{
lean_object* v_size_230_; 
v_size_230_ = lean_ctor_get(v_r_202_, 0);
lean_inc(v_size_230_);
v___y_213_ = v___x_228_;
v___y_214_ = v___x_229_;
v___y_215_ = v_size_230_;
goto v___jp_212_;
}
else
{
lean_object* v___x_231_; 
v___x_231_ = lean_unsigned_to_nat(0u);
v___y_213_ = v___x_228_;
v___y_214_ = v___x_229_;
v___y_215_ = v___x_231_;
goto v___jp_212_;
}
}
}
}
}
else
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_241_ = lean_unsigned_to_nat(1u);
v___x_242_ = lean_nat_add(v___x_241_, v_size_180_);
lean_dec(v_size_180_);
v___x_243_ = lean_nat_add(v___x_242_, v_size_179_);
lean_dec(v___x_242_);
v___x_244_ = lean_nat_add(v___x_241_, v_size_179_);
v___x_245_ = lean_nat_add(v___x_244_, v_size_198_);
lean_dec(v___x_244_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 4, v_r_173_);
lean_ctor_set(v___x_195_, 3, v_r_184_);
lean_ctor_set(v___x_195_, 2, v_v_171_);
lean_ctor_set(v___x_195_, 1, v_k_170_);
lean_ctor_set(v___x_195_, 0, v___x_245_);
v___x_247_ = v___x_195_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_251_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_251_, 3, v_r_184_);
lean_ctor_set(v_reuseFailAlloc_251_, 4, v_r_173_);
v___x_247_ = v_reuseFailAlloc_251_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
lean_object* v___x_249_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_247_);
lean_ctor_set(v___x_175_, 3, v_l_183_);
lean_ctor_set(v___x_175_, 2, v_v_182_);
lean_ctor_set(v___x_175_, 1, v_k_181_);
lean_ctor_set(v___x_175_, 0, v___x_243_);
v___x_249_ = v___x_175_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v_k_181_);
lean_ctor_set(v_reuseFailAlloc_250_, 2, v_v_182_);
lean_ctor_set(v_reuseFailAlloc_250_, 3, v_l_183_);
lean_ctor_set(v_reuseFailAlloc_250_, 4, v___x_247_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
return v___x_249_;
}
}
}
}
else
{
lean_object* v___x_252_; lean_object* v___x_253_; 
lean_dec_ref_known(v_l_183_, 5);
lean_del_object(v___x_195_);
lean_dec(v_v_182_);
lean_dec(v_k_181_);
lean_dec(v_size_180_);
lean_dec_ref_known(v_r_173_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_252_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3);
v___x_253_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_252_);
return v___x_253_;
}
}
else
{
lean_object* v___x_254_; lean_object* v___x_255_; 
lean_del_object(v___x_195_);
lean_dec(v_r_184_);
lean_dec(v_v_182_);
lean_dec(v_k_181_);
lean_dec(v_size_180_);
lean_dec_ref_known(v_r_173_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_254_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4);
v___x_255_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_254_);
return v___x_255_;
}
}
}
}
else
{
lean_object* v_size_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_266_; 
v_size_262_ = lean_ctor_get(v_r_173_, 0);
v___x_263_ = lean_unsigned_to_nat(1u);
v___x_264_ = lean_nat_add(v___x_263_, v_size_262_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 3, v___x_178_);
lean_ctor_set(v___x_175_, 0, v___x_264_);
v___x_266_ = v___x_175_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_267_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_267_, 3, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_267_, 4, v_r_173_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
}
else
{
if (!lean_is_scalar(v___x_178_))
{
lean_object* v_l_268_; 
v_l_268_ = lean_ctor_get(v___x_178_, 3);
if (!lean_is_scalar(v_l_268_))
{
lean_object* v_r_269_; 
lean_inc_ref(v_l_268_);
v_r_269_ = lean_ctor_get(v___x_178_, 4);
lean_inc(v_r_269_);
if (!lean_is_scalar(v_r_269_))
{
lean_object* v_size_270_; lean_object* v_k_271_; lean_object* v_v_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_286_; 
v_size_270_ = lean_ctor_get(v___x_178_, 0);
v_k_271_ = lean_ctor_get(v___x_178_, 1);
v_v_272_ = lean_ctor_get(v___x_178_, 2);
v_isSharedCheck_286_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_286_ == 0)
{
lean_object* v_unused_287_; lean_object* v_unused_288_; 
v_unused_287_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_287_);
v_unused_288_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_288_);
v___x_274_ = v___x_178_;
v_isShared_275_ = v_isSharedCheck_286_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_v_272_);
lean_inc(v_k_271_);
lean_inc(v_size_270_);
lean_dec(v___x_178_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_286_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v_size_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_281_; 
v_size_276_ = lean_ctor_get(v_r_269_, 0);
v___x_277_ = lean_unsigned_to_nat(1u);
v___x_278_ = lean_nat_add(v___x_277_, v_size_270_);
lean_dec(v_size_270_);
v___x_279_ = lean_nat_add(v___x_277_, v_size_276_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 4, v_r_173_);
lean_ctor_set(v___x_274_, 3, v_r_269_);
lean_ctor_set(v___x_274_, 2, v_v_171_);
lean_ctor_set(v___x_274_, 1, v_k_170_);
lean_ctor_set(v___x_274_, 0, v___x_279_);
v___x_281_ = v___x_274_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_285_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_285_, 3, v_r_269_);
lean_ctor_set(v_reuseFailAlloc_285_, 4, v_r_173_);
v___x_281_ = v_reuseFailAlloc_285_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
lean_object* v___x_283_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_281_);
lean_ctor_set(v___x_175_, 3, v_l_268_);
lean_ctor_set(v___x_175_, 2, v_v_272_);
lean_ctor_set(v___x_175_, 1, v_k_271_);
lean_ctor_set(v___x_175_, 0, v___x_278_);
v___x_283_ = v___x_175_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_278_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_k_271_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v_v_272_);
lean_ctor_set(v_reuseFailAlloc_284_, 3, v_l_268_);
lean_ctor_set(v_reuseFailAlloc_284_, 4, v___x_281_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
}
}
else
{
lean_object* v_k_289_; lean_object* v_v_290_; lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_302_; 
v_k_289_ = lean_ctor_get(v___x_178_, 1);
v_v_290_ = lean_ctor_get(v___x_178_, 2);
v_isSharedCheck_302_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_302_ == 0)
{
lean_object* v_unused_303_; lean_object* v_unused_304_; lean_object* v_unused_305_; 
v_unused_303_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_303_);
v_unused_304_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_304_);
v_unused_305_ = lean_ctor_get(v___x_178_, 0);
lean_dec(v_unused_305_);
v___x_292_ = v___x_178_;
v_isShared_293_ = v_isSharedCheck_302_;
goto v_resetjp_291_;
}
else
{
lean_inc(v_v_290_);
lean_inc(v_k_289_);
lean_dec(v___x_178_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_302_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_297_; 
v___x_294_ = lean_unsigned_to_nat(3u);
v___x_295_ = lean_unsigned_to_nat(1u);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 3, v_r_269_);
lean_ctor_set(v___x_292_, 2, v_v_171_);
lean_ctor_set(v___x_292_, 1, v_k_170_);
lean_ctor_set(v___x_292_, 0, v___x_295_);
v___x_297_ = v___x_292_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_301_; 
v_reuseFailAlloc_301_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_301_, 0, v___x_295_);
lean_ctor_set(v_reuseFailAlloc_301_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_301_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_301_, 3, v_r_269_);
lean_ctor_set(v_reuseFailAlloc_301_, 4, v_r_269_);
v___x_297_ = v_reuseFailAlloc_301_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
lean_object* v___x_299_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_297_);
lean_ctor_set(v___x_175_, 3, v_l_268_);
lean_ctor_set(v___x_175_, 2, v_v_290_);
lean_ctor_set(v___x_175_, 1, v_k_289_);
lean_ctor_set(v___x_175_, 0, v___x_294_);
v___x_299_ = v___x_175_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v___x_294_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_k_289_);
lean_ctor_set(v_reuseFailAlloc_300_, 2, v_v_290_);
lean_ctor_set(v_reuseFailAlloc_300_, 3, v_l_268_);
lean_ctor_set(v_reuseFailAlloc_300_, 4, v___x_297_);
v___x_299_ = v_reuseFailAlloc_300_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
return v___x_299_;
}
}
}
}
}
else
{
lean_object* v_r_306_; 
v_r_306_ = lean_ctor_get(v___x_178_, 4);
lean_inc(v_r_306_);
if (!lean_is_scalar(v_r_306_))
{
lean_object* v_k_307_; lean_object* v_v_308_; lean_object* v___x_310_; uint8_t v_isShared_311_; uint8_t v_isSharedCheck_332_; 
lean_inc(v_l_268_);
v_k_307_ = lean_ctor_get(v___x_178_, 1);
v_v_308_ = lean_ctor_get(v___x_178_, 2);
v_isSharedCheck_332_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_332_ == 0)
{
lean_object* v_unused_333_; lean_object* v_unused_334_; lean_object* v_unused_335_; 
v_unused_333_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_333_);
v_unused_334_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v___x_178_, 0);
lean_dec(v_unused_335_);
v___x_310_ = v___x_178_;
v_isShared_311_ = v_isSharedCheck_332_;
goto v_resetjp_309_;
}
else
{
lean_inc(v_v_308_);
lean_inc(v_k_307_);
lean_dec(v___x_178_);
v___x_310_ = lean_box(0);
v_isShared_311_ = v_isSharedCheck_332_;
goto v_resetjp_309_;
}
v_resetjp_309_:
{
lean_object* v_k_312_; lean_object* v_v_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_328_; 
v_k_312_ = lean_ctor_get(v_r_306_, 1);
v_v_313_ = lean_ctor_get(v_r_306_, 2);
v_isSharedCheck_328_ = !lean_is_exclusive(v_r_306_);
if (v_isSharedCheck_328_ == 0)
{
lean_object* v_unused_329_; lean_object* v_unused_330_; lean_object* v_unused_331_; 
v_unused_329_ = lean_ctor_get(v_r_306_, 4);
lean_dec(v_unused_329_);
v_unused_330_ = lean_ctor_get(v_r_306_, 3);
lean_dec(v_unused_330_);
v_unused_331_ = lean_ctor_get(v_r_306_, 0);
lean_dec(v_unused_331_);
v___x_315_ = v_r_306_;
v_isShared_316_ = v_isSharedCheck_328_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_v_313_);
lean_inc(v_k_312_);
lean_dec(v_r_306_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_328_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_320_; 
v___x_317_ = lean_unsigned_to_nat(3u);
v___x_318_ = lean_unsigned_to_nat(1u);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 4, v_l_268_);
lean_ctor_set(v___x_315_, 3, v_l_268_);
lean_ctor_set(v___x_315_, 2, v_v_308_);
lean_ctor_set(v___x_315_, 1, v_k_307_);
lean_ctor_set(v___x_315_, 0, v___x_318_);
v___x_320_ = v___x_315_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_k_307_);
lean_ctor_set(v_reuseFailAlloc_327_, 2, v_v_308_);
lean_ctor_set(v_reuseFailAlloc_327_, 3, v_l_268_);
lean_ctor_set(v_reuseFailAlloc_327_, 4, v_l_268_);
v___x_320_ = v_reuseFailAlloc_327_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
lean_object* v___x_322_; 
if (v_isShared_311_ == 0)
{
lean_ctor_set(v___x_310_, 4, v_l_268_);
lean_ctor_set(v___x_310_, 2, v_v_171_);
lean_ctor_set(v___x_310_, 1, v_k_170_);
lean_ctor_set(v___x_310_, 0, v___x_318_);
v___x_322_ = v___x_310_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_326_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_326_, 3, v_l_268_);
lean_ctor_set(v_reuseFailAlloc_326_, 4, v_l_268_);
v___x_322_ = v_reuseFailAlloc_326_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
lean_object* v___x_324_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_322_);
lean_ctor_set(v___x_175_, 3, v___x_320_);
lean_ctor_set(v___x_175_, 2, v_v_313_);
lean_ctor_set(v___x_175_, 1, v_k_312_);
lean_ctor_set(v___x_175_, 0, v___x_317_);
v___x_324_ = v___x_175_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_325_, 1, v_k_312_);
lean_ctor_set(v_reuseFailAlloc_325_, 2, v_v_313_);
lean_ctor_set(v_reuseFailAlloc_325_, 3, v___x_320_);
lean_ctor_set(v_reuseFailAlloc_325_, 4, v___x_322_);
v___x_324_ = v_reuseFailAlloc_325_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
return v___x_324_;
}
}
}
}
}
}
else
{
lean_object* v___x_336_; lean_object* v___x_338_; 
v___x_336_ = lean_unsigned_to_nat(2u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_306_);
lean_ctor_set(v___x_175_, 3, v___x_178_);
lean_ctor_set(v___x_175_, 0, v___x_336_);
v___x_338_ = v___x_175_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_339_; 
v_reuseFailAlloc_339_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_339_, 0, v___x_336_);
lean_ctor_set(v_reuseFailAlloc_339_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_339_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_339_, 3, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_339_, 4, v_r_306_);
v___x_338_ = v_reuseFailAlloc_339_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
return v___x_338_;
}
}
}
}
else
{
lean_object* v___x_340_; lean_object* v___x_342_; 
v___x_340_ = lean_unsigned_to_nat(1u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_178_);
lean_ctor_set(v___x_175_, 3, v___x_178_);
lean_ctor_set(v___x_175_, 0, v___x_340_);
v___x_342_ = v___x_175_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_343_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_343_, 3, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_343_, 4, v___x_178_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
return v___x_342_;
}
}
}
}
case 1:
{
lean_object* v___x_345_; 
lean_dec(v_v_171_);
lean_dec(v_k_170_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 2, v_v_167_);
lean_ctor_set(v___x_175_, 1, v_k_166_);
v___x_345_ = v___x_175_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v_size_169_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_k_166_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v_v_167_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v_r_173_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
return v___x_345_;
}
}
case 2:
{
lean_object* v___x_347_; 
lean_dec(v_size_169_);
v___x_347_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_k_166_, v_v_167_, v_r_173_);
if (!lean_is_scalar(v_l_172_))
{
if (!lean_is_scalar(v___x_347_))
{
lean_object* v_size_348_; lean_object* v_size_349_; lean_object* v_k_350_; lean_object* v_v_351_; lean_object* v_l_352_; lean_object* v_r_353_; lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v_size_348_ = lean_ctor_get(v_l_172_, 0);
v_size_349_ = lean_ctor_get(v___x_347_, 0);
v_k_350_ = lean_ctor_get(v___x_347_, 1);
v_v_351_ = lean_ctor_get(v___x_347_, 2);
v_l_352_ = lean_ctor_get(v___x_347_, 3);
lean_inc(v_l_352_);
v_r_353_ = lean_ctor_get(v___x_347_, 4);
v___x_354_ = lean_unsigned_to_nat(3u);
v___x_355_ = lean_nat_mul(v___x_354_, v_size_348_);
v___x_356_ = lean_nat_dec_lt(v___x_355_, v_size_349_);
lean_dec(v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_361_; 
lean_dec(v_l_352_);
v___x_357_ = lean_unsigned_to_nat(1u);
v___x_358_ = lean_nat_add(v___x_357_, v_size_348_);
v___x_359_ = lean_nat_add(v___x_358_, v_size_349_);
lean_dec(v___x_358_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_347_);
lean_ctor_set(v___x_175_, 0, v___x_359_);
v___x_361_ = v___x_175_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_362_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_362_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_362_, 4, v___x_347_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
else
{
lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_423_; 
lean_inc(v_r_353_);
lean_inc(v_v_351_);
lean_inc(v_k_350_);
lean_inc(v_size_349_);
v_isSharedCheck_423_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_423_ == 0)
{
lean_object* v_unused_424_; lean_object* v_unused_425_; lean_object* v_unused_426_; lean_object* v_unused_427_; lean_object* v_unused_428_; 
v_unused_424_ = lean_ctor_get(v___x_347_, 4);
lean_dec(v_unused_424_);
v_unused_425_ = lean_ctor_get(v___x_347_, 3);
lean_dec(v_unused_425_);
v_unused_426_ = lean_ctor_get(v___x_347_, 2);
lean_dec(v_unused_426_);
v_unused_427_ = lean_ctor_get(v___x_347_, 1);
lean_dec(v_unused_427_);
v_unused_428_ = lean_ctor_get(v___x_347_, 0);
lean_dec(v_unused_428_);
v___x_364_ = v___x_347_;
v_isShared_365_ = v_isSharedCheck_423_;
goto v_resetjp_363_;
}
else
{
lean_dec(v___x_347_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_423_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
if (!lean_is_scalar(v_l_352_))
{
if (!lean_is_scalar(v_r_353_))
{
lean_object* v_size_366_; lean_object* v_k_367_; lean_object* v_v_368_; lean_object* v_l_369_; lean_object* v_r_370_; lean_object* v_size_371_; lean_object* v___x_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v_size_366_ = lean_ctor_get(v_l_352_, 0);
v_k_367_ = lean_ctor_get(v_l_352_, 1);
v_v_368_ = lean_ctor_get(v_l_352_, 2);
v_l_369_ = lean_ctor_get(v_l_352_, 3);
v_r_370_ = lean_ctor_get(v_l_352_, 4);
v_size_371_ = lean_ctor_get(v_r_353_, 0);
v___x_372_ = lean_unsigned_to_nat(2u);
v___x_373_ = lean_nat_mul(v___x_372_, v_size_371_);
v___x_374_ = lean_nat_dec_lt(v_size_366_, v___x_373_);
lean_dec(v___x_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_403_; 
lean_inc(v_r_370_);
lean_inc(v_l_369_);
lean_inc(v_v_368_);
lean_inc(v_k_367_);
v_isSharedCheck_403_ = !lean_is_exclusive(v_l_352_);
if (v_isSharedCheck_403_ == 0)
{
lean_object* v_unused_404_; lean_object* v_unused_405_; lean_object* v_unused_406_; lean_object* v_unused_407_; lean_object* v_unused_408_; 
v_unused_404_ = lean_ctor_get(v_l_352_, 4);
lean_dec(v_unused_404_);
v_unused_405_ = lean_ctor_get(v_l_352_, 3);
lean_dec(v_unused_405_);
v_unused_406_ = lean_ctor_get(v_l_352_, 2);
lean_dec(v_unused_406_);
v_unused_407_ = lean_ctor_get(v_l_352_, 1);
lean_dec(v_unused_407_);
v_unused_408_ = lean_ctor_get(v_l_352_, 0);
lean_dec(v_unused_408_);
v___x_376_ = v_l_352_;
v_isShared_377_ = v_isSharedCheck_403_;
goto v_resetjp_375_;
}
else
{
lean_dec(v_l_352_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_403_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___y_382_; lean_object* v___y_383_; lean_object* v___y_384_; lean_object* v___y_393_; 
v___x_378_ = lean_unsigned_to_nat(1u);
v___x_379_ = lean_nat_add(v___x_378_, v_size_348_);
v___x_380_ = lean_nat_add(v___x_379_, v_size_349_);
lean_dec(v_size_349_);
if (!lean_is_scalar(v_l_369_))
{
lean_object* v_size_401_; 
v_size_401_ = lean_ctor_get(v_l_369_, 0);
lean_inc(v_size_401_);
v___y_393_ = v_size_401_;
goto v___jp_392_;
}
else
{
lean_object* v___x_402_; 
v___x_402_ = lean_unsigned_to_nat(0u);
v___y_393_ = v___x_402_;
goto v___jp_392_;
}
v___jp_381_:
{
lean_object* v___x_385_; lean_object* v___x_387_; 
v___x_385_ = lean_nat_add(v___y_383_, v___y_384_);
lean_dec(v___y_384_);
lean_dec(v___y_383_);
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 4, v_r_353_);
lean_ctor_set(v___x_376_, 3, v_r_370_);
lean_ctor_set(v___x_376_, 2, v_v_351_);
lean_ctor_set(v___x_376_, 1, v_k_350_);
lean_ctor_set(v___x_376_, 0, v___x_385_);
v___x_387_ = v___x_376_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_k_350_);
lean_ctor_set(v_reuseFailAlloc_391_, 2, v_v_351_);
lean_ctor_set(v_reuseFailAlloc_391_, 3, v_r_370_);
lean_ctor_set(v_reuseFailAlloc_391_, 4, v_r_353_);
v___x_387_ = v_reuseFailAlloc_391_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_389_; 
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 4, v___x_387_);
lean_ctor_set(v___x_364_, 3, v___y_382_);
lean_ctor_set(v___x_364_, 2, v_v_368_);
lean_ctor_set(v___x_364_, 1, v_k_367_);
lean_ctor_set(v___x_364_, 0, v___x_380_);
v___x_389_ = v___x_364_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_380_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_k_367_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_v_368_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v___y_382_);
lean_ctor_set(v_reuseFailAlloc_390_, 4, v___x_387_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
}
}
}
v___jp_392_:
{
lean_object* v___x_394_; lean_object* v___x_396_; 
v___x_394_ = lean_nat_add(v___x_379_, v___y_393_);
lean_dec(v___y_393_);
lean_dec(v___x_379_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_l_369_);
lean_ctor_set(v___x_175_, 0, v___x_394_);
v___x_396_ = v___x_175_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_400_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_400_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_400_, 4, v_l_369_);
v___x_396_ = v_reuseFailAlloc_400_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_397_; 
v___x_397_ = lean_nat_add(v___x_378_, v_size_371_);
if (!lean_is_scalar(v_r_370_))
{
lean_object* v_size_398_; 
v_size_398_ = lean_ctor_get(v_r_370_, 0);
lean_inc(v_size_398_);
v___y_382_ = v___x_396_;
v___y_383_ = v___x_397_;
v___y_384_ = v_size_398_;
goto v___jp_381_;
}
else
{
lean_object* v___x_399_; 
v___x_399_ = lean_unsigned_to_nat(0u);
v___y_382_ = v___x_396_;
v___y_383_ = v___x_397_;
v___y_384_ = v___x_399_;
goto v___jp_381_;
}
}
}
}
}
else
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_414_; 
v___x_409_ = lean_unsigned_to_nat(1u);
v___x_410_ = lean_nat_add(v___x_409_, v_size_348_);
v___x_411_ = lean_nat_add(v___x_410_, v_size_349_);
lean_dec(v_size_349_);
v___x_412_ = lean_nat_add(v___x_410_, v_size_366_);
lean_dec(v___x_410_);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 4, v_l_352_);
lean_ctor_set(v___x_364_, 3, v_l_172_);
lean_ctor_set(v___x_364_, 2, v_v_171_);
lean_ctor_set(v___x_364_, 1, v_k_170_);
lean_ctor_set(v___x_364_, 0, v___x_412_);
v___x_414_ = v___x_364_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_412_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_418_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_418_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_418_, 4, v_l_352_);
v___x_414_ = v_reuseFailAlloc_418_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
lean_object* v___x_416_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_353_);
lean_ctor_set(v___x_175_, 3, v___x_414_);
lean_ctor_set(v___x_175_, 2, v_v_351_);
lean_ctor_set(v___x_175_, 1, v_k_350_);
lean_ctor_set(v___x_175_, 0, v___x_411_);
v___x_416_ = v___x_175_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v___x_411_);
lean_ctor_set(v_reuseFailAlloc_417_, 1, v_k_350_);
lean_ctor_set(v_reuseFailAlloc_417_, 2, v_v_351_);
lean_ctor_set(v_reuseFailAlloc_417_, 3, v___x_414_);
lean_ctor_set(v_reuseFailAlloc_417_, 4, v_r_353_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
else
{
lean_object* v___x_419_; lean_object* v___x_420_; 
lean_dec_ref_known(v_l_352_, 5);
lean_del_object(v___x_364_);
lean_dec(v_v_351_);
lean_dec(v_k_350_);
lean_dec(v_size_349_);
lean_dec_ref_known(v_l_172_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_419_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7);
v___x_420_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_419_);
return v___x_420_;
}
}
else
{
lean_object* v___x_421_; lean_object* v___x_422_; 
lean_del_object(v___x_364_);
lean_dec(v_r_353_);
lean_dec(v_v_351_);
lean_dec(v_k_350_);
lean_dec(v_size_349_);
lean_dec_ref_known(v_l_172_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_421_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8);
v___x_422_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_421_);
return v___x_422_;
}
}
}
}
else
{
lean_object* v_size_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_433_; 
v_size_429_ = lean_ctor_get(v_l_172_, 0);
v___x_430_ = lean_unsigned_to_nat(1u);
v___x_431_ = lean_nat_add(v___x_430_, v_size_429_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_347_);
lean_ctor_set(v___x_175_, 0, v___x_431_);
v___x_433_ = v___x_175_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_434_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_434_, 4, v___x_347_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
}
else
{
if (!lean_is_scalar(v___x_347_))
{
lean_object* v_l_435_; 
v_l_435_ = lean_ctor_get(v___x_347_, 3);
lean_inc(v_l_435_);
if (!lean_is_scalar(v_l_435_))
{
lean_object* v_r_436_; 
v_r_436_ = lean_ctor_get(v___x_347_, 4);
lean_inc(v_r_436_);
if (!lean_is_scalar(v_r_436_))
{
lean_object* v_size_437_; lean_object* v_k_438_; lean_object* v_v_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_453_; 
v_size_437_ = lean_ctor_get(v___x_347_, 0);
v_k_438_ = lean_ctor_get(v___x_347_, 1);
v_v_439_ = lean_ctor_get(v___x_347_, 2);
v_isSharedCheck_453_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_453_ == 0)
{
lean_object* v_unused_454_; lean_object* v_unused_455_; 
v_unused_454_ = lean_ctor_get(v___x_347_, 4);
lean_dec(v_unused_454_);
v_unused_455_ = lean_ctor_get(v___x_347_, 3);
lean_dec(v_unused_455_);
v___x_441_ = v___x_347_;
v_isShared_442_ = v_isSharedCheck_453_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_v_439_);
lean_inc(v_k_438_);
lean_inc(v_size_437_);
lean_dec(v___x_347_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_453_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v_size_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_448_; 
v_size_443_ = lean_ctor_get(v_l_435_, 0);
v___x_444_ = lean_unsigned_to_nat(1u);
v___x_445_ = lean_nat_add(v___x_444_, v_size_437_);
lean_dec(v_size_437_);
v___x_446_ = lean_nat_add(v___x_444_, v_size_443_);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 4, v_l_435_);
lean_ctor_set(v___x_441_, 3, v_l_172_);
lean_ctor_set(v___x_441_, 2, v_v_171_);
lean_ctor_set(v___x_441_, 1, v_k_170_);
lean_ctor_set(v___x_441_, 0, v___x_446_);
v___x_448_ = v___x_441_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_446_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v_l_435_);
v___x_448_ = v_reuseFailAlloc_452_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
lean_object* v___x_450_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_436_);
lean_ctor_set(v___x_175_, 3, v___x_448_);
lean_ctor_set(v___x_175_, 2, v_v_439_);
lean_ctor_set(v___x_175_, 1, v_k_438_);
lean_ctor_set(v___x_175_, 0, v___x_445_);
v___x_450_ = v___x_175_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v___x_445_);
lean_ctor_set(v_reuseFailAlloc_451_, 1, v_k_438_);
lean_ctor_set(v_reuseFailAlloc_451_, 2, v_v_439_);
lean_ctor_set(v_reuseFailAlloc_451_, 3, v___x_448_);
lean_ctor_set(v_reuseFailAlloc_451_, 4, v_r_436_);
v___x_450_ = v_reuseFailAlloc_451_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
return v___x_450_;
}
}
}
}
else
{
lean_object* v_k_456_; lean_object* v_v_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_481_; 
v_k_456_ = lean_ctor_get(v___x_347_, 1);
v_v_457_ = lean_ctor_get(v___x_347_, 2);
v_isSharedCheck_481_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_481_ == 0)
{
lean_object* v_unused_482_; lean_object* v_unused_483_; lean_object* v_unused_484_; 
v_unused_482_ = lean_ctor_get(v___x_347_, 4);
lean_dec(v_unused_482_);
v_unused_483_ = lean_ctor_get(v___x_347_, 3);
lean_dec(v_unused_483_);
v_unused_484_ = lean_ctor_get(v___x_347_, 0);
lean_dec(v_unused_484_);
v___x_459_ = v___x_347_;
v_isShared_460_ = v_isSharedCheck_481_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_v_457_);
lean_inc(v_k_456_);
lean_dec(v___x_347_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_481_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v_k_461_; lean_object* v_v_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_477_; 
v_k_461_ = lean_ctor_get(v_l_435_, 1);
v_v_462_ = lean_ctor_get(v_l_435_, 2);
v_isSharedCheck_477_ = !lean_is_exclusive(v_l_435_);
if (v_isSharedCheck_477_ == 0)
{
lean_object* v_unused_478_; lean_object* v_unused_479_; lean_object* v_unused_480_; 
v_unused_478_ = lean_ctor_get(v_l_435_, 4);
lean_dec(v_unused_478_);
v_unused_479_ = lean_ctor_get(v_l_435_, 3);
lean_dec(v_unused_479_);
v_unused_480_ = lean_ctor_get(v_l_435_, 0);
lean_dec(v_unused_480_);
v___x_464_ = v_l_435_;
v_isShared_465_ = v_isSharedCheck_477_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_v_462_);
lean_inc(v_k_461_);
lean_dec(v_l_435_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_477_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_469_; 
v___x_466_ = lean_unsigned_to_nat(3u);
v___x_467_ = lean_unsigned_to_nat(1u);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 4, v_r_436_);
lean_ctor_set(v___x_464_, 3, v_r_436_);
lean_ctor_set(v___x_464_, 2, v_v_171_);
lean_ctor_set(v___x_464_, 1, v_k_170_);
lean_ctor_set(v___x_464_, 0, v___x_467_);
v___x_469_ = v___x_464_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_467_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_476_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_476_, 3, v_r_436_);
lean_ctor_set(v_reuseFailAlloc_476_, 4, v_r_436_);
v___x_469_ = v_reuseFailAlloc_476_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
lean_object* v___x_471_; 
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 3, v_r_436_);
lean_ctor_set(v___x_459_, 0, v___x_467_);
v___x_471_ = v___x_459_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v___x_467_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_k_456_);
lean_ctor_set(v_reuseFailAlloc_475_, 2, v_v_457_);
lean_ctor_set(v_reuseFailAlloc_475_, 3, v_r_436_);
lean_ctor_set(v_reuseFailAlloc_475_, 4, v_r_436_);
v___x_471_ = v_reuseFailAlloc_475_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
lean_object* v___x_473_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_471_);
lean_ctor_set(v___x_175_, 3, v___x_469_);
lean_ctor_set(v___x_175_, 2, v_v_462_);
lean_ctor_set(v___x_175_, 1, v_k_461_);
lean_ctor_set(v___x_175_, 0, v___x_466_);
v___x_473_ = v___x_175_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_474_; 
v_reuseFailAlloc_474_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_474_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_474_, 1, v_k_461_);
lean_ctor_set(v_reuseFailAlloc_474_, 2, v_v_462_);
lean_ctor_set(v_reuseFailAlloc_474_, 3, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_474_, 4, v___x_471_);
v___x_473_ = v_reuseFailAlloc_474_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
return v___x_473_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_485_; 
v_r_485_ = lean_ctor_get(v___x_347_, 4);
lean_inc(v_r_485_);
if (!lean_is_scalar(v_r_485_))
{
lean_object* v_k_486_; lean_object* v_v_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_499_; 
v_k_486_ = lean_ctor_get(v___x_347_, 1);
v_v_487_ = lean_ctor_get(v___x_347_, 2);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_499_ == 0)
{
lean_object* v_unused_500_; lean_object* v_unused_501_; lean_object* v_unused_502_; 
v_unused_500_ = lean_ctor_get(v___x_347_, 4);
lean_dec(v_unused_500_);
v_unused_501_ = lean_ctor_get(v___x_347_, 3);
lean_dec(v_unused_501_);
v_unused_502_ = lean_ctor_get(v___x_347_, 0);
lean_dec(v_unused_502_);
v___x_489_ = v___x_347_;
v_isShared_490_ = v_isSharedCheck_499_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_v_487_);
lean_inc(v_k_486_);
lean_dec(v___x_347_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_499_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_491_ = lean_unsigned_to_nat(3u);
v___x_492_ = lean_unsigned_to_nat(1u);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 4, v_l_435_);
lean_ctor_set(v___x_489_, 2, v_v_171_);
lean_ctor_set(v___x_489_, 1, v_k_170_);
lean_ctor_set(v___x_489_, 0, v___x_492_);
v___x_494_ = v___x_489_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_498_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_498_, 3, v_l_435_);
lean_ctor_set(v_reuseFailAlloc_498_, 4, v_l_435_);
v___x_494_ = v_reuseFailAlloc_498_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_496_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_485_);
lean_ctor_set(v___x_175_, 3, v___x_494_);
lean_ctor_set(v___x_175_, 2, v_v_487_);
lean_ctor_set(v___x_175_, 1, v_k_486_);
lean_ctor_set(v___x_175_, 0, v___x_491_);
v___x_496_ = v___x_175_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v___x_491_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_k_486_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_v_487_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v___x_494_);
lean_ctor_set(v_reuseFailAlloc_497_, 4, v_r_485_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
}
else
{
lean_object* v___x_503_; lean_object* v___x_505_; 
v___x_503_ = lean_unsigned_to_nat(2u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_347_);
lean_ctor_set(v___x_175_, 3, v_r_485_);
lean_ctor_set(v___x_175_, 0, v___x_503_);
v___x_505_ = v___x_175_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v___x_503_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_506_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_506_, 3, v_r_485_);
lean_ctor_set(v_reuseFailAlloc_506_, 4, v___x_347_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
}
else
{
lean_object* v___x_507_; lean_object* v___x_509_; 
v___x_507_ = lean_unsigned_to_nat(1u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_347_);
lean_ctor_set(v___x_175_, 3, v___x_347_);
lean_ctor_set(v___x_175_, 0, v___x_507_);
v___x_509_ = v___x_175_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_510_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_510_, 3, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_510_, 4, v___x_347_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
return v___x_509_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_unsigned_to_nat(1u);
v___x_513_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_513_, 0, v___x_512_);
lean_ctor_set(v___x_513_, 1, v_k_166_);
lean_ctor_set(v___x_513_, 2, v_v_167_);
lean_ctor_set(v___x_513_, 3, v_t_168_);
lean_ctor_set(v___x_513_, 4, v_t_168_);
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(lean_object* v_val_514_, lean_object* v_k_515_){
_start:
{
if (!lean_is_scalar(v_k_515_))
{
lean_object* v_head_519_; lean_object* v_tail_520_; lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_531_; 
v_head_519_ = lean_ctor_get(v_k_515_, 0);
v_tail_520_ = lean_ctor_get(v_k_515_, 1);
v_isSharedCheck_531_ = !lean_is_exclusive(v_k_515_);
if (v_isSharedCheck_531_ == 0)
{
v___x_522_ = v_k_515_;
v_isShared_523_ = v_isSharedCheck_531_;
goto v_resetjp_521_;
}
else
{
lean_inc(v_tail_520_);
lean_inc(v_head_519_);
lean_dec(v_k_515_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_531_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
lean_object* v_t_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_529_; 
v_t_524_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(v_val_514_, v_tail_520_);
v___x_525_ = lean_box(0);
v___x_526_ = lean_box(1);
v___x_527_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_head_519_, v_t_524_, v___x_526_);
if (v_isShared_523_ == 0)
{
lean_ctor_set_tag(v___x_522_, 0);
lean_ctor_set(v___x_522_, 1, v___x_527_);
lean_ctor_set(v___x_522_, 0, v___x_525_);
v___x_529_ = v___x_522_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v___x_527_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
else
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; 
v___x_516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_516_, 0, v_val_514_);
v___x_517_ = lean_box(1);
v___x_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_518_, 0, v___x_516_);
lean_ctor_set(v___x_518_, 1, v___x_517_);
return v___x_518_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(lean_object* v_val_532_, lean_object* v_x_533_, lean_object* v_x_534_){
_start:
{
if (!lean_is_scalar(v_x_534_))
{
lean_object* v_a_545_; lean_object* v_a_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_562_; 
v_a_545_ = lean_ctor_get(v_x_533_, 0);
v_a_546_ = lean_ctor_get(v_x_533_, 1);
v_isSharedCheck_562_ = !lean_is_exclusive(v_x_533_);
if (v_isSharedCheck_562_ == 0)
{
v___x_548_ = v_x_533_;
v_isShared_549_ = v_isSharedCheck_562_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_a_546_);
lean_inc(v_a_545_);
lean_dec(v_x_533_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_562_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v_head_550_; lean_object* v_tail_551_; lean_object* v___y_553_; lean_object* v___x_558_; 
v_head_550_ = lean_ctor_get(v_x_534_, 0);
lean_inc(v_head_550_);
v_tail_551_ = lean_ctor_get(v_x_534_, 1);
lean_inc(v_tail_551_);
lean_dec_ref_known(v_x_534_, 2);
v___x_558_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_a_546_, v_head_550_);
if (!lean_is_scalar(v___x_558_))
{
lean_object* v_val_560_; lean_object* v___x_561_; 
v_val_560_ = lean_ctor_get(v___x_558_, 0);
lean_inc(v_val_560_);
lean_dec_ref_known(v___x_558_, 1);
v___x_561_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(v_val_532_, v_val_560_, v_tail_551_);
v___y_553_ = v___x_561_;
goto v___jp_552_;
}
else
{
lean_object* v___x_559_; 
v___x_559_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(v_val_532_, v_tail_551_);
v___y_553_ = v___x_559_;
goto v___jp_552_;
}
v___jp_552_:
{
lean_object* v___x_554_; lean_object* v___x_556_; 
v___x_554_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_head_550_, v___y_553_, v_a_546_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 1, v___x_554_);
v___x_556_ = v___x_548_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_557_; 
v_reuseFailAlloc_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_557_, 0, v_a_545_);
lean_ctor_set(v_reuseFailAlloc_557_, 1, v___x_554_);
v___x_556_ = v_reuseFailAlloc_557_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
return v___x_556_;
}
}
}
}
else
{
lean_object* v_a_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_543_; 
v_a_535_ = lean_ctor_get(v_x_533_, 1);
v_isSharedCheck_543_ = !lean_is_exclusive(v_x_533_);
if (v_isSharedCheck_543_ == 0)
{
lean_object* v_unused_544_; 
v_unused_544_ = lean_ctor_get(v_x_533_, 0);
lean_dec(v_unused_544_);
v___x_537_ = v_x_533_;
v_isShared_538_ = v_isSharedCheck_543_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_a_535_);
lean_dec(v_x_533_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_543_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; lean_object* v___x_541_; 
v___x_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_539_, 0, v_val_532_);
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 0, v___x_539_);
v___x_541_ = v___x_537_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_a_535_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___redArg(lean_object* v_t_563_, lean_object* v_n_564_, lean_object* v_b_565_){
_start:
{
lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_566_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_n_564_);
v___x_567_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(v_b_565_, v_t_563_, v___x_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___redArg___boxed(lean_object* v_t_568_, lean_object* v_n_569_, lean_object* v_b_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l_Lean_NameTrie_insert___redArg(v_t_568_, v_n_569_, v_b_570_);
lean_dec(v_n_569_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert(lean_object* v_00_u03b2_572_, lean_object* v_t_573_, lean_object* v_n_574_, lean_object* v_b_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_Lean_NameTrie_insert___redArg(v_t_573_, v_n_574_, v_b_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___boxed(lean_object* v_00_u03b2_577_, lean_object* v_t_578_, lean_object* v_n_579_, lean_object* v_b_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Lean_NameTrie_insert(v_00_u03b2_577_, v_t_578_, v_n_579_, v_b_580_);
lean_dec(v_n_579_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0(lean_object* v_00_u03b2_582_, lean_object* v_val_583_, lean_object* v_x_584_, lean_object* v_x_585_){
_start:
{
lean_object* v___x_586_; 
v___x_586_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(v_val_583_, v_x_584_, v_x_585_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_587_, lean_object* v_msg_588_){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v_msg_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0(lean_object* v_00_u03b2_590_, lean_object* v_k_591_, lean_object* v_v_592_, lean_object* v_t_593_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_k_591_, v_v_592_, v_t_593_);
return v___x_594_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1(lean_object* v_00_u03b4_595_, lean_object* v_t_596_, lean_object* v_k_597_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_t_596_, v_k_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___boxed(lean_object* v_00_u03b4_599_, lean_object* v_t_600_, lean_object* v_k_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1(v_00_u03b4_599_, v_t_600_, v_k_601_);
lean_dec_ref(v_k_601_);
lean_dec(v_t_600_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2(lean_object* v_00_u03b2_603_, lean_object* v_val_604_, lean_object* v_k_605_){
_start:
{
lean_object* v___x_606_; 
v___x_606_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(v_val_604_, v_k_605_);
return v___x_606_;
}
}
static lean_object* _init_l_Lean_NameTrie_empty___redArg___closed__0(void){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_Lean_PrefixTreeNode_empty___redArg();
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty___redArg(){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty___redArg___boxed(lean_object* v___dummy_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l_Lean_NameTrie_empty___redArg();
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty(lean_object* v_00_u03b2_612_){
_start:
{
lean_object* v___x_613_; 
v___x_613_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie___redArg(){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie___redArg___boxed(lean_object* v___dummy_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Lean_instInhabitedNameTrie___redArg();
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie(lean_object* v_00_u03b2_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie___redArg(){
_start:
{
lean_object* v___x_621_; 
v___x_621_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie___redArg___boxed(lean_object* v___dummy_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_instEmptyCollectionNameTrie___redArg();
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie(lean_object* v_00_u03b2_624_){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(lean_object* v_x_626_, lean_object* v_x_627_){
_start:
{
if (!lean_is_scalar(v_x_627_))
{
lean_object* v_a_629_; lean_object* v_head_630_; lean_object* v_tail_631_; lean_object* v___x_632_; 
v_a_629_ = lean_ctor_get(v_x_626_, 1);
lean_inc(v_a_629_);
lean_dec_ref(v_x_626_);
v_head_630_ = lean_ctor_get(v_x_627_, 0);
v_tail_631_ = lean_ctor_get(v_x_627_, 1);
v___x_632_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_a_629_, v_head_630_);
lean_dec(v_a_629_);
if (!lean_is_scalar(v___x_632_))
{
lean_object* v_val_634_; 
v_val_634_ = lean_ctor_get(v___x_632_, 0);
lean_inc(v_val_634_);
lean_dec_ref_known(v___x_632_, 1);
v_x_626_ = v_val_634_;
v_x_627_ = v_tail_631_;
goto _start;
}
else
{
lean_object* v___x_633_; 
v___x_633_ = lean_box(0);
return v___x_633_;
}
}
else
{
lean_object* v_a_628_; 
v_a_628_ = lean_ctor_get(v_x_626_, 0);
lean_inc(v_a_628_);
lean_dec_ref(v_x_626_);
return v_a_628_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg___boxed(lean_object* v_x_636_, lean_object* v_x_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(v_x_636_, v_x_637_);
lean_dec(v_x_637_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___redArg(lean_object* v_t_639_, lean_object* v_k_640_){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_641_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_640_);
v___x_642_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(v_t_639_, v___x_641_);
lean_dec(v___x_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___redArg___boxed(lean_object* v_t_643_, lean_object* v_k_644_){
_start:
{
lean_object* v_res_645_; 
v_res_645_ = l_Lean_NameTrie_find_x3f___redArg(v_t_643_, v_k_644_);
lean_dec(v_k_644_);
return v_res_645_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f(lean_object* v_00_u03b2_646_, lean_object* v_t_647_, lean_object* v_k_648_){
_start:
{
lean_object* v___x_649_; 
v___x_649_ = l_Lean_NameTrie_find_x3f___redArg(v_t_647_, v_k_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___boxed(lean_object* v_00_u03b2_650_, lean_object* v_t_651_, lean_object* v_k_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Lean_NameTrie_find_x3f(v_00_u03b2_650_, v_t_651_, v_k_652_);
lean_dec(v_k_652_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0(lean_object* v_00_u03b2_654_, lean_object* v_x_655_, lean_object* v_x_656_){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(v_x_655_, v_x_656_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_658_, lean_object* v_x_659_, lean_object* v_x_660_){
_start:
{
lean_object* v_res_661_; 
v_res_661_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0(v_00_u03b2_658_, v_x_659_, v_x_660_);
lean_dec(v_x_660_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___redArg(lean_object* v_t_663_, lean_object* v_k_664_){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_665_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_666_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_664_);
v___x_667_ = lean_box(0);
v___x_668_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_findLongestPrefix_x3f_loop(lean_box(0), lean_box(0), v___x_665_, v___x_667_, v_t_663_, v___x_666_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___redArg___boxed(lean_object* v_t_669_, lean_object* v_k_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Lean_NameTrie_findLongestPrefix_x3f___redArg(v_t_669_, v_k_670_);
lean_dec(v_k_670_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f(lean_object* v_00_u03b2_672_, lean_object* v_t_673_, lean_object* v_k_674_){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_675_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_676_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_674_);
v___x_677_ = lean_box(0);
v___x_678_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_findLongestPrefix_x3f_loop(lean_box(0), lean_box(0), v___x_675_, v___x_677_, v_t_673_, v___x_676_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___boxed(lean_object* v_00_u03b2_679_, lean_object* v_t_680_, lean_object* v_k_681_){
_start:
{
lean_object* v_res_682_; 
v_res_682_ = l_Lean_NameTrie_findLongestPrefix_x3f(v_00_u03b2_679_, v_t_680_, v_k_681_);
lean_dec(v_k_681_);
return v_res_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___redArg(lean_object* v_inst_683_, lean_object* v_t_684_, lean_object* v_k_685_, lean_object* v_init_686_, lean_object* v_f_687_){
_start:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_688_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_689_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_685_);
lean_inc(v_init_686_);
v___x_690_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_683_, v___x_688_, v_init_686_, v_f_687_, v___x_689_, v_t_684_, v_init_686_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___redArg___boxed(lean_object* v_inst_691_, lean_object* v_t_692_, lean_object* v_k_693_, lean_object* v_init_694_, lean_object* v_f_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_Lean_NameTrie_foldMatchingM___redArg(v_inst_691_, v_t_692_, v_k_693_, v_init_694_, v_f_695_);
lean_dec(v_k_693_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM(lean_object* v_m_697_, lean_object* v_00_u03b2_698_, lean_object* v_00_u03c3_699_, lean_object* v_inst_700_, lean_object* v_t_701_, lean_object* v_k_702_, lean_object* v_init_703_, lean_object* v_f_704_){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_705_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_706_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_702_);
lean_inc(v_init_703_);
v___x_707_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_700_, v___x_705_, v_init_703_, v_f_704_, v___x_706_, v_t_701_, v_init_703_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___boxed(lean_object* v_m_708_, lean_object* v_00_u03b2_709_, lean_object* v_00_u03c3_710_, lean_object* v_inst_711_, lean_object* v_t_712_, lean_object* v_k_713_, lean_object* v_init_714_, lean_object* v_f_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_NameTrie_foldMatchingM(v_m_708_, v_00_u03b2_709_, v_00_u03c3_710_, v_inst_711_, v_t_712_, v_k_713_, v_init_714_, v_f_715_);
lean_dec(v_k_713_);
return v_res_716_;
}
}
static lean_object* _init_l_Lean_NameTrie_foldM___redArg___closed__0(void){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_717_ = lean_box(0);
v___x_718_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v___x_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldM___redArg(lean_object* v_inst_719_, lean_object* v_t_720_, lean_object* v_init_721_, lean_object* v_f_722_){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_723_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_724_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
lean_inc(v_init_721_);
v___x_725_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_719_, v___x_723_, v_init_721_, v_f_722_, v___x_724_, v_t_720_, v_init_721_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldM(lean_object* v_m_726_, lean_object* v_00_u03b2_727_, lean_object* v_00_u03c3_728_, lean_object* v_inst_729_, lean_object* v_t_730_, lean_object* v_init_731_, lean_object* v_f_732_){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_733_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_734_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
lean_inc(v_init_731_);
v___x_735_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_729_, v___x_733_, v_init_731_, v_f_732_, v___x_734_, v_t_730_, v_init_731_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg___lam__0(lean_object* v_f_736_, lean_object* v_b_737_, lean_object* v_x_738_){
_start:
{
lean_object* v___x_739_; 
v___x_739_ = lean_apply_1(v_f_736_, v_b_737_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg(lean_object* v_inst_740_, lean_object* v_t_741_, lean_object* v_k_742_, lean_object* v_f_743_){
_start:
{
lean_object* v___f_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___f_744_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_744_, 0, v_f_743_);
v___x_745_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_746_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_742_);
v___x_747_ = lean_box(0);
v___x_748_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_740_, v___x_745_, v___x_747_, v___f_744_, v___x_746_, v_t_741_, v___x_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg___boxed(lean_object* v_inst_749_, lean_object* v_t_750_, lean_object* v_k_751_, lean_object* v_f_752_){
_start:
{
lean_object* v_res_753_; 
v_res_753_ = l_Lean_NameTrie_forMatchingM___redArg(v_inst_749_, v_t_750_, v_k_751_, v_f_752_);
lean_dec(v_k_751_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM(lean_object* v_m_754_, lean_object* v_00_u03b2_755_, lean_object* v_inst_756_, lean_object* v_t_757_, lean_object* v_k_758_, lean_object* v_f_759_){
_start:
{
lean_object* v___f_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v___f_760_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_760_, 0, v_f_759_);
v___x_761_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_762_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_758_);
v___x_763_ = lean_box(0);
v___x_764_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_756_, v___x_761_, v___x_763_, v___f_760_, v___x_762_, v_t_757_, v___x_763_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___boxed(lean_object* v_m_765_, lean_object* v_00_u03b2_766_, lean_object* v_inst_767_, lean_object* v_t_768_, lean_object* v_k_769_, lean_object* v_f_770_){
_start:
{
lean_object* v_res_771_; 
v_res_771_ = l_Lean_NameTrie_forMatchingM(v_m_765_, v_00_u03b2_766_, v_inst_767_, v_t_768_, v_k_769_, v_f_770_);
lean_dec(v_k_769_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forM___redArg(lean_object* v_inst_772_, lean_object* v_t_773_, lean_object* v_f_774_){
_start:
{
lean_object* v___f_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___f_775_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_775_, 0, v_f_774_);
v___x_776_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_777_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
v___x_778_ = lean_box(0);
v___x_779_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_772_, v___x_776_, v___x_778_, v___f_775_, v___x_777_, v_t_773_, v___x_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forM(lean_object* v_m_780_, lean_object* v_00_u03b2_781_, lean_object* v_inst_782_, lean_object* v_t_783_, lean_object* v_f_784_){
_start:
{
lean_object* v___f_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; 
v___f_785_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_785_, 0, v_f_784_);
v___x_786_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_787_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
v___x_788_ = lean_box(0);
v___x_789_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_782_, v___x_786_, v___x_788_, v___f_785_, v___x_787_, v_t_783_, v___x_788_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(lean_object* v_a_790_, lean_object* v_a_791_){
_start:
{
lean_object* v_a_792_; 
v_a_792_ = lean_ctor_get(v_a_790_, 0);
if (!lean_is_scalar(v_a_792_))
{
lean_object* v_a_795_; lean_object* v_val_796_; lean_object* v___x_797_; lean_object* v___x_798_; 
lean_inc_ref(v_a_792_);
v_a_795_ = lean_ctor_get(v_a_790_, 1);
lean_inc(v_a_795_);
lean_dec_ref(v_a_790_);
v_val_796_ = lean_ctor_get(v_a_792_, 0);
lean_inc(v_val_796_);
lean_dec_ref_known(v_a_792_, 1);
v___x_797_ = lean_array_push(v_a_791_, v_val_796_);
v___x_798_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v___x_797_, v_a_795_);
return v___x_798_;
}
else
{
lean_object* v_a_793_; lean_object* v___x_794_; 
v_a_793_ = lean_ctor_get(v_a_790_, 1);
lean_inc(v_a_793_);
lean_dec_ref(v_a_790_);
v___x_794_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v_a_791_, v_a_793_);
return v___x_794_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(lean_object* v_init_799_, lean_object* v_x_800_){
_start:
{
if (!lean_is_scalar(v_x_800_))
{
lean_object* v_v_801_; lean_object* v_l_802_; lean_object* v_r_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v_v_801_ = lean_ctor_get(v_x_800_, 2);
lean_inc(v_v_801_);
v_l_802_ = lean_ctor_get(v_x_800_, 3);
lean_inc(v_l_802_);
v_r_803_ = lean_ctor_get(v_x_800_, 4);
lean_inc(v_r_803_);
lean_dec_ref_known(v_x_800_, 5);
v___x_804_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v_init_799_, v_l_802_);
v___x_805_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(v_v_801_, v___x_804_);
v_init_799_ = v___x_805_;
v_x_800_ = v_r_803_;
goto _start;
}
else
{
return v_init_799_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(lean_object* v_init_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_){
_start:
{
if (!lean_is_scalar(v_a_808_))
{
lean_object* v_head_812_; lean_object* v_tail_813_; lean_object* v_a_814_; lean_object* v___x_815_; 
v_head_812_ = lean_ctor_get(v_a_808_, 0);
v_tail_813_ = lean_ctor_get(v_a_808_, 1);
v_a_814_ = lean_ctor_get(v_a_809_, 1);
lean_inc(v_a_814_);
lean_dec_ref(v_a_809_);
v___x_815_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_a_814_, v_head_812_);
lean_dec(v_a_814_);
if (!lean_is_scalar(v___x_815_))
{
lean_object* v_val_816_; 
v_val_816_ = lean_ctor_get(v___x_815_, 0);
lean_inc(v_val_816_);
lean_dec_ref_known(v___x_815_, 1);
v_a_808_ = v_tail_813_;
v_a_809_ = v_val_816_;
goto _start;
}
else
{
lean_dec_ref(v_a_810_);
lean_inc_ref(v_init_807_);
return v_init_807_;
}
}
else
{
lean_object* v___x_811_; 
v___x_811_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(v_a_809_, v_a_810_);
return v___x_811_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg___boxed(lean_object* v_init_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_){
_start:
{
lean_object* v_res_822_; 
v_res_822_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v_init_818_, v_a_819_, v_a_820_, v_a_821_);
lean_dec(v_a_819_);
lean_dec_ref(v_init_818_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___redArg(lean_object* v_t_825_, lean_object* v_k_826_){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_827_ = ((lean_object*)(l_Lean_NameTrie_matchingToArray___redArg___closed__0));
v___x_828_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_826_);
v___x_829_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v___x_827_, v___x_828_, v_t_825_, v___x_827_);
lean_dec(v___x_828_);
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___redArg___boxed(lean_object* v_t_830_, lean_object* v_k_831_){
_start:
{
lean_object* v_res_832_; 
v_res_832_ = l_Lean_NameTrie_matchingToArray___redArg(v_t_830_, v_k_831_);
lean_dec(v_k_831_);
return v_res_832_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray(lean_object* v_00_u03b2_833_, lean_object* v_t_834_, lean_object* v_k_835_){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = l_Lean_NameTrie_matchingToArray___redArg(v_t_834_, v_k_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___boxed(lean_object* v_00_u03b2_837_, lean_object* v_t_838_, lean_object* v_k_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Lean_NameTrie_matchingToArray(v_00_u03b2_837_, v_t_838_, v_k_839_);
lean_dec(v_k_839_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0(lean_object* v_00_u03b2_841_, lean_object* v_init_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v_init_842_, v_a_843_, v_a_844_, v_a_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___boxed(lean_object* v_00_u03b2_847_, lean_object* v_init_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0(v_00_u03b2_847_, v_init_848_, v_a_849_, v_a_850_, v_a_851_);
lean_dec(v_a_849_);
lean_dec_ref(v_init_848_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0(lean_object* v_00_u03b2_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_object* v___x_856_; 
v___x_856_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(v_a_854_, v_a_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_857_, lean_object* v_init_858_, lean_object* v_x_859_){
_start:
{
lean_object* v___x_860_; 
v___x_860_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v_init_858_, v_x_859_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_toArray___redArg(lean_object* v_t_861_){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v___x_862_ = ((lean_object*)(l_Lean_NameTrie_matchingToArray___redArg___closed__0));
v___x_863_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
v___x_864_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v___x_862_, v___x_863_, v_t_861_, v___x_862_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_toArray(lean_object* v_00_u03b2_865_, lean_object* v_t_866_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Lean_NameTrie_toArray___redArg(v_t_866_);
return v___x_867_;
}
}
lean_object* runtime_initialize_Lean_Data_PrefixTree(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_String(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_NameTrie(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_PrefixTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_NameTrie(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_PrefixTree(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_String(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_NameTrie(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_PrefixTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_NameTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_NameTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_NameTrie(builtin);
}
#ifdef __cplusplus
}
#endif
