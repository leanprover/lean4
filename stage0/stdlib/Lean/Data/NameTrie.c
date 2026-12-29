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
lean_object* v_size_169_; lean_object* v_k_170_; lean_object* v_v_171_; lean_object* v_l_172_; lean_object* v_r_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_529_; 
v_size_169_ = lean_ctor_get(v_t_168_, 0);
v_k_170_ = lean_ctor_get(v_t_168_, 1);
v_v_171_ = lean_ctor_get(v_t_168_, 2);
v_l_172_ = lean_ctor_get(v_t_168_, 3);
v_r_173_ = lean_ctor_get(v_t_168_, 4);
v_isSharedCheck_529_ = !lean_is_exclusive(v_t_168_);
if (v_isSharedCheck_529_ == 0)
{
v___x_175_ = v_t_168_;
v_isShared_176_ = v_isSharedCheck_529_;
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
v_isShared_176_ = v_isSharedCheck_529_;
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
lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_265_; 
lean_inc(v_l_183_);
lean_inc(v_v_182_);
lean_inc(v_k_181_);
lean_inc(v_size_180_);
v_isSharedCheck_265_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_265_ == 0)
{
lean_object* v_unused_266_; lean_object* v_unused_267_; lean_object* v_unused_268_; lean_object* v_unused_269_; lean_object* v_unused_270_; 
v_unused_266_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v___x_178_, 2);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v___x_178_, 1);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v___x_178_, 0);
lean_dec(v_unused_270_);
v___x_195_ = v___x_178_;
v_isShared_196_ = v_isSharedCheck_265_;
goto v_resetjp_194_;
}
else
{
lean_dec(v___x_178_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_265_;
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
lean_del_object(v___x_175_);
v___x_241_ = lean_unsigned_to_nat(1u);
v___x_242_ = lean_nat_add(v___x_241_, v_size_180_);
lean_dec(v_size_180_);
v___x_243_ = lean_nat_add(v___x_242_, v_size_179_);
lean_dec(v___x_242_);
v___x_244_ = lean_nat_add(v___x_241_, v_size_179_);
v___x_245_ = lean_nat_add(v___x_244_, v_size_198_);
lean_dec(v___x_244_);
lean_inc_ref(v_r_173_);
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
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_260_, 3, v_r_184_);
lean_ctor_set(v_reuseFailAlloc_260_, 4, v_r_173_);
v___x_247_ = v_reuseFailAlloc_260_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_254_; 
v_isSharedCheck_254_ = !lean_is_exclusive(v_r_173_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; lean_object* v_unused_256_; lean_object* v_unused_257_; lean_object* v_unused_258_; lean_object* v_unused_259_; 
v_unused_255_ = lean_ctor_get(v_r_173_, 4);
lean_dec(v_unused_255_);
v_unused_256_ = lean_ctor_get(v_r_173_, 3);
lean_dec(v_unused_256_);
v_unused_257_ = lean_ctor_get(v_r_173_, 2);
lean_dec(v_unused_257_);
v_unused_258_ = lean_ctor_get(v_r_173_, 1);
lean_dec(v_unused_258_);
v_unused_259_ = lean_ctor_get(v_r_173_, 0);
lean_dec(v_unused_259_);
v___x_249_ = v_r_173_;
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
else
{
lean_dec(v_r_173_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_252_; 
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 4, v___x_247_);
lean_ctor_set(v___x_249_, 3, v_l_183_);
lean_ctor_set(v___x_249_, 2, v_v_182_);
lean_ctor_set(v___x_249_, 1, v_k_181_);
lean_ctor_set(v___x_249_, 0, v___x_243_);
v___x_252_ = v___x_249_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_243_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v_k_181_);
lean_ctor_set(v_reuseFailAlloc_253_, 2, v_v_182_);
lean_ctor_set(v_reuseFailAlloc_253_, 3, v_l_183_);
lean_ctor_set(v_reuseFailAlloc_253_, 4, v___x_247_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
}
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; 
lean_dec_ref_known(v_l_183_, 5);
lean_del_object(v___x_195_);
lean_dec(v_v_182_);
lean_dec(v_k_181_);
lean_dec(v_size_180_);
lean_dec_ref_known(v_r_173_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_261_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__3);
v___x_262_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_261_);
return v___x_262_;
}
}
else
{
lean_object* v___x_263_; lean_object* v___x_264_; 
lean_del_object(v___x_195_);
lean_dec(v_r_184_);
lean_dec(v_v_182_);
lean_dec(v_k_181_);
lean_dec(v_size_180_);
lean_dec_ref_known(v_r_173_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_263_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__4);
v___x_264_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_263_);
return v___x_264_;
}
}
}
}
else
{
lean_object* v_size_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_275_; 
v_size_271_ = lean_ctor_get(v_r_173_, 0);
v___x_272_ = lean_unsigned_to_nat(1u);
v___x_273_ = lean_nat_add(v___x_272_, v_size_271_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 3, v___x_178_);
lean_ctor_set(v___x_175_, 0, v___x_273_);
v___x_275_ = v___x_175_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_273_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_276_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_276_, 3, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_276_, 4, v_r_173_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
else
{
if (!lean_is_scalar(v___x_178_))
{
lean_object* v_l_277_; 
v_l_277_ = lean_ctor_get(v___x_178_, 3);
if (!lean_is_scalar(v_l_277_))
{
lean_object* v_r_278_; 
lean_inc_ref(v_l_277_);
v_r_278_ = lean_ctor_get(v___x_178_, 4);
lean_inc(v_r_278_);
if (!lean_is_scalar(v_r_278_))
{
lean_object* v_size_279_; lean_object* v_k_280_; lean_object* v_v_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_295_; 
v_size_279_ = lean_ctor_get(v___x_178_, 0);
v_k_280_ = lean_ctor_get(v___x_178_, 1);
v_v_281_ = lean_ctor_get(v___x_178_, 2);
v_isSharedCheck_295_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_295_ == 0)
{
lean_object* v_unused_296_; lean_object* v_unused_297_; 
v_unused_296_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_296_);
v_unused_297_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_297_);
v___x_283_ = v___x_178_;
v_isShared_284_ = v_isSharedCheck_295_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_v_281_);
lean_inc(v_k_280_);
lean_inc(v_size_279_);
lean_dec(v___x_178_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_295_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v_size_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_290_; 
v_size_285_ = lean_ctor_get(v_r_278_, 0);
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = lean_nat_add(v___x_286_, v_size_279_);
lean_dec(v_size_279_);
v___x_288_ = lean_nat_add(v___x_286_, v_size_285_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 4, v_r_173_);
lean_ctor_set(v___x_283_, 3, v_r_278_);
lean_ctor_set(v___x_283_, 2, v_v_171_);
lean_ctor_set(v___x_283_, 1, v_k_170_);
lean_ctor_set(v___x_283_, 0, v___x_288_);
v___x_290_ = v___x_283_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_294_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_294_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_294_, 3, v_r_278_);
lean_ctor_set(v_reuseFailAlloc_294_, 4, v_r_173_);
v___x_290_ = v_reuseFailAlloc_294_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
lean_object* v___x_292_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_290_);
lean_ctor_set(v___x_175_, 3, v_l_277_);
lean_ctor_set(v___x_175_, 2, v_v_281_);
lean_ctor_set(v___x_175_, 1, v_k_280_);
lean_ctor_set(v___x_175_, 0, v___x_287_);
v___x_292_ = v___x_175_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_k_280_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_v_281_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_l_277_);
lean_ctor_set(v_reuseFailAlloc_293_, 4, v___x_290_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
return v___x_292_;
}
}
}
}
else
{
lean_object* v_k_298_; lean_object* v_v_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_311_; 
v_k_298_ = lean_ctor_get(v___x_178_, 1);
v_v_299_ = lean_ctor_get(v___x_178_, 2);
v_isSharedCheck_311_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; lean_object* v_unused_313_; lean_object* v_unused_314_; 
v_unused_312_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_312_);
v_unused_313_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_313_);
v_unused_314_ = lean_ctor_get(v___x_178_, 0);
lean_dec(v_unused_314_);
v___x_301_ = v___x_178_;
v_isShared_302_ = v_isSharedCheck_311_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_v_299_);
lean_inc(v_k_298_);
lean_dec(v___x_178_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_311_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_306_; 
v___x_303_ = lean_unsigned_to_nat(3u);
v___x_304_ = lean_unsigned_to_nat(1u);
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 3, v_r_278_);
lean_ctor_set(v___x_301_, 2, v_v_171_);
lean_ctor_set(v___x_301_, 1, v_k_170_);
lean_ctor_set(v___x_301_, 0, v___x_304_);
v___x_306_ = v___x_301_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_304_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_310_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_310_, 3, v_r_278_);
lean_ctor_set(v_reuseFailAlloc_310_, 4, v_r_278_);
v___x_306_ = v_reuseFailAlloc_310_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
lean_object* v___x_308_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_306_);
lean_ctor_set(v___x_175_, 3, v_l_277_);
lean_ctor_set(v___x_175_, 2, v_v_299_);
lean_ctor_set(v___x_175_, 1, v_k_298_);
lean_ctor_set(v___x_175_, 0, v___x_303_);
v___x_308_ = v___x_175_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_303_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_k_298_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v_v_299_);
lean_ctor_set(v_reuseFailAlloc_309_, 3, v_l_277_);
lean_ctor_set(v_reuseFailAlloc_309_, 4, v___x_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
}
else
{
lean_object* v_r_315_; 
v_r_315_ = lean_ctor_get(v___x_178_, 4);
lean_inc(v_r_315_);
if (!lean_is_scalar(v_r_315_))
{
lean_object* v_k_316_; lean_object* v_v_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_341_; 
lean_inc(v_l_277_);
v_k_316_ = lean_ctor_get(v___x_178_, 1);
v_v_317_ = lean_ctor_get(v___x_178_, 2);
v_isSharedCheck_341_ = !lean_is_exclusive(v___x_178_);
if (v_isSharedCheck_341_ == 0)
{
lean_object* v_unused_342_; lean_object* v_unused_343_; lean_object* v_unused_344_; 
v_unused_342_ = lean_ctor_get(v___x_178_, 4);
lean_dec(v_unused_342_);
v_unused_343_ = lean_ctor_get(v___x_178_, 3);
lean_dec(v_unused_343_);
v_unused_344_ = lean_ctor_get(v___x_178_, 0);
lean_dec(v_unused_344_);
v___x_319_ = v___x_178_;
v_isShared_320_ = v_isSharedCheck_341_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_v_317_);
lean_inc(v_k_316_);
lean_dec(v___x_178_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_341_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v_k_321_; lean_object* v_v_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_337_; 
v_k_321_ = lean_ctor_get(v_r_315_, 1);
v_v_322_ = lean_ctor_get(v_r_315_, 2);
v_isSharedCheck_337_ = !lean_is_exclusive(v_r_315_);
if (v_isSharedCheck_337_ == 0)
{
lean_object* v_unused_338_; lean_object* v_unused_339_; lean_object* v_unused_340_; 
v_unused_338_ = lean_ctor_get(v_r_315_, 4);
lean_dec(v_unused_338_);
v_unused_339_ = lean_ctor_get(v_r_315_, 3);
lean_dec(v_unused_339_);
v_unused_340_ = lean_ctor_get(v_r_315_, 0);
lean_dec(v_unused_340_);
v___x_324_ = v_r_315_;
v_isShared_325_ = v_isSharedCheck_337_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_v_322_);
lean_inc(v_k_321_);
lean_dec(v_r_315_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_337_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_329_; 
v___x_326_ = lean_unsigned_to_nat(3u);
v___x_327_ = lean_unsigned_to_nat(1u);
if (v_isShared_325_ == 0)
{
lean_ctor_set(v___x_324_, 4, v_l_277_);
lean_ctor_set(v___x_324_, 3, v_l_277_);
lean_ctor_set(v___x_324_, 2, v_v_317_);
lean_ctor_set(v___x_324_, 1, v_k_316_);
lean_ctor_set(v___x_324_, 0, v___x_327_);
v___x_329_ = v___x_324_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v___x_327_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_k_316_);
lean_ctor_set(v_reuseFailAlloc_336_, 2, v_v_317_);
lean_ctor_set(v_reuseFailAlloc_336_, 3, v_l_277_);
lean_ctor_set(v_reuseFailAlloc_336_, 4, v_l_277_);
v___x_329_ = v_reuseFailAlloc_336_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
lean_object* v___x_331_; 
if (v_isShared_320_ == 0)
{
lean_ctor_set(v___x_319_, 4, v_l_277_);
lean_ctor_set(v___x_319_, 2, v_v_171_);
lean_ctor_set(v___x_319_, 1, v_k_170_);
lean_ctor_set(v___x_319_, 0, v___x_327_);
v___x_331_ = v___x_319_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v___x_327_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_335_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_335_, 3, v_l_277_);
lean_ctor_set(v_reuseFailAlloc_335_, 4, v_l_277_);
v___x_331_ = v_reuseFailAlloc_335_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
lean_object* v___x_333_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_331_);
lean_ctor_set(v___x_175_, 3, v___x_329_);
lean_ctor_set(v___x_175_, 2, v_v_322_);
lean_ctor_set(v___x_175_, 1, v_k_321_);
lean_ctor_set(v___x_175_, 0, v___x_326_);
v___x_333_ = v___x_175_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v___x_326_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_k_321_);
lean_ctor_set(v_reuseFailAlloc_334_, 2, v_v_322_);
lean_ctor_set(v_reuseFailAlloc_334_, 3, v___x_329_);
lean_ctor_set(v_reuseFailAlloc_334_, 4, v___x_331_);
v___x_333_ = v_reuseFailAlloc_334_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
return v___x_333_;
}
}
}
}
}
}
else
{
lean_object* v___x_345_; lean_object* v___x_347_; 
v___x_345_ = lean_unsigned_to_nat(2u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_315_);
lean_ctor_set(v___x_175_, 3, v___x_178_);
lean_ctor_set(v___x_175_, 0, v___x_345_);
v___x_347_ = v___x_175_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v___x_345_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_348_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_348_, 3, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_348_, 4, v_r_315_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
else
{
lean_object* v___x_349_; lean_object* v___x_351_; 
v___x_349_ = lean_unsigned_to_nat(1u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_178_);
lean_ctor_set(v___x_175_, 3, v___x_178_);
lean_ctor_set(v___x_175_, 0, v___x_349_);
v___x_351_ = v___x_175_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v___x_349_);
lean_ctor_set(v_reuseFailAlloc_352_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_352_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_352_, 3, v___x_178_);
lean_ctor_set(v_reuseFailAlloc_352_, 4, v___x_178_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
case 1:
{
lean_object* v___x_354_; 
lean_dec(v_v_171_);
lean_dec(v_k_170_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 2, v_v_167_);
lean_ctor_set(v___x_175_, 1, v_k_166_);
v___x_354_ = v___x_175_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_size_169_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v_k_166_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v_v_167_);
lean_ctor_set(v_reuseFailAlloc_355_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_355_, 4, v_r_173_);
v___x_354_ = v_reuseFailAlloc_355_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
return v___x_354_;
}
}
case 2:
{
lean_object* v___x_356_; 
lean_dec(v_size_169_);
v___x_356_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_k_166_, v_v_167_, v_r_173_);
if (!lean_is_scalar(v_l_172_))
{
if (!lean_is_scalar(v___x_356_))
{
lean_object* v_size_357_; lean_object* v_size_358_; lean_object* v_k_359_; lean_object* v_v_360_; lean_object* v_l_361_; lean_object* v_r_362_; lean_object* v___x_363_; lean_object* v___x_364_; uint8_t v___x_365_; 
v_size_357_ = lean_ctor_get(v_l_172_, 0);
v_size_358_ = lean_ctor_get(v___x_356_, 0);
v_k_359_ = lean_ctor_get(v___x_356_, 1);
v_v_360_ = lean_ctor_get(v___x_356_, 2);
v_l_361_ = lean_ctor_get(v___x_356_, 3);
lean_inc(v_l_361_);
v_r_362_ = lean_ctor_get(v___x_356_, 4);
v___x_363_ = lean_unsigned_to_nat(3u);
v___x_364_ = lean_nat_mul(v___x_363_, v_size_357_);
v___x_365_ = lean_nat_dec_lt(v___x_364_, v_size_358_);
lean_dec(v___x_364_);
if (v___x_365_ == 0)
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_370_; 
lean_dec(v_l_361_);
v___x_366_ = lean_unsigned_to_nat(1u);
v___x_367_ = lean_nat_add(v___x_366_, v_size_357_);
v___x_368_ = lean_nat_add(v___x_367_, v_size_358_);
lean_dec(v___x_367_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_356_);
lean_ctor_set(v___x_175_, 0, v___x_368_);
v___x_370_ = v___x_175_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v___x_368_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_371_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_371_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_371_, 4, v___x_356_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
return v___x_370_;
}
}
else
{
lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_441_; 
lean_inc(v_r_362_);
lean_inc(v_v_360_);
lean_inc(v_k_359_);
lean_inc(v_size_358_);
v_isSharedCheck_441_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_441_ == 0)
{
lean_object* v_unused_442_; lean_object* v_unused_443_; lean_object* v_unused_444_; lean_object* v_unused_445_; lean_object* v_unused_446_; 
v_unused_442_ = lean_ctor_get(v___x_356_, 4);
lean_dec(v_unused_442_);
v_unused_443_ = lean_ctor_get(v___x_356_, 3);
lean_dec(v_unused_443_);
v_unused_444_ = lean_ctor_get(v___x_356_, 2);
lean_dec(v_unused_444_);
v_unused_445_ = lean_ctor_get(v___x_356_, 1);
lean_dec(v_unused_445_);
v_unused_446_ = lean_ctor_get(v___x_356_, 0);
lean_dec(v_unused_446_);
v___x_373_ = v___x_356_;
v_isShared_374_ = v_isSharedCheck_441_;
goto v_resetjp_372_;
}
else
{
lean_dec(v___x_356_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_441_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
if (!lean_is_scalar(v_l_361_))
{
if (!lean_is_scalar(v_r_362_))
{
lean_object* v_size_375_; lean_object* v_k_376_; lean_object* v_v_377_; lean_object* v_l_378_; lean_object* v_r_379_; lean_object* v_size_380_; lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v_size_375_ = lean_ctor_get(v_l_361_, 0);
v_k_376_ = lean_ctor_get(v_l_361_, 1);
v_v_377_ = lean_ctor_get(v_l_361_, 2);
v_l_378_ = lean_ctor_get(v_l_361_, 3);
v_r_379_ = lean_ctor_get(v_l_361_, 4);
v_size_380_ = lean_ctor_get(v_r_362_, 0);
v___x_381_ = lean_unsigned_to_nat(2u);
v___x_382_ = lean_nat_mul(v___x_381_, v_size_380_);
v___x_383_ = lean_nat_dec_lt(v_size_375_, v___x_382_);
lean_dec(v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_412_; 
lean_inc(v_r_379_);
lean_inc(v_l_378_);
lean_inc(v_v_377_);
lean_inc(v_k_376_);
v_isSharedCheck_412_ = !lean_is_exclusive(v_l_361_);
if (v_isSharedCheck_412_ == 0)
{
lean_object* v_unused_413_; lean_object* v_unused_414_; lean_object* v_unused_415_; lean_object* v_unused_416_; lean_object* v_unused_417_; 
v_unused_413_ = lean_ctor_get(v_l_361_, 4);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v_l_361_, 3);
lean_dec(v_unused_414_);
v_unused_415_ = lean_ctor_get(v_l_361_, 2);
lean_dec(v_unused_415_);
v_unused_416_ = lean_ctor_get(v_l_361_, 1);
lean_dec(v_unused_416_);
v_unused_417_ = lean_ctor_get(v_l_361_, 0);
lean_dec(v_unused_417_);
v___x_385_ = v_l_361_;
v_isShared_386_ = v_isSharedCheck_412_;
goto v_resetjp_384_;
}
else
{
lean_dec(v_l_361_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_412_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___y_391_; lean_object* v___y_392_; lean_object* v___y_393_; lean_object* v___y_402_; 
v___x_387_ = lean_unsigned_to_nat(1u);
v___x_388_ = lean_nat_add(v___x_387_, v_size_357_);
v___x_389_ = lean_nat_add(v___x_388_, v_size_358_);
lean_dec(v_size_358_);
if (!lean_is_scalar(v_l_378_))
{
lean_object* v_size_410_; 
v_size_410_ = lean_ctor_get(v_l_378_, 0);
lean_inc(v_size_410_);
v___y_402_ = v_size_410_;
goto v___jp_401_;
}
else
{
lean_object* v___x_411_; 
v___x_411_ = lean_unsigned_to_nat(0u);
v___y_402_ = v___x_411_;
goto v___jp_401_;
}
v___jp_390_:
{
lean_object* v___x_394_; lean_object* v___x_396_; 
v___x_394_ = lean_nat_add(v___y_392_, v___y_393_);
lean_dec(v___y_393_);
lean_dec(v___y_392_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 4, v_r_362_);
lean_ctor_set(v___x_385_, 3, v_r_379_);
lean_ctor_set(v___x_385_, 2, v_v_360_);
lean_ctor_set(v___x_385_, 1, v_k_359_);
lean_ctor_set(v___x_385_, 0, v___x_394_);
v___x_396_ = v___x_385_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v_k_359_);
lean_ctor_set(v_reuseFailAlloc_400_, 2, v_v_360_);
lean_ctor_set(v_reuseFailAlloc_400_, 3, v_r_379_);
lean_ctor_set(v_reuseFailAlloc_400_, 4, v_r_362_);
v___x_396_ = v_reuseFailAlloc_400_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
lean_object* v___x_398_; 
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 4, v___x_396_);
lean_ctor_set(v___x_373_, 3, v___y_391_);
lean_ctor_set(v___x_373_, 2, v_v_377_);
lean_ctor_set(v___x_373_, 1, v_k_376_);
lean_ctor_set(v___x_373_, 0, v___x_389_);
v___x_398_ = v___x_373_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_389_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v_k_376_);
lean_ctor_set(v_reuseFailAlloc_399_, 2, v_v_377_);
lean_ctor_set(v_reuseFailAlloc_399_, 3, v___y_391_);
lean_ctor_set(v_reuseFailAlloc_399_, 4, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
}
v___jp_401_:
{
lean_object* v___x_403_; lean_object* v___x_405_; 
v___x_403_ = lean_nat_add(v___x_388_, v___y_402_);
lean_dec(v___y_402_);
lean_dec(v___x_388_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_l_378_);
lean_ctor_set(v___x_175_, 0, v___x_403_);
v___x_405_ = v___x_175_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_403_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_409_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_409_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_409_, 4, v_l_378_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_406_; 
v___x_406_ = lean_nat_add(v___x_387_, v_size_380_);
if (!lean_is_scalar(v_r_379_))
{
lean_object* v_size_407_; 
v_size_407_ = lean_ctor_get(v_r_379_, 0);
lean_inc(v_size_407_);
v___y_391_ = v___x_405_;
v___y_392_ = v___x_406_;
v___y_393_ = v_size_407_;
goto v___jp_390_;
}
else
{
lean_object* v___x_408_; 
v___x_408_ = lean_unsigned_to_nat(0u);
v___y_391_ = v___x_405_;
v___y_392_ = v___x_406_;
v___y_393_ = v___x_408_;
goto v___jp_390_;
}
}
}
}
}
else
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_423_; 
lean_del_object(v___x_175_);
v___x_418_ = lean_unsigned_to_nat(1u);
v___x_419_ = lean_nat_add(v___x_418_, v_size_357_);
v___x_420_ = lean_nat_add(v___x_419_, v_size_358_);
lean_dec(v_size_358_);
v___x_421_ = lean_nat_add(v___x_419_, v_size_375_);
lean_dec(v___x_419_);
lean_inc_ref(v_l_172_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 4, v_l_361_);
lean_ctor_set(v___x_373_, 3, v_l_172_);
lean_ctor_set(v___x_373_, 2, v_v_171_);
lean_ctor_set(v___x_373_, 1, v_k_170_);
lean_ctor_set(v___x_373_, 0, v___x_421_);
v___x_423_ = v___x_373_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v___x_421_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_436_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_436_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_436_, 4, v_l_361_);
v___x_423_ = v_reuseFailAlloc_436_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_430_; 
v_isSharedCheck_430_ = !lean_is_exclusive(v_l_172_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; lean_object* v_unused_432_; lean_object* v_unused_433_; lean_object* v_unused_434_; lean_object* v_unused_435_; 
v_unused_431_ = lean_ctor_get(v_l_172_, 4);
lean_dec(v_unused_431_);
v_unused_432_ = lean_ctor_get(v_l_172_, 3);
lean_dec(v_unused_432_);
v_unused_433_ = lean_ctor_get(v_l_172_, 2);
lean_dec(v_unused_433_);
v_unused_434_ = lean_ctor_get(v_l_172_, 1);
lean_dec(v_unused_434_);
v_unused_435_ = lean_ctor_get(v_l_172_, 0);
lean_dec(v_unused_435_);
v___x_425_ = v_l_172_;
v_isShared_426_ = v_isSharedCheck_430_;
goto v_resetjp_424_;
}
else
{
lean_dec(v_l_172_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_430_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_428_; 
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 4, v_r_362_);
lean_ctor_set(v___x_425_, 3, v___x_423_);
lean_ctor_set(v___x_425_, 2, v_v_360_);
lean_ctor_set(v___x_425_, 1, v_k_359_);
lean_ctor_set(v___x_425_, 0, v___x_420_);
v___x_428_ = v___x_425_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_429_; 
v_reuseFailAlloc_429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_429_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_429_, 1, v_k_359_);
lean_ctor_set(v_reuseFailAlloc_429_, 2, v_v_360_);
lean_ctor_set(v_reuseFailAlloc_429_, 3, v___x_423_);
lean_ctor_set(v_reuseFailAlloc_429_, 4, v_r_362_);
v___x_428_ = v_reuseFailAlloc_429_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
return v___x_428_;
}
}
}
}
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; 
lean_dec_ref_known(v_l_361_, 5);
lean_del_object(v___x_373_);
lean_dec(v_v_360_);
lean_dec(v_k_359_);
lean_dec(v_size_358_);
lean_dec_ref_known(v_l_172_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_437_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__7);
v___x_438_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_437_);
return v___x_438_;
}
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; 
lean_del_object(v___x_373_);
lean_dec(v_r_362_);
lean_dec(v_v_360_);
lean_dec(v_k_359_);
lean_dec(v_size_358_);
lean_dec_ref_known(v_l_172_, 5);
lean_del_object(v___x_175_);
lean_dec(v_v_171_);
lean_dec(v_k_170_);
v___x_439_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8, &l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8_once, _init_l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg___closed__8);
v___x_440_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v___x_439_);
return v___x_440_;
}
}
}
}
else
{
lean_object* v_size_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_451_; 
v_size_447_ = lean_ctor_get(v_l_172_, 0);
v___x_448_ = lean_unsigned_to_nat(1u);
v___x_449_ = lean_nat_add(v___x_448_, v_size_447_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_356_);
lean_ctor_set(v___x_175_, 0, v___x_449_);
v___x_451_ = v___x_175_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_449_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v___x_356_);
v___x_451_ = v_reuseFailAlloc_452_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
return v___x_451_;
}
}
}
else
{
if (!lean_is_scalar(v___x_356_))
{
lean_object* v_l_453_; 
v_l_453_ = lean_ctor_get(v___x_356_, 3);
lean_inc(v_l_453_);
if (!lean_is_scalar(v_l_453_))
{
lean_object* v_r_454_; 
v_r_454_ = lean_ctor_get(v___x_356_, 4);
lean_inc(v_r_454_);
if (!lean_is_scalar(v_r_454_))
{
lean_object* v_size_455_; lean_object* v_k_456_; lean_object* v_v_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_471_; 
v_size_455_ = lean_ctor_get(v___x_356_, 0);
v_k_456_ = lean_ctor_get(v___x_356_, 1);
v_v_457_ = lean_ctor_get(v___x_356_, 2);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_471_ == 0)
{
lean_object* v_unused_472_; lean_object* v_unused_473_; 
v_unused_472_ = lean_ctor_get(v___x_356_, 4);
lean_dec(v_unused_472_);
v_unused_473_ = lean_ctor_get(v___x_356_, 3);
lean_dec(v_unused_473_);
v___x_459_ = v___x_356_;
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_v_457_);
lean_inc(v_k_456_);
lean_inc(v_size_455_);
lean_dec(v___x_356_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_471_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v_size_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_466_; 
v_size_461_ = lean_ctor_get(v_l_453_, 0);
v___x_462_ = lean_unsigned_to_nat(1u);
v___x_463_ = lean_nat_add(v___x_462_, v_size_455_);
lean_dec(v_size_455_);
v___x_464_ = lean_nat_add(v___x_462_, v_size_461_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 4, v_l_453_);
lean_ctor_set(v___x_459_, 3, v_l_172_);
lean_ctor_set(v___x_459_, 2, v_v_171_);
lean_ctor_set(v___x_459_, 1, v_k_170_);
lean_ctor_set(v___x_459_, 0, v___x_464_);
v___x_466_ = v___x_459_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___x_464_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_470_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_470_, 3, v_l_172_);
lean_ctor_set(v_reuseFailAlloc_470_, 4, v_l_453_);
v___x_466_ = v_reuseFailAlloc_470_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
lean_object* v___x_468_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_454_);
lean_ctor_set(v___x_175_, 3, v___x_466_);
lean_ctor_set(v___x_175_, 2, v_v_457_);
lean_ctor_set(v___x_175_, 1, v_k_456_);
lean_ctor_set(v___x_175_, 0, v___x_463_);
v___x_468_ = v___x_175_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v___x_463_);
lean_ctor_set(v_reuseFailAlloc_469_, 1, v_k_456_);
lean_ctor_set(v_reuseFailAlloc_469_, 2, v_v_457_);
lean_ctor_set(v_reuseFailAlloc_469_, 3, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_469_, 4, v_r_454_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
}
else
{
lean_object* v_k_474_; lean_object* v_v_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_499_; 
v_k_474_ = lean_ctor_get(v___x_356_, 1);
v_v_475_ = lean_ctor_get(v___x_356_, 2);
v_isSharedCheck_499_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_499_ == 0)
{
lean_object* v_unused_500_; lean_object* v_unused_501_; lean_object* v_unused_502_; 
v_unused_500_ = lean_ctor_get(v___x_356_, 4);
lean_dec(v_unused_500_);
v_unused_501_ = lean_ctor_get(v___x_356_, 3);
lean_dec(v_unused_501_);
v_unused_502_ = lean_ctor_get(v___x_356_, 0);
lean_dec(v_unused_502_);
v___x_477_ = v___x_356_;
v_isShared_478_ = v_isSharedCheck_499_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_v_475_);
lean_inc(v_k_474_);
lean_dec(v___x_356_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_499_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v_k_479_; lean_object* v_v_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_495_; 
v_k_479_ = lean_ctor_get(v_l_453_, 1);
v_v_480_ = lean_ctor_get(v_l_453_, 2);
v_isSharedCheck_495_ = !lean_is_exclusive(v_l_453_);
if (v_isSharedCheck_495_ == 0)
{
lean_object* v_unused_496_; lean_object* v_unused_497_; lean_object* v_unused_498_; 
v_unused_496_ = lean_ctor_get(v_l_453_, 4);
lean_dec(v_unused_496_);
v_unused_497_ = lean_ctor_get(v_l_453_, 3);
lean_dec(v_unused_497_);
v_unused_498_ = lean_ctor_get(v_l_453_, 0);
lean_dec(v_unused_498_);
v___x_482_ = v_l_453_;
v_isShared_483_ = v_isSharedCheck_495_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_v_480_);
lean_inc(v_k_479_);
lean_dec(v_l_453_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_495_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_487_; 
v___x_484_ = lean_unsigned_to_nat(3u);
v___x_485_ = lean_unsigned_to_nat(1u);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 4, v_r_454_);
lean_ctor_set(v___x_482_, 3, v_r_454_);
lean_ctor_set(v___x_482_, 2, v_v_171_);
lean_ctor_set(v___x_482_, 1, v_k_170_);
lean_ctor_set(v___x_482_, 0, v___x_485_);
v___x_487_ = v___x_482_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_494_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_494_, 3, v_r_454_);
lean_ctor_set(v_reuseFailAlloc_494_, 4, v_r_454_);
v___x_487_ = v_reuseFailAlloc_494_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
lean_object* v___x_489_; 
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 3, v_r_454_);
lean_ctor_set(v___x_477_, 0, v___x_485_);
v___x_489_ = v___x_477_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v___x_485_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_k_474_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v_v_475_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v_r_454_);
lean_ctor_set(v_reuseFailAlloc_493_, 4, v_r_454_);
v___x_489_ = v_reuseFailAlloc_493_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_491_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_489_);
lean_ctor_set(v___x_175_, 3, v___x_487_);
lean_ctor_set(v___x_175_, 2, v_v_480_);
lean_ctor_set(v___x_175_, 1, v_k_479_);
lean_ctor_set(v___x_175_, 0, v___x_484_);
v___x_491_ = v___x_175_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v_k_479_);
lean_ctor_set(v_reuseFailAlloc_492_, 2, v_v_480_);
lean_ctor_set(v_reuseFailAlloc_492_, 3, v___x_487_);
lean_ctor_set(v_reuseFailAlloc_492_, 4, v___x_489_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_503_; 
v_r_503_ = lean_ctor_get(v___x_356_, 4);
lean_inc(v_r_503_);
if (!lean_is_scalar(v_r_503_))
{
lean_object* v_k_504_; lean_object* v_v_505_; lean_object* v___x_507_; uint8_t v_isShared_508_; uint8_t v_isSharedCheck_517_; 
v_k_504_ = lean_ctor_get(v___x_356_, 1);
v_v_505_ = lean_ctor_get(v___x_356_, 2);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_517_ == 0)
{
lean_object* v_unused_518_; lean_object* v_unused_519_; lean_object* v_unused_520_; 
v_unused_518_ = lean_ctor_get(v___x_356_, 4);
lean_dec(v_unused_518_);
v_unused_519_ = lean_ctor_get(v___x_356_, 3);
lean_dec(v_unused_519_);
v_unused_520_ = lean_ctor_get(v___x_356_, 0);
lean_dec(v_unused_520_);
v___x_507_ = v___x_356_;
v_isShared_508_ = v_isSharedCheck_517_;
goto v_resetjp_506_;
}
else
{
lean_inc(v_v_505_);
lean_inc(v_k_504_);
lean_dec(v___x_356_);
v___x_507_ = lean_box(0);
v_isShared_508_ = v_isSharedCheck_517_;
goto v_resetjp_506_;
}
v_resetjp_506_:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_509_ = lean_unsigned_to_nat(3u);
v___x_510_ = lean_unsigned_to_nat(1u);
if (v_isShared_508_ == 0)
{
lean_ctor_set(v___x_507_, 4, v_l_453_);
lean_ctor_set(v___x_507_, 2, v_v_171_);
lean_ctor_set(v___x_507_, 1, v_k_170_);
lean_ctor_set(v___x_507_, 0, v___x_510_);
v___x_512_ = v___x_507_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_516_, 3, v_l_453_);
lean_ctor_set(v_reuseFailAlloc_516_, 4, v_l_453_);
v___x_512_ = v_reuseFailAlloc_516_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_object* v___x_514_; 
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v_r_503_);
lean_ctor_set(v___x_175_, 3, v___x_512_);
lean_ctor_set(v___x_175_, 2, v_v_505_);
lean_ctor_set(v___x_175_, 1, v_k_504_);
lean_ctor_set(v___x_175_, 0, v___x_509_);
v___x_514_ = v___x_175_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v___x_509_);
lean_ctor_set(v_reuseFailAlloc_515_, 1, v_k_504_);
lean_ctor_set(v_reuseFailAlloc_515_, 2, v_v_505_);
lean_ctor_set(v_reuseFailAlloc_515_, 3, v___x_512_);
lean_ctor_set(v_reuseFailAlloc_515_, 4, v_r_503_);
v___x_514_ = v_reuseFailAlloc_515_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
return v___x_514_;
}
}
}
}
else
{
lean_object* v___x_521_; lean_object* v___x_523_; 
v___x_521_ = lean_unsigned_to_nat(2u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_356_);
lean_ctor_set(v___x_175_, 3, v_r_503_);
lean_ctor_set(v___x_175_, 0, v___x_521_);
v___x_523_ = v___x_175_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_521_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_524_, 3, v_r_503_);
lean_ctor_set(v_reuseFailAlloc_524_, 4, v___x_356_);
v___x_523_ = v_reuseFailAlloc_524_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
return v___x_523_;
}
}
}
}
else
{
lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_525_ = lean_unsigned_to_nat(1u);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 4, v___x_356_);
lean_ctor_set(v___x_175_, 3, v___x_356_);
lean_ctor_set(v___x_175_, 0, v___x_525_);
v___x_527_ = v___x_175_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_k_170_);
lean_ctor_set(v_reuseFailAlloc_528_, 2, v_v_171_);
lean_ctor_set(v_reuseFailAlloc_528_, 3, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_528_, 4, v___x_356_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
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
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = lean_unsigned_to_nat(1u);
v___x_531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
lean_ctor_set(v___x_531_, 1, v_k_166_);
lean_ctor_set(v___x_531_, 2, v_v_167_);
lean_ctor_set(v___x_531_, 3, v_t_168_);
lean_ctor_set(v___x_531_, 4, v_t_168_);
return v___x_531_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(lean_object* v_val_532_, lean_object* v_k_533_){
_start:
{
if (!lean_is_scalar(v_k_533_))
{
lean_object* v_head_537_; lean_object* v_tail_538_; lean_object* v___x_540_; uint8_t v_isShared_541_; uint8_t v_isSharedCheck_549_; 
v_head_537_ = lean_ctor_get(v_k_533_, 0);
v_tail_538_ = lean_ctor_get(v_k_533_, 1);
v_isSharedCheck_549_ = !lean_is_exclusive(v_k_533_);
if (v_isSharedCheck_549_ == 0)
{
v___x_540_ = v_k_533_;
v_isShared_541_ = v_isSharedCheck_549_;
goto v_resetjp_539_;
}
else
{
lean_inc(v_tail_538_);
lean_inc(v_head_537_);
lean_dec(v_k_533_);
v___x_540_ = lean_box(0);
v_isShared_541_ = v_isSharedCheck_549_;
goto v_resetjp_539_;
}
v_resetjp_539_:
{
lean_object* v_t_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_547_; 
v_t_542_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(v_val_532_, v_tail_538_);
v___x_543_ = lean_box(0);
v___x_544_ = lean_box(1);
v___x_545_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_head_537_, v_t_542_, v___x_544_);
if (v_isShared_541_ == 0)
{
lean_ctor_set_tag(v___x_540_, 0);
lean_ctor_set(v___x_540_, 1, v___x_545_);
lean_ctor_set(v___x_540_, 0, v___x_543_);
v___x_547_ = v___x_540_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_543_);
lean_ctor_set(v_reuseFailAlloc_548_, 1, v___x_545_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
}
else
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_534_, 0, v_val_532_);
v___x_535_ = lean_box(1);
v___x_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_534_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
return v___x_536_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(lean_object* v_val_550_, lean_object* v_x_551_, lean_object* v_x_552_){
_start:
{
if (!lean_is_scalar(v_x_552_))
{
lean_object* v_a_563_; lean_object* v_a_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_580_; 
v_a_563_ = lean_ctor_get(v_x_551_, 0);
v_a_564_ = lean_ctor_get(v_x_551_, 1);
v_isSharedCheck_580_ = !lean_is_exclusive(v_x_551_);
if (v_isSharedCheck_580_ == 0)
{
v___x_566_ = v_x_551_;
v_isShared_567_ = v_isSharedCheck_580_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_a_564_);
lean_inc(v_a_563_);
lean_dec(v_x_551_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_580_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v_head_568_; lean_object* v_tail_569_; lean_object* v___y_571_; lean_object* v___x_576_; 
v_head_568_ = lean_ctor_get(v_x_552_, 0);
lean_inc(v_head_568_);
v_tail_569_ = lean_ctor_get(v_x_552_, 1);
lean_inc(v_tail_569_);
lean_dec_ref_known(v_x_552_, 2);
v___x_576_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_a_564_, v_head_568_);
if (!lean_is_scalar(v___x_576_))
{
lean_object* v_val_578_; lean_object* v___x_579_; 
v_val_578_ = lean_ctor_get(v___x_576_, 0);
lean_inc(v_val_578_);
lean_dec_ref_known(v___x_576_, 1);
v___x_579_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(v_val_550_, v_val_578_, v_tail_569_);
v___y_571_ = v___x_579_;
goto v___jp_570_;
}
else
{
lean_object* v___x_577_; 
v___x_577_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(v_val_550_, v_tail_569_);
v___y_571_ = v___x_577_;
goto v___jp_570_;
}
v___jp_570_:
{
lean_object* v___x_572_; lean_object* v___x_574_; 
v___x_572_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_head_568_, v___y_571_, v_a_564_);
if (v_isShared_567_ == 0)
{
lean_ctor_set(v___x_566_, 1, v___x_572_);
v___x_574_ = v___x_566_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v_a_563_);
lean_ctor_set(v_reuseFailAlloc_575_, 1, v___x_572_);
v___x_574_ = v_reuseFailAlloc_575_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
return v___x_574_;
}
}
}
}
else
{
lean_object* v_a_553_; lean_object* v___x_555_; uint8_t v_isShared_556_; uint8_t v_isSharedCheck_561_; 
v_a_553_ = lean_ctor_get(v_x_551_, 1);
v_isSharedCheck_561_ = !lean_is_exclusive(v_x_551_);
if (v_isSharedCheck_561_ == 0)
{
lean_object* v_unused_562_; 
v_unused_562_ = lean_ctor_get(v_x_551_, 0);
lean_dec(v_unused_562_);
v___x_555_ = v_x_551_;
v_isShared_556_ = v_isSharedCheck_561_;
goto v_resetjp_554_;
}
else
{
lean_inc(v_a_553_);
lean_dec(v_x_551_);
v___x_555_ = lean_box(0);
v_isShared_556_ = v_isSharedCheck_561_;
goto v_resetjp_554_;
}
v_resetjp_554_:
{
lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_557_, 0, v_val_550_);
if (v_isShared_556_ == 0)
{
lean_ctor_set(v___x_555_, 0, v___x_557_);
v___x_559_ = v___x_555_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_a_553_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___redArg(lean_object* v_t_581_, lean_object* v_n_582_, lean_object* v_b_583_){
_start:
{
lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_584_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_n_582_);
v___x_585_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(v_b_583_, v_t_581_, v___x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___redArg___boxed(lean_object* v_t_586_, lean_object* v_n_587_, lean_object* v_b_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_Lean_NameTrie_insert___redArg(v_t_586_, v_n_587_, v_b_588_);
lean_dec(v_n_587_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert(lean_object* v_00_u03b2_590_, lean_object* v_t_591_, lean_object* v_n_592_, lean_object* v_b_593_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l_Lean_NameTrie_insert___redArg(v_t_591_, v_n_592_, v_b_593_);
return v___x_594_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_insert___boxed(lean_object* v_00_u03b2_595_, lean_object* v_t_596_, lean_object* v_n_597_, lean_object* v_b_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l_Lean_NameTrie_insert(v_00_u03b2_595_, v_t_596_, v_n_597_, v_b_598_);
lean_dec(v_n_597_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0(lean_object* v_00_u03b2_600_, lean_object* v_val_601_, lean_object* v_x_602_, lean_object* v_x_603_){
_start:
{
lean_object* v___x_604_; 
v___x_604_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0___redArg(v_val_601_, v_x_602_, v_x_603_);
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_605_, lean_object* v_msg_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_panic___at___00Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0_spec__1___redArg(v_msg_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0(lean_object* v_00_u03b2_608_, lean_object* v_k_609_, lean_object* v_v_610_, lean_object* v_t_611_){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = l_Std_DTreeMap_Internal_Impl_insert_x21___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__0___redArg(v_k_609_, v_v_610_, v_t_611_);
return v___x_612_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1(lean_object* v_00_u03b4_613_, lean_object* v_t_614_, lean_object* v_k_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_t_614_, v_k_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___boxed(lean_object* v_00_u03b4_617_, lean_object* v_t_618_, lean_object* v_k_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1(v_00_u03b4_617_, v_t_618_, v_k_619_);
lean_dec_ref(v_k_619_);
lean_dec(v_t_618_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2(lean_object* v_00_u03b2_621_, lean_object* v_val_622_, lean_object* v_k_623_){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_insertEmpty___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__2___redArg(v_val_622_, v_k_623_);
return v___x_624_;
}
}
static lean_object* _init_l_Lean_NameTrie_empty___redArg___closed__0(void){
_start:
{
lean_object* v___x_625_; 
v___x_625_ = l_Lean_PrefixTreeNode_empty___redArg();
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty___redArg(){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty___redArg___boxed(lean_object* v___dummy_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_Lean_NameTrie_empty___redArg();
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_empty(lean_object* v_00_u03b2_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie___redArg(){
_start:
{
lean_object* v___x_633_; 
v___x_633_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie___redArg___boxed(lean_object* v___dummy_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l_Lean_instInhabitedNameTrie___redArg();
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedNameTrie(lean_object* v_00_u03b2_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie___redArg(){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie___redArg___boxed(lean_object* v___dummy_640_){
_start:
{
lean_object* v_res_641_; 
v_res_641_ = l_Lean_instEmptyCollectionNameTrie___redArg();
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_instEmptyCollectionNameTrie(lean_object* v_00_u03b2_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = lean_obj_once(&l_Lean_NameTrie_empty___redArg___closed__0, &l_Lean_NameTrie_empty___redArg___closed__0_once, _init_l_Lean_NameTrie_empty___redArg___closed__0);
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(lean_object* v_x_644_, lean_object* v_x_645_){
_start:
{
if (!lean_is_scalar(v_x_645_))
{
lean_object* v_a_647_; lean_object* v_head_648_; lean_object* v_tail_649_; lean_object* v___x_650_; 
v_a_647_ = lean_ctor_get(v_x_644_, 1);
lean_inc(v_a_647_);
lean_dec_ref(v_x_644_);
v_head_648_ = lean_ctor_get(v_x_645_, 0);
v_tail_649_ = lean_ctor_get(v_x_645_, 1);
v___x_650_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_a_647_, v_head_648_);
lean_dec(v_a_647_);
if (!lean_is_scalar(v___x_650_))
{
lean_object* v_val_652_; 
v_val_652_ = lean_ctor_get(v___x_650_, 0);
lean_inc(v_val_652_);
lean_dec_ref_known(v___x_650_, 1);
v_x_644_ = v_val_652_;
v_x_645_ = v_tail_649_;
goto _start;
}
else
{
lean_object* v___x_651_; 
v___x_651_ = lean_box(0);
return v___x_651_;
}
}
else
{
lean_object* v_a_646_; 
v_a_646_ = lean_ctor_get(v_x_644_, 0);
lean_inc(v_a_646_);
lean_dec_ref(v_x_644_);
return v_a_646_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg___boxed(lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(v_x_654_, v_x_655_);
lean_dec(v_x_655_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___redArg(lean_object* v_t_657_, lean_object* v_k_658_){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_659_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_658_);
v___x_660_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(v_t_657_, v___x_659_);
lean_dec(v___x_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___redArg___boxed(lean_object* v_t_661_, lean_object* v_k_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Lean_NameTrie_find_x3f___redArg(v_t_661_, v_k_662_);
lean_dec(v_k_662_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f(lean_object* v_00_u03b2_664_, lean_object* v_t_665_, lean_object* v_k_666_){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = l_Lean_NameTrie_find_x3f___redArg(v_t_665_, v_k_666_);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_find_x3f___boxed(lean_object* v_00_u03b2_668_, lean_object* v_t_669_, lean_object* v_k_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Lean_NameTrie_find_x3f(v_00_u03b2_668_, v_t_669_, v_k_670_);
lean_dec(v_k_670_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0(lean_object* v_00_u03b2_672_, lean_object* v_x_673_, lean_object* v_x_674_){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___redArg(v_x_673_, v_x_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_676_, lean_object* v_x_677_, lean_object* v_x_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_find_x3f_loop___at___00Lean_NameTrie_find_x3f_spec__0(v_00_u03b2_676_, v_x_677_, v_x_678_);
lean_dec(v_x_678_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___redArg(lean_object* v_t_681_, lean_object* v_k_682_){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_683_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_684_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_682_);
v___x_685_ = lean_box(0);
v___x_686_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_findLongestPrefix_x3f_loop(lean_box(0), lean_box(0), v___x_683_, v___x_685_, v_t_681_, v___x_684_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___redArg___boxed(lean_object* v_t_687_, lean_object* v_k_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l_Lean_NameTrie_findLongestPrefix_x3f___redArg(v_t_687_, v_k_688_);
lean_dec(v_k_688_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f(lean_object* v_00_u03b2_690_, lean_object* v_t_691_, lean_object* v_k_692_){
_start:
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; 
v___x_693_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_694_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_692_);
v___x_695_ = lean_box(0);
v___x_696_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_findLongestPrefix_x3f_loop(lean_box(0), lean_box(0), v___x_693_, v___x_695_, v_t_691_, v___x_694_);
return v___x_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_findLongestPrefix_x3f___boxed(lean_object* v_00_u03b2_697_, lean_object* v_t_698_, lean_object* v_k_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lean_NameTrie_findLongestPrefix_x3f(v_00_u03b2_697_, v_t_698_, v_k_699_);
lean_dec(v_k_699_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___redArg(lean_object* v_inst_701_, lean_object* v_t_702_, lean_object* v_k_703_, lean_object* v_init_704_, lean_object* v_f_705_){
_start:
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_706_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_707_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_703_);
lean_inc(v_init_704_);
v___x_708_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_701_, v___x_706_, v_init_704_, v_f_705_, v___x_707_, v_t_702_, v_init_704_);
return v___x_708_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___redArg___boxed(lean_object* v_inst_709_, lean_object* v_t_710_, lean_object* v_k_711_, lean_object* v_init_712_, lean_object* v_f_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l_Lean_NameTrie_foldMatchingM___redArg(v_inst_709_, v_t_710_, v_k_711_, v_init_712_, v_f_713_);
lean_dec(v_k_711_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM(lean_object* v_m_715_, lean_object* v_00_u03b2_716_, lean_object* v_00_u03c3_717_, lean_object* v_inst_718_, lean_object* v_t_719_, lean_object* v_k_720_, lean_object* v_init_721_, lean_object* v_f_722_){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v___x_723_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_724_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_720_);
lean_inc(v_init_721_);
v___x_725_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_718_, v___x_723_, v_init_721_, v_f_722_, v___x_724_, v_t_719_, v_init_721_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldMatchingM___boxed(lean_object* v_m_726_, lean_object* v_00_u03b2_727_, lean_object* v_00_u03c3_728_, lean_object* v_inst_729_, lean_object* v_t_730_, lean_object* v_k_731_, lean_object* v_init_732_, lean_object* v_f_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Lean_NameTrie_foldMatchingM(v_m_726_, v_00_u03b2_727_, v_00_u03c3_728_, v_inst_729_, v_t_730_, v_k_731_, v_init_732_, v_f_733_);
lean_dec(v_k_731_);
return v_res_734_;
}
}
static lean_object* _init_l_Lean_NameTrie_foldM___redArg___closed__0(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = lean_box(0);
v___x_736_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v___x_735_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldM___redArg(lean_object* v_inst_737_, lean_object* v_t_738_, lean_object* v_init_739_, lean_object* v_f_740_){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_741_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_742_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
lean_inc(v_init_739_);
v___x_743_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_737_, v___x_741_, v_init_739_, v_f_740_, v___x_742_, v_t_738_, v_init_739_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_foldM(lean_object* v_m_744_, lean_object* v_00_u03b2_745_, lean_object* v_00_u03c3_746_, lean_object* v_inst_747_, lean_object* v_t_748_, lean_object* v_init_749_, lean_object* v_f_750_){
_start:
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_751_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_752_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
lean_inc(v_init_749_);
v___x_753_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_747_, v___x_751_, v_init_749_, v_f_750_, v___x_752_, v_t_748_, v_init_749_);
return v___x_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg___lam__0(lean_object* v_f_754_, lean_object* v_b_755_, lean_object* v_x_756_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = lean_apply_1(v_f_754_, v_b_755_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg(lean_object* v_inst_758_, lean_object* v_t_759_, lean_object* v_k_760_, lean_object* v_f_761_){
_start:
{
lean_object* v___f_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
v___f_762_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_762_, 0, v_f_761_);
v___x_763_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_764_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_760_);
v___x_765_ = lean_box(0);
v___x_766_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_758_, v___x_763_, v___x_765_, v___f_762_, v___x_764_, v_t_759_, v___x_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___redArg___boxed(lean_object* v_inst_767_, lean_object* v_t_768_, lean_object* v_k_769_, lean_object* v_f_770_){
_start:
{
lean_object* v_res_771_; 
v_res_771_ = l_Lean_NameTrie_forMatchingM___redArg(v_inst_767_, v_t_768_, v_k_769_, v_f_770_);
lean_dec(v_k_769_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM(lean_object* v_m_772_, lean_object* v_00_u03b2_773_, lean_object* v_inst_774_, lean_object* v_t_775_, lean_object* v_k_776_, lean_object* v_f_777_){
_start:
{
lean_object* v___f_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___f_778_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_778_, 0, v_f_777_);
v___x_779_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_780_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_776_);
v___x_781_ = lean_box(0);
v___x_782_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_774_, v___x_779_, v___x_781_, v___f_778_, v___x_780_, v_t_775_, v___x_781_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forMatchingM___boxed(lean_object* v_m_783_, lean_object* v_00_u03b2_784_, lean_object* v_inst_785_, lean_object* v_t_786_, lean_object* v_k_787_, lean_object* v_f_788_){
_start:
{
lean_object* v_res_789_; 
v_res_789_ = l_Lean_NameTrie_forMatchingM(v_m_783_, v_00_u03b2_784_, v_inst_785_, v_t_786_, v_k_787_, v_f_788_);
lean_dec(v_k_787_);
return v_res_789_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forM___redArg(lean_object* v_inst_790_, lean_object* v_t_791_, lean_object* v_f_792_){
_start:
{
lean_object* v___f_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v___f_793_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_793_, 0, v_f_792_);
v___x_794_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_795_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
v___x_796_ = lean_box(0);
v___x_797_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_790_, v___x_794_, v___x_796_, v___f_793_, v___x_795_, v_t_791_, v___x_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_forM(lean_object* v_m_798_, lean_object* v_00_u03b2_799_, lean_object* v_inst_800_, lean_object* v_t_801_, lean_object* v_f_802_){
_start:
{
lean_object* v___f_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v___f_803_ = lean_alloc_closure((void*)(l_Lean_NameTrie_forMatchingM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_803_, 0, v_f_802_);
v___x_804_ = ((lean_object*)(l_Lean_NameTrie_findLongestPrefix_x3f___redArg___closed__0));
v___x_805_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
v___x_806_ = lean_box(0);
v___x_807_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find(lean_box(0), lean_box(0), lean_box(0), lean_box(0), v_inst_800_, v___x_804_, v___x_806_, v___f_803_, v___x_805_, v_t_801_, v___x_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(lean_object* v_a_808_, lean_object* v_a_809_){
_start:
{
lean_object* v_a_810_; 
v_a_810_ = lean_ctor_get(v_a_808_, 0);
if (!lean_is_scalar(v_a_810_))
{
lean_object* v_a_813_; lean_object* v_val_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
lean_inc_ref(v_a_810_);
v_a_813_ = lean_ctor_get(v_a_808_, 1);
lean_inc(v_a_813_);
lean_dec_ref(v_a_808_);
v_val_814_ = lean_ctor_get(v_a_810_, 0);
lean_inc(v_val_814_);
lean_dec_ref_known(v_a_810_, 1);
v___x_815_ = lean_array_push(v_a_809_, v_val_814_);
v___x_816_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v___x_815_, v_a_813_);
return v___x_816_;
}
else
{
lean_object* v_a_811_; lean_object* v___x_812_; 
v_a_811_ = lean_ctor_get(v_a_808_, 1);
lean_inc(v_a_811_);
lean_dec_ref(v_a_808_);
v___x_812_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v_a_809_, v_a_811_);
return v___x_812_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(lean_object* v_init_817_, lean_object* v_x_818_){
_start:
{
if (!lean_is_scalar(v_x_818_))
{
lean_object* v_v_819_; lean_object* v_l_820_; lean_object* v_r_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v_v_819_ = lean_ctor_get(v_x_818_, 2);
lean_inc(v_v_819_);
v_l_820_ = lean_ctor_get(v_x_818_, 3);
lean_inc(v_l_820_);
v_r_821_ = lean_ctor_get(v_x_818_, 4);
lean_inc(v_r_821_);
lean_dec_ref_known(v_x_818_, 5);
v___x_822_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v_init_817_, v_l_820_);
v___x_823_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(v_v_819_, v___x_822_);
v_init_817_ = v___x_823_;
v_x_818_ = v_r_821_;
goto _start;
}
else
{
return v_init_817_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(lean_object* v_init_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_){
_start:
{
if (!lean_is_scalar(v_a_826_))
{
lean_object* v_head_830_; lean_object* v_tail_831_; lean_object* v_a_832_; lean_object* v___x_833_; 
v_head_830_ = lean_ctor_get(v_a_826_, 0);
v_tail_831_ = lean_ctor_get(v_a_826_, 1);
v_a_832_ = lean_ctor_get(v_a_827_, 1);
lean_inc(v_a_832_);
lean_dec_ref(v_a_827_);
v___x_833_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_insert_loop___at___00Lean_NameTrie_insert_spec__0_spec__1___redArg(v_a_832_, v_head_830_);
lean_dec(v_a_832_);
if (!lean_is_scalar(v___x_833_))
{
lean_object* v_val_834_; 
v_val_834_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_val_834_);
lean_dec_ref_known(v___x_833_, 1);
v_a_826_ = v_tail_831_;
v_a_827_ = v_val_834_;
goto _start;
}
else
{
lean_dec_ref(v_a_828_);
lean_inc_ref(v_init_825_);
return v_init_825_;
}
}
else
{
lean_object* v___x_829_; 
v___x_829_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(v_a_827_, v_a_828_);
return v___x_829_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg___boxed(lean_object* v_init_836_, lean_object* v_a_837_, lean_object* v_a_838_, lean_object* v_a_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v_init_836_, v_a_837_, v_a_838_, v_a_839_);
lean_dec(v_a_837_);
lean_dec_ref(v_init_836_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___redArg(lean_object* v_t_843_, lean_object* v_k_844_){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_845_ = ((lean_object*)(l_Lean_NameTrie_matchingToArray___redArg___closed__0));
v___x_846_ = l___private_Lean_Data_NameTrie_0__Lean_toKey(v_k_844_);
v___x_847_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v___x_845_, v___x_846_, v_t_843_, v___x_845_);
lean_dec(v___x_846_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___redArg___boxed(lean_object* v_t_848_, lean_object* v_k_849_){
_start:
{
lean_object* v_res_850_; 
v_res_850_ = l_Lean_NameTrie_matchingToArray___redArg(v_t_848_, v_k_849_);
lean_dec(v_k_849_);
return v_res_850_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray(lean_object* v_00_u03b2_851_, lean_object* v_t_852_, lean_object* v_k_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = l_Lean_NameTrie_matchingToArray___redArg(v_t_852_, v_k_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_matchingToArray___boxed(lean_object* v_00_u03b2_855_, lean_object* v_t_856_, lean_object* v_k_857_){
_start:
{
lean_object* v_res_858_; 
v_res_858_ = l_Lean_NameTrie_matchingToArray(v_00_u03b2_855_, v_t_856_, v_k_857_);
lean_dec(v_k_857_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0(lean_object* v_00_u03b2_859_, lean_object* v_init_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v_init_860_, v_a_861_, v_a_862_, v_a_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___boxed(lean_object* v_00_u03b2_865_, lean_object* v_init_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0(v_00_u03b2_865_, v_init_866_, v_a_867_, v_a_868_, v_a_869_);
lean_dec(v_a_867_);
lean_dec_ref(v_init_866_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0(lean_object* v_00_u03b2_871_, lean_object* v_a_872_, lean_object* v_a_873_){
_start:
{
lean_object* v___x_874_; 
v___x_874_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0___redArg(v_a_872_, v_a_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_875_, lean_object* v_init_876_, lean_object* v_x_877_){
_start:
{
lean_object* v___x_878_; 
v___x_878_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_fold___at___00__private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0_spec__0_spec__1___redArg(v_init_876_, v_x_877_);
return v___x_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_toArray___redArg(lean_object* v_t_879_){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_880_ = ((lean_object*)(l_Lean_NameTrie_matchingToArray___redArg___closed__0));
v___x_881_ = lean_obj_once(&l_Lean_NameTrie_foldM___redArg___closed__0, &l_Lean_NameTrie_foldM___redArg___closed__0_once, _init_l_Lean_NameTrie_foldM___redArg___closed__0);
v___x_882_ = l___private_Lean_Data_PrefixTree_0__Lean_PrefixTreeNode_foldMatchingM_find___at___00Lean_NameTrie_matchingToArray_spec__0___redArg(v___x_880_, v___x_881_, v_t_879_, v___x_880_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameTrie_toArray(lean_object* v_00_u03b2_883_, lean_object* v_t_884_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = l_Lean_NameTrie_toArray___redArg(v_t_884_);
return v___x_885_;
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
