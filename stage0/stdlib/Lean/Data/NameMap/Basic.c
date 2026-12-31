// Lean compiler output
// Module: Lean.Data.NameMap.Basic
// Imports: public import Std.Data.HashSet.Basic public import Std.Data.TreeSet.Basic public import Lean.Data.SSet public import Lean.Data.Name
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_erase___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link2___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_link___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofArray___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_reprPrec___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Std_DHashMap_Internal_AssocList_length___redArg(lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
uint8_t l_Lean_SMap_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SMap_empty___redArg();
lean_object* l_instReprTupleOfRepr___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Prod_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_repr___redArg(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Std_TreeSet_ofList___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Name_isSuffixOf(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_SMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNameMap___redArg();
LEAN_EXPORT lean_object* l_Lean_mkNameMap___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNameMap(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameMap_instRepr___aux__1___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__0 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__0_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_reprPrec___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__1 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__1_value;
static const lean_string_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Std.TreeMap.ofList "};
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__2 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__2_value;
static const lean_ctor_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__2_value)}};
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__3 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__3_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__4 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__4_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__5 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__5_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__6 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__6_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__7 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__7_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__8 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__8_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__9 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__9_value;
static const lean_closure_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__10 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__10_value;
static const lean_ctor_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__4_value),((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__5_value)}};
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__11 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__11_value;
static const lean_ctor_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__11_value),((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__6_value),((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__7_value),((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__8_value),((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__9_value)}};
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__12 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__12_value;
static const lean_ctor_object l_Lean_NameMap_instRepr___aux__1___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__12_value),((lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__10_value)}};
static const lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___closed__13 = (const lean_object*)&l_Lean_NameMap_instRepr___aux__1___redArg___closed__13_value;
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Lean_NameMap_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instEmptyCollection(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_NameMap_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_NameMap_contains___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_contains___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_NameMap_contains(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_contains___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName___redArg___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameMap_instInsertProdName___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameMap_instInsertProdName___redArg___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameMap_instInsertProdName___redArg___closed__0 = (const lean_object*)&l_Lean_NameMap_instInsertProdName___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName___redArg();
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_filter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameMap_filter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_empty;
LEAN_EXPORT lean_object* l_Lean_NameSet_instEmptyCollection;
LEAN_EXPORT lean_object* l_Lean_NameSet_instInhabited;
LEAN_EXPORT lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_instInsertName___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameSet_instInsertName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_instInsertName___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSet_instInsertName___closed__0 = (const lean_object*)&l_Lean_NameSet_instInsertName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_NameSet_instInsertName = (const lean_object*)&l_Lean_NameSet_instInsertName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameSet_append_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_append(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameSet_append_spec__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameSet_instAppend___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_append, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSet_instAppend___closed__0 = (const lean_object*)&l_Lean_NameSet_instAppend___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_NameSet_instAppend = (const lean_object*)&l_Lean_NameSet_instAppend___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameSet_instSingletonName___lam__0(lean_object*);
static const lean_closure_object l_Lean_NameSet_instSingletonName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_instSingletonName___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSet_instSingletonName___closed__0 = (const lean_object*)&l_Lean_NameSet_instSingletonName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_NameSet_instSingletonName = (const lean_object*)&l_Lean_NameSet_instSingletonName___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_NameSet_instUnion = (const lean_object*)&l_Lean_NameSet_instAppend___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameSet_instInter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_instInter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_instInter___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameSet_instInter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_instInter___lam__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSet_instInter___closed__0 = (const lean_object*)&l_Lean_NameSet_instInter___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_NameSet_instInter = (const lean_object*)&l_Lean_NameSet_instInter___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_NameSet_instSDiff___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameSet_instSDiff___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSet_instSDiff___lam__1___closed__0 = (const lean_object*)&l_Lean_NameSet_instSDiff___lam__1___closed__0_value;
static const lean_closure_object l_Lean_NameSet_instSDiff___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_instSDiff___lam__0, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_NameSet_instSDiff___lam__1___closed__0_value)} };
static const lean_object* l_Lean_NameSet_instSDiff___lam__1___closed__1 = (const lean_object*)&l_Lean_NameSet_instSDiff___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_NameSet_instSDiff___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_NameSet_instSDiff___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_NameSet_instSDiff___lam__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSet_instSDiff___closed__0 = (const lean_object*)&l_Lean_NameSet_instSDiff___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_NameSet_instSDiff = (const lean_object*)&l_Lean_NameSet_instSDiff___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_filter(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_ofList(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_ofList___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_ofArray(lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSet_ofArray___boxed(lean_object*);
static lean_once_cell_t l_Lean_NameSSet_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_NameSSet_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_NameSSet_empty;
LEAN_EXPORT lean_object* l_Lean_NameSSet_instEmptyCollection;
LEAN_EXPORT lean_object* l_Lean_NameSSet_instInhabited;
static const lean_closure_object l_Lean_NameSSet_insert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSSet_insert___closed__0 = (const lean_object*)&l_Lean_NameSSet_insert___closed__0_value;
static const lean_closure_object l_Lean_NameSSet_insert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_NameSSet_insert___closed__1 = (const lean_object*)&l_Lean_NameSSet_insert___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_NameSSet_insert(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_NameSSet_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameSSet_contains___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_NameHashSet_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_NameHashSet_empty___closed__0;
static lean_once_cell_t l_Lean_NameHashSet_empty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_NameHashSet_empty___closed__1;
LEAN_EXPORT lean_object* l_Lean_NameHashSet_empty;
LEAN_EXPORT lean_object* l_Lean_NameHashSet_instEmptyCollection;
LEAN_EXPORT lean_object* l_Lean_NameHashSet_instInhabited;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameHashSet_insert(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_NameHashSet_contains(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameHashSet_contains___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_NameHashSet_filter(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_MacroScopesView_isPrefixOf_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_MacroScopesView_isPrefixOf_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MacroScopesView_isPrefixOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MacroScopesView_isPrefixOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_MacroScopesView_isSuffixOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MacroScopesView_isSuffixOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkNameMap___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(1);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNameMap___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_mkNameMap___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkNameMap(lean_object* v_00_u03b1_5_){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = lean_box(1);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___lam__0(lean_object* v_x1_7_, lean_object* v_x2_8_, lean_object* v_x3_9_){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v_x1_7_);
lean_ctor_set(v___x_10_, 1, v_x2_8_);
v___x_11_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_11_, 0, v___x_10_);
lean_ctor_set(v___x_11_, 1, v_x3_9_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___redArg(lean_object* v_inst_36_, lean_object* v_m_37_, lean_object* v_prec_38_){
_start:
{
lean_object* v___f_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___f_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___f_39_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__0));
v___x_40_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__1));
v___x_41_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__3));
v___f_42_ = lean_alloc_closure((void*)(l_instReprTupleOfRepr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_42_, 0, v_inst_36_);
v___x_43_ = lean_alloc_closure((void*)(l_Prod_repr___boxed), 6, 4);
lean_closure_set(v___x_43_, 0, lean_box(0));
lean_closure_set(v___x_43_, 1, lean_box(0));
lean_closure_set(v___x_43_, 2, v___x_40_);
lean_closure_set(v___x_43_, 3, v___f_42_);
v___x_44_ = lean_box(0);
v___x_45_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__13));
v___x_46_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_45_, v___f_39_, v___x_44_, v_m_37_);
v___x_47_ = l_List_repr___redArg(v___x_43_, v___x_46_);
v___x_48_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_48_, 0, v___x_41_);
lean_ctor_set(v___x_48_, 1, v___x_47_);
v___x_49_ = l_Repr_addAppParen(v___x_48_, v_prec_38_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___redArg___boxed(lean_object* v_inst_50_, lean_object* v_m_51_, lean_object* v_prec_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l_Lean_NameMap_instRepr___aux__1___redArg(v_inst_50_, v_m_51_, v_prec_52_);
lean_dec(v_prec_52_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1(lean_object* v_00_u03b1_54_, lean_object* v_inst_55_, lean_object* v_m_56_, lean_object* v_prec_57_){
_start:
{
lean_object* v___f_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___f_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___f_58_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__0));
v___x_59_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__1));
v___x_60_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__3));
v___f_61_ = lean_alloc_closure((void*)(l_instReprTupleOfRepr___redArg___lam__0), 3, 1);
lean_closure_set(v___f_61_, 0, v_inst_55_);
v___x_62_ = lean_alloc_closure((void*)(l_Prod_repr___boxed), 6, 4);
lean_closure_set(v___x_62_, 0, lean_box(0));
lean_closure_set(v___x_62_, 1, lean_box(0));
lean_closure_set(v___x_62_, 2, v___x_59_);
lean_closure_set(v___x_62_, 3, v___f_61_);
v___x_63_ = lean_box(0);
v___x_64_ = ((lean_object*)(l_Lean_NameMap_instRepr___aux__1___redArg___closed__13));
v___x_65_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_64_, v___f_58_, v___x_63_, v_m_56_);
v___x_66_ = l_List_repr___redArg(v___x_62_, v___x_65_);
v___x_67_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_60_);
lean_ctor_set(v___x_67_, 1, v___x_66_);
v___x_68_ = l_Repr_addAppParen(v___x_67_, v_prec_57_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___aux__1___boxed(lean_object* v_00_u03b1_69_, lean_object* v_inst_70_, lean_object* v_m_71_, lean_object* v_prec_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Lean_NameMap_instRepr___aux__1(v_00_u03b1_69_, v_inst_70_, v_m_71_, v_prec_72_);
lean_dec(v_prec_72_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr___redArg(lean_object* v_inst_74_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = lean_alloc_closure((void*)(l_Lean_NameMap_instRepr___aux__1___boxed), 4, 2);
lean_closure_set(v___x_75_, 0, lean_box(0));
lean_closure_set(v___x_75_, 1, v_inst_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instRepr(lean_object* v_00_u03b1_76_, lean_object* v_inst_77_){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = lean_alloc_closure((void*)(l_Lean_NameMap_instRepr___aux__1___boxed), 4, 2);
lean_closure_set(v___x_78_, 0, lean_box(0));
lean_closure_set(v___x_78_, 1, v_inst_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lean_box(1);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instEmptyCollection___redArg___boxed(lean_object* v___dummy_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l_Lean_NameMap_instEmptyCollection___redArg();
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instEmptyCollection(lean_object* v_00_u03b1_83_){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = lean_box(1);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instInhabited___redArg(){
_start:
{
lean_object* v___x_86_; 
v___x_86_ = lean_box(1);
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instInhabited___redArg___boxed(lean_object* v___dummy_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Lean_NameMap_instInhabited___redArg();
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instInhabited(lean_object* v_00_u03b1_89_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = lean_box(1);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object* v_k_91_, lean_object* v_v_92_, lean_object* v_t_93_){
_start:
{
if (!lean_is_scalar(v_t_93_))
{
lean_object* v_size_94_; lean_object* v_k_95_; lean_object* v_v_96_; lean_object* v_l_97_; lean_object* v_r_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_360_; 
v_size_94_ = lean_ctor_get(v_t_93_, 0);
v_k_95_ = lean_ctor_get(v_t_93_, 1);
v_v_96_ = lean_ctor_get(v_t_93_, 2);
v_l_97_ = lean_ctor_get(v_t_93_, 3);
v_r_98_ = lean_ctor_get(v_t_93_, 4);
v_isSharedCheck_360_ = !lean_is_exclusive(v_t_93_);
if (v_isSharedCheck_360_ == 0)
{
v___x_100_ = v_t_93_;
v_isShared_101_ = v_isSharedCheck_360_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_r_98_);
lean_inc(v_l_97_);
lean_inc(v_v_96_);
lean_inc(v_k_95_);
lean_inc(v_size_94_);
lean_dec(v_t_93_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_360_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
uint8_t v___x_102_; 
v___x_102_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_91_, v_k_95_);
switch(v___x_102_)
{
case 0:
{
lean_object* v_impl_103_; lean_object* v___x_104_; 
lean_dec(v_size_94_);
v_impl_103_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_91_, v_v_92_, v_l_97_);
v___x_104_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_98_))
{
lean_object* v_size_105_; lean_object* v_size_106_; lean_object* v_k_107_; lean_object* v_v_108_; lean_object* v_l_109_; lean_object* v_r_110_; lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; 
v_size_105_ = lean_ctor_get(v_r_98_, 0);
v_size_106_ = lean_ctor_get(v_impl_103_, 0);
v_k_107_ = lean_ctor_get(v_impl_103_, 1);
v_v_108_ = lean_ctor_get(v_impl_103_, 2);
v_l_109_ = lean_ctor_get(v_impl_103_, 3);
v_r_110_ = lean_ctor_get(v_impl_103_, 4);
lean_inc(v_r_110_);
v___x_111_ = lean_unsigned_to_nat(3u);
v___x_112_ = lean_nat_mul(v___x_111_, v_size_105_);
v___x_113_ = lean_nat_dec_lt(v___x_112_, v_size_106_);
lean_dec(v___x_112_);
if (v___x_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_117_; 
lean_dec(v_r_110_);
v___x_114_ = lean_nat_add(v___x_104_, v_size_106_);
v___x_115_ = lean_nat_add(v___x_114_, v_size_105_);
lean_dec(v___x_114_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 3, v_impl_103_);
lean_ctor_set(v___x_100_, 0, v___x_115_);
v___x_117_ = v___x_100_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v___x_115_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_118_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_118_, 3, v_impl_103_);
lean_ctor_set(v_reuseFailAlloc_118_, 4, v_r_98_);
v___x_117_ = v_reuseFailAlloc_118_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
return v___x_117_;
}
}
else
{
lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_175_; 
lean_inc(v_l_109_);
lean_inc(v_v_108_);
lean_inc(v_k_107_);
lean_inc(v_size_106_);
v_isSharedCheck_175_ = !lean_is_exclusive(v_impl_103_);
if (v_isSharedCheck_175_ == 0)
{
lean_object* v_unused_176_; lean_object* v_unused_177_; lean_object* v_unused_178_; lean_object* v_unused_179_; lean_object* v_unused_180_; 
v_unused_176_ = lean_ctor_get(v_impl_103_, 4);
lean_dec(v_unused_176_);
v_unused_177_ = lean_ctor_get(v_impl_103_, 3);
lean_dec(v_unused_177_);
v_unused_178_ = lean_ctor_get(v_impl_103_, 2);
lean_dec(v_unused_178_);
v_unused_179_ = lean_ctor_get(v_impl_103_, 1);
lean_dec(v_unused_179_);
v_unused_180_ = lean_ctor_get(v_impl_103_, 0);
lean_dec(v_unused_180_);
v___x_120_ = v_impl_103_;
v_isShared_121_ = v_isSharedCheck_175_;
goto v_resetjp_119_;
}
else
{
lean_dec(v_impl_103_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_175_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v_size_122_; lean_object* v_size_123_; lean_object* v_k_124_; lean_object* v_v_125_; lean_object* v_l_126_; lean_object* v_r_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; 
v_size_122_ = lean_ctor_get(v_l_109_, 0);
v_size_123_ = lean_ctor_get(v_r_110_, 0);
v_k_124_ = lean_ctor_get(v_r_110_, 1);
v_v_125_ = lean_ctor_get(v_r_110_, 2);
v_l_126_ = lean_ctor_get(v_r_110_, 3);
v_r_127_ = lean_ctor_get(v_r_110_, 4);
v___x_128_ = lean_unsigned_to_nat(2u);
v___x_129_ = lean_nat_mul(v___x_128_, v_size_122_);
v___x_130_ = lean_nat_dec_lt(v_size_123_, v___x_129_);
lean_dec(v___x_129_);
if (v___x_130_ == 0)
{
lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_159_; 
lean_inc(v_r_127_);
lean_inc(v_l_126_);
lean_inc(v_v_125_);
lean_inc(v_k_124_);
v_isSharedCheck_159_ = !lean_is_exclusive(v_r_110_);
if (v_isSharedCheck_159_ == 0)
{
lean_object* v_unused_160_; lean_object* v_unused_161_; lean_object* v_unused_162_; lean_object* v_unused_163_; lean_object* v_unused_164_; 
v_unused_160_ = lean_ctor_get(v_r_110_, 4);
lean_dec(v_unused_160_);
v_unused_161_ = lean_ctor_get(v_r_110_, 3);
lean_dec(v_unused_161_);
v_unused_162_ = lean_ctor_get(v_r_110_, 2);
lean_dec(v_unused_162_);
v_unused_163_ = lean_ctor_get(v_r_110_, 1);
lean_dec(v_unused_163_);
v_unused_164_ = lean_ctor_get(v_r_110_, 0);
lean_dec(v_unused_164_);
v___x_132_ = v_r_110_;
v_isShared_133_ = v_isSharedCheck_159_;
goto v_resetjp_131_;
}
else
{
lean_dec(v_r_110_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_159_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___y_137_; lean_object* v___y_138_; lean_object* v___y_139_; lean_object* v___x_147_; lean_object* v___y_149_; 
v___x_134_ = lean_nat_add(v___x_104_, v_size_106_);
lean_dec(v_size_106_);
v___x_135_ = lean_nat_add(v___x_134_, v_size_105_);
lean_dec(v___x_134_);
v___x_147_ = lean_nat_add(v___x_104_, v_size_122_);
if (!lean_is_scalar(v_l_126_))
{
lean_object* v_size_157_; 
v_size_157_ = lean_ctor_get(v_l_126_, 0);
lean_inc(v_size_157_);
v___y_149_ = v_size_157_;
goto v___jp_148_;
}
else
{
lean_object* v___x_158_; 
v___x_158_ = lean_unsigned_to_nat(0u);
v___y_149_ = v___x_158_;
goto v___jp_148_;
}
v___jp_136_:
{
lean_object* v___x_140_; lean_object* v___x_142_; 
v___x_140_ = lean_nat_add(v___y_138_, v___y_139_);
lean_dec(v___y_139_);
lean_dec(v___y_138_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 4, v_r_98_);
lean_ctor_set(v___x_132_, 3, v_r_127_);
lean_ctor_set(v___x_132_, 2, v_v_96_);
lean_ctor_set(v___x_132_, 1, v_k_95_);
lean_ctor_set(v___x_132_, 0, v___x_140_);
v___x_142_ = v___x_132_;
goto v_reusejp_141_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v___x_140_);
lean_ctor_set(v_reuseFailAlloc_146_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_146_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_146_, 3, v_r_127_);
lean_ctor_set(v_reuseFailAlloc_146_, 4, v_r_98_);
v___x_142_ = v_reuseFailAlloc_146_;
goto v_reusejp_141_;
}
v_reusejp_141_:
{
lean_object* v___x_144_; 
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 4, v___x_142_);
lean_ctor_set(v___x_120_, 3, v___y_137_);
lean_ctor_set(v___x_120_, 2, v_v_125_);
lean_ctor_set(v___x_120_, 1, v_k_124_);
lean_ctor_set(v___x_120_, 0, v___x_135_);
v___x_144_ = v___x_120_;
goto v_reusejp_143_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_135_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_k_124_);
lean_ctor_set(v_reuseFailAlloc_145_, 2, v_v_125_);
lean_ctor_set(v_reuseFailAlloc_145_, 3, v___y_137_);
lean_ctor_set(v_reuseFailAlloc_145_, 4, v___x_142_);
v___x_144_ = v_reuseFailAlloc_145_;
goto v_reusejp_143_;
}
v_reusejp_143_:
{
return v___x_144_;
}
}
}
v___jp_148_:
{
lean_object* v___x_150_; lean_object* v___x_152_; 
v___x_150_ = lean_nat_add(v___x_147_, v___y_149_);
lean_dec(v___y_149_);
lean_dec(v___x_147_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v_l_126_);
lean_ctor_set(v___x_100_, 3, v_l_109_);
lean_ctor_set(v___x_100_, 2, v_v_108_);
lean_ctor_set(v___x_100_, 1, v_k_107_);
lean_ctor_set(v___x_100_, 0, v___x_150_);
v___x_152_ = v___x_100_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v___x_150_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_k_107_);
lean_ctor_set(v_reuseFailAlloc_156_, 2, v_v_108_);
lean_ctor_set(v_reuseFailAlloc_156_, 3, v_l_109_);
lean_ctor_set(v_reuseFailAlloc_156_, 4, v_l_126_);
v___x_152_ = v_reuseFailAlloc_156_;
goto v_reusejp_151_;
}
v_reusejp_151_:
{
lean_object* v___x_153_; 
v___x_153_ = lean_nat_add(v___x_104_, v_size_105_);
if (!lean_is_scalar(v_r_127_))
{
lean_object* v_size_154_; 
v_size_154_ = lean_ctor_get(v_r_127_, 0);
lean_inc(v_size_154_);
v___y_137_ = v___x_152_;
v___y_138_ = v___x_153_;
v___y_139_ = v_size_154_;
goto v___jp_136_;
}
else
{
lean_object* v___x_155_; 
v___x_155_ = lean_unsigned_to_nat(0u);
v___y_137_ = v___x_152_;
v___y_138_ = v___x_153_;
v___y_139_ = v___x_155_;
goto v___jp_136_;
}
}
}
}
}
else
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_170_; 
v___x_165_ = lean_nat_add(v___x_104_, v_size_106_);
lean_dec(v_size_106_);
v___x_166_ = lean_nat_add(v___x_165_, v_size_105_);
lean_dec(v___x_165_);
v___x_167_ = lean_nat_add(v___x_104_, v_size_105_);
v___x_168_ = lean_nat_add(v___x_167_, v_size_123_);
lean_dec(v___x_167_);
if (v_isShared_121_ == 0)
{
lean_ctor_set(v___x_120_, 4, v_r_98_);
lean_ctor_set(v___x_120_, 3, v_r_110_);
lean_ctor_set(v___x_120_, 2, v_v_96_);
lean_ctor_set(v___x_120_, 1, v_k_95_);
lean_ctor_set(v___x_120_, 0, v___x_168_);
v___x_170_ = v___x_120_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_168_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_174_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_174_, 3, v_r_110_);
lean_ctor_set(v_reuseFailAlloc_174_, 4, v_r_98_);
v___x_170_ = v_reuseFailAlloc_174_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_172_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v___x_170_);
lean_ctor_set(v___x_100_, 3, v_l_109_);
lean_ctor_set(v___x_100_, 2, v_v_108_);
lean_ctor_set(v___x_100_, 1, v_k_107_);
lean_ctor_set(v___x_100_, 0, v___x_166_);
v___x_172_ = v___x_100_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_k_107_);
lean_ctor_set(v_reuseFailAlloc_173_, 2, v_v_108_);
lean_ctor_set(v_reuseFailAlloc_173_, 3, v_l_109_);
lean_ctor_set(v_reuseFailAlloc_173_, 4, v___x_170_);
v___x_172_ = v_reuseFailAlloc_173_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
return v___x_172_;
}
}
}
}
}
}
else
{
lean_object* v_l_181_; 
v_l_181_ = lean_ctor_get(v_impl_103_, 3);
if (!lean_is_scalar(v_l_181_))
{
lean_object* v_r_182_; lean_object* v_k_183_; lean_object* v_v_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_195_; 
lean_inc_ref(v_l_181_);
v_r_182_ = lean_ctor_get(v_impl_103_, 4);
v_k_183_ = lean_ctor_get(v_impl_103_, 1);
v_v_184_ = lean_ctor_get(v_impl_103_, 2);
v_isSharedCheck_195_ = !lean_is_exclusive(v_impl_103_);
if (v_isSharedCheck_195_ == 0)
{
lean_object* v_unused_196_; lean_object* v_unused_197_; 
v_unused_196_ = lean_ctor_get(v_impl_103_, 3);
lean_dec(v_unused_196_);
v_unused_197_ = lean_ctor_get(v_impl_103_, 0);
lean_dec(v_unused_197_);
v___x_186_ = v_impl_103_;
v_isShared_187_ = v_isSharedCheck_195_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_r_182_);
lean_inc(v_v_184_);
lean_inc(v_k_183_);
lean_dec(v_impl_103_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_195_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_188_; lean_object* v___x_190_; 
v___x_188_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_182_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 3, v_r_182_);
lean_ctor_set(v___x_186_, 2, v_v_96_);
lean_ctor_set(v___x_186_, 1, v_k_95_);
lean_ctor_set(v___x_186_, 0, v___x_104_);
v___x_190_ = v___x_186_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_194_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_194_, 3, v_r_182_);
lean_ctor_set(v_reuseFailAlloc_194_, 4, v_r_182_);
v___x_190_ = v_reuseFailAlloc_194_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
lean_object* v___x_192_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v___x_190_);
lean_ctor_set(v___x_100_, 3, v_l_181_);
lean_ctor_set(v___x_100_, 2, v_v_184_);
lean_ctor_set(v___x_100_, 1, v_k_183_);
lean_ctor_set(v___x_100_, 0, v___x_188_);
v___x_192_ = v___x_100_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_k_183_);
lean_ctor_set(v_reuseFailAlloc_193_, 2, v_v_184_);
lean_ctor_set(v_reuseFailAlloc_193_, 3, v_l_181_);
lean_ctor_set(v_reuseFailAlloc_193_, 4, v___x_190_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
}
else
{
lean_object* v_r_198_; 
v_r_198_ = lean_ctor_get(v_impl_103_, 4);
lean_inc(v_r_198_);
if (!lean_is_scalar(v_r_198_))
{
lean_object* v_k_199_; lean_object* v_v_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_223_; 
lean_inc(v_l_181_);
v_k_199_ = lean_ctor_get(v_impl_103_, 1);
v_v_200_ = lean_ctor_get(v_impl_103_, 2);
v_isSharedCheck_223_ = !lean_is_exclusive(v_impl_103_);
if (v_isSharedCheck_223_ == 0)
{
lean_object* v_unused_224_; lean_object* v_unused_225_; lean_object* v_unused_226_; 
v_unused_224_ = lean_ctor_get(v_impl_103_, 4);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_impl_103_, 3);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_impl_103_, 0);
lean_dec(v_unused_226_);
v___x_202_ = v_impl_103_;
v_isShared_203_ = v_isSharedCheck_223_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_v_200_);
lean_inc(v_k_199_);
lean_dec(v_impl_103_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_223_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v_k_204_; lean_object* v_v_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_219_; 
v_k_204_ = lean_ctor_get(v_r_198_, 1);
v_v_205_ = lean_ctor_get(v_r_198_, 2);
v_isSharedCheck_219_ = !lean_is_exclusive(v_r_198_);
if (v_isSharedCheck_219_ == 0)
{
lean_object* v_unused_220_; lean_object* v_unused_221_; lean_object* v_unused_222_; 
v_unused_220_ = lean_ctor_get(v_r_198_, 4);
lean_dec(v_unused_220_);
v_unused_221_ = lean_ctor_get(v_r_198_, 3);
lean_dec(v_unused_221_);
v_unused_222_ = lean_ctor_get(v_r_198_, 0);
lean_dec(v_unused_222_);
v___x_207_ = v_r_198_;
v_isShared_208_ = v_isSharedCheck_219_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_v_205_);
lean_inc(v_k_204_);
lean_dec(v_r_198_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_219_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___x_209_; lean_object* v___x_211_; 
v___x_209_ = lean_unsigned_to_nat(3u);
if (v_isShared_208_ == 0)
{
lean_ctor_set(v___x_207_, 4, v_l_181_);
lean_ctor_set(v___x_207_, 3, v_l_181_);
lean_ctor_set(v___x_207_, 2, v_v_200_);
lean_ctor_set(v___x_207_, 1, v_k_199_);
lean_ctor_set(v___x_207_, 0, v___x_104_);
v___x_211_ = v___x_207_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v_k_199_);
lean_ctor_set(v_reuseFailAlloc_218_, 2, v_v_200_);
lean_ctor_set(v_reuseFailAlloc_218_, 3, v_l_181_);
lean_ctor_set(v_reuseFailAlloc_218_, 4, v_l_181_);
v___x_211_ = v_reuseFailAlloc_218_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_213_; 
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 4, v_l_181_);
lean_ctor_set(v___x_202_, 2, v_v_96_);
lean_ctor_set(v___x_202_, 1, v_k_95_);
lean_ctor_set(v___x_202_, 0, v___x_104_);
v___x_213_ = v___x_202_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v_l_181_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v_l_181_);
v___x_213_ = v_reuseFailAlloc_217_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_215_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v___x_213_);
lean_ctor_set(v___x_100_, 3, v___x_211_);
lean_ctor_set(v___x_100_, 2, v_v_205_);
lean_ctor_set(v___x_100_, 1, v_k_204_);
lean_ctor_set(v___x_100_, 0, v___x_209_);
v___x_215_ = v___x_100_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v_k_204_);
lean_ctor_set(v_reuseFailAlloc_216_, 2, v_v_205_);
lean_ctor_set(v_reuseFailAlloc_216_, 3, v___x_211_);
lean_ctor_set(v_reuseFailAlloc_216_, 4, v___x_213_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
}
}
}
else
{
lean_object* v___x_227_; lean_object* v___x_229_; 
v___x_227_ = lean_unsigned_to_nat(2u);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v_r_198_);
lean_ctor_set(v___x_100_, 3, v_impl_103_);
lean_ctor_set(v___x_100_, 0, v___x_227_);
v___x_229_ = v___x_100_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_230_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_230_, 3, v_impl_103_);
lean_ctor_set(v_reuseFailAlloc_230_, 4, v_r_198_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
}
}
}
case 1:
{
lean_object* v___x_232_; 
lean_dec(v_v_96_);
lean_dec(v_k_95_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 2, v_v_92_);
lean_ctor_set(v___x_100_, 1, v_k_91_);
v___x_232_ = v___x_100_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_size_94_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v_k_91_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v_v_92_);
lean_ctor_set(v_reuseFailAlloc_233_, 3, v_l_97_);
lean_ctor_set(v_reuseFailAlloc_233_, 4, v_r_98_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
case 2:
{
lean_object* v_impl_234_; lean_object* v___x_235_; 
lean_dec(v_size_94_);
v_impl_234_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_91_, v_v_92_, v_r_98_);
v___x_235_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_97_))
{
lean_object* v_size_236_; lean_object* v_size_237_; lean_object* v_k_238_; lean_object* v_v_239_; lean_object* v_l_240_; lean_object* v_r_241_; lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v_size_236_ = lean_ctor_get(v_l_97_, 0);
v_size_237_ = lean_ctor_get(v_impl_234_, 0);
v_k_238_ = lean_ctor_get(v_impl_234_, 1);
v_v_239_ = lean_ctor_get(v_impl_234_, 2);
v_l_240_ = lean_ctor_get(v_impl_234_, 3);
lean_inc(v_l_240_);
v_r_241_ = lean_ctor_get(v_impl_234_, 4);
v___x_242_ = lean_unsigned_to_nat(3u);
v___x_243_ = lean_nat_mul(v___x_242_, v_size_236_);
v___x_244_ = lean_nat_dec_lt(v___x_243_, v_size_237_);
lean_dec(v___x_243_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_248_; 
lean_dec(v_l_240_);
v___x_245_ = lean_nat_add(v___x_235_, v_size_236_);
v___x_246_ = lean_nat_add(v___x_245_, v_size_237_);
lean_dec(v___x_245_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v_impl_234_);
lean_ctor_set(v___x_100_, 0, v___x_246_);
v___x_248_ = v___x_100_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_249_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_249_, 3, v_l_97_);
lean_ctor_set(v_reuseFailAlloc_249_, 4, v_impl_234_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
else
{
lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_304_; 
lean_inc(v_r_241_);
lean_inc(v_v_239_);
lean_inc(v_k_238_);
lean_inc(v_size_237_);
v_isSharedCheck_304_ = !lean_is_exclusive(v_impl_234_);
if (v_isSharedCheck_304_ == 0)
{
lean_object* v_unused_305_; lean_object* v_unused_306_; lean_object* v_unused_307_; lean_object* v_unused_308_; lean_object* v_unused_309_; 
v_unused_305_ = lean_ctor_get(v_impl_234_, 4);
lean_dec(v_unused_305_);
v_unused_306_ = lean_ctor_get(v_impl_234_, 3);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_impl_234_, 2);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_impl_234_, 1);
lean_dec(v_unused_308_);
v_unused_309_ = lean_ctor_get(v_impl_234_, 0);
lean_dec(v_unused_309_);
v___x_251_ = v_impl_234_;
v_isShared_252_ = v_isSharedCheck_304_;
goto v_resetjp_250_;
}
else
{
lean_dec(v_impl_234_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_304_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v_size_253_; lean_object* v_k_254_; lean_object* v_v_255_; lean_object* v_l_256_; lean_object* v_r_257_; lean_object* v_size_258_; lean_object* v___x_259_; lean_object* v___x_260_; uint8_t v___x_261_; 
v_size_253_ = lean_ctor_get(v_l_240_, 0);
v_k_254_ = lean_ctor_get(v_l_240_, 1);
v_v_255_ = lean_ctor_get(v_l_240_, 2);
v_l_256_ = lean_ctor_get(v_l_240_, 3);
v_r_257_ = lean_ctor_get(v_l_240_, 4);
v_size_258_ = lean_ctor_get(v_r_241_, 0);
v___x_259_ = lean_unsigned_to_nat(2u);
v___x_260_ = lean_nat_mul(v___x_259_, v_size_258_);
v___x_261_ = lean_nat_dec_lt(v_size_253_, v___x_260_);
lean_dec(v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_289_; 
lean_inc(v_r_257_);
lean_inc(v_l_256_);
lean_inc(v_v_255_);
lean_inc(v_k_254_);
v_isSharedCheck_289_ = !lean_is_exclusive(v_l_240_);
if (v_isSharedCheck_289_ == 0)
{
lean_object* v_unused_290_; lean_object* v_unused_291_; lean_object* v_unused_292_; lean_object* v_unused_293_; lean_object* v_unused_294_; 
v_unused_290_ = lean_ctor_get(v_l_240_, 4);
lean_dec(v_unused_290_);
v_unused_291_ = lean_ctor_get(v_l_240_, 3);
lean_dec(v_unused_291_);
v_unused_292_ = lean_ctor_get(v_l_240_, 2);
lean_dec(v_unused_292_);
v_unused_293_ = lean_ctor_get(v_l_240_, 1);
lean_dec(v_unused_293_);
v_unused_294_ = lean_ctor_get(v_l_240_, 0);
lean_dec(v_unused_294_);
v___x_263_ = v_l_240_;
v_isShared_264_ = v_isSharedCheck_289_;
goto v_resetjp_262_;
}
else
{
lean_dec(v_l_240_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_289_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___y_268_; lean_object* v___y_269_; lean_object* v___y_270_; lean_object* v___y_279_; 
v___x_265_ = lean_nat_add(v___x_235_, v_size_236_);
v___x_266_ = lean_nat_add(v___x_265_, v_size_237_);
lean_dec(v_size_237_);
if (!lean_is_scalar(v_l_256_))
{
lean_object* v_size_287_; 
v_size_287_ = lean_ctor_get(v_l_256_, 0);
lean_inc(v_size_287_);
v___y_279_ = v_size_287_;
goto v___jp_278_;
}
else
{
lean_object* v___x_288_; 
v___x_288_ = lean_unsigned_to_nat(0u);
v___y_279_ = v___x_288_;
goto v___jp_278_;
}
v___jp_267_:
{
lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_271_ = lean_nat_add(v___y_269_, v___y_270_);
lean_dec(v___y_270_);
lean_dec(v___y_269_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 4, v_r_241_);
lean_ctor_set(v___x_263_, 3, v_r_257_);
lean_ctor_set(v___x_263_, 2, v_v_239_);
lean_ctor_set(v___x_263_, 1, v_k_238_);
lean_ctor_set(v___x_263_, 0, v___x_271_);
v___x_273_ = v___x_263_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_k_238_);
lean_ctor_set(v_reuseFailAlloc_277_, 2, v_v_239_);
lean_ctor_set(v_reuseFailAlloc_277_, 3, v_r_257_);
lean_ctor_set(v_reuseFailAlloc_277_, 4, v_r_241_);
v___x_273_ = v_reuseFailAlloc_277_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
lean_object* v___x_275_; 
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 4, v___x_273_);
lean_ctor_set(v___x_251_, 3, v___y_268_);
lean_ctor_set(v___x_251_, 2, v_v_255_);
lean_ctor_set(v___x_251_, 1, v_k_254_);
lean_ctor_set(v___x_251_, 0, v___x_266_);
v___x_275_ = v___x_251_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_266_);
lean_ctor_set(v_reuseFailAlloc_276_, 1, v_k_254_);
lean_ctor_set(v_reuseFailAlloc_276_, 2, v_v_255_);
lean_ctor_set(v_reuseFailAlloc_276_, 3, v___y_268_);
lean_ctor_set(v_reuseFailAlloc_276_, 4, v___x_273_);
v___x_275_ = v_reuseFailAlloc_276_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
return v___x_275_;
}
}
}
v___jp_278_:
{
lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_280_ = lean_nat_add(v___x_265_, v___y_279_);
lean_dec(v___y_279_);
lean_dec(v___x_265_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v_l_256_);
lean_ctor_set(v___x_100_, 0, v___x_280_);
v___x_282_ = v___x_100_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_286_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_286_, 3, v_l_97_);
lean_ctor_set(v_reuseFailAlloc_286_, 4, v_l_256_);
v___x_282_ = v_reuseFailAlloc_286_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
lean_object* v___x_283_; 
v___x_283_ = lean_nat_add(v___x_235_, v_size_258_);
if (!lean_is_scalar(v_r_257_))
{
lean_object* v_size_284_; 
v_size_284_ = lean_ctor_get(v_r_257_, 0);
lean_inc(v_size_284_);
v___y_268_ = v___x_282_;
v___y_269_ = v___x_283_;
v___y_270_ = v_size_284_;
goto v___jp_267_;
}
else
{
lean_object* v___x_285_; 
v___x_285_ = lean_unsigned_to_nat(0u);
v___y_268_ = v___x_282_;
v___y_269_ = v___x_283_;
v___y_270_ = v___x_285_;
goto v___jp_267_;
}
}
}
}
}
else
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_299_; 
v___x_295_ = lean_nat_add(v___x_235_, v_size_236_);
v___x_296_ = lean_nat_add(v___x_295_, v_size_237_);
lean_dec(v_size_237_);
v___x_297_ = lean_nat_add(v___x_295_, v_size_253_);
lean_dec(v___x_295_);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 4, v_l_240_);
lean_ctor_set(v___x_251_, 3, v_l_97_);
lean_ctor_set(v___x_251_, 2, v_v_96_);
lean_ctor_set(v___x_251_, 1, v_k_95_);
lean_ctor_set(v___x_251_, 0, v___x_297_);
v___x_299_ = v___x_251_;
goto v_reusejp_298_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_297_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_303_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_303_, 3, v_l_97_);
lean_ctor_set(v_reuseFailAlloc_303_, 4, v_l_240_);
v___x_299_ = v_reuseFailAlloc_303_;
goto v_reusejp_298_;
}
v_reusejp_298_:
{
lean_object* v___x_301_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v_r_241_);
lean_ctor_set(v___x_100_, 3, v___x_299_);
lean_ctor_set(v___x_100_, 2, v_v_239_);
lean_ctor_set(v___x_100_, 1, v_k_238_);
lean_ctor_set(v___x_100_, 0, v___x_296_);
v___x_301_ = v___x_100_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_296_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_k_238_);
lean_ctor_set(v_reuseFailAlloc_302_, 2, v_v_239_);
lean_ctor_set(v_reuseFailAlloc_302_, 3, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_302_, 4, v_r_241_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
return v___x_301_;
}
}
}
}
}
}
else
{
lean_object* v_l_310_; 
v_l_310_ = lean_ctor_get(v_impl_234_, 3);
lean_inc(v_l_310_);
if (!lean_is_scalar(v_l_310_))
{
lean_object* v_r_311_; lean_object* v_k_312_; lean_object* v_v_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_336_; 
v_r_311_ = lean_ctor_get(v_impl_234_, 4);
v_k_312_ = lean_ctor_get(v_impl_234_, 1);
v_v_313_ = lean_ctor_get(v_impl_234_, 2);
v_isSharedCheck_336_ = !lean_is_exclusive(v_impl_234_);
if (v_isSharedCheck_336_ == 0)
{
lean_object* v_unused_337_; lean_object* v_unused_338_; 
v_unused_337_ = lean_ctor_get(v_impl_234_, 3);
lean_dec(v_unused_337_);
v_unused_338_ = lean_ctor_get(v_impl_234_, 0);
lean_dec(v_unused_338_);
v___x_315_ = v_impl_234_;
v_isShared_316_ = v_isSharedCheck_336_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_r_311_);
lean_inc(v_v_313_);
lean_inc(v_k_312_);
lean_dec(v_impl_234_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_336_;
goto v_resetjp_314_;
}
v_resetjp_314_:
{
lean_object* v_k_317_; lean_object* v_v_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_332_; 
v_k_317_ = lean_ctor_get(v_l_310_, 1);
v_v_318_ = lean_ctor_get(v_l_310_, 2);
v_isSharedCheck_332_ = !lean_is_exclusive(v_l_310_);
if (v_isSharedCheck_332_ == 0)
{
lean_object* v_unused_333_; lean_object* v_unused_334_; lean_object* v_unused_335_; 
v_unused_333_ = lean_ctor_get(v_l_310_, 4);
lean_dec(v_unused_333_);
v_unused_334_ = lean_ctor_get(v_l_310_, 3);
lean_dec(v_unused_334_);
v_unused_335_ = lean_ctor_get(v_l_310_, 0);
lean_dec(v_unused_335_);
v___x_320_ = v_l_310_;
v_isShared_321_ = v_isSharedCheck_332_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_v_318_);
lean_inc(v_k_317_);
lean_dec(v_l_310_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_332_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_322_; lean_object* v___x_324_; 
v___x_322_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_311_, 2);
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 4, v_r_311_);
lean_ctor_set(v___x_320_, 3, v_r_311_);
lean_ctor_set(v___x_320_, 2, v_v_96_);
lean_ctor_set(v___x_320_, 1, v_k_95_);
lean_ctor_set(v___x_320_, 0, v___x_235_);
v___x_324_ = v___x_320_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_331_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_331_, 3, v_r_311_);
lean_ctor_set(v_reuseFailAlloc_331_, 4, v_r_311_);
v___x_324_ = v_reuseFailAlloc_331_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
lean_object* v___x_326_; 
lean_inc(v_r_311_);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 3, v_r_311_);
lean_ctor_set(v___x_315_, 0, v___x_235_);
v___x_326_ = v___x_315_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_k_312_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_v_313_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v_r_311_);
lean_ctor_set(v_reuseFailAlloc_330_, 4, v_r_311_);
v___x_326_ = v_reuseFailAlloc_330_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_328_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v___x_326_);
lean_ctor_set(v___x_100_, 3, v___x_324_);
lean_ctor_set(v___x_100_, 2, v_v_318_);
lean_ctor_set(v___x_100_, 1, v_k_317_);
lean_ctor_set(v___x_100_, 0, v___x_322_);
v___x_328_ = v___x_100_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_322_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_k_317_);
lean_ctor_set(v_reuseFailAlloc_329_, 2, v_v_318_);
lean_ctor_set(v_reuseFailAlloc_329_, 3, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_329_, 4, v___x_326_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
}
}
else
{
lean_object* v_r_339_; 
v_r_339_ = lean_ctor_get(v_impl_234_, 4);
lean_inc(v_r_339_);
if (!lean_is_scalar(v_r_339_))
{
lean_object* v_k_340_; lean_object* v_v_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_352_; 
v_k_340_ = lean_ctor_get(v_impl_234_, 1);
v_v_341_ = lean_ctor_get(v_impl_234_, 2);
v_isSharedCheck_352_ = !lean_is_exclusive(v_impl_234_);
if (v_isSharedCheck_352_ == 0)
{
lean_object* v_unused_353_; lean_object* v_unused_354_; lean_object* v_unused_355_; 
v_unused_353_ = lean_ctor_get(v_impl_234_, 4);
lean_dec(v_unused_353_);
v_unused_354_ = lean_ctor_get(v_impl_234_, 3);
lean_dec(v_unused_354_);
v_unused_355_ = lean_ctor_get(v_impl_234_, 0);
lean_dec(v_unused_355_);
v___x_343_ = v_impl_234_;
v_isShared_344_ = v_isSharedCheck_352_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_v_341_);
lean_inc(v_k_340_);
lean_dec(v_impl_234_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_352_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v___x_345_; lean_object* v___x_347_; 
v___x_345_ = lean_unsigned_to_nat(3u);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 4, v_l_310_);
lean_ctor_set(v___x_343_, 2, v_v_96_);
lean_ctor_set(v___x_343_, 1, v_k_95_);
lean_ctor_set(v___x_343_, 0, v___x_235_);
v___x_347_ = v___x_343_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_351_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_351_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_351_, 3, v_l_310_);
lean_ctor_set(v_reuseFailAlloc_351_, 4, v_l_310_);
v___x_347_ = v_reuseFailAlloc_351_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_349_; 
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v_r_339_);
lean_ctor_set(v___x_100_, 3, v___x_347_);
lean_ctor_set(v___x_100_, 2, v_v_341_);
lean_ctor_set(v___x_100_, 1, v_k_340_);
lean_ctor_set(v___x_100_, 0, v___x_345_);
v___x_349_ = v___x_100_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_345_);
lean_ctor_set(v_reuseFailAlloc_350_, 1, v_k_340_);
lean_ctor_set(v_reuseFailAlloc_350_, 2, v_v_341_);
lean_ctor_set(v_reuseFailAlloc_350_, 3, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_350_, 4, v_r_339_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
}
else
{
lean_object* v___x_356_; lean_object* v___x_358_; 
v___x_356_ = lean_unsigned_to_nat(2u);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 4, v_impl_234_);
lean_ctor_set(v___x_100_, 3, v_r_339_);
lean_ctor_set(v___x_100_, 0, v___x_356_);
v___x_358_ = v___x_100_;
goto v_reusejp_357_;
}
else
{
lean_object* v_reuseFailAlloc_359_; 
v_reuseFailAlloc_359_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_359_, 0, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_359_, 1, v_k_95_);
lean_ctor_set(v_reuseFailAlloc_359_, 2, v_v_96_);
lean_ctor_set(v_reuseFailAlloc_359_, 3, v_r_339_);
lean_ctor_set(v_reuseFailAlloc_359_, 4, v_impl_234_);
v___x_358_ = v_reuseFailAlloc_359_;
goto v_reusejp_357_;
}
v_reusejp_357_:
{
return v___x_358_;
}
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
lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_361_ = lean_unsigned_to_nat(1u);
v___x_362_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_362_, 0, v___x_361_);
lean_ctor_set(v___x_362_, 1, v_k_91_);
lean_ctor_set(v___x_362_, 2, v_v_92_);
lean_ctor_set(v___x_362_, 3, v_t_93_);
lean_ctor_set(v___x_362_, 4, v_t_93_);
return v___x_362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_insert___redArg(lean_object* v_m_363_, lean_object* v_n_364_, lean_object* v_a_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_364_, v_a_365_, v_m_363_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_insert(lean_object* v_00_u03b1_367_, lean_object* v_m_368_, lean_object* v_n_369_, lean_object* v_a_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_369_, v_a_370_, v_m_368_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0(lean_object* v_00_u03b2_372_, lean_object* v_k_373_, lean_object* v_v_374_, lean_object* v_t_375_, lean_object* v_hl_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_373_, v_v_374_, v_t_375_);
return v___x_377_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object* v_k_378_, lean_object* v_t_379_){
_start:
{
if (!lean_is_scalar(v_t_379_))
{
lean_object* v_k_380_; lean_object* v_l_381_; lean_object* v_r_382_; uint8_t v___x_383_; 
v_k_380_ = lean_ctor_get(v_t_379_, 1);
v_l_381_ = lean_ctor_get(v_t_379_, 3);
v_r_382_ = lean_ctor_get(v_t_379_, 4);
v___x_383_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_378_, v_k_380_);
switch(v___x_383_)
{
case 0:
{
v_t_379_ = v_l_381_;
goto _start;
}
case 1:
{
uint8_t v___x_385_; 
v___x_385_ = 1;
return v___x_385_;
}
case 2:
{
v_t_379_ = v_r_382_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_387_; 
v___x_387_ = 0;
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg___boxed(lean_object* v_k_388_, lean_object* v_t_389_){
_start:
{
uint8_t v_res_390_; lean_object* v_r_391_; 
v_res_390_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_k_388_, v_t_389_);
lean_dec(v_t_389_);
lean_dec(v_k_388_);
v_r_391_ = lean_box(v_res_390_);
return v_r_391_;
}
}
LEAN_EXPORT uint8_t l_Lean_NameMap_contains___redArg(lean_object* v_m_392_, lean_object* v_n_393_){
_start:
{
uint8_t v___x_394_; 
v___x_394_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_n_393_, v_m_392_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_contains___redArg___boxed(lean_object* v_m_395_, lean_object* v_n_396_){
_start:
{
uint8_t v_res_397_; lean_object* v_r_398_; 
v_res_397_ = l_Lean_NameMap_contains___redArg(v_m_395_, v_n_396_);
lean_dec(v_n_396_);
lean_dec(v_m_395_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
LEAN_EXPORT uint8_t l_Lean_NameMap_contains(lean_object* v_00_u03b1_399_, lean_object* v_m_400_, lean_object* v_n_401_){
_start:
{
uint8_t v___x_402_; 
v___x_402_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_n_401_, v_m_400_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_contains___boxed(lean_object* v_00_u03b1_403_, lean_object* v_m_404_, lean_object* v_n_405_){
_start:
{
uint8_t v_res_406_; lean_object* v_r_407_; 
v_res_406_ = l_Lean_NameMap_contains(v_00_u03b1_403_, v_m_404_, v_n_405_);
lean_dec(v_n_405_);
lean_dec(v_m_404_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0(lean_object* v_00_u03b2_408_, lean_object* v_k_409_, lean_object* v_t_410_){
_start:
{
uint8_t v___x_411_; 
v___x_411_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_k_409_, v_t_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___boxed(lean_object* v_00_u03b2_412_, lean_object* v_k_413_, lean_object* v_t_414_){
_start:
{
uint8_t v_res_415_; lean_object* v_r_416_; 
v_res_415_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0(v_00_u03b2_412_, v_k_413_, v_t_414_);
lean_dec(v_t_414_);
lean_dec(v_k_413_);
v_r_416_ = lean_box(v_res_415_);
return v_r_416_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object* v_t_417_, lean_object* v_k_418_){
_start:
{
if (!lean_is_scalar(v_t_417_))
{
lean_object* v_k_419_; lean_object* v_v_420_; lean_object* v_l_421_; lean_object* v_r_422_; uint8_t v___x_423_; 
v_k_419_ = lean_ctor_get(v_t_417_, 1);
v_v_420_ = lean_ctor_get(v_t_417_, 2);
v_l_421_ = lean_ctor_get(v_t_417_, 3);
v_r_422_ = lean_ctor_get(v_t_417_, 4);
v___x_423_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_418_, v_k_419_);
switch(v___x_423_)
{
case 0:
{
v_t_417_ = v_l_421_;
goto _start;
}
case 1:
{
lean_object* v___x_425_; 
lean_inc(v_v_420_);
v___x_425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_425_, 0, v_v_420_);
return v___x_425_;
}
case 2:
{
v_t_417_ = v_r_422_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_427_; 
v___x_427_ = lean_box(0);
return v___x_427_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg___boxed(lean_object* v_t_428_, lean_object* v_k_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_t_428_, v_k_429_);
lean_dec(v_k_429_);
lean_dec(v_t_428_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f___redArg(lean_object* v_m_431_, lean_object* v_n_432_){
_start:
{
lean_object* v___x_433_; 
v___x_433_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_m_431_, v_n_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f___redArg___boxed(lean_object* v_m_434_, lean_object* v_n_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_NameMap_find_x3f___redArg(v_m_434_, v_n_435_);
lean_dec(v_n_435_);
lean_dec(v_m_434_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f(lean_object* v_00_u03b1_437_, lean_object* v_m_438_, lean_object* v_n_439_){
_start:
{
lean_object* v___x_440_; 
v___x_440_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_m_438_, v_n_439_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_find_x3f___boxed(lean_object* v_00_u03b1_441_, lean_object* v_m_442_, lean_object* v_n_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lean_NameMap_find_x3f(v_00_u03b1_441_, v_m_442_, v_n_443_);
lean_dec(v_n_443_);
lean_dec(v_m_442_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0(lean_object* v_00_u03b4_445_, lean_object* v_t_446_, lean_object* v_k_447_){
_start:
{
lean_object* v___x_448_; 
v___x_448_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_t_446_, v_k_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___boxed(lean_object* v_00_u03b4_449_, lean_object* v_t_450_, lean_object* v_k_451_){
_start:
{
lean_object* v_res_452_; 
v_res_452_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0(v_00_u03b4_449_, v_t_450_, v_k_451_);
lean_dec(v_k_451_);
lean_dec(v_t_450_);
return v_res_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName___redArg___lam__0(lean_object* v_e_453_, lean_object* v_s_454_){
_start:
{
lean_object* v_fst_455_; lean_object* v_snd_456_; lean_object* v___x_457_; 
v_fst_455_ = lean_ctor_get(v_e_453_, 0);
lean_inc(v_fst_455_);
v_snd_456_ = lean_ctor_get(v_e_453_, 1);
lean_inc(v_snd_456_);
lean_dec_ref(v_e_453_);
v___x_457_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_fst_455_, v_snd_456_, v_s_454_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName___redArg(){
_start:
{
lean_object* v___f_460_; 
v___f_460_ = ((lean_object*)(l_Lean_NameMap_instInsertProdName___redArg___closed__0));
return v___f_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName___redArg___boxed(lean_object* v___dummy_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_Lean_NameMap_instInsertProdName___redArg();
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instInsertProdName(lean_object* v_00_u03b1_463_){
_start:
{
lean_object* v___f_464_; 
v___f_464_ = ((lean_object*)(l_Lean_NameMap_instInsertProdName___redArg___closed__0));
return v___f_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__0(lean_object* v_f_465_, lean_object* v_a_466_, lean_object* v_b_467_, lean_object* v_c_468_){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_469_, 0, v_a_466_);
lean_ctor_set(v___x_469_, 1, v_b_467_);
v___x_470_ = lean_apply_2(v_f_465_, v___x_469_, v_c_468_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_471_, lean_object* v_____do__lift_472_){
_start:
{
lean_object* v_a_473_; lean_object* v___x_474_; 
v_a_473_ = lean_ctor_get(v_____do__lift_472_, 0);
lean_inc(v_a_473_);
lean_dec_ref(v_____do__lift_472_);
v___x_474_ = lean_apply_2(v_toPure_471_, lean_box(0), v_a_473_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg(lean_object* v_inst_475_, lean_object* v_m_476_, lean_object* v_init_477_, lean_object* v_f_478_){
_start:
{
lean_object* v_toApplicative_479_; lean_object* v_toBind_480_; lean_object* v_toPure_481_; lean_object* v___f_482_; lean_object* v___x_483_; lean_object* v___f_484_; lean_object* v___x_485_; 
v_toApplicative_479_ = lean_ctor_get(v_inst_475_, 0);
v_toBind_480_ = lean_ctor_get(v_inst_475_, 1);
lean_inc(v_toBind_480_);
v_toPure_481_ = lean_ctor_get(v_toApplicative_479_, 1);
lean_inc(v_toPure_481_);
v___f_482_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_482_, 0, v_f_478_);
v___x_483_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_475_, v___f_482_, v_init_477_, v_m_476_);
v___f_484_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_484_, 0, v_toPure_481_);
v___x_485_ = lean_apply_4(v_toBind_480_, lean_box(0), lean_box(0), v___x_483_, v___f_484_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___aux__1(lean_object* v_00_u03b1_486_, lean_object* v_m_487_, lean_object* v_inst_488_, lean_object* v_00_u03b2_489_, lean_object* v_m_490_, lean_object* v_init_491_, lean_object* v_f_492_){
_start:
{
lean_object* v_toApplicative_493_; lean_object* v_toBind_494_; lean_object* v_toPure_495_; lean_object* v___f_496_; lean_object* v___x_497_; lean_object* v___f_498_; lean_object* v___x_499_; 
v_toApplicative_493_ = lean_ctor_get(v_inst_488_, 0);
v_toBind_494_ = lean_ctor_get(v_inst_488_, 1);
lean_inc(v_toBind_494_);
v_toPure_495_ = lean_ctor_get(v_toApplicative_493_, 1);
lean_inc(v_toPure_495_);
v___f_496_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_496_, 0, v_f_492_);
v___x_497_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_488_, v___f_496_, v_init_491_, v_m_490_);
v___f_498_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_498_, 0, v_toPure_495_);
v___x_499_ = lean_apply_4(v_toBind_494_, lean_box(0), lean_box(0), v___x_497_, v___f_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad___redArg(lean_object* v_inst_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_501_, 0, lean_box(0));
lean_closure_set(v___x_501_, 1, lean_box(0));
lean_closure_set(v___x_501_, 2, v_inst_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_instForInProdNameOfMonad(lean_object* v_00_u03b1_502_, lean_object* v_m_503_, lean_object* v_inst_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_505_, 0, lean_box(0));
lean_closure_set(v___x_505_, 1, lean_box(0));
lean_closure_set(v___x_505_, 2, v_inst_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(lean_object* v_f_506_, lean_object* v_t_507_){
_start:
{
if (!lean_is_scalar(v_t_507_))
{
lean_object* v_k_508_; lean_object* v_v_509_; lean_object* v_l_510_; lean_object* v_r_511_; lean_object* v___x_512_; uint8_t v___x_513_; 
v_k_508_ = lean_ctor_get(v_t_507_, 1);
lean_inc_n(v_k_508_, 2);
v_v_509_ = lean_ctor_get(v_t_507_, 2);
lean_inc_n(v_v_509_, 2);
v_l_510_ = lean_ctor_get(v_t_507_, 3);
lean_inc(v_l_510_);
v_r_511_ = lean_ctor_get(v_t_507_, 4);
lean_inc(v_r_511_);
lean_dec_ref_known(v_t_507_, 5);
lean_inc_ref(v_f_506_);
v___x_512_ = lean_apply_2(v_f_506_, v_k_508_, v_v_509_);
v___x_513_ = lean_unbox(v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v_impl_514_; lean_object* v_impl_515_; lean_object* v___x_516_; 
lean_dec(v_v_509_);
lean_dec(v_k_508_);
lean_inc_ref(v_f_506_);
v_impl_514_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v_f_506_, v_l_510_);
v_impl_515_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v_f_506_, v_r_511_);
v___x_516_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_514_, v_impl_515_);
return v___x_516_;
}
else
{
lean_object* v_impl_517_; lean_object* v_impl_518_; lean_object* v___x_519_; 
lean_inc_ref(v_f_506_);
v_impl_517_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v_f_506_, v_l_510_);
v_impl_518_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v_f_506_, v_r_511_);
v___x_519_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_508_, v_v_509_, v_impl_517_, v_impl_518_);
return v___x_519_;
}
}
else
{
lean_dec_ref(v_f_506_);
return v_t_507_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_filter___redArg(lean_object* v_f_520_, lean_object* v_m_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v_f_520_, v_m_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameMap_filter(lean_object* v_00_u03b1_523_, lean_object* v_f_524_, lean_object* v_m_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v_f_524_, v_m_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0(lean_object* v_00_u03b1_527_, lean_object* v_f_528_, lean_object* v_t_529_, lean_object* v_hl_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameMap_filter_spec__0___redArg(v_f_528_, v_t_529_);
return v___x_531_;
}
}
static lean_object* _init_l_Lean_NameSet_empty(void){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = lean_box(1);
return v___x_532_;
}
}
static lean_object* _init_l_Lean_NameSet_instEmptyCollection(void){
_start:
{
lean_object* v___x_533_; 
v___x_533_ = lean_box(1);
return v___x_533_;
}
}
static lean_object* _init_l_Lean_NameSet_instInhabited(void){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = lean_box(1);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_insert(lean_object* v_s_535_, lean_object* v_n_536_){
_start:
{
uint8_t v___x_537_; 
v___x_537_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_n_536_, v_s_535_);
if (v___x_537_ == 0)
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = lean_box(0);
v___x_539_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_n_536_, v___x_538_, v_s_535_);
return v___x_539_;
}
else
{
lean_dec(v_n_536_);
return v_s_535_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_NameSet_contains(lean_object* v_s_540_, lean_object* v_n_541_){
_start:
{
uint8_t v___x_542_; 
v___x_542_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_n_541_, v_s_540_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_contains___boxed(lean_object* v_s_543_, lean_object* v_n_544_){
_start:
{
uint8_t v_res_545_; lean_object* v_r_546_; 
v_res_545_ = l_Lean_NameSet_contains(v_s_543_, v_n_544_);
lean_dec(v_n_544_);
lean_dec(v_s_543_);
v_r_546_ = lean_box(v_res_545_);
return v_r_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instInsertName___lam__0(lean_object* v_n_547_, lean_object* v_s_548_){
_start:
{
lean_object* v___x_549_; 
v___x_549_ = l_Lean_NameSet_insert(v_s_548_, v_n_547_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___aux__1___redArg___lam__0(lean_object* v_f_552_, lean_object* v_a_553_, lean_object* v_b_554_, lean_object* v_c_555_){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = lean_apply_2(v_f_552_, v_a_553_, v_c_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___aux__1___redArg(lean_object* v_inst_557_, lean_object* v_m_558_, lean_object* v_init_559_, lean_object* v_f_560_){
_start:
{
lean_object* v_toApplicative_561_; lean_object* v_toBind_562_; lean_object* v_toPure_563_; lean_object* v___f_564_; lean_object* v___x_565_; lean_object* v___f_566_; lean_object* v___x_567_; 
v_toApplicative_561_ = lean_ctor_get(v_inst_557_, 0);
v_toBind_562_ = lean_ctor_get(v_inst_557_, 1);
lean_inc(v_toBind_562_);
v_toPure_563_ = lean_ctor_get(v_toApplicative_561_, 1);
lean_inc(v_toPure_563_);
v___f_564_ = lean_alloc_closure((void*)(l_Lean_NameSet_instForInNameOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_564_, 0, v_f_560_);
v___x_565_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_557_, v___f_564_, v_init_559_, v_m_558_);
v___f_566_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_566_, 0, v_toPure_563_);
v___x_567_ = lean_apply_4(v_toBind_562_, lean_box(0), lean_box(0), v___x_565_, v___f_566_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___aux__1(lean_object* v_m_568_, lean_object* v_inst_569_, lean_object* v_00_u03b2_570_, lean_object* v_m_571_, lean_object* v_init_572_, lean_object* v_f_573_){
_start:
{
lean_object* v_toApplicative_574_; lean_object* v_toBind_575_; lean_object* v_toPure_576_; lean_object* v___f_577_; lean_object* v___x_578_; lean_object* v___f_579_; lean_object* v___x_580_; 
v_toApplicative_574_ = lean_ctor_get(v_inst_569_, 0);
v_toBind_575_ = lean_ctor_get(v_inst_569_, 1);
lean_inc(v_toBind_575_);
v_toPure_576_ = lean_ctor_get(v_toApplicative_574_, 1);
lean_inc(v_toPure_576_);
v___f_577_ = lean_alloc_closure((void*)(l_Lean_NameSet_instForInNameOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_577_, 0, v_f_573_);
v___x_578_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_569_, v___f_577_, v_init_572_, v_m_571_);
v___f_579_ = lean_alloc_closure((void*)(l_Lean_NameMap_instForInProdNameOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_579_, 0, v_toPure_576_);
v___x_580_ = lean_apply_4(v_toBind_575_, lean_box(0), lean_box(0), v___x_578_, v___f_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad___redArg(lean_object* v_inst_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = lean_alloc_closure((void*)(l_Lean_NameSet_instForInNameOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_582_, 0, lean_box(0));
lean_closure_set(v___x_582_, 1, v_inst_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instForInNameOfMonad(lean_object* v_m_583_, lean_object* v_inst_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = lean_alloc_closure((void*)(l_Lean_NameSet_instForInNameOfMonad___aux__1), 6, 2);
lean_closure_set(v___x_585_, 0, lean_box(0));
lean_closure_set(v___x_585_, 1, v_inst_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameSet_append_spec__0_spec__0(lean_object* v_init_586_, lean_object* v_x_587_){
_start:
{
if (!lean_is_scalar(v_x_587_))
{
lean_object* v_k_588_; lean_object* v_l_589_; lean_object* v_r_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v_k_588_ = lean_ctor_get(v_x_587_, 1);
lean_inc(v_k_588_);
v_l_589_ = lean_ctor_get(v_x_587_, 3);
lean_inc(v_l_589_);
v_r_590_ = lean_ctor_get(v_x_587_, 4);
lean_inc(v_r_590_);
lean_dec_ref_known(v_x_587_, 5);
v___x_591_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameSet_append_spec__0_spec__0(v_init_586_, v_l_589_);
v___x_592_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_k_588_, v___x_591_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; lean_object* v___x_594_; 
v___x_593_ = lean_box(0);
v___x_594_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_588_, v___x_593_, v___x_591_);
v_init_586_ = v___x_594_;
v_x_587_ = v_r_590_;
goto _start;
}
else
{
lean_dec(v_k_588_);
v_init_586_ = v___x_591_;
v_x_587_ = v_r_590_;
goto _start;
}
}
else
{
return v_init_586_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_append(lean_object* v_s_597_, lean_object* v_t_598_){
_start:
{
lean_object* v___x_599_; 
v___x_599_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameSet_append_spec__0_spec__0(v_s_597_, v_t_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameSet_append_spec__0(lean_object* v_init_600_, lean_object* v_t_601_){
_start:
{
lean_object* v___x_602_; 
v___x_602_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_NameSet_append_spec__0_spec__0(v_init_600_, v_t_601_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instSingletonName___lam__0(lean_object* v_n_605_){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = lean_box(1);
v___x_607_ = l_Lean_NameSet_insert(v___x_606_, v_n_605_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instInter___lam__0(lean_object* v_t_611_, lean_object* v_c_612_, lean_object* v_a_613_, lean_object* v_x_614_){
_start:
{
uint8_t v___x_615_; 
v___x_615_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_a_613_, v_t_611_);
if (v___x_615_ == 0)
{
lean_dec(v_a_613_);
return v_c_612_;
}
else
{
lean_object* v___x_616_; 
v___x_616_ = l_Lean_NameSet_insert(v_c_612_, v_a_613_);
return v___x_616_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instInter___lam__0___boxed(lean_object* v_t_617_, lean_object* v_c_618_, lean_object* v_a_619_, lean_object* v_x_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Lean_NameSet_instInter___lam__0(v_t_617_, v_c_618_, v_a_619_, v_x_620_);
lean_dec(v_t_617_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instInter___lam__1(lean_object* v_s_622_, lean_object* v_t_623_){
_start:
{
lean_object* v___f_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
v___f_624_ = lean_alloc_closure((void*)(l_Lean_NameSet_instInter___lam__0___boxed), 4, 1);
lean_closure_set(v___f_624_, 0, v_t_623_);
v___x_625_ = lean_box(1);
v___x_626_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_624_, v___x_625_, v_s_622_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instSDiff___lam__0(lean_object* v___x_629_, lean_object* v_c_630_, lean_object* v_a_631_, lean_object* v_x_632_){
_start:
{
lean_object* v___x_633_; 
v___x_633_ = l_Std_DTreeMap_Internal_Impl_erase___redArg(v___x_629_, v_a_631_, v_c_630_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_instSDiff___lam__1(lean_object* v_s_637_, lean_object* v_t_638_){
_start:
{
lean_object* v___f_639_; lean_object* v___x_640_; 
v___f_639_ = ((lean_object*)(l_Lean_NameSet_instSDiff___lam__1___closed__1));
v___x_640_ = l_Std_DTreeMap_Internal_Impl_foldl___redArg(v___f_639_, v_s_637_, v_t_638_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(lean_object* v_f_643_, lean_object* v_t_644_){
_start:
{
if (!lean_is_scalar(v_t_644_))
{
lean_object* v_k_645_; lean_object* v_v_646_; lean_object* v_l_647_; lean_object* v_r_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v_k_645_ = lean_ctor_get(v_t_644_, 1);
lean_inc_n(v_k_645_, 2);
v_v_646_ = lean_ctor_get(v_t_644_, 2);
lean_inc(v_v_646_);
v_l_647_ = lean_ctor_get(v_t_644_, 3);
lean_inc(v_l_647_);
v_r_648_ = lean_ctor_get(v_t_644_, 4);
lean_inc(v_r_648_);
lean_dec_ref_known(v_t_644_, 5);
lean_inc_ref(v_f_643_);
v___x_649_ = lean_apply_1(v_f_643_, v_k_645_);
v___x_650_ = lean_unbox(v___x_649_);
if (v___x_650_ == 0)
{
lean_object* v_impl_651_; lean_object* v_impl_652_; lean_object* v___x_653_; 
lean_dec(v_v_646_);
lean_dec(v_k_645_);
lean_inc_ref(v_f_643_);
v_impl_651_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(v_f_643_, v_l_647_);
v_impl_652_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(v_f_643_, v_r_648_);
v___x_653_ = l_Std_DTreeMap_Internal_Impl_link2___redArg(v_impl_651_, v_impl_652_);
return v___x_653_;
}
else
{
lean_object* v_impl_654_; lean_object* v_impl_655_; lean_object* v___x_656_; 
lean_inc_ref(v_f_643_);
v_impl_654_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(v_f_643_, v_l_647_);
v_impl_655_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(v_f_643_, v_r_648_);
v___x_656_ = l_Std_DTreeMap_Internal_Impl_link___redArg(v_k_645_, v_v_646_, v_impl_654_, v_impl_655_);
return v___x_656_;
}
}
else
{
lean_dec_ref(v_f_643_);
return v_t_644_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_filter(lean_object* v_f_657_, lean_object* v_s_658_){
_start:
{
lean_object* v___x_659_; 
v___x_659_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(v_f_657_, v_s_658_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0(lean_object* v_f_660_, lean_object* v_t_661_, lean_object* v_hl_662_){
_start:
{
lean_object* v___x_663_; 
v___x_663_ = l_Std_DTreeMap_Internal_Impl_filter___at___00Lean_NameSet_filter_spec__0___redArg(v_f_660_, v_t_661_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_ofList(lean_object* v_l_664_){
_start:
{
lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_665_ = ((lean_object*)(l_Lean_NameSet_instSDiff___lam__1___closed__0));
v___x_666_ = l_Std_TreeSet_ofList___redArg(v_l_664_, v___x_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_ofList___boxed(lean_object* v_l_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Lean_NameSet_ofList(v_l_667_);
lean_dec(v_l_667_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_ofArray(lean_object* v_l_669_){
_start:
{
lean_object* v___x_670_; lean_object* v___x_671_; 
v___x_670_ = ((lean_object*)(l_Lean_NameSet_instSDiff___lam__1___closed__0));
v___x_671_ = l_Std_TreeSet_ofArray___redArg(v_l_669_, v___x_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSet_ofArray___boxed(lean_object* v_l_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lean_NameSet_ofArray(v_l_672_);
lean_dec_ref(v_l_672_);
return v_res_673_;
}
}
static lean_object* _init_l_Lean_NameSSet_empty___closed__0(void){
_start:
{
lean_object* v___x_674_; 
v___x_674_ = l_Lean_SMap_empty___redArg();
return v___x_674_;
}
}
static lean_object* _init_l_Lean_NameSSet_empty(void){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = lean_obj_once(&l_Lean_NameSSet_empty___closed__0, &l_Lean_NameSSet_empty___closed__0_once, _init_l_Lean_NameSSet_empty___closed__0);
return v___x_675_;
}
}
static lean_object* _init_l_Lean_NameSSet_instEmptyCollection(void){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = lean_obj_once(&l_Lean_NameSSet_empty___closed__0, &l_Lean_NameSSet_empty___closed__0_once, _init_l_Lean_NameSSet_empty___closed__0);
return v___x_676_;
}
}
static lean_object* _init_l_Lean_NameSSet_instInhabited(void){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = lean_obj_once(&l_Lean_NameSSet_empty___closed__0, &l_Lean_NameSSet_empty___closed__0_once, _init_l_Lean_NameSSet_empty___closed__0);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSSet_insert(lean_object* v_s_680_, lean_object* v_n_681_){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_682_ = ((lean_object*)(l_Lean_NameSSet_insert___closed__0));
v___x_683_ = ((lean_object*)(l_Lean_NameSSet_insert___closed__1));
v___x_684_ = lean_box(0);
v___x_685_ = l_Lean_SMap_insert___redArg(v___x_682_, v___x_683_, v_s_680_, v_n_681_, v___x_684_);
return v___x_685_;
}
}
LEAN_EXPORT uint8_t l_Lean_NameSSet_contains(lean_object* v_s_686_, lean_object* v_n_687_){
_start:
{
lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_688_ = ((lean_object*)(l_Lean_NameSSet_insert___closed__0));
v___x_689_ = ((lean_object*)(l_Lean_NameSSet_insert___closed__1));
v___x_690_ = l_Lean_SMap_contains___redArg(v___x_688_, v___x_689_, v_s_686_, v_n_687_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameSSet_contains___boxed(lean_object* v_s_691_, lean_object* v_n_692_){
_start:
{
uint8_t v_res_693_; lean_object* v_r_694_; 
v_res_693_ = l_Lean_NameSSet_contains(v_s_691_, v_n_692_);
v_r_694_ = lean_box(v_res_693_);
return v_r_694_;
}
}
static lean_object* _init_l_Lean_NameHashSet_empty___closed__0(void){
_start:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_695_ = lean_box(0);
v___x_696_ = lean_unsigned_to_nat(16u);
v___x_697_ = lean_mk_array(v___x_696_, v___x_695_);
return v___x_697_;
}
}
static lean_object* _init_l_Lean_NameHashSet_empty___closed__1(void){
_start:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_698_ = lean_obj_once(&l_Lean_NameHashSet_empty___closed__0, &l_Lean_NameHashSet_empty___closed__0_once, _init_l_Lean_NameHashSet_empty___closed__0);
v___x_699_ = lean_unsigned_to_nat(0u);
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v___x_699_);
lean_ctor_set(v___x_700_, 1, v___x_698_);
return v___x_700_;
}
}
static lean_object* _init_l_Lean_NameHashSet_empty(void){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = lean_obj_once(&l_Lean_NameHashSet_empty___closed__1, &l_Lean_NameHashSet_empty___closed__1_once, _init_l_Lean_NameHashSet_empty___closed__1);
return v___x_701_;
}
}
static lean_object* _init_l_Lean_NameHashSet_instEmptyCollection(void){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = lean_obj_once(&l_Lean_NameHashSet_empty___closed__1, &l_Lean_NameHashSet_empty___closed__1_once, _init_l_Lean_NameHashSet_empty___closed__1);
return v___x_702_;
}
}
static lean_object* _init_l_Lean_NameHashSet_instInhabited(void){
_start:
{
lean_object* v___x_703_; 
v___x_703_ = lean_obj_once(&l_Lean_NameHashSet_empty___closed__1, &l_Lean_NameHashSet_empty___closed__1_once, _init_l_Lean_NameHashSet_empty___closed__1);
return v___x_703_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg(lean_object* v_a_704_, lean_object* v_x_705_){
_start:
{
if (!lean_is_scalar(v_x_705_))
{
lean_object* v_key_707_; lean_object* v_tail_708_; uint8_t v___x_709_; 
v_key_707_ = lean_ctor_get(v_x_705_, 0);
v_tail_708_ = lean_ctor_get(v_x_705_, 2);
v___x_709_ = lean_name_eq(v_key_707_, v_a_704_);
if (v___x_709_ == 0)
{
v_x_705_ = v_tail_708_;
goto _start;
}
else
{
return v___x_709_;
}
}
else
{
uint8_t v___x_706_; 
v___x_706_ = 0;
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_711_, lean_object* v_x_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg(v_a_711_, v_x_712_);
lean_dec(v_x_712_);
lean_dec(v_a_711_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_715_, lean_object* v_x_716_){
_start:
{
if (!lean_is_scalar(v_x_716_))
{
lean_object* v_key_717_; lean_object* v_value_718_; lean_object* v_tail_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_745_; 
v_key_717_ = lean_ctor_get(v_x_716_, 0);
v_value_718_ = lean_ctor_get(v_x_716_, 1);
v_tail_719_ = lean_ctor_get(v_x_716_, 2);
v_isSharedCheck_745_ = !lean_is_exclusive(v_x_716_);
if (v_isSharedCheck_745_ == 0)
{
v___x_721_ = v_x_716_;
v_isShared_722_ = v_isSharedCheck_745_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_tail_719_);
lean_inc(v_value_718_);
lean_inc(v_key_717_);
lean_dec(v_x_716_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_745_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v___x_723_; uint64_t v___y_725_; 
v___x_723_ = lean_array_get_size(v_x_715_);
if (lean_obj_tag(v_key_717_) == 0)
{
uint64_t v___x_743_; 
v___x_743_ = 1723ULL;
v___y_725_ = v___x_743_;
goto v___jp_724_;
}
else
{
uint64_t v_hash_744_; 
v_hash_744_ = lean_ctor_get_uint64(v_key_717_, sizeof(void*)*2);
v___y_725_ = v_hash_744_;
goto v___jp_724_;
}
v___jp_724_:
{
uint64_t v___x_726_; uint64_t v___x_727_; uint64_t v_fold_728_; uint64_t v___x_729_; uint64_t v___x_730_; uint64_t v___x_731_; size_t v___x_732_; size_t v___x_733_; size_t v___x_734_; size_t v___x_735_; size_t v___x_736_; lean_object* v___x_737_; lean_object* v___x_739_; 
v___x_726_ = 32ULL;
v___x_727_ = lean_uint64_shift_right(v___y_725_, v___x_726_);
v_fold_728_ = lean_uint64_xor(v___y_725_, v___x_727_);
v___x_729_ = 16ULL;
v___x_730_ = lean_uint64_shift_right(v_fold_728_, v___x_729_);
v___x_731_ = lean_uint64_xor(v_fold_728_, v___x_730_);
v___x_732_ = lean_uint64_to_usize(v___x_731_);
v___x_733_ = lean_usize_of_nat(v___x_723_);
v___x_734_ = ((size_t)1ULL);
v___x_735_ = lean_usize_sub(v___x_733_, v___x_734_);
v___x_736_ = lean_usize_land(v___x_732_, v___x_735_);
v___x_737_ = lean_array_uget_borrowed(v_x_715_, v___x_736_);
lean_inc(v___x_737_);
if (v_isShared_722_ == 0)
{
lean_ctor_set(v___x_721_, 2, v___x_737_);
v___x_739_ = v___x_721_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_key_717_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_value_718_);
lean_ctor_set(v_reuseFailAlloc_742_, 2, v___x_737_);
v___x_739_ = v_reuseFailAlloc_742_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_740_; 
v___x_740_ = lean_array_uset(v_x_715_, v___x_736_, v___x_739_);
v_x_715_ = v___x_740_;
v_x_716_ = v_tail_719_;
goto _start;
}
}
}
}
else
{
return v_x_715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2___redArg(lean_object* v_i_746_, lean_object* v_source_747_, lean_object* v_target_748_){
_start:
{
lean_object* v___x_749_; uint8_t v___x_750_; 
v___x_749_ = lean_array_get_size(v_source_747_);
v___x_750_ = lean_nat_dec_lt(v_i_746_, v___x_749_);
if (v___x_750_ == 0)
{
lean_dec_ref(v_source_747_);
lean_dec(v_i_746_);
return v_target_748_;
}
else
{
lean_object* v_xs_751_; lean_object* v_es_752_; lean_object* v___x_753_; lean_object* v_source_754_; lean_object* v_target_755_; lean_object* v___x_756_; lean_object* v___x_757_; 
v_xs_751_ = lean_ensure_exclusive_array(v_source_747_);
v_es_752_ = lean_array_fget_borrowed(v_xs_751_, v_i_746_);
v___x_753_ = lean_box(0);
v_source_754_ = lean_array_fset_exclusive_no_dec(v_xs_751_, v_i_746_, v___x_753_);
v_target_755_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2_spec__3___redArg(v_target_748_, v_es_752_);
v___x_756_ = lean_unsigned_to_nat(1u);
v___x_757_ = lean_nat_add(v_i_746_, v___x_756_);
lean_dec(v_i_746_);
v_i_746_ = v___x_757_;
v_source_747_ = v_source_754_;
v_target_748_ = v_target_755_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1___redArg(lean_object* v_data_759_){
_start:
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v_nbuckets_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_760_ = lean_array_get_size(v_data_759_);
v___x_761_ = lean_unsigned_to_nat(2u);
v_nbuckets_762_ = lean_nat_mul(v___x_760_, v___x_761_);
v___x_763_ = lean_unsigned_to_nat(0u);
v___x_764_ = lean_box(0);
v___x_765_ = lean_mk_array(v_nbuckets_762_, v___x_764_);
v___x_766_ = lean_array_propagate_mark(v_data_759_, v___x_765_);
v___x_767_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2___redArg(v___x_763_, v_data_759_, v___x_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0___redArg(lean_object* v_m_768_, lean_object* v_a_769_, lean_object* v_b_770_){
_start:
{
lean_object* v_size_771_; lean_object* v_buckets_772_; lean_object* v___x_773_; uint64_t v___y_775_; 
v_size_771_ = lean_ctor_get(v_m_768_, 0);
v_buckets_772_ = lean_ctor_get(v_m_768_, 1);
v___x_773_ = lean_array_get_size(v_buckets_772_);
if (lean_obj_tag(v_a_769_) == 0)
{
uint64_t v___x_812_; 
v___x_812_ = 1723ULL;
v___y_775_ = v___x_812_;
goto v___jp_774_;
}
else
{
uint64_t v_hash_813_; 
v_hash_813_ = lean_ctor_get_uint64(v_a_769_, sizeof(void*)*2);
v___y_775_ = v_hash_813_;
goto v___jp_774_;
}
v___jp_774_:
{
uint64_t v___x_776_; uint64_t v___x_777_; uint64_t v_fold_778_; uint64_t v___x_779_; uint64_t v___x_780_; uint64_t v___x_781_; size_t v___x_782_; size_t v___x_783_; size_t v___x_784_; size_t v___x_785_; size_t v___x_786_; lean_object* v_bkt_787_; uint8_t v___x_788_; 
v___x_776_ = 32ULL;
v___x_777_ = lean_uint64_shift_right(v___y_775_, v___x_776_);
v_fold_778_ = lean_uint64_xor(v___y_775_, v___x_777_);
v___x_779_ = 16ULL;
v___x_780_ = lean_uint64_shift_right(v_fold_778_, v___x_779_);
v___x_781_ = lean_uint64_xor(v_fold_778_, v___x_780_);
v___x_782_ = lean_uint64_to_usize(v___x_781_);
v___x_783_ = lean_usize_of_nat(v___x_773_);
v___x_784_ = ((size_t)1ULL);
v___x_785_ = lean_usize_sub(v___x_783_, v___x_784_);
v___x_786_ = lean_usize_land(v___x_782_, v___x_785_);
v_bkt_787_ = lean_array_uget_borrowed(v_buckets_772_, v___x_786_);
v___x_788_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg(v_a_769_, v_bkt_787_);
if (v___x_788_ == 0)
{
lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_809_; 
lean_inc_ref(v_buckets_772_);
lean_inc(v_size_771_);
v_isSharedCheck_809_ = !lean_is_exclusive(v_m_768_);
if (v_isSharedCheck_809_ == 0)
{
lean_object* v_unused_810_; lean_object* v_unused_811_; 
v_unused_810_ = lean_ctor_get(v_m_768_, 1);
lean_dec(v_unused_810_);
v_unused_811_ = lean_ctor_get(v_m_768_, 0);
lean_dec(v_unused_811_);
v___x_790_ = v_m_768_;
v_isShared_791_ = v_isSharedCheck_809_;
goto v_resetjp_789_;
}
else
{
lean_dec(v_m_768_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_809_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v_size_x27_793_; lean_object* v___x_794_; lean_object* v_buckets_x27_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; 
v___x_792_ = lean_unsigned_to_nat(1u);
v_size_x27_793_ = lean_nat_add(v_size_771_, v___x_792_);
lean_dec(v_size_771_);
lean_inc(v_bkt_787_);
v___x_794_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_794_, 0, v_a_769_);
lean_ctor_set(v___x_794_, 1, v_b_770_);
lean_ctor_set(v___x_794_, 2, v_bkt_787_);
v_buckets_x27_795_ = lean_array_uset(v_buckets_772_, v___x_786_, v___x_794_);
v___x_796_ = lean_unsigned_to_nat(4u);
v___x_797_ = lean_nat_mul(v_size_x27_793_, v___x_796_);
v___x_798_ = lean_unsigned_to_nat(3u);
v___x_799_ = lean_nat_div(v___x_797_, v___x_798_);
lean_dec(v___x_797_);
v___x_800_ = lean_array_get_size(v_buckets_x27_795_);
v___x_801_ = lean_nat_dec_le(v___x_799_, v___x_800_);
lean_dec(v___x_799_);
if (v___x_801_ == 0)
{
lean_object* v_val_802_; lean_object* v___x_804_; 
v_val_802_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1___redArg(v_buckets_x27_795_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 1, v_val_802_);
lean_ctor_set(v___x_790_, 0, v_size_x27_793_);
v___x_804_ = v___x_790_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_size_x27_793_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_val_802_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
return v___x_804_;
}
}
else
{
lean_object* v___x_807_; 
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 1, v_buckets_x27_795_);
lean_ctor_set(v___x_790_, 0, v_size_x27_793_);
v___x_807_ = v___x_790_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v_size_x27_793_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_buckets_x27_795_);
v___x_807_ = v_reuseFailAlloc_808_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
return v___x_807_;
}
}
}
}
else
{
lean_dec(v_b_770_);
lean_dec(v_a_769_);
return v_m_768_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameHashSet_insert(lean_object* v_s_814_, lean_object* v_n_815_){
_start:
{
lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_816_ = lean_box(0);
v___x_817_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0___redArg(v_s_814_, v_n_815_, v___x_816_);
return v___x_817_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0(lean_object* v_00_u03b2_818_, lean_object* v_m_819_, lean_object* v_a_820_, lean_object* v_b_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0___redArg(v_m_819_, v_a_820_, v_b_821_);
return v___x_822_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0(lean_object* v_00_u03b2_823_, lean_object* v_a_824_, lean_object* v_x_825_){
_start:
{
uint8_t v___x_826_; 
v___x_826_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg(v_a_824_, v_x_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_827_, lean_object* v_a_828_, lean_object* v_x_829_){
_start:
{
uint8_t v_res_830_; lean_object* v_r_831_; 
v_res_830_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0(v_00_u03b2_827_, v_a_828_, v_x_829_);
lean_dec(v_x_829_);
lean_dec(v_a_828_);
v_r_831_ = lean_box(v_res_830_);
return v_r_831_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1(lean_object* v_00_u03b2_832_, lean_object* v_data_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1___redArg(v_data_833_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_835_, lean_object* v_i_836_, lean_object* v_source_837_, lean_object* v_target_838_){
_start:
{
lean_object* v___x_839_; 
v___x_839_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2___redArg(v_i_836_, v_source_837_, v_target_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_840_, lean_object* v_x_841_, lean_object* v_x_842_){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__1_spec__2_spec__3___redArg(v_x_841_, v_x_842_);
return v___x_843_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___redArg(lean_object* v_m_844_, lean_object* v_a_845_){
_start:
{
lean_object* v_buckets_846_; lean_object* v___x_847_; uint64_t v___y_849_; 
v_buckets_846_ = lean_ctor_get(v_m_844_, 1);
v___x_847_ = lean_array_get_size(v_buckets_846_);
if (lean_obj_tag(v_a_845_) == 0)
{
uint64_t v___x_863_; 
v___x_863_ = 1723ULL;
v___y_849_ = v___x_863_;
goto v___jp_848_;
}
else
{
uint64_t v_hash_864_; 
v_hash_864_ = lean_ctor_get_uint64(v_a_845_, sizeof(void*)*2);
v___y_849_ = v_hash_864_;
goto v___jp_848_;
}
v___jp_848_:
{
uint64_t v___x_850_; uint64_t v___x_851_; uint64_t v_fold_852_; uint64_t v___x_853_; uint64_t v___x_854_; uint64_t v___x_855_; size_t v___x_856_; size_t v___x_857_; size_t v___x_858_; size_t v___x_859_; size_t v___x_860_; lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_850_ = 32ULL;
v___x_851_ = lean_uint64_shift_right(v___y_849_, v___x_850_);
v_fold_852_ = lean_uint64_xor(v___y_849_, v___x_851_);
v___x_853_ = 16ULL;
v___x_854_ = lean_uint64_shift_right(v_fold_852_, v___x_853_);
v___x_855_ = lean_uint64_xor(v_fold_852_, v___x_854_);
v___x_856_ = lean_uint64_to_usize(v___x_855_);
v___x_857_ = lean_usize_of_nat(v___x_847_);
v___x_858_ = ((size_t)1ULL);
v___x_859_ = lean_usize_sub(v___x_857_, v___x_858_);
v___x_860_ = lean_usize_land(v___x_856_, v___x_859_);
v___x_861_ = lean_array_uget_borrowed(v_buckets_846_, v___x_860_);
v___x_862_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_NameHashSet_insert_spec__0_spec__0___redArg(v_a_845_, v___x_861_);
return v___x_862_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___redArg___boxed(lean_object* v_m_865_, lean_object* v_a_866_){
_start:
{
uint8_t v_res_867_; lean_object* v_r_868_; 
v_res_867_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___redArg(v_m_865_, v_a_866_);
lean_dec(v_a_866_);
lean_dec_ref(v_m_865_);
v_r_868_ = lean_box(v_res_867_);
return v_r_868_;
}
}
LEAN_EXPORT uint8_t l_Lean_NameHashSet_contains(lean_object* v_s_869_, lean_object* v_n_870_){
_start:
{
uint8_t v___x_871_; 
v___x_871_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___redArg(v_s_869_, v_n_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_NameHashSet_contains___boxed(lean_object* v_s_872_, lean_object* v_n_873_){
_start:
{
uint8_t v_res_874_; lean_object* v_r_875_; 
v_res_874_ = l_Lean_NameHashSet_contains(v_s_872_, v_n_873_);
lean_dec(v_n_873_);
lean_dec_ref(v_s_872_);
v_r_875_ = lean_box(v_res_874_);
return v_r_875_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0(lean_object* v_00_u03b2_876_, lean_object* v_m_877_, lean_object* v_a_878_){
_start:
{
uint8_t v___x_879_; 
v___x_879_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___redArg(v_m_877_, v_a_878_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0___boxed(lean_object* v_00_u03b2_880_, lean_object* v_m_881_, lean_object* v_a_882_){
_start:
{
uint8_t v_res_883_; lean_object* v_r_884_; 
v_res_883_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_NameHashSet_contains_spec__0(v_00_u03b2_880_, v_m_881_, v_a_882_);
lean_dec(v_a_882_);
lean_dec_ref(v_m_881_);
v_r_884_ = lean_box(v_res_883_);
return v_r_884_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__0(lean_object* v_f_885_, lean_object* v_acc_886_, lean_object* v_a_887_){
_start:
{
if (!lean_is_scalar(v_a_887_))
{
lean_object* v_key_888_; lean_object* v_value_889_; lean_object* v_tail_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_901_; 
v_key_888_ = lean_ctor_get(v_a_887_, 0);
v_value_889_ = lean_ctor_get(v_a_887_, 1);
v_tail_890_ = lean_ctor_get(v_a_887_, 2);
v_isSharedCheck_901_ = !lean_is_exclusive(v_a_887_);
if (v_isSharedCheck_901_ == 0)
{
v___x_892_ = v_a_887_;
v_isShared_893_ = v_isSharedCheck_901_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_tail_890_);
lean_inc(v_value_889_);
lean_inc(v_key_888_);
lean_dec(v_a_887_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_901_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_894_; uint8_t v___x_895_; 
lean_inc_ref(v_f_885_);
lean_inc(v_key_888_);
v___x_894_ = lean_apply_1(v_f_885_, v_key_888_);
v___x_895_ = lean_unbox(v___x_894_);
if (v___x_895_ == 0)
{
lean_del_object(v___x_892_);
lean_dec(v_value_889_);
lean_dec(v_key_888_);
v_a_887_ = v_tail_890_;
goto _start;
}
else
{
lean_object* v___x_898_; 
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 2, v_acc_886_);
v___x_898_ = v___x_892_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_key_888_);
lean_ctor_set(v_reuseFailAlloc_900_, 1, v_value_889_);
lean_ctor_set(v_reuseFailAlloc_900_, 2, v_acc_886_);
v___x_898_ = v_reuseFailAlloc_900_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
v_acc_886_ = v___x_898_;
v_a_887_ = v_tail_890_;
goto _start;
}
}
}
}
else
{
lean_dec_ref(v_f_885_);
return v_acc_886_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__1(lean_object* v_f_902_, size_t v_sz_903_, size_t v_i_904_, lean_object* v_bs_905_){
_start:
{
uint8_t v___x_906_; 
v___x_906_ = lean_usize_dec_lt(v_i_904_, v_sz_903_);
if (v___x_906_ == 0)
{
lean_dec_ref(v_f_902_);
return v_bs_905_;
}
else
{
lean_object* v_v_907_; lean_object* v___x_908_; lean_object* v_bs_x27_909_; lean_object* v___x_910_; lean_object* v___x_911_; size_t v___x_912_; size_t v___x_913_; lean_object* v___x_914_; 
v_v_907_ = lean_array_uget(v_bs_905_, v_i_904_);
v___x_908_ = lean_unsigned_to_nat(0u);
v_bs_x27_909_ = lean_array_uset(v_bs_905_, v_i_904_, v___x_908_);
v___x_910_ = lean_box(0);
lean_inc_ref(v_f_902_);
v___x_911_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_filter_go___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__0(v_f_902_, v___x_910_, v_v_907_);
v___x_912_ = ((size_t)1ULL);
v___x_913_ = lean_usize_add(v_i_904_, v___x_912_);
v___x_914_ = lean_array_uset(v_bs_x27_909_, v_i_904_, v___x_911_);
v_i_904_ = v___x_913_;
v_bs_905_ = v___x_914_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__1___boxed(lean_object* v_f_916_, lean_object* v_sz_917_, lean_object* v_i_918_, lean_object* v_bs_919_){
_start:
{
size_t v_sz_boxed_920_; size_t v_i_boxed_921_; lean_object* v_res_922_; 
v_sz_boxed_920_ = lean_unbox_usize(v_sz_917_);
lean_dec(v_sz_917_);
v_i_boxed_921_ = lean_unbox_usize(v_i_918_);
lean_dec(v_i_918_);
v_res_922_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__1(v_f_916_, v_sz_boxed_920_, v_i_boxed_921_, v_bs_919_);
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__2(lean_object* v_as_923_, size_t v_i_924_, size_t v_stop_925_, lean_object* v_b_926_){
_start:
{
uint8_t v___x_927_; 
v___x_927_ = lean_usize_dec_eq(v_i_924_, v_stop_925_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; size_t v___x_931_; size_t v___x_932_; 
v___x_928_ = lean_array_uget_borrowed(v_as_923_, v_i_924_);
v___x_929_ = l_Std_DHashMap_Internal_AssocList_length___redArg(v___x_928_);
v___x_930_ = lean_nat_add(v_b_926_, v___x_929_);
lean_dec(v___x_929_);
lean_dec(v_b_926_);
v___x_931_ = ((size_t)1ULL);
v___x_932_ = lean_usize_add(v_i_924_, v___x_931_);
v_i_924_ = v___x_932_;
v_b_926_ = v___x_930_;
goto _start;
}
else
{
return v_b_926_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__2___boxed(lean_object* v_as_934_, lean_object* v_i_935_, lean_object* v_stop_936_, lean_object* v_b_937_){
_start:
{
size_t v_i_boxed_938_; size_t v_stop_boxed_939_; lean_object* v_res_940_; 
v_i_boxed_938_ = lean_unbox_usize(v_i_935_);
lean_dec(v_i_935_);
v_stop_boxed_939_ = lean_unbox_usize(v_stop_936_);
lean_dec(v_stop_936_);
v_res_940_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__2(v_as_934_, v_i_boxed_938_, v_stop_boxed_939_, v_b_937_);
lean_dec_ref(v_as_934_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0(lean_object* v_f_941_, lean_object* v_m_942_){
_start:
{
lean_object* v_buckets_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_961_; 
v_buckets_943_ = lean_ctor_get(v_m_942_, 1);
v_isSharedCheck_961_ = !lean_is_exclusive(v_m_942_);
if (v_isSharedCheck_961_ == 0)
{
lean_object* v_unused_962_; 
v_unused_962_ = lean_ctor_get(v_m_942_, 0);
lean_dec(v_unused_962_);
v___x_945_ = v_m_942_;
v_isShared_946_ = v_isSharedCheck_961_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_buckets_943_);
lean_dec(v_m_942_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_961_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
size_t v_sz_947_; size_t v___x_948_; lean_object* v_newBuckets_949_; lean_object* v___x_950_; lean_object* v___x_951_; uint8_t v___x_952_; 
v_sz_947_ = lean_array_size(v_buckets_943_);
v___x_948_ = ((size_t)0ULL);
v_newBuckets_949_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__1(v_f_941_, v_sz_947_, v___x_948_, v_buckets_943_);
v___x_950_ = lean_unsigned_to_nat(0u);
v___x_951_ = lean_array_get_size(v_newBuckets_949_);
v___x_952_ = lean_nat_dec_lt(v___x_950_, v___x_951_);
if (v___x_952_ == 0)
{
lean_object* v___x_954_; 
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 1, v_newBuckets_949_);
lean_ctor_set(v___x_945_, 0, v___x_950_);
v___x_954_ = v___x_945_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_950_);
lean_ctor_set(v_reuseFailAlloc_955_, 1, v_newBuckets_949_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
else
{
size_t v___x_956_; lean_object* v___x_957_; lean_object* v___x_959_; 
v___x_956_ = lean_usize_of_nat(v___x_951_);
v___x_957_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0_spec__2(v_newBuckets_949_, v___x_948_, v___x_956_, v___x_950_);
if (v_isShared_946_ == 0)
{
lean_ctor_set(v___x_945_, 1, v_newBuckets_949_);
lean_ctor_set(v___x_945_, 0, v___x_957_);
v___x_959_ = v___x_945_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v___x_957_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v_newBuckets_949_);
v___x_959_ = v_reuseFailAlloc_960_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
return v___x_959_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_NameHashSet_filter(lean_object* v_f_963_, lean_object* v_s_964_){
_start:
{
lean_object* v___x_965_; 
v___x_965_ = l_Std_DHashMap_Internal_Raw_u2080_filter___at___00Lean_NameHashSet_filter_spec__0(v_f_963_, v_s_964_);
return v___x_965_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_MacroScopesView_isPrefixOf_spec__0(lean_object* v_x_966_, lean_object* v_x_967_){
_start:
{
if (!lean_is_scalar(v_x_966_))
{
if (!lean_is_scalar(v_x_967_))
{
lean_object* v_head_971_; lean_object* v_tail_972_; lean_object* v_head_973_; lean_object* v_tail_974_; uint8_t v___x_975_; 
v_head_971_ = lean_ctor_get(v_x_966_, 0);
v_tail_972_ = lean_ctor_get(v_x_966_, 1);
v_head_973_ = lean_ctor_get(v_x_967_, 0);
v_tail_974_ = lean_ctor_get(v_x_967_, 1);
v___x_975_ = lean_nat_dec_eq(v_head_971_, v_head_973_);
if (v___x_975_ == 0)
{
return v___x_975_;
}
else
{
v_x_966_ = v_tail_972_;
v_x_967_ = v_tail_974_;
goto _start;
}
}
else
{
uint8_t v___x_970_; 
v___x_970_ = 0;
return v___x_970_;
}
}
else
{
if (!lean_is_scalar(v_x_967_))
{
uint8_t v___x_969_; 
v___x_969_ = 0;
return v___x_969_;
}
else
{
uint8_t v___x_968_; 
v___x_968_ = 1;
return v___x_968_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_MacroScopesView_isPrefixOf_spec__0___boxed(lean_object* v_x_977_, lean_object* v_x_978_){
_start:
{
uint8_t v_res_979_; lean_object* v_r_980_; 
v_res_979_ = l_List_beq___at___00Lean_MacroScopesView_isPrefixOf_spec__0(v_x_977_, v_x_978_);
lean_dec(v_x_978_);
lean_dec(v_x_977_);
v_r_980_ = lean_box(v_res_979_);
return v_r_980_;
}
}
LEAN_EXPORT uint8_t l_Lean_MacroScopesView_isPrefixOf(lean_object* v_v_u2081_981_, lean_object* v_v_u2082_982_){
_start:
{
lean_object* v_name_983_; lean_object* v_imported_984_; lean_object* v_ctx_985_; lean_object* v_scopes_986_; lean_object* v_name_987_; lean_object* v_imported_988_; lean_object* v_ctx_989_; lean_object* v_scopes_990_; uint8_t v___x_991_; 
v_name_983_ = lean_ctor_get(v_v_u2081_981_, 0);
v_imported_984_ = lean_ctor_get(v_v_u2081_981_, 1);
v_ctx_985_ = lean_ctor_get(v_v_u2081_981_, 2);
v_scopes_986_ = lean_ctor_get(v_v_u2081_981_, 3);
v_name_987_ = lean_ctor_get(v_v_u2082_982_, 0);
v_imported_988_ = lean_ctor_get(v_v_u2082_982_, 1);
v_ctx_989_ = lean_ctor_get(v_v_u2082_982_, 2);
v_scopes_990_ = lean_ctor_get(v_v_u2082_982_, 3);
v___x_991_ = l_Lean_Name_isPrefixOf(v_name_983_, v_name_987_);
if (v___x_991_ == 0)
{
return v___x_991_;
}
else
{
uint8_t v___x_992_; 
v___x_992_ = l_List_beq___at___00Lean_MacroScopesView_isPrefixOf_spec__0(v_scopes_986_, v_scopes_990_);
if (v___x_992_ == 0)
{
return v___x_992_;
}
else
{
uint8_t v___x_993_; 
v___x_993_ = lean_name_eq(v_ctx_985_, v_ctx_989_);
if (v___x_993_ == 0)
{
return v___x_993_;
}
else
{
uint8_t v___x_994_; 
v___x_994_ = lean_name_eq(v_imported_984_, v_imported_988_);
return v___x_994_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MacroScopesView_isPrefixOf___boxed(lean_object* v_v_u2081_995_, lean_object* v_v_u2082_996_){
_start:
{
uint8_t v_res_997_; lean_object* v_r_998_; 
v_res_997_ = l_Lean_MacroScopesView_isPrefixOf(v_v_u2081_995_, v_v_u2082_996_);
lean_dec_ref(v_v_u2082_996_);
lean_dec_ref(v_v_u2081_995_);
v_r_998_ = lean_box(v_res_997_);
return v_r_998_;
}
}
LEAN_EXPORT uint8_t l_Lean_MacroScopesView_isSuffixOf(lean_object* v_v_u2081_999_, lean_object* v_v_u2082_1000_){
_start:
{
lean_object* v_name_1001_; lean_object* v_imported_1002_; lean_object* v_ctx_1003_; lean_object* v_scopes_1004_; lean_object* v_name_1005_; lean_object* v_imported_1006_; lean_object* v_ctx_1007_; lean_object* v_scopes_1008_; uint8_t v___x_1009_; 
v_name_1001_ = lean_ctor_get(v_v_u2081_999_, 0);
v_imported_1002_ = lean_ctor_get(v_v_u2081_999_, 1);
v_ctx_1003_ = lean_ctor_get(v_v_u2081_999_, 2);
v_scopes_1004_ = lean_ctor_get(v_v_u2081_999_, 3);
v_name_1005_ = lean_ctor_get(v_v_u2082_1000_, 0);
v_imported_1006_ = lean_ctor_get(v_v_u2082_1000_, 1);
v_ctx_1007_ = lean_ctor_get(v_v_u2082_1000_, 2);
v_scopes_1008_ = lean_ctor_get(v_v_u2082_1000_, 3);
v___x_1009_ = l_Lean_Name_isSuffixOf(v_name_1001_, v_name_1005_);
if (v___x_1009_ == 0)
{
return v___x_1009_;
}
else
{
uint8_t v___x_1010_; 
v___x_1010_ = l_List_beq___at___00Lean_MacroScopesView_isPrefixOf_spec__0(v_scopes_1004_, v_scopes_1008_);
if (v___x_1010_ == 0)
{
return v___x_1010_;
}
else
{
uint8_t v___x_1011_; 
v___x_1011_ = lean_name_eq(v_ctx_1003_, v_ctx_1007_);
if (v___x_1011_ == 0)
{
return v___x_1011_;
}
else
{
uint8_t v___x_1012_; 
v___x_1012_ = lean_name_eq(v_imported_1002_, v_imported_1006_);
return v___x_1012_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MacroScopesView_isSuffixOf___boxed(lean_object* v_v_u2081_1013_, lean_object* v_v_u2082_1014_){
_start:
{
uint8_t v_res_1015_; lean_object* v_r_1016_; 
v_res_1015_ = l_Lean_MacroScopesView_isSuffixOf(v_v_u2081_1013_, v_v_u2082_1014_);
lean_dec_ref(v_v_u2082_1014_);
lean_dec_ref(v_v_u2081_1013_);
v_r_1016_ = lean_box(v_res_1015_);
return v_r_1016_;
}
}
lean_object* runtime_initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_TreeSet_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_SSet(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Name(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_NameMap_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_TreeSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_SSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_NameSet_empty = _init_l_Lean_NameSet_empty();
lean_mark_persistent(l_Lean_NameSet_empty);
l_Lean_NameSet_instEmptyCollection = _init_l_Lean_NameSet_instEmptyCollection();
lean_mark_persistent(l_Lean_NameSet_instEmptyCollection);
l_Lean_NameSet_instInhabited = _init_l_Lean_NameSet_instInhabited();
lean_mark_persistent(l_Lean_NameSet_instInhabited);
l_Lean_NameSSet_empty = _init_l_Lean_NameSSet_empty();
lean_mark_persistent(l_Lean_NameSSet_empty);
l_Lean_NameSSet_instEmptyCollection = _init_l_Lean_NameSSet_instEmptyCollection();
lean_mark_persistent(l_Lean_NameSSet_instEmptyCollection);
l_Lean_NameSSet_instInhabited = _init_l_Lean_NameSSet_instInhabited();
lean_mark_persistent(l_Lean_NameSSet_instInhabited);
l_Lean_NameHashSet_empty = _init_l_Lean_NameHashSet_empty();
lean_mark_persistent(l_Lean_NameHashSet_empty);
l_Lean_NameHashSet_instEmptyCollection = _init_l_Lean_NameHashSet_instEmptyCollection();
lean_mark_persistent(l_Lean_NameHashSet_instEmptyCollection);
l_Lean_NameHashSet_instInhabited = _init_l_Lean_NameHashSet_instInhabited();
lean_mark_persistent(l_Lean_NameHashSet_instInhabited);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_NameMap_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_TreeSet_Basic(uint8_t builtin);
lean_object* initialize_Lean_Data_SSet(uint8_t builtin);
lean_object* initialize_Lean_Data_Name(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_NameMap_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_TreeSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_SSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_NameMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_NameMap_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
