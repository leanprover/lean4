// Lean compiler output
// Module: Lean.Meta.DiscrTree.Basic
// Imports: public import Lean.Meta.DiscrTree.Types public import Lean.CoreM import Init.Data.Range.Polymorphic.Iterators import Init.Omega import Std.Data.HashMap.Basic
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
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Literal_lt(lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lean_Meta_DiscrTree_instBEqKey_beq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Array_binInsertM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Array_binSearchAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_Key_quickCmp___boxed(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_alter_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_ByteArray_quote(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_MessageData_paren(lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint64_t l_Lean_Meta_DiscrTree_Key_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_length(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Format_join(lean_object*);
lean_object* l_List_format___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_mk_thunk(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_annotation_x3f(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAnnotation(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_DiscrTree_Key_hash___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_alterAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_lit___override(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_Name_toExprAux(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_foldl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
static const lean_string_object l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "noindex"};
static const lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 166, 27, 47, 207, 202, 99, 39)}};
static const lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_hasNoindexAnnotation(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_hasNoindexAnnotation___boxed(lean_object*);
static const lean_array_object l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0_value),((lean_object*)&l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie(lean_object*);
static lean_once_cell_t l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabited___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_DiscrTree_instInhabited___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instInhabited___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_DiscrTree_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_empty(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isForced___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isForced___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isForced(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isForced___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedForced___redArg();
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedForced___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedForced(lean_object*);
static const lean_array_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.DiscrTree.Basic"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.Trie.forceSlow"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "merged discrimination tree node is lazy"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_force___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_force(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "DiscrTree"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Key"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "star"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value_aux_3),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(8, 3, 45, 254, 183, 37, 206, 62)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__6;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "other"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__7_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value_aux_3),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(138, 126, 131, 170, 147, 7, 98, 166)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__9;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lit"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__10 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__10_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value_aux_3),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__10_value),LEAN_SCALAR_PTR_LITERAL(202, 151, 84, 78, 164, 133, 51, 209)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__12;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Literal"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__13 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__13_value;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natVal"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__14 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__14_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(39, 22, 220, 12, 129, 114, 43, 97)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(64, 199, 201, 37, 137, 51, 1, 129)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__16;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "strVal"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__17 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__17_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(39, 22, 220, 12, 129, 114, 43, 97)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__17_value),LEAN_SCALAR_PTR_LITERAL(68, 214, 249, 146, 84, 160, 212, 27)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__19;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "byteArrayVal"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__20 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__20_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(39, 22, 220, 12, 129, 114, 43, 97)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(137, 234, 73, 198, 36, 211, 67, 51)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__22;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "fvar"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__23 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__23_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value_aux_3),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(191, 195, 92, 248, 246, 94, 216, 42)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__25;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "FVarId"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__26 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__26_value;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__27 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__27_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__26_value),LEAN_SCALAR_PTR_LITERAL(134, 80, 170, 214, 218, 146, 55, 86)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__27_value),LEAN_SCALAR_PTR_LITERAL(246, 212, 153, 136, 172, 214, 179, 96)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__29;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__30 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__30_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value_aux_3),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__30_value),LEAN_SCALAR_PTR_LITERAL(146, 102, 128, 62, 226, 52, 61, 241)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__32;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "arrow"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__33 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__33_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value_aux_3),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__33_value),LEAN_SCALAR_PTR_LITERAL(89, 115, 112, 17, 35, 166, 93, 117)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__35;
static const lean_string_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__36 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__36_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value_aux_3),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__36_value),LEAN_SCALAR_PTR_LITERAL(96, 241, 3, 72, 213, 31, 49, 170)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__38;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0(lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_instToExprKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_instToExprKey___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(19, 99, 219, 73, 75, 134, 74, 174)}};
static const lean_ctor_object l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value_aux_2),((lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(160, 101, 12, 51, 56, 72, 50, 91)}};
static const lean_object* l_Lean_Meta_DiscrTree_instToExprKey___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToExprKey___closed__1_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___closed__2;
static lean_once_cell_t l_Lean_Meta_DiscrTree_instToExprKey___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_instToExprKey___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToExprKey;
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Key_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instLTKey;
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_instDecidableLtKey(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instDecidableLtKey___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_DiscrTree_Key_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Key_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__1_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Key_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "◾"};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__2_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Key_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__2_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__3 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__3_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Key_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "∀"};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__4 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__4_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Key_format___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__4_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__5 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__5_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Key_format___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__6 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__6_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Key_format___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__6_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Key_format___closed__7 = (const lean_object*)&l_Lean_Meta_DiscrTree_Key_format___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_format(lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_instToFormatKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_Key_format, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_instToFormatKey___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_instToFormatKey___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_DiscrTree_instToFormatKey = (const lean_object*)&l_Lean_Meta_DiscrTree_instToFormatKey___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_WideChildren_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_WideChildren_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_Key_quickCmp___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " => "};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__4;
static lean_once_cell_t l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__3_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "chain "};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__0_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "node"};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__2_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__4_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__5_value;
static const lean_string_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__6_value)}};
static const lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_format(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormatTrie___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormatTrie(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_format___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_DiscrTree_format___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_DiscrTree_format___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_format___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_format___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_format(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormat___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__0_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__2_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__3;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__4 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__4_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__21;
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN___closed__0_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__2;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "<other>"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__3_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__5;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__6;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_keysAsPattern(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_keysAsPattern___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_createNodes___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_createNodes(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__7_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__1_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__8 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__8_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__3_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__4_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__5_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__9 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__9_value),((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_instBEqKey_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_Key_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.insertKeyValueCore"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid key sequence"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValuePersistent___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValuePersistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Meta.DiscrTree.Basic.0.Lean.Meta.DiscrTree.Trie.unfold"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1;
static const lean_array_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__1(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__1;
static const lean_closure_object l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__3, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__3_value;
static const lean_closure_object l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__4, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10_value),((lean_object*)&l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__3_value)} };
static const lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Meta.DiscrTree.getEntriesWithKeys"};
static const lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_mkNoindexAnnotation(lean_object* v_e_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__1));
v___x_6_ = l_Lean_mkAnnotation(v___x_5_, v_e_4_);
return v___x_6_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_hasNoindexAnnotation(lean_object* v_e_7_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = ((lean_object*)(l_Lean_Meta_DiscrTree_mkNoindexAnnotation___closed__1));
v___x_9_ = l_Lean_annotation_x3f(v___x_8_, v_e_7_);
if (!lean_is_scalar(v___x_9_))
{
uint8_t v___x_11_; 
lean_dec_ref_known(v___x_9_, 1);
v___x_11_ = 1;
return v___x_11_;
}
else
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_hasNoindexAnnotation___boxed(lean_object* v_e_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Lean_Meta_DiscrTree_hasNoindexAnnotation(v_e_12_);
lean_dec_ref(v_e_12_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg(){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1));
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___boxed(lean_object* v___dummy_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
return v_res_22_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0(void){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg();
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedTrie(lean_object* v_00_u03b1_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0, &l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0);
return v___x_25_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0(void){
_start:
{
lean_object* v___x_26_; 
v___x_26_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_26_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0);
v___x_28_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_28_, 0, v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabited___redArg(){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1, &l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabited___redArg___boxed(lean_object* v___dummy_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_Meta_DiscrTree_instInhabited___redArg();
return v_res_32_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instInhabited___closed__0(void){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_Meta_DiscrTree_instInhabited___redArg();
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabited(lean_object* v_00_u03b1_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___closed__0, &l_Lean_Meta_DiscrTree_instInhabited___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabited___closed__0);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_empty___redArg(){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1, &l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_empty___redArg___boxed(lean_object* v___dummy_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_Meta_DiscrTree_empty___redArg();
return v_res_39_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_empty___closed__0(void){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_Meta_DiscrTree_empty___redArg();
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_empty(lean_object* v_00_u03b1_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = lean_obj_once(&l_Lean_Meta_DiscrTree_empty___closed__0, &l_Lean_Meta_DiscrTree_empty___closed__0_once, _init_l_Lean_Meta_DiscrTree_empty___closed__0);
return v___x_42_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isForced___redArg(lean_object* v_x_43_){
_start:
{
switch(lean_ptr_tag(v_x_43_))
{
case 2:
{
uint8_t v___x_44_; 
v___x_44_ = 0;
return v___x_44_;
}
case 3:
{
uint8_t v___x_45_; 
v___x_45_ = 0;
return v___x_45_;
}
default: 
{
uint8_t v___x_46_; 
v___x_46_ = 1;
return v___x_46_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isForced___redArg___boxed(lean_object* v_x_47_){
_start:
{
uint8_t v_res_48_; lean_object* v_r_49_; 
v_res_48_ = l_Lean_Meta_DiscrTree_Trie_isForced___redArg(v_x_47_);
lean_dec_ref(v_x_47_);
v_r_49_ = lean_box(v_res_48_);
return v_r_49_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Trie_isForced(lean_object* v_00_u03b1_50_, lean_object* v_x_51_){
_start:
{
switch(lean_ptr_tag(v_x_51_))
{
case 2:
{
uint8_t v___x_52_; 
v___x_52_ = 0;
return v___x_52_;
}
case 3:
{
uint8_t v___x_53_; 
v___x_53_ = 0;
return v___x_53_;
}
default: 
{
uint8_t v___x_54_; 
v___x_54_ = 1;
return v___x_54_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_isForced___boxed(lean_object* v_00_u03b1_55_, lean_object* v_x_56_){
_start:
{
uint8_t v_res_57_; lean_object* v_r_58_; 
v_res_57_ = l_Lean_Meta_DiscrTree_Trie_isForced(v_00_u03b1_55_, v_x_56_);
lean_dec_ref(v_x_56_);
v_r_58_ = lean_box(v_res_57_);
return v_r_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedForced___redArg(){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1));
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedForced___redArg___boxed(lean_object* v___dummy_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_Meta_DiscrTree_instInhabitedForced___redArg();
return v_res_62_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0(void){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_Meta_DiscrTree_instInhabitedForced___redArg();
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instInhabitedForced(lean_object* v_00_u03b1_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0, &l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg(lean_object* v_ks_68_, lean_object* v_i_69_, lean_object* v_v_70_){
_start:
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = lean_array_get_size(v_ks_68_);
v___x_72_ = lean_nat_dec_lt(v_i_69_, v___x_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
lean_dec_ref(v_ks_68_);
v___x_73_ = lean_unsigned_to_nat(1u);
v___x_74_ = lean_mk_empty_array_with_capacity(v___x_73_);
v___x_75_ = lean_array_push(v___x_74_, v_v_70_);
v___x_76_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg___closed__0));
v___x_77_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_75_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
return v___x_77_;
}
else
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_78_ = lean_array_fget(v_ks_68_, v_i_69_);
v___x_79_ = lean_unsigned_to_nat(1u);
v___x_80_ = lean_nat_add(v_i_69_, v___x_79_);
v___x_81_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_81_, 0, v_ks_68_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
lean_ctor_set(v___x_81_, 2, v_v_70_);
v___x_82_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_78_);
lean_ctor_set(v___x_82_, 1, v___x_81_);
return v___x_82_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg___boxed(lean_object* v_ks_83_, lean_object* v_i_84_, lean_object* v_v_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg(v_ks_83_, v_i_84_, v_v_85_);
lean_dec(v_i_84_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix(lean_object* v_00_u03b1_87_, lean_object* v_ks_88_, lean_object* v_i_89_, lean_object* v_v_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg(v_ks_88_, v_i_89_, v_v_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___boxed(lean_object* v_00_u03b1_92_, lean_object* v_ks_93_, lean_object* v_i_94_, lean_object* v_v_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix(v_00_u03b1_92_, v_ks_93_, v_i_94_, v_v_95_);
lean_dec(v_i_94_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow_spec__0___redArg(lean_object* v_msg_97_){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0, &l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabitedForced___closed__0);
v___x_99_ = lean_panic_fn_borrowed(v___x_98_, v_msg_97_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow_spec__0(lean_object* v_00_u03b1_100_, lean_object* v_msg_101_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow_spec__0___redArg(v_msg_101_);
return v___x_102_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__3(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_106_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__2));
v___x_107_ = lean_unsigned_to_nat(11u);
v___x_108_ = lean_unsigned_to_nat(51u);
v___x_109_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__1));
v___x_110_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__0));
v___x_111_ = l_mkPanicMessageWithDecl(v___x_110_, v___x_109_, v___x_108_, v___x_107_, v___x_106_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(lean_object* v_x_112_){
_start:
{
switch(lean_ptr_tag(v_x_112_))
{
case 2:
{
lean_object* v_t_115_; lean_object* v_t_116_; 
v_t_115_ = lean_ctor_get(v_x_112_, 0);
lean_inc_ref(v_t_115_);
lean_dec_ref_known(v_x_112_, 1);
v_t_116_ = lean_thunk_get_own(v_t_115_);
lean_dec_ref(v_t_115_);
switch(lean_obj_tag(v_t_116_))
{
case 2:
{
goto v___jp_117_;
}
case 3:
{
goto v___jp_117_;
}
default: 
{
return v_t_116_;
}
}
v___jp_117_:
{
if (lean_obj_tag(v_t_116_) == 3)
{
lean_object* v_keys_118_; lean_object* v_i_119_; lean_object* v_v_120_; lean_object* v___x_121_; 
v_keys_118_ = lean_ctor_get(v_t_116_, 0);
lean_inc_ref(v_keys_118_);
v_i_119_ = lean_ctor_get(v_t_116_, 1);
lean_inc(v_i_119_);
v_v_120_ = lean_ctor_get(v_t_116_, 2);
lean_inc(v_v_120_);
lean_dec_ref_known(v_t_116_, 3);
v___x_121_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg(v_keys_118_, v_i_119_, v_v_120_);
lean_dec(v_i_119_);
return v___x_121_;
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; 
lean_dec(v_t_116_);
v___x_122_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__3, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__3_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__3);
v___x_123_ = l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow_spec__0___redArg(v___x_122_);
return v___x_123_;
}
}
}
case 3:
{
lean_object* v_keys_124_; lean_object* v_i_125_; lean_object* v_v_126_; lean_object* v___x_127_; 
v_keys_124_ = lean_ctor_get(v_x_112_, 0);
lean_inc_ref(v_keys_124_);
v_i_125_ = lean_ctor_get(v_x_112_, 1);
lean_inc(v_i_125_);
v_v_126_ = lean_ctor_get(v_x_112_, 2);
lean_inc(v_v_126_);
lean_dec_ref_known(v_x_112_, 3);
v___x_127_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg(v_keys_124_, v_i_125_, v_v_126_);
lean_dec(v_i_125_);
return v___x_127_;
}
default: 
{
switch(lean_ptr_tag(v_x_112_))
{
case 2:
{
lean_dec_ref_known(v_x_112_, 1);
goto v___jp_113_;
}
case 3:
{
lean_dec_ref_known(v_x_112_, 3);
goto v___jp_113_;
}
default: 
{
return v_x_112_;
}
}
}
}
v___jp_113_:
{
lean_object* v___x_114_; 
v___x_114_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1));
return v___x_114_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow(lean_object* v_00_u03b1_128_, lean_object* v_x_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_x_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_force___redArg(lean_object* v_t_131_){
_start:
{
switch(lean_ptr_tag(v_t_131_))
{
case 2:
{
lean_object* v___x_132_; 
v___x_132_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_131_);
return v___x_132_;
}
case 3:
{
lean_object* v___x_133_; 
v___x_133_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_131_);
return v___x_133_;
}
default: 
{
return v_t_131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_force(lean_object* v_00_u03b1_134_, lean_object* v_t_135_){
_start:
{
switch(lean_ptr_tag(v_t_135_))
{
case 2:
{
lean_object* v___x_136_; 
v___x_136_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_135_);
return v___x_136_;
}
case 3:
{
lean_object* v___x_137_; 
v___x_137_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_135_);
return v___x_137_;
}
default: 
{
return v_t_135_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__6(void){
_start:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_149_ = lean_box(0);
v___x_150_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__5));
v___x_151_ = l_Lean_mkConst(v___x_150_, v___x_149_);
return v___x_151_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__9(void){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_159_ = lean_box(0);
v___x_160_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__8));
v___x_161_ = l_Lean_mkConst(v___x_160_, v___x_159_);
return v___x_161_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__12(void){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_169_ = lean_box(0);
v___x_170_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__11));
v___x_171_ = l_Lean_mkConst(v___x_170_, v___x_169_);
return v___x_171_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__16(void){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_178_ = lean_box(0);
v___x_179_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__15));
v___x_180_ = l_Lean_mkConst(v___x_179_, v___x_178_);
return v___x_180_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__19(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_186_ = lean_box(0);
v___x_187_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__18));
v___x_188_ = l_Lean_mkConst(v___x_187_, v___x_186_);
return v___x_188_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__22(void){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_194_ = lean_box(0);
v___x_195_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__21));
v___x_196_ = l_Lean_mkConst(v___x_195_, v___x_194_);
return v___x_196_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__25(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = lean_box(0);
v___x_205_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__24));
v___x_206_ = l_Lean_mkConst(v___x_205_, v___x_204_);
return v___x_206_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__29(void){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_213_ = lean_box(0);
v___x_214_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__28));
v___x_215_ = l_Lean_mkConst(v___x_214_, v___x_213_);
return v___x_215_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__32(void){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_223_ = lean_box(0);
v___x_224_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__31));
v___x_225_ = l_Lean_mkConst(v___x_224_, v___x_223_);
return v___x_225_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__35(void){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_233_ = lean_box(0);
v___x_234_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__34));
v___x_235_ = l_Lean_mkConst(v___x_234_, v___x_233_);
return v___x_235_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__38(void){
_start:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_243_ = lean_box(0);
v___x_244_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__37));
v___x_245_ = l_Lean_mkConst(v___x_244_, v___x_243_);
return v___x_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToExprKey___lam__0(lean_object* v_k_246_){
_start:
{
switch(lean_obj_tag(v_k_246_))
{
case 0:
{
lean_object* v___x_247_; 
v___x_247_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__6, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__6_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__6);
return v___x_247_;
}
case 1:
{
lean_object* v___x_248_; 
v___x_248_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__9, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__9_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__9);
return v___x_248_;
}
case 2:
{
lean_object* v_a_249_; lean_object* v___x_250_; 
v_a_249_ = lean_ctor_get(v_k_246_, 0);
lean_inc_ref(v_a_249_);
lean_dec_ref_known(v_k_246_, 1);
v___x_250_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__12, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__12_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__12);
switch(lean_ptr_tag(v_a_249_))
{
case 0:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_251_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__16, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__16_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__16);
v___x_252_ = l_Lean_Expr_lit___override(v_a_249_);
v___x_253_ = l_Lean_Expr_app___override(v___x_251_, v___x_252_);
v___x_254_ = l_Lean_Expr_app___override(v___x_250_, v___x_253_);
return v___x_254_;
}
case 1:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_255_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__19, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__19_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__19);
v___x_256_ = l_Lean_Expr_lit___override(v_a_249_);
v___x_257_ = l_Lean_Expr_app___override(v___x_255_, v___x_256_);
v___x_258_ = l_Lean_Expr_app___override(v___x_250_, v___x_257_);
return v___x_258_;
}
default: 
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_259_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__22, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__22_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__22);
v___x_260_ = l_Lean_Expr_lit___override(v_a_249_);
v___x_261_ = l_Lean_Expr_app___override(v___x_259_, v___x_260_);
v___x_262_ = l_Lean_Expr_app___override(v___x_250_, v___x_261_);
return v___x_262_;
}
}
}
case 3:
{
lean_object* v_a_263_; lean_object* v_a_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v_a_263_ = lean_ctor_get(v_k_246_, 0);
lean_inc(v_a_263_);
v_a_264_ = lean_ctor_get(v_k_246_, 1);
lean_inc(v_a_264_);
lean_dec_ref_known(v_k_246_, 2);
v___x_265_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__25, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__25_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__25);
v___x_266_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__29, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__29_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__29);
v___x_267_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_a_263_);
v___x_268_ = l_Lean_Expr_app___override(v___x_266_, v___x_267_);
v___x_269_ = l_Lean_mkNatLit(v_a_264_);
v___x_270_ = l_Lean_mkAppB(v___x_265_, v___x_268_, v___x_269_);
return v___x_270_;
}
case 4:
{
lean_object* v_a_271_; lean_object* v_a_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v_a_271_ = lean_ctor_get(v_k_246_, 0);
lean_inc(v_a_271_);
v_a_272_ = lean_ctor_get(v_k_246_, 1);
lean_inc(v_a_272_);
lean_dec_ref_known(v_k_246_, 2);
v___x_273_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__32, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__32_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__32);
v___x_274_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_a_271_);
v___x_275_ = l_Lean_mkNatLit(v_a_272_);
v___x_276_ = l_Lean_mkAppB(v___x_273_, v___x_274_, v___x_275_);
return v___x_276_;
}
case 5:
{
lean_object* v___x_277_; 
v___x_277_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__35, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__35_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__35);
return v___x_277_;
}
default: 
{
lean_object* v_a_278_; lean_object* v_a_279_; lean_object* v_a_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v_a_278_ = lean_ctor_get(v_k_246_, 0);
lean_inc(v_a_278_);
v_a_279_ = lean_ctor_get(v_k_246_, 1);
lean_inc(v_a_279_);
v_a_280_ = lean_ctor_get(v_k_246_, 2);
lean_inc(v_a_280_);
lean_dec_ref_known(v_k_246_, 3);
v___x_281_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__38, &l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__38_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___lam__0___closed__38);
v___x_282_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_a_278_);
v___x_283_ = l_Lean_mkNatLit(v_a_279_);
v___x_284_ = l_Lean_mkNatLit(v_a_280_);
v___x_285_ = l_Lean_mkApp3(v___x_281_, v___x_282_, v___x_283_, v___x_284_);
return v___x_285_;
}
}
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___closed__2(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_292_ = lean_box(0);
v___x_293_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___closed__1));
v___x_294_ = l_Lean_mkConst(v___x_293_, v___x_292_);
return v___x_294_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey___closed__3(void){
_start:
{
lean_object* v___x_295_; lean_object* v___f_296_; lean_object* v___x_297_; 
v___x_295_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___closed__2, &l_Lean_Meta_DiscrTree_instToExprKey___closed__2_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___closed__2);
v___f_296_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instToExprKey___closed__0));
v___x_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_297_, 0, v___f_296_);
lean_ctor_set(v___x_297_, 1, v___x_295_);
return v___x_297_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instToExprKey(void){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instToExprKey___closed__3, &l_Lean_Meta_DiscrTree_instToExprKey___closed__3_once, _init_l_Lean_Meta_DiscrTree_instToExprKey___closed__3);
return v___x_298_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_Key_lt(lean_object* v_x_299_, lean_object* v_x_300_){
_start:
{
lean_object* v_k_u2081_302_; lean_object* v_k_u2082_303_; 
switch(lean_obj_tag(v_x_299_))
{
case 2:
{
if (lean_obj_tag(v_x_300_) == 2)
{
lean_object* v_a_307_; lean_object* v_a_308_; uint8_t v___x_309_; 
v_a_307_ = lean_ctor_get(v_x_299_, 0);
v_a_308_ = lean_ctor_get(v_x_300_, 0);
v___x_309_ = l_Lean_Literal_lt(v_a_307_, v_a_308_);
return v___x_309_;
}
else
{
v_k_u2081_302_ = v_x_299_;
v_k_u2082_303_ = v_x_300_;
goto v___jp_301_;
}
}
case 3:
{
if (lean_obj_tag(v_x_300_) == 3)
{
lean_object* v_a_310_; lean_object* v_a_311_; lean_object* v_a_312_; lean_object* v_a_313_; uint8_t v___x_314_; 
v_a_310_ = lean_ctor_get(v_x_299_, 0);
v_a_311_ = lean_ctor_get(v_x_299_, 1);
v_a_312_ = lean_ctor_get(v_x_300_, 0);
v_a_313_ = lean_ctor_get(v_x_300_, 1);
v___x_314_ = l_Lean_Name_quickLt(v_a_310_, v_a_312_);
if (v___x_314_ == 0)
{
uint8_t v___x_315_; 
v___x_315_ = l_Lean_instBEqFVarId_beq(v_a_310_, v_a_312_);
if (v___x_315_ == 0)
{
return v___x_315_;
}
else
{
uint8_t v___x_316_; 
v___x_316_ = lean_nat_dec_lt(v_a_311_, v_a_313_);
return v___x_316_;
}
}
else
{
return v___x_314_;
}
}
else
{
v_k_u2081_302_ = v_x_299_;
v_k_u2082_303_ = v_x_300_;
goto v___jp_301_;
}
}
case 4:
{
if (lean_obj_tag(v_x_300_) == 4)
{
lean_object* v_a_317_; lean_object* v_a_318_; lean_object* v_a_319_; lean_object* v_a_320_; uint8_t v___x_321_; 
v_a_317_ = lean_ctor_get(v_x_299_, 0);
v_a_318_ = lean_ctor_get(v_x_299_, 1);
v_a_319_ = lean_ctor_get(v_x_300_, 0);
v_a_320_ = lean_ctor_get(v_x_300_, 1);
v___x_321_ = l_Lean_Name_quickLt(v_a_317_, v_a_319_);
if (v___x_321_ == 0)
{
uint8_t v___x_322_; 
v___x_322_ = lean_name_eq(v_a_317_, v_a_319_);
if (v___x_322_ == 0)
{
return v___x_322_;
}
else
{
uint8_t v___x_323_; 
v___x_323_ = lean_nat_dec_lt(v_a_318_, v_a_320_);
return v___x_323_;
}
}
else
{
return v___x_321_;
}
}
else
{
v_k_u2081_302_ = v_x_299_;
v_k_u2082_303_ = v_x_300_;
goto v___jp_301_;
}
}
case 6:
{
if (lean_obj_tag(v_x_300_) == 6)
{
lean_object* v_a_324_; lean_object* v_a_325_; lean_object* v_a_326_; lean_object* v_a_327_; lean_object* v_a_328_; lean_object* v_a_329_; uint8_t v___x_334_; 
v_a_324_ = lean_ctor_get(v_x_299_, 0);
v_a_325_ = lean_ctor_get(v_x_299_, 1);
v_a_326_ = lean_ctor_get(v_x_299_, 2);
v_a_327_ = lean_ctor_get(v_x_300_, 0);
v_a_328_ = lean_ctor_get(v_x_300_, 1);
v_a_329_ = lean_ctor_get(v_x_300_, 2);
v___x_334_ = l_Lean_Name_quickLt(v_a_324_, v_a_327_);
if (v___x_334_ == 0)
{
uint8_t v___x_335_; 
v___x_335_ = lean_name_eq(v_a_324_, v_a_327_);
if (v___x_335_ == 0)
{
goto v___jp_330_;
}
else
{
uint8_t v___x_336_; 
v___x_336_ = lean_nat_dec_lt(v_a_325_, v_a_328_);
if (v___x_336_ == 0)
{
goto v___jp_330_;
}
else
{
return v___x_336_;
}
}
}
else
{
return v___x_334_;
}
v___jp_330_:
{
uint8_t v___x_331_; 
v___x_331_ = lean_name_eq(v_a_324_, v_a_327_);
if (v___x_331_ == 0)
{
return v___x_331_;
}
else
{
uint8_t v___x_332_; 
v___x_332_ = lean_nat_dec_eq(v_a_325_, v_a_328_);
if (v___x_332_ == 0)
{
return v___x_332_;
}
else
{
uint8_t v___x_333_; 
v___x_333_ = lean_nat_dec_lt(v_a_326_, v_a_329_);
return v___x_333_;
}
}
}
}
else
{
v_k_u2081_302_ = v_x_299_;
v_k_u2082_303_ = v_x_300_;
goto v___jp_301_;
}
}
default: 
{
v_k_u2081_302_ = v_x_299_;
v_k_u2082_303_ = v_x_300_;
goto v___jp_301_;
}
}
v___jp_301_:
{
lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_304_ = lean_obj_tag_nat(v_k_u2081_302_);
v___x_305_ = lean_obj_tag_nat(v_k_u2082_303_);
v___x_306_ = lean_nat_dec_lt(v___x_304_, v___x_305_);
return v___x_306_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_lt___boxed(lean_object* v_x_337_, lean_object* v_x_338_){
_start:
{
uint8_t v_res_339_; lean_object* v_r_340_; 
v_res_339_ = l_Lean_Meta_DiscrTree_Key_lt(v_x_337_, v_x_338_);
lean_dec(v_x_338_);
lean_dec(v_x_337_);
v_r_340_ = lean_box(v_res_339_);
return v_r_340_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_instLTKey(void){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = lean_box(0);
return v___x_341_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_instDecidableLtKey(lean_object* v_a_342_, lean_object* v_b_343_){
_start:
{
uint8_t v___x_344_; 
v___x_344_ = l_Lean_Meta_DiscrTree_Key_lt(v_a_342_, v_b_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instDecidableLtKey___boxed(lean_object* v_a_345_, lean_object* v_b_346_){
_start:
{
uint8_t v_res_347_; lean_object* v_r_348_; 
v_res_347_ = l_Lean_Meta_DiscrTree_instDecidableLtKey(v_a_345_, v_b_346_);
lean_dec(v_b_346_);
lean_dec(v_a_345_);
v_r_348_ = lean_box(v_res_347_);
return v_r_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Key_format(lean_object* v_x_361_){
_start:
{
switch(lean_obj_tag(v_x_361_))
{
case 0:
{
lean_object* v___x_362_; 
v___x_362_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Key_format___closed__1));
return v___x_362_;
}
case 1:
{
lean_object* v___x_363_; 
v___x_363_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Key_format___closed__3));
return v___x_363_;
}
case 2:
{
lean_object* v_a_364_; 
v_a_364_ = lean_ctor_get(v_x_361_, 0);
lean_inc_ref(v_a_364_);
lean_dec_ref_known(v_x_361_, 1);
switch(lean_ptr_tag(v_a_364_))
{
case 0:
{
lean_object* v_val_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_373_; 
v_val_365_ = lean_ctor_get(v_a_364_, 0);
v_isSharedCheck_373_ = !lean_is_exclusive(v_a_364_);
if (v_isSharedCheck_373_ == 0)
{
v___x_367_ = v_a_364_;
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_val_365_);
lean_dec(v_a_364_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_369_ = l_Nat_reprFast(v_val_365_);
lean_dec(v_val_365_);
if (v_isShared_368_ == 0)
{
lean_ctor_set_tag(v___x_367_, 3);
lean_ctor_set(v___x_367_, 0, v___x_369_);
v___x_371_ = v___x_367_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v___x_369_);
v___x_371_ = v_reuseFailAlloc_372_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
return v___x_371_;
}
}
}
case 1:
{
lean_object* v_val_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_382_; 
v_val_374_ = lean_ctor_get(v_a_364_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v_a_364_);
if (v_isSharedCheck_382_ == 0)
{
v___x_376_ = v_a_364_;
v_isShared_377_ = v_isSharedCheck_382_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_val_374_);
lean_dec(v_a_364_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_382_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_378_; lean_object* v___x_380_; 
v___x_378_ = l_String_quote(v_val_374_);
if (v_isShared_377_ == 0)
{
lean_ctor_set_tag(v___x_376_, 3);
lean_ctor_set(v___x_376_, 0, v___x_378_);
v___x_380_ = v___x_376_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_378_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
default: 
{
lean_object* v_val_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_391_; 
v_val_383_ = lean_ctor_get(v_a_364_, 0);
v_isSharedCheck_391_ = !lean_is_exclusive(v_a_364_);
if (v_isSharedCheck_391_ == 0)
{
v___x_385_ = v_a_364_;
v_isShared_386_ = v_isSharedCheck_391_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_val_383_);
lean_dec(v_a_364_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_391_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_387_ = l_ByteArray_quote(v_val_383_);
lean_dec_ref(v_val_383_);
if (v_isShared_386_ == 0)
{
lean_ctor_set_tag(v___x_385_, 3);
lean_ctor_set(v___x_385_, 0, v___x_387_);
v___x_389_ = v___x_385_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_387_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
}
}
}
}
}
case 5:
{
lean_object* v___x_392_; 
v___x_392_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Key_format___closed__5));
return v___x_392_;
}
case 6:
{
lean_object* v_a_393_; lean_object* v_a_394_; uint8_t v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v_a_393_ = lean_ctor_get(v_x_361_, 0);
lean_inc(v_a_393_);
v_a_394_ = lean_ctor_get(v_x_361_, 1);
lean_inc(v_a_394_);
lean_dec_ref_known(v_x_361_, 3);
v___x_395_ = 1;
v___x_396_ = l_Lean_Name_toString(v_a_393_, v___x_395_);
v___x_397_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
v___x_398_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Key_format___closed__7));
v___x_399_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_397_);
lean_ctor_set(v___x_399_, 1, v___x_398_);
v___x_400_ = l_Nat_reprFast(v_a_394_);
lean_dec(v_a_394_);
v___x_401_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
v___x_402_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_402_, 0, v___x_399_);
lean_ctor_set(v___x_402_, 1, v___x_401_);
return v___x_402_;
}
default: 
{
lean_object* v_a_403_; uint8_t v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v_a_403_ = lean_ctor_get(v_x_361_, 0);
lean_inc(v_a_403_);
lean_dec(v_x_361_);
v___x_404_ = 1;
v___x_405_ = l_Lean_Name_toString(v_a_403_, v___x_404_);
v___x_406_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_406_, 0, v___x_405_);
return v___x_406_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_WideChildren_isEmpty___redArg(lean_object* v_cs_409_){
_start:
{
lean_object* v_base_410_; lean_object* v_updates_411_; lean_object* v___x_412_; lean_object* v___x_413_; uint8_t v___x_414_; 
v_base_410_ = lean_ctor_get(v_cs_409_, 0);
v_updates_411_ = lean_ctor_get(v_cs_409_, 1);
v___x_412_ = lean_array_get_size(v_base_410_);
v___x_413_ = lean_unsigned_to_nat(0u);
v___x_414_ = lean_nat_dec_eq(v___x_412_, v___x_413_);
if (v___x_414_ == 0)
{
return v___x_414_;
}
else
{
if (!lean_is_scalar(v_updates_411_))
{
uint8_t v___x_415_; 
v___x_415_ = 0;
return v___x_415_;
}
else
{
return v___x_414_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_isEmpty___redArg___boxed(lean_object* v_cs_416_){
_start:
{
uint8_t v_res_417_; lean_object* v_r_418_; 
v_res_417_ = l_Lean_Meta_DiscrTree_WideChildren_isEmpty___redArg(v_cs_416_);
lean_dec_ref(v_cs_416_);
v_r_418_ = lean_box(v_res_417_);
return v_r_418_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_WideChildren_isEmpty(lean_object* v_00_u03b1_419_, lean_object* v_cs_420_){
_start:
{
lean_object* v_base_421_; lean_object* v_updates_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v_base_421_ = lean_ctor_get(v_cs_420_, 0);
v_updates_422_ = lean_ctor_get(v_cs_420_, 1);
v___x_423_ = lean_array_get_size(v_base_421_);
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_nat_dec_eq(v___x_423_, v___x_424_);
if (v___x_425_ == 0)
{
return v___x_425_;
}
else
{
if (!lean_is_scalar(v_updates_422_))
{
uint8_t v___x_426_; 
v___x_426_ = 0;
return v___x_426_;
}
else
{
return v___x_425_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_isEmpty___boxed(lean_object* v_00_u03b1_427_, lean_object* v_cs_428_){
_start:
{
uint8_t v_res_429_; lean_object* v_r_430_; 
v_res_429_ = l_Lean_Meta_DiscrTree_WideChildren_isEmpty(v_00_u03b1_427_, v_cs_428_);
lean_dec_ref(v_cs_428_);
v_r_430_ = lean_box(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___lam__0(lean_object* v_a_431_, lean_object* v_b_432_){
_start:
{
lean_object* v_fst_433_; lean_object* v_fst_434_; uint8_t v___x_435_; 
v_fst_433_ = lean_ctor_get(v_a_431_, 0);
v_fst_434_ = lean_ctor_get(v_b_432_, 0);
v___x_435_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_433_, v_fst_434_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___lam__0___boxed(lean_object* v_a_436_, lean_object* v_b_437_){
_start:
{
uint8_t v_res_438_; lean_object* v_r_439_; 
v_res_438_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___lam__0(v_a_436_, v_b_437_);
lean_dec_ref(v_b_437_);
lean_dec_ref(v_a_436_);
v_r_439_ = lean_box(v_res_438_);
return v_r_439_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg(lean_object* v_inst_442_, lean_object* v_cs_443_, lean_object* v_k_444_){
_start:
{
lean_object* v_base_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_473_; 
v_base_445_ = lean_ctor_get(v_cs_443_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v_cs_443_);
if (v_isSharedCheck_473_ == 0)
{
lean_object* v_unused_474_; 
v_unused_474_ = lean_ctor_get(v_cs_443_, 1);
lean_dec(v_unused_474_);
v___x_447_ = v_cs_443_;
v_isShared_448_ = v_isSharedCheck_473_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_base_445_);
lean_dec(v_cs_443_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_473_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v___x_449_; lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_449_ = lean_unsigned_to_nat(0u);
v___x_450_ = lean_array_get_size(v_base_445_);
v___x_451_ = lean_nat_dec_lt(v___x_449_, v___x_450_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; 
lean_del_object(v___x_447_);
lean_dec_ref(v_base_445_);
lean_dec(v_k_444_);
lean_dec(v_inst_442_);
v___x_452_ = lean_box(0);
return v___x_452_;
}
else
{
lean_object* v___x_453_; lean_object* v___x_454_; uint8_t v___x_455_; 
v___x_453_ = lean_unsigned_to_nat(1u);
v___x_454_ = lean_nat_sub(v___x_450_, v___x_453_);
v___x_455_ = lean_nat_dec_le(v___x_449_, v___x_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; 
lean_dec(v___x_454_);
lean_del_object(v___x_447_);
lean_dec_ref(v_base_445_);
lean_dec(v_k_444_);
lean_dec(v_inst_442_);
v___x_456_ = lean_box(0);
return v___x_456_;
}
else
{
lean_object* v___f_457_; lean_object* v___x_459_; 
v___f_457_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__0));
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 1, v_inst_442_);
lean_ctor_set(v___x_447_, 0, v_k_444_);
v___x_459_ = v___x_447_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_k_444_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v_inst_442_);
v___x_459_ = v_reuseFailAlloc_472_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_460_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg___closed__1));
v___x_461_ = l_Array_binSearchAux___redArg(v___f_457_, v___x_460_, v_base_445_, v___x_459_, v___x_449_, v___x_454_);
lean_dec_ref(v_base_445_);
if (!lean_is_scalar(v___x_461_))
{
lean_object* v_val_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_471_; 
v_val_463_ = lean_ctor_get(v___x_461_, 0);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_461_);
if (v_isSharedCheck_471_ == 0)
{
v___x_465_ = v___x_461_;
v_isShared_466_ = v_isSharedCheck_471_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_val_463_);
lean_dec(v___x_461_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_471_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v_snd_467_; lean_object* v___x_469_; 
v_snd_467_ = lean_ctor_get(v_val_463_, 1);
lean_inc(v_snd_467_);
lean_dec(v_val_463_);
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 0, v_snd_467_);
v___x_469_ = v___x_465_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_snd_467_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
else
{
lean_object* v___x_462_; 
v___x_462_ = lean_box(0);
return v___x_462_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f(lean_object* v_00_u03b1_475_, lean_object* v_inst_476_, lean_object* v_cs_477_, lean_object* v_k_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg(v_inst_476_, v_cs_477_, v_k_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(lean_object* v_inst_481_, lean_object* v_cs_482_, lean_object* v_k_483_){
_start:
{
lean_object* v_updates_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v_updates_484_ = lean_ctor_get(v_cs_482_, 1);
v___x_485_ = ((lean_object*)(l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg___closed__0));
lean_inc(v_k_483_);
lean_inc(v_updates_484_);
v___x_486_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___x_485_, v_updates_484_, v_k_483_);
if (!lean_is_scalar(v___x_486_))
{
lean_dec(v_k_483_);
lean_dec_ref(v_cs_482_);
lean_dec(v_inst_481_);
return v___x_486_;
}
else
{
lean_object* v___x_487_; 
v___x_487_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg(v_inst_481_, v_cs_482_, v_k_483_);
return v___x_487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_get_x3f(lean_object* v_00_u03b1_488_, lean_object* v_inst_489_, lean_object* v_cs_490_, lean_object* v_k_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v_inst_489_, v_cs_490_, v_k_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update___redArg___lam__0(lean_object* v_f_493_, lean_object* v_inst_494_, lean_object* v_cs_495_, lean_object* v_k_496_, lean_object* v_v_497_){
_start:
{
lean_object* v___y_499_; 
if (!lean_is_scalar(v_v_497_))
{
lean_dec(v_k_496_);
lean_dec_ref(v_cs_495_);
lean_dec(v_inst_494_);
v___y_499_ = v_v_497_;
goto v___jp_498_;
}
else
{
lean_object* v___x_502_; 
v___x_502_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_findBase_x3f___redArg(v_inst_494_, v_cs_495_, v_k_496_);
v___y_499_ = v___x_502_;
goto v___jp_498_;
}
v___jp_498_:
{
lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_500_ = lean_apply_1(v_f_493_, v___y_499_);
v___x_501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
return v___x_501_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update___redArg(lean_object* v_inst_503_, lean_object* v_cs_504_, lean_object* v_k_505_, lean_object* v_f_506_){
_start:
{
lean_object* v_base_507_; lean_object* v_updates_508_; lean_object* v___f_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v_base_507_ = lean_ctor_get(v_cs_504_, 0);
lean_inc_ref(v_base_507_);
v_updates_508_ = lean_ctor_get(v_cs_504_, 1);
lean_inc(v_updates_508_);
lean_inc(v_k_505_);
v___f_509_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update___redArg___lam__0), 5, 4);
lean_closure_set(v___f_509_, 0, v_f_506_);
lean_closure_set(v___f_509_, 1, v_inst_503_);
lean_closure_set(v___f_509_, 2, v_cs_504_);
lean_closure_set(v___f_509_, 3, v_k_505_);
v___x_510_ = ((lean_object*)(l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg___closed__0));
v___x_511_ = l_Std_DTreeMap_Internal_Impl_Const_alter_x21___redArg(v___x_510_, v_k_505_, v___f_509_, v_updates_508_);
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v_base_507_);
lean_ctor_set(v___x_512_, 1, v___x_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update(lean_object* v_00_u03b1_513_, lean_object* v_inst_514_, lean_object* v_cs_515_, lean_object* v_k_516_, lean_object* v_f_517_){
_start:
{
lean_object* v___x_518_; 
v___x_518_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update___redArg(v_inst_514_, v_cs_515_, v_k_516_, v_f_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__0(lean_object* v_f_519_, lean_object* v_s_520_, lean_object* v_x_521_){
_start:
{
lean_object* v_fst_522_; lean_object* v_snd_523_; lean_object* v___x_524_; 
v_fst_522_ = lean_ctor_get(v_x_521_, 0);
lean_inc(v_fst_522_);
v_snd_523_ = lean_ctor_get(v_x_521_, 1);
lean_inc(v_snd_523_);
lean_dec_ref(v_x_521_);
v___x_524_ = lean_apply_3(v_f_519_, v_s_520_, v_fst_522_, v_snd_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__1(lean_object* v_base_525_, lean_object* v_toPure_526_, lean_object* v_inst_527_, lean_object* v___f_528_, lean_object* v_____x_529_){
_start:
{
lean_object* v_fst_530_; lean_object* v_snd_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v_fst_530_ = lean_ctor_get(v_____x_529_, 0);
lean_inc(v_fst_530_);
v_snd_531_ = lean_ctor_get(v_____x_529_, 1);
lean_inc(v_snd_531_);
lean_dec_ref(v_____x_529_);
v___x_532_ = lean_array_get_size(v_base_525_);
v___x_533_ = lean_nat_dec_lt(v_fst_530_, v___x_532_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; 
lean_dec(v_fst_530_);
lean_dec(v___f_528_);
lean_dec_ref(v_inst_527_);
lean_dec_ref(v_base_525_);
v___x_534_ = lean_apply_2(v_toPure_526_, lean_box(0), v_snd_531_);
return v___x_534_;
}
else
{
size_t v___x_535_; size_t v___x_536_; lean_object* v___x_537_; 
lean_dec(v_toPure_526_);
v___x_535_ = lean_usize_of_nat(v_fst_530_);
lean_dec(v_fst_530_);
v___x_536_ = lean_usize_of_nat(v___x_532_);
v___x_537_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_527_, v___f_528_, v_base_525_, v___x_535_, v___x_536_, v_snd_531_);
return v___x_537_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__2(lean_object* v_fst_538_, lean_object* v_toPure_539_, lean_object* v_____do__lift_540_){
_start:
{
lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v_fst_538_);
lean_ctor_set(v___x_541_, 1, v_____do__lift_540_);
v___x_542_ = lean_apply_2(v_toPure_539_, lean_box(0), v___x_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__3(lean_object* v_toPure_543_, lean_object* v_f_544_, lean_object* v_k_545_, lean_object* v_v_546_, lean_object* v_toBind_547_, lean_object* v_____s_548_){
_start:
{
lean_object* v_fst_549_; lean_object* v_snd_550_; lean_object* v___f_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v_fst_549_ = lean_ctor_get(v_____s_548_, 0);
lean_inc(v_fst_549_);
v_snd_550_ = lean_ctor_get(v_____s_548_, 1);
lean_inc(v_snd_550_);
lean_dec_ref(v_____s_548_);
v___f_551_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__2), 3, 2);
lean_closure_set(v___f_551_, 0, v_fst_549_);
lean_closure_set(v___f_551_, 1, v_toPure_543_);
v___x_552_ = lean_apply_3(v_f_544_, v_snd_550_, v_k_545_, v_v_546_);
v___x_553_ = lean_apply_4(v_toBind_547_, lean_box(0), lean_box(0), v___x_552_, v___f_551_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__4(lean_object* v_i_554_, lean_object* v_toPure_555_, lean_object* v_____x_556_){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_557_, 0, v_i_554_);
lean_ctor_set(v___x_557_, 1, v_____x_556_);
v___x_558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
v___x_559_ = lean_apply_2(v_toPure_555_, lean_box(0), v___x_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__5(lean_object* v_base_560_, lean_object* v_k_561_, lean_object* v___x_562_, lean_object* v_toPure_563_, lean_object* v_f_564_, lean_object* v_toBind_565_, lean_object* v_j_566_, lean_object* v_h_567_, lean_object* v_____s_568_){
_start:
{
lean_object* v___x_569_; lean_object* v_fst_570_; lean_object* v_snd_571_; lean_object* v_fst_572_; lean_object* v_snd_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_593_; 
v___x_569_ = lean_array_fget_borrowed(v_base_560_, v_j_566_);
v_fst_570_ = lean_ctor_get(v___x_569_, 0);
v_snd_571_ = lean_ctor_get(v___x_569_, 1);
v_fst_572_ = lean_ctor_get(v_____s_568_, 0);
v_snd_573_ = lean_ctor_get(v_____s_568_, 1);
v_isSharedCheck_593_ = !lean_is_exclusive(v_____s_568_);
if (v_isSharedCheck_593_ == 0)
{
v___x_575_ = v_____s_568_;
v_isShared_576_ = v_isSharedCheck_593_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_snd_573_);
lean_inc(v_fst_572_);
lean_dec(v_____s_568_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_593_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
uint8_t v___x_577_; 
v___x_577_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_561_, v_fst_570_);
if (v___x_577_ == 0)
{
lean_object* v_i_578_; uint8_t v___x_579_; 
lean_dec(v_fst_572_);
v_i_578_ = lean_nat_add(v_j_566_, v___x_562_);
v___x_579_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_561_, v_fst_570_);
if (v___x_579_ == 0)
{
lean_object* v___f_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
lean_del_object(v___x_575_);
v___f_580_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__4), 3, 2);
lean_closure_set(v___f_580_, 0, v_i_578_);
lean_closure_set(v___f_580_, 1, v_toPure_563_);
lean_inc(v_snd_571_);
lean_inc(v_fst_570_);
v___x_581_ = lean_apply_3(v_f_564_, v_snd_573_, v_fst_570_, v_snd_571_);
v___x_582_ = lean_apply_4(v_toBind_565_, lean_box(0), lean_box(0), v___x_581_, v___f_580_);
return v___x_582_;
}
else
{
lean_object* v___x_584_; 
lean_dec(v_toBind_565_);
lean_dec(v_f_564_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v_i_578_);
v___x_584_ = v___x_575_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_587_; 
v_reuseFailAlloc_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_587_, 0, v_i_578_);
lean_ctor_set(v_reuseFailAlloc_587_, 1, v_snd_573_);
v___x_584_ = v_reuseFailAlloc_587_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
v___x_586_ = lean_apply_2(v_toPure_563_, lean_box(0), v___x_585_);
return v___x_586_;
}
}
}
else
{
lean_object* v___x_589_; 
lean_dec(v_toBind_565_);
lean_dec(v_f_564_);
if (v_isShared_576_ == 0)
{
v___x_589_ = v___x_575_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_592_; 
v_reuseFailAlloc_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_592_, 0, v_fst_572_);
lean_ctor_set(v_reuseFailAlloc_592_, 1, v_snd_573_);
v___x_589_ = v_reuseFailAlloc_592_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
v___x_591_ = lean_apply_2(v_toPure_563_, lean_box(0), v___x_590_);
return v___x_591_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__5___boxed(lean_object* v_base_594_, lean_object* v_k_595_, lean_object* v___x_596_, lean_object* v_toPure_597_, lean_object* v_f_598_, lean_object* v_toBind_599_, lean_object* v_j_600_, lean_object* v_h_601_, lean_object* v_____s_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__5(v_base_594_, v_k_595_, v___x_596_, v_toPure_597_, v_f_598_, v_toBind_599_, v_j_600_, v_h_601_, v_____s_602_);
lean_dec(v_j_600_);
lean_dec(v___x_596_);
lean_dec(v_k_595_);
lean_dec_ref(v_base_594_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__6(lean_object* v_toPure_604_, lean_object* v_f_605_, lean_object* v_toBind_606_, lean_object* v_base_607_, lean_object* v_inst_608_, lean_object* v_x_609_, lean_object* v_k_610_, lean_object* v_v_611_){
_start:
{
lean_object* v_fst_612_; lean_object* v___f_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___f_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v_fst_612_ = lean_ctor_get(v_x_609_, 0);
lean_inc_n(v_fst_612_, 2);
lean_inc_n(v_toBind_606_, 2);
lean_inc(v_k_610_);
lean_inc(v_f_605_);
lean_inc(v_toPure_604_);
v___f_613_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__3), 6, 5);
lean_closure_set(v___f_613_, 0, v_toPure_604_);
lean_closure_set(v___f_613_, 1, v_f_605_);
lean_closure_set(v___f_613_, 2, v_k_610_);
lean_closure_set(v___f_613_, 3, v_v_611_);
lean_closure_set(v___f_613_, 4, v_toBind_606_);
v___x_614_ = lean_array_get_size(v_base_607_);
v___x_615_ = lean_unsigned_to_nat(1u);
v___f_616_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__5___boxed), 9, 6);
lean_closure_set(v___f_616_, 0, v_base_607_);
lean_closure_set(v___f_616_, 1, v_k_610_);
lean_closure_set(v___f_616_, 2, v___x_615_);
lean_closure_set(v___f_616_, 3, v_toPure_604_);
lean_closure_set(v___f_616_, 4, v_f_605_);
lean_closure_set(v___f_616_, 5, v_toBind_606_);
v___x_617_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_617_, 0, v_fst_612_);
lean_ctor_set(v___x_617_, 1, v___x_614_);
lean_ctor_set(v___x_617_, 2, v___x_615_);
v___x_618_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop(lean_box(0), lean_box(0), v_inst_608_, v___x_617_, v___f_616_, v_x_609_, v_fst_612_, lean_box(0), lean_box(0));
v___x_619_ = lean_apply_4(v_toBind_606_, lean_box(0), lean_box(0), v___x_618_, v___f_613_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(lean_object* v_inst_620_, lean_object* v_f_621_, lean_object* v_init_622_, lean_object* v_cs_623_){
_start:
{
lean_object* v_toApplicative_624_; lean_object* v_toBind_625_; lean_object* v_toPure_626_; lean_object* v_base_627_; lean_object* v_updates_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_641_; 
v_toApplicative_624_ = lean_ctor_get(v_inst_620_, 0);
v_toBind_625_ = lean_ctor_get(v_inst_620_, 1);
lean_inc(v_toBind_625_);
v_toPure_626_ = lean_ctor_get(v_toApplicative_624_, 1);
v_base_627_ = lean_ctor_get(v_cs_623_, 0);
v_updates_628_ = lean_ctor_get(v_cs_623_, 1);
v_isSharedCheck_641_ = !lean_is_exclusive(v_cs_623_);
if (v_isSharedCheck_641_ == 0)
{
v___x_630_ = v_cs_623_;
v_isShared_631_ = v_isSharedCheck_641_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_updates_628_);
lean_inc(v_base_627_);
lean_dec(v_cs_623_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_641_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
lean_object* v___f_632_; lean_object* v___f_633_; lean_object* v___f_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
lean_inc(v_f_621_);
v___f_632_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_632_, 0, v_f_621_);
lean_inc_ref_n(v_inst_620_, 2);
lean_inc_n(v_toPure_626_, 2);
lean_inc_ref(v_base_627_);
v___f_633_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__1), 5, 4);
lean_closure_set(v___f_633_, 0, v_base_627_);
lean_closure_set(v___f_633_, 1, v_toPure_626_);
lean_closure_set(v___f_633_, 2, v_inst_620_);
lean_closure_set(v___f_633_, 3, v___f_632_);
lean_inc(v_toBind_625_);
v___f_634_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg___lam__6), 8, 5);
lean_closure_set(v___f_634_, 0, v_toPure_626_);
lean_closure_set(v___f_634_, 1, v_f_621_);
lean_closure_set(v___f_634_, 2, v_toBind_625_);
lean_closure_set(v___f_634_, 3, v_base_627_);
lean_closure_set(v___f_634_, 4, v_inst_620_);
v___x_635_ = lean_unsigned_to_nat(0u);
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 1, v_init_622_);
lean_ctor_set(v___x_630_, 0, v___x_635_);
v___x_637_ = v___x_630_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_635_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v_init_622_);
v___x_637_ = v_reuseFailAlloc_640_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_638_ = l_Std_DTreeMap_Internal_Impl_foldlM___redArg(v_inst_620_, v___f_634_, v___x_637_, v_updates_628_);
v___x_639_ = lean_apply_4(v_toBind_625_, lean_box(0), lean_box(0), v___x_638_, v___f_633_);
return v___x_639_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM(lean_object* v_m_642_, lean_object* v_00_u03c3_643_, lean_object* v_00_u03b1_644_, lean_object* v_inst_645_, lean_object* v_f_646_, lean_object* v_init_647_, lean_object* v_cs_648_){
_start:
{
lean_object* v___x_649_; 
v___x_649_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___redArg(v_inst_645_, v_f_646_, v_init_647_, v_cs_648_);
return v___x_649_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v___x_650_, lean_object* v_k_651_, lean_object* v_range_652_, lean_object* v_b_653_, lean_object* v_i_654_){
_start:
{
lean_object* v_stop_655_; lean_object* v_step_656_; uint8_t v___x_657_; 
v_stop_655_ = lean_ctor_get(v_range_652_, 1);
v_step_656_ = lean_ctor_get(v_range_652_, 2);
v___x_657_ = lean_nat_dec_lt(v_i_654_, v_stop_655_);
if (v___x_657_ == 0)
{
lean_dec(v_i_654_);
return v_b_653_;
}
else
{
lean_object* v___x_658_; lean_object* v_fst_659_; lean_object* v_fst_660_; lean_object* v_snd_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_681_; 
v___x_658_ = lean_array_fget_borrowed(v___x_650_, v_i_654_);
v_fst_659_ = lean_ctor_get(v___x_658_, 0);
v_fst_660_ = lean_ctor_get(v_b_653_, 0);
v_snd_661_ = lean_ctor_get(v_b_653_, 1);
v_isSharedCheck_681_ = !lean_is_exclusive(v_b_653_);
if (v_isSharedCheck_681_ == 0)
{
v___x_663_ = v_b_653_;
v_isShared_664_ = v_isSharedCheck_681_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_snd_661_);
lean_inc(v_fst_660_);
lean_dec(v_b_653_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_681_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
uint8_t v___x_665_; 
v___x_665_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_651_, v_fst_659_);
if (v___x_665_ == 0)
{
lean_object* v___x_666_; lean_object* v_i_667_; uint8_t v___x_668_; 
lean_dec(v_fst_660_);
v___x_666_ = lean_unsigned_to_nat(1u);
v_i_667_ = lean_nat_add(v_i_654_, v___x_666_);
v___x_668_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_651_, v_fst_659_);
if (v___x_668_ == 0)
{
lean_object* v___x_669_; lean_object* v___x_671_; 
lean_inc(v___x_658_);
v___x_669_ = lean_array_push(v_snd_661_, v___x_658_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 1, v___x_669_);
lean_ctor_set(v___x_663_, 0, v_i_667_);
v___x_671_ = v___x_663_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_i_667_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v___x_669_);
v___x_671_ = v_reuseFailAlloc_674_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
lean_object* v___x_672_; 
v___x_672_ = lean_nat_add(v_i_654_, v_step_656_);
lean_dec(v_i_654_);
v_b_653_ = v___x_671_;
v_i_654_ = v___x_672_;
goto _start;
}
}
else
{
lean_object* v___x_676_; 
lean_dec(v_i_654_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 0, v_i_667_);
v___x_676_ = v___x_663_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_i_667_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_snd_661_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
else
{
lean_object* v___x_679_; 
lean_dec(v_i_654_);
if (v_isShared_664_ == 0)
{
v___x_679_ = v___x_663_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_fst_660_);
lean_ctor_set(v_reuseFailAlloc_680_, 1, v_snd_661_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___x_682_, lean_object* v_k_683_, lean_object* v_range_684_, lean_object* v_b_685_, lean_object* v_i_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___redArg(v___x_682_, v_k_683_, v_range_684_, v_b_685_, v_i_686_);
lean_dec_ref(v_range_684_);
lean_dec(v_k_683_);
lean_dec_ref(v___x_682_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg(lean_object* v___x_688_, lean_object* v_k_689_, lean_object* v_range_690_, lean_object* v_b_691_, lean_object* v_i_692_){
_start:
{
lean_object* v_stop_693_; lean_object* v_step_694_; uint8_t v___x_695_; 
v_stop_693_ = lean_ctor_get(v_range_690_, 1);
v_step_694_ = lean_ctor_get(v_range_690_, 2);
v___x_695_ = lean_nat_dec_lt(v_i_692_, v_stop_693_);
if (v___x_695_ == 0)
{
return v_b_691_;
}
else
{
lean_object* v___x_696_; lean_object* v_fst_697_; lean_object* v_fst_698_; lean_object* v_snd_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_719_; 
v___x_696_ = lean_array_fget_borrowed(v___x_688_, v_i_692_);
v_fst_697_ = lean_ctor_get(v___x_696_, 0);
v_fst_698_ = lean_ctor_get(v_b_691_, 0);
v_snd_699_ = lean_ctor_get(v_b_691_, 1);
v_isSharedCheck_719_ = !lean_is_exclusive(v_b_691_);
if (v_isSharedCheck_719_ == 0)
{
v___x_701_ = v_b_691_;
v_isShared_702_ = v_isSharedCheck_719_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_snd_699_);
lean_inc(v_fst_698_);
lean_dec(v_b_691_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_719_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
uint8_t v___x_703_; 
v___x_703_ = l_Lean_Meta_DiscrTree_Key_lt(v_k_689_, v_fst_697_);
if (v___x_703_ == 0)
{
lean_object* v___x_704_; lean_object* v_i_705_; uint8_t v___x_706_; 
lean_dec(v_fst_698_);
v___x_704_ = lean_unsigned_to_nat(1u);
v_i_705_ = lean_nat_add(v_i_692_, v___x_704_);
v___x_706_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_689_, v_fst_697_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; lean_object* v___x_709_; 
lean_inc(v___x_696_);
v___x_707_ = lean_array_push(v_snd_699_, v___x_696_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 1, v___x_707_);
lean_ctor_set(v___x_701_, 0, v_i_705_);
v___x_709_ = v___x_701_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_i_705_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v___x_707_);
v___x_709_ = v_reuseFailAlloc_712_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = lean_nat_add(v_i_692_, v_step_694_);
v___x_711_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___redArg(v___x_688_, v_k_689_, v_range_690_, v___x_709_, v___x_710_);
return v___x_711_;
}
}
else
{
lean_object* v___x_714_; 
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 0, v_i_705_);
v___x_714_ = v___x_701_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_i_705_);
lean_ctor_set(v_reuseFailAlloc_715_, 1, v_snd_699_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
else
{
lean_object* v___x_717_; 
if (v_isShared_702_ == 0)
{
v___x_717_ = v___x_701_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v_fst_698_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_snd_699_);
v___x_717_ = v_reuseFailAlloc_718_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
return v___x_717_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg___boxed(lean_object* v___x_720_, lean_object* v_k_721_, lean_object* v_range_722_, lean_object* v_b_723_, lean_object* v_i_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg(v___x_720_, v_k_721_, v_range_722_, v_b_723_, v_i_724_);
lean_dec(v_i_724_);
lean_dec_ref(v_range_722_);
lean_dec(v_k_721_);
lean_dec_ref(v___x_720_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg(lean_object* v_cs_726_, lean_object* v_init_727_, lean_object* v_x_728_){
_start:
{
if (!lean_is_scalar(v_x_728_))
{
lean_object* v_k_729_; lean_object* v_v_730_; lean_object* v_l_731_; lean_object* v_r_732_; lean_object* v___x_733_; lean_object* v_fst_734_; lean_object* v_base_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v_fst_740_; lean_object* v_snd_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_751_; 
v_k_729_ = lean_ctor_get(v_x_728_, 1);
v_v_730_ = lean_ctor_get(v_x_728_, 2);
v_l_731_ = lean_ctor_get(v_x_728_, 3);
v_r_732_ = lean_ctor_get(v_x_728_, 4);
v___x_733_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg(v_cs_726_, v_init_727_, v_l_731_);
v_fst_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc_n(v_fst_734_, 2);
v_base_735_ = lean_ctor_get(v_cs_726_, 0);
v___x_736_ = lean_array_get_size(v_base_735_);
v___x_737_ = lean_unsigned_to_nat(1u);
v___x_738_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_738_, 0, v_fst_734_);
lean_ctor_set(v___x_738_, 1, v___x_736_);
lean_ctor_set(v___x_738_, 2, v___x_737_);
v___x_739_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg(v_base_735_, v_k_729_, v___x_738_, v___x_733_, v_fst_734_);
lean_dec(v_fst_734_);
lean_dec_ref_known(v___x_738_, 3);
v_fst_740_ = lean_ctor_get(v___x_739_, 0);
v_snd_741_ = lean_ctor_get(v___x_739_, 1);
v_isSharedCheck_751_ = !lean_is_exclusive(v___x_739_);
if (v_isSharedCheck_751_ == 0)
{
v___x_743_ = v___x_739_;
v_isShared_744_ = v_isSharedCheck_751_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_snd_741_);
lean_inc(v_fst_740_);
lean_dec(v___x_739_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_751_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_746_; 
lean_inc(v_v_730_);
lean_inc(v_k_729_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 1, v_v_730_);
lean_ctor_set(v___x_743_, 0, v_k_729_);
v___x_746_ = v___x_743_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v_k_729_);
lean_ctor_set(v_reuseFailAlloc_750_, 1, v_v_730_);
v___x_746_ = v_reuseFailAlloc_750_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_array_push(v_snd_741_, v___x_746_);
v___x_748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_748_, 0, v_fst_740_);
lean_ctor_set(v___x_748_, 1, v___x_747_);
v_init_727_ = v___x_748_;
v_x_728_ = v_r_732_;
goto _start;
}
}
}
else
{
return v_init_727_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_cs_752_, lean_object* v_init_753_, lean_object* v_x_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg(v_cs_752_, v_init_753_, v_x_754_);
lean_dec(v_x_754_);
lean_dec_ref(v_cs_752_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___redArg(lean_object* v_cs_756_, lean_object* v_init_757_, lean_object* v_x_758_){
_start:
{
if (!lean_is_scalar(v_x_758_))
{
lean_object* v_k_759_; lean_object* v_v_760_; lean_object* v_l_761_; lean_object* v_r_762_; lean_object* v___x_763_; lean_object* v_fst_764_; lean_object* v_base_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v_fst_770_; lean_object* v_snd_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_781_; 
v_k_759_ = lean_ctor_get(v_x_758_, 1);
v_v_760_ = lean_ctor_get(v_x_758_, 2);
v_l_761_ = lean_ctor_get(v_x_758_, 3);
v_r_762_ = lean_ctor_get(v_x_758_, 4);
v___x_763_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg(v_cs_756_, v_init_757_, v_l_761_);
v_fst_764_ = lean_ctor_get(v___x_763_, 0);
lean_inc_n(v_fst_764_, 2);
v_base_765_ = lean_ctor_get(v_cs_756_, 0);
v___x_766_ = lean_array_get_size(v_base_765_);
v___x_767_ = lean_unsigned_to_nat(1u);
v___x_768_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_768_, 0, v_fst_764_);
lean_ctor_set(v___x_768_, 1, v___x_766_);
lean_ctor_set(v___x_768_, 2, v___x_767_);
v___x_769_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg(v_base_765_, v_k_759_, v___x_768_, v___x_763_, v_fst_764_);
lean_dec(v_fst_764_);
lean_dec_ref_known(v___x_768_, 3);
v_fst_770_ = lean_ctor_get(v___x_769_, 0);
v_snd_771_ = lean_ctor_get(v___x_769_, 1);
v_isSharedCheck_781_ = !lean_is_exclusive(v___x_769_);
if (v_isSharedCheck_781_ == 0)
{
v___x_773_ = v___x_769_;
v_isShared_774_ = v_isSharedCheck_781_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_snd_771_);
lean_inc(v_fst_770_);
lean_dec(v___x_769_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_781_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_776_; 
lean_inc(v_v_760_);
lean_inc(v_k_759_);
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 1, v_v_760_);
lean_ctor_set(v___x_773_, 0, v_k_759_);
v___x_776_ = v___x_773_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_k_759_);
lean_ctor_set(v_reuseFailAlloc_780_, 1, v_v_760_);
v___x_776_ = v_reuseFailAlloc_780_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_777_ = lean_array_push(v_snd_771_, v___x_776_);
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v_fst_770_);
lean_ctor_set(v___x_778_, 1, v___x_777_);
v___x_779_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg(v_cs_756_, v___x_778_, v_r_762_);
return v___x_779_;
}
}
}
else
{
return v_init_757_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___redArg___boxed(lean_object* v_cs_782_, lean_object* v_init_783_, lean_object* v_x_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___redArg(v_cs_782_, v_init_783_, v_x_784_);
lean_dec(v_x_784_);
lean_dec_ref(v_cs_782_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___redArg(lean_object* v_as_786_, size_t v_i_787_, size_t v_stop_788_, lean_object* v_b_789_){
_start:
{
uint8_t v___x_790_; 
v___x_790_ = lean_usize_dec_eq(v_i_787_, v_stop_788_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; lean_object* v___x_792_; size_t v___x_793_; size_t v___x_794_; 
v___x_791_ = lean_array_uget_borrowed(v_as_786_, v_i_787_);
lean_inc(v___x_791_);
v___x_792_ = lean_array_push(v_b_789_, v___x_791_);
v___x_793_ = ((size_t)1ULL);
v___x_794_ = lean_usize_add(v_i_787_, v___x_793_);
v_i_787_ = v___x_794_;
v_b_789_ = v___x_792_;
goto _start;
}
else
{
return v_b_789_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_796_, lean_object* v_i_797_, lean_object* v_stop_798_, lean_object* v_b_799_){
_start:
{
size_t v_i_boxed_800_; size_t v_stop_boxed_801_; lean_object* v_res_802_; 
v_i_boxed_800_ = lean_unbox_usize(v_i_797_);
lean_dec(v_i_797_);
v_stop_boxed_801_ = lean_unbox_usize(v_stop_798_);
lean_dec(v_stop_798_);
v_res_802_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___redArg(v_as_796_, v_i_boxed_800_, v_stop_boxed_801_, v_b_799_);
lean_dec_ref(v_as_796_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___redArg(lean_object* v_as_803_, size_t v_i_804_, size_t v_stop_805_, lean_object* v_b_806_){
_start:
{
uint8_t v___x_807_; 
v___x_807_ = lean_usize_dec_eq(v_i_804_, v_stop_805_);
if (v___x_807_ == 0)
{
lean_object* v___x_808_; lean_object* v___x_809_; size_t v___x_810_; size_t v___x_811_; lean_object* v___x_812_; 
v___x_808_ = lean_array_uget_borrowed(v_as_803_, v_i_804_);
lean_inc(v___x_808_);
v___x_809_ = lean_array_push(v_b_806_, v___x_808_);
v___x_810_ = ((size_t)1ULL);
v___x_811_ = lean_usize_add(v_i_804_, v___x_810_);
v___x_812_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___redArg(v_as_803_, v___x_811_, v_stop_805_, v___x_809_);
return v___x_812_;
}
else
{
return v_b_806_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___redArg___boxed(lean_object* v_as_813_, lean_object* v_i_814_, lean_object* v_stop_815_, lean_object* v_b_816_){
_start:
{
size_t v_i_boxed_817_; size_t v_stop_boxed_818_; lean_object* v_res_819_; 
v_i_boxed_817_ = lean_unbox_usize(v_i_814_);
lean_dec(v_i_814_);
v_stop_boxed_818_ = lean_unbox_usize(v_stop_815_);
lean_dec(v_stop_815_);
v_res_819_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___redArg(v_as_813_, v_i_boxed_817_, v_stop_boxed_818_, v_b_816_);
lean_dec_ref(v_as_813_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___redArg(lean_object* v_init_820_, lean_object* v_cs_821_){
_start:
{
lean_object* v_base_822_; lean_object* v_updates_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v_fst_827_; lean_object* v_snd_828_; lean_object* v___x_829_; uint8_t v___x_830_; 
v_base_822_ = lean_ctor_get(v_cs_821_, 0);
v_updates_823_ = lean_ctor_get(v_cs_821_, 1);
v___x_824_ = lean_unsigned_to_nat(0u);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
lean_ctor_set(v___x_825_, 1, v_init_820_);
v___x_826_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___redArg(v_cs_821_, v___x_825_, v_updates_823_);
v_fst_827_ = lean_ctor_get(v___x_826_, 0);
lean_inc(v_fst_827_);
v_snd_828_ = lean_ctor_get(v___x_826_, 1);
lean_inc(v_snd_828_);
lean_dec_ref(v___x_826_);
v___x_829_ = lean_array_get_size(v_base_822_);
v___x_830_ = lean_nat_dec_lt(v_fst_827_, v___x_829_);
if (v___x_830_ == 0)
{
lean_dec(v_fst_827_);
return v_snd_828_;
}
else
{
size_t v___x_831_; size_t v___x_832_; lean_object* v___x_833_; 
v___x_831_ = lean_usize_of_nat(v_fst_827_);
lean_dec(v_fst_827_);
v___x_832_ = lean_usize_of_nat(v___x_829_);
v___x_833_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___redArg(v_base_822_, v___x_831_, v___x_832_, v_snd_828_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___redArg___boxed(lean_object* v_init_834_, lean_object* v_cs_835_){
_start:
{
lean_object* v_res_836_; 
v_res_836_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___redArg(v_init_834_, v_cs_835_);
lean_dec_ref(v_cs_835_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(lean_object* v_cs_839_){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = ((lean_object*)(l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg___closed__0));
v___x_841_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___redArg(v___x_840_, v_cs_839_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg___boxed(lean_object* v_cs_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_cs_842_);
lean_dec_ref(v_cs_842_);
return v_res_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray(lean_object* v_00_u03b1_844_, lean_object* v_cs_845_){
_start:
{
lean_object* v___x_846_; 
v___x_846_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_cs_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_toArray___boxed(lean_object* v_00_u03b1_847_, lean_object* v_cs_848_){
_start:
{
lean_object* v_res_849_; 
v_res_849_ = l_Lean_Meta_DiscrTree_WideChildren_toArray(v_00_u03b1_847_, v_cs_848_);
lean_dec_ref(v_cs_848_);
return v_res_849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0(lean_object* v_00_u03b1_850_, lean_object* v_init_851_, lean_object* v_cs_852_){
_start:
{
lean_object* v___x_853_; 
v___x_853_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___redArg(v_init_851_, v_cs_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0___boxed(lean_object* v_00_u03b1_854_, lean_object* v_init_855_, lean_object* v_cs_856_){
_start:
{
lean_object* v_res_857_; 
v_res_857_ = l_Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0(v_00_u03b1_854_, v_init_855_, v_cs_856_);
lean_dec_ref(v_cs_856_);
return v_res_857_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0(lean_object* v_00_u03b1_858_, lean_object* v___x_859_, lean_object* v_k_860_, lean_object* v_range_861_, lean_object* v_b_862_, lean_object* v_i_863_, lean_object* v_hs_864_, lean_object* v_hl_865_){
_start:
{
lean_object* v___x_866_; 
v___x_866_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___redArg(v___x_859_, v_k_860_, v_range_861_, v_b_862_, v_i_863_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0___boxed(lean_object* v_00_u03b1_867_, lean_object* v___x_868_, lean_object* v_k_869_, lean_object* v_range_870_, lean_object* v_b_871_, lean_object* v_i_872_, lean_object* v_hs_873_, lean_object* v_hl_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0(v_00_u03b1_867_, v___x_868_, v_k_869_, v_range_870_, v_b_871_, v_i_872_, v_hs_873_, v_hl_874_);
lean_dec(v_i_872_);
lean_dec_ref(v_range_870_);
lean_dec(v_k_869_);
lean_dec_ref(v___x_868_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1(lean_object* v_00_u03b1_876_, lean_object* v_cs_877_, lean_object* v_init_878_, lean_object* v_x_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___redArg(v_cs_877_, v_init_878_, v_x_879_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1___boxed(lean_object* v_00_u03b1_881_, lean_object* v_cs_882_, lean_object* v_init_883_, lean_object* v_x_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1(v_00_u03b1_881_, v_cs_882_, v_init_883_, v_x_884_);
lean_dec(v_x_884_);
lean_dec_ref(v_cs_882_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2(lean_object* v_00_u03b1_886_, lean_object* v_as_887_, size_t v_i_888_, size_t v_stop_889_, lean_object* v_b_890_){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___redArg(v_as_887_, v_i_888_, v_stop_889_, v_b_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2___boxed(lean_object* v_00_u03b1_892_, lean_object* v_as_893_, lean_object* v_i_894_, lean_object* v_stop_895_, lean_object* v_b_896_){
_start:
{
size_t v_i_boxed_897_; size_t v_stop_boxed_898_; lean_object* v_res_899_; 
v_i_boxed_897_ = lean_unbox_usize(v_i_894_);
lean_dec(v_i_894_);
v_stop_boxed_898_ = lean_unbox_usize(v_stop_895_);
lean_dec(v_stop_895_);
v_res_899_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2(v_00_u03b1_892_, v_as_893_, v_i_boxed_897_, v_stop_boxed_898_, v_b_896_);
lean_dec_ref(v_as_893_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_900_, lean_object* v___x_901_, lean_object* v_k_902_, lean_object* v_range_903_, lean_object* v_b_904_, lean_object* v_i_905_, lean_object* v_hs_906_, lean_object* v_hl_907_){
_start:
{
lean_object* v___x_908_; 
v___x_908_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___redArg(v___x_901_, v_k_902_, v_range_903_, v_b_904_, v_i_905_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_909_, lean_object* v___x_910_, lean_object* v_k_911_, lean_object* v_range_912_, lean_object* v_b_913_, lean_object* v_i_914_, lean_object* v_hs_915_, lean_object* v_hl_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__0_spec__1(v_00_u03b1_909_, v___x_910_, v_k_911_, v_range_912_, v_b_913_, v_i_914_, v_hs_915_, v_hl_916_);
lean_dec_ref(v_range_912_);
lean_dec(v_k_911_);
lean_dec_ref(v___x_910_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_918_, lean_object* v_cs_919_, lean_object* v_init_920_, lean_object* v_x_921_){
_start:
{
lean_object* v___x_922_; 
v___x_922_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___redArg(v_cs_919_, v_init_920_, v_x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_923_, lean_object* v_cs_924_, lean_object* v_init_925_, lean_object* v_x_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__1_spec__3(v_00_u03b1_923_, v_cs_924_, v_init_925_, v_x_926_);
lean_dec(v_x_926_);
lean_dec_ref(v_cs_924_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5(lean_object* v_00_u03b1_928_, lean_object* v_as_929_, size_t v_i_930_, size_t v_stop_931_, lean_object* v_b_932_){
_start:
{
lean_object* v___x_933_; 
v___x_933_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___redArg(v_as_929_, v_i_930_, v_stop_931_, v_b_932_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b1_934_, lean_object* v_as_935_, lean_object* v_i_936_, lean_object* v_stop_937_, lean_object* v_b_938_){
_start:
{
size_t v_i_boxed_939_; size_t v_stop_boxed_940_; lean_object* v_res_941_; 
v_i_boxed_939_ = lean_unbox_usize(v_i_936_);
lean_dec(v_i_936_);
v_stop_boxed_940_ = lean_unbox_usize(v_stop_937_);
lean_dec(v_stop_937_);
v_res_941_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_DiscrTree_WideChildren_foldlM___at___00Lean_Meta_DiscrTree_WideChildren_toArray_spec__0_spec__2_spec__5(v_00_u03b1_934_, v_as_935_, v_i_boxed_939_, v_stop_boxed_940_, v_b_938_);
lean_dec_ref(v_as_935_);
return v_res_941_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__4(void){
_start:
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__2));
v___x_948_ = lean_string_length(v___x_947_);
return v___x_948_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_949_; lean_object* v___x_950_; 
v___x_949_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__4, &l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__4_once, _init_l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__4);
v___x_950_ = lean_nat_to_int(v___x_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg(lean_object* v_inst_967_, lean_object* v_x_968_){
_start:
{
switch(lean_ptr_tag(v_x_968_))
{
case 0:
{
lean_object* v_key_969_; lean_object* v_child_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; uint8_t v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
v_key_969_ = lean_ctor_get(v_x_968_, 0);
lean_inc(v_key_969_);
v_child_970_ = lean_ctor_get(v_x_968_, 1);
lean_inc_ref(v_child_970_);
lean_dec_ref_known(v_x_968_, 2);
v___x_971_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__1));
v___x_972_ = l_Lean_Meta_DiscrTree_Key_format(v_key_969_);
v___x_973_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_973_, 0, v___x_971_);
lean_ctor_set(v___x_973_, 1, v___x_972_);
v___x_974_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__1));
v___x_975_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_973_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
v___x_976_ = l_Lean_Meta_DiscrTree_Trie_format___redArg(v_inst_967_, v_child_970_);
v___x_977_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_975_);
lean_ctor_set(v___x_977_, 1, v___x_976_);
v___x_978_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5, &l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5_once, _init_l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5);
v___x_979_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6));
v___x_980_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
lean_ctor_set(v___x_980_, 1, v___x_977_);
v___x_981_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7));
v___x_982_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_982_, 0, v___x_980_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_983_, 0, v___x_978_);
lean_ctor_set(v___x_983_, 1, v___x_982_);
v___x_984_ = 0;
v___x_985_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_985_, 0, v___x_983_);
lean_ctor_set_uint8(v___x_985_, sizeof(void*)*1, v___x_984_);
v___x_986_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_986_, 0, v___x_985_);
lean_ctor_set_uint8(v___x_986_, sizeof(void*)*1, v___x_984_);
return v___x_986_;
}
case 1:
{
lean_object* v_vs_987_; lean_object* v_children_988_; lean_object* v___f_989_; lean_object* v___x_990_; lean_object* v___y_992_; lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v_vs_987_ = lean_ctor_get(v_x_968_, 0);
lean_inc_ref(v_vs_987_);
v_children_988_ = lean_ctor_get(v_x_968_, 1);
lean_inc_ref(v_children_988_);
lean_dec_ref_known(v_x_968_, 2);
lean_inc_ref(v_inst_967_);
v___f_989_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0), 2, 1);
lean_closure_set(v___f_989_, 0, v_inst_967_);
v___x_990_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__3));
v___x_1008_ = lean_array_get_size(v_vs_987_);
v___x_1009_ = lean_unsigned_to_nat(0u);
v___x_1010_ = lean_nat_dec_eq(v___x_1008_, v___x_1009_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1011_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__5));
v___x_1012_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___closed__7));
v___x_1013_ = lean_array_to_list(v_vs_987_);
v___x_1014_ = l_List_format___redArg(v_inst_967_, v___x_1013_);
v___x_1015_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1015_, 0, v___x_1012_);
lean_ctor_set(v___x_1015_, 1, v___x_1014_);
v___x_1016_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1011_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
v___y_992_ = v___x_1016_;
goto v___jp_991_;
}
else
{
lean_object* v___x_1017_; 
lean_dec_ref(v_vs_987_);
lean_dec_ref(v_inst_967_);
v___x_1017_ = lean_box(0);
v___y_992_ = v___x_1017_;
goto v___jp_991_;
}
v___jp_991_:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; uint8_t v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_993_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_990_);
lean_ctor_set(v___x_993_, 1, v___y_992_);
v___x_994_ = lean_array_to_list(v_children_988_);
v___x_995_ = lean_box(0);
v___x_996_ = l_List_mapTR_loop___redArg(v___f_989_, v___x_994_, v___x_995_);
v___x_997_ = l_Std_Format_join(v___x_996_);
v___x_998_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_993_);
lean_ctor_set(v___x_998_, 1, v___x_997_);
v___x_999_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5, &l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5_once, _init_l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5);
v___x_1000_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6));
v___x_1001_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set(v___x_1001_, 1, v___x_998_);
v___x_1002_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7));
v___x_1003_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1001_);
lean_ctor_set(v___x_1003_, 1, v___x_1002_);
v___x_1004_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1004_, 0, v___x_999_);
lean_ctor_set(v___x_1004_, 1, v___x_1003_);
v___x_1005_ = 0;
v___x_1006_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1006_, 0, v___x_1004_);
lean_ctor_set_uint8(v___x_1006_, sizeof(void*)*1, v___x_1005_);
v___x_1007_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1007_, 0, v___x_1006_);
lean_ctor_set_uint8(v___x_1007_, sizeof(void*)*1, v___x_1005_);
return v___x_1007_;
}
}
case 2:
{
lean_object* v_t_1018_; lean_object* v___x_1019_; 
v_t_1018_ = lean_ctor_get(v_x_968_, 0);
lean_inc_ref(v_t_1018_);
lean_dec_ref_known(v_x_968_, 1);
v___x_1019_ = lean_thunk_get_own(v_t_1018_);
lean_dec_ref(v_t_1018_);
v_x_968_ = v___x_1019_;
goto _start;
}
case 3:
{
lean_object* v___x_1021_; 
v___x_1021_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_x_968_);
v_x_968_ = v___x_1021_;
goto _start;
}
default: 
{
lean_object* v_vs_1023_; lean_object* v_children_1024_; lean_object* v___x_1026_; uint8_t v_isShared_1027_; uint8_t v_isSharedCheck_1033_; 
v_vs_1023_ = lean_ctor_get(v_x_968_, 0);
v_children_1024_ = lean_ctor_get(v_x_968_, 1);
v_isSharedCheck_1033_ = !lean_is_exclusive(v_x_968_);
if (v_isSharedCheck_1033_ == 0)
{
v___x_1026_ = v_x_968_;
v_isShared_1027_ = v_isSharedCheck_1033_;
goto v_resetjp_1025_;
}
else
{
lean_inc(v_children_1024_);
lean_inc(v_vs_1023_);
lean_dec(v_x_968_);
v___x_1026_ = lean_box(0);
v_isShared_1027_ = v_isSharedCheck_1033_;
goto v_resetjp_1025_;
}
v_resetjp_1025_:
{
lean_object* v___x_1028_; lean_object* v___x_1030_; 
v___x_1028_ = l_Lean_Meta_DiscrTree_WideChildren_toArray___redArg(v_children_1024_);
lean_dec_ref(v_children_1024_);
if (v_isShared_1027_ == 0)
{
lean_ctor_set_tag(v___x_1026_, 1);
lean_ctor_set(v___x_1026_, 1, v___x_1028_);
v___x_1030_ = v___x_1026_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v_vs_1023_);
lean_ctor_set(v_reuseFailAlloc_1032_, 1, v___x_1028_);
v___x_1030_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
v_x_968_ = v___x_1030_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0(lean_object* v_inst_1034_, lean_object* v_x_1035_){
_start:
{
lean_object* v_fst_1036_; lean_object* v_snd_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1058_; 
v_fst_1036_ = lean_ctor_get(v_x_1035_, 0);
v_snd_1037_ = lean_ctor_get(v_x_1035_, 1);
v_isSharedCheck_1058_ = !lean_is_exclusive(v_x_1035_);
if (v_isSharedCheck_1058_ == 0)
{
v___x_1039_ = v_x_1035_;
v_isShared_1040_ = v_isSharedCheck_1058_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_snd_1037_);
lean_inc(v_fst_1036_);
lean_dec(v_x_1035_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1058_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1045_; 
v___x_1041_ = lean_box(1);
v___x_1042_ = l_Lean_Meta_DiscrTree_Key_format(v_fst_1036_);
v___x_1043_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__1));
if (v_isShared_1040_ == 0)
{
lean_ctor_set_tag(v___x_1039_, 5);
lean_ctor_set(v___x_1039_, 1, v___x_1043_);
lean_ctor_set(v___x_1039_, 0, v___x_1042_);
v___x_1045_ = v___x_1039_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v___x_1042_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v___x_1043_);
v___x_1045_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; uint8_t v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1046_ = l_Lean_Meta_DiscrTree_Trie_format___redArg(v_inst_1034_, v_snd_1037_);
v___x_1047_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1045_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
v___x_1048_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5, &l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5_once, _init_l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5);
v___x_1049_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6));
v___x_1050_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1049_);
lean_ctor_set(v___x_1050_, 1, v___x_1047_);
v___x_1051_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7));
v___x_1052_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1050_);
lean_ctor_set(v___x_1052_, 1, v___x_1051_);
v___x_1053_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1053_, 0, v___x_1048_);
lean_ctor_set(v___x_1053_, 1, v___x_1052_);
v___x_1054_ = 0;
v___x_1055_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1055_, 0, v___x_1053_);
lean_ctor_set_uint8(v___x_1055_, sizeof(void*)*1, v___x_1054_);
v___x_1056_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1041_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
return v___x_1056_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_Trie_format(lean_object* v_00_u03b1_1059_, lean_object* v_inst_1060_, lean_object* v_x_1061_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = l_Lean_Meta_DiscrTree_Trie_format___redArg(v_inst_1060_, v_x_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormatTrie___redArg(lean_object* v_inst_1063_){
_start:
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_format), 3, 2);
lean_closure_set(v___x_1064_, 0, lean_box(0));
lean_closure_set(v___x_1064_, 1, v_inst_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormatTrie(lean_object* v_00_u03b1_1065_, lean_object* v_inst_1066_){
_start:
{
lean_object* v___x_1067_; 
v___x_1067_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_Trie_format), 3, 2);
lean_closure_set(v___x_1067_, 0, lean_box(0));
lean_closure_set(v___x_1067_, 1, v_inst_1066_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_format___redArg___lam__0(lean_object* v_inst_1068_, lean_object* v_p_1069_, lean_object* v_k_1070_, lean_object* v_c_1071_){
_start:
{
lean_object* v_fst_1072_; lean_object* v_snd_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1102_; 
v_fst_1072_ = lean_ctor_get(v_p_1069_, 0);
v_snd_1073_ = lean_ctor_get(v_p_1069_, 1);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_p_1069_);
if (v_isSharedCheck_1102_ == 0)
{
v___x_1075_ = v_p_1069_;
v_isShared_1076_ = v_isSharedCheck_1102_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_snd_1073_);
lean_inc(v_fst_1072_);
lean_dec(v_p_1069_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1102_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
uint8_t v___x_1077_; lean_object* v___y_1079_; uint8_t v___x_1099_; 
v___x_1077_ = 0;
v___x_1099_ = lean_unbox(v_fst_1072_);
lean_dec(v_fst_1072_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; 
v___x_1100_ = lean_box(1);
v___y_1079_ = v___x_1100_;
goto v___jp_1078_;
}
else
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_box(0);
v___y_1079_ = v___x_1101_;
goto v___jp_1078_;
}
v___jp_1078_:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; uint8_t v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1097_; 
lean_inc(v___y_1079_);
v___x_1080_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1080_, 0, v_snd_1073_);
lean_ctor_set(v___x_1080_, 1, v___y_1079_);
v___x_1081_ = l_Lean_Meta_DiscrTree_Key_format(v_k_1070_);
v___x_1082_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__1));
v___x_1083_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1081_);
lean_ctor_set(v___x_1083_, 1, v___x_1082_);
v___x_1084_ = l_Lean_Meta_DiscrTree_Trie_format___redArg(v_inst_1068_, v_c_1071_);
v___x_1085_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___x_1083_);
lean_ctor_set(v___x_1085_, 1, v___x_1084_);
v___x_1086_ = lean_obj_once(&l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5, &l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5_once, _init_l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__5);
v___x_1087_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__6));
v___x_1088_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1087_);
lean_ctor_set(v___x_1088_, 1, v___x_1085_);
v___x_1089_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Trie_format___redArg___lam__0___closed__7));
v___x_1090_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1088_);
lean_ctor_set(v___x_1090_, 1, v___x_1089_);
v___x_1091_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1086_);
lean_ctor_set(v___x_1091_, 1, v___x_1090_);
v___x_1092_ = 0;
v___x_1093_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1093_, 0, v___x_1091_);
lean_ctor_set_uint8(v___x_1093_, sizeof(void*)*1, v___x_1092_);
v___x_1094_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1080_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
v___x_1095_ = lean_box(v___x_1077_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 1, v___x_1094_);
lean_ctor_set(v___x_1075_, 0, v___x_1095_);
v___x_1097_ = v___x_1075_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1095_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v___x_1094_);
v___x_1097_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
return v___x_1097_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_format___redArg(lean_object* v_inst_1107_, lean_object* v_d_1108_){
_start:
{
lean_object* v___f_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v_snd_1112_; uint8_t v___x_1113_; lean_object* v___x_1114_; 
v___f_1109_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_format___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1109_, 0, v_inst_1107_);
v___x_1110_ = ((lean_object*)(l_Lean_Meta_DiscrTree_format___redArg___closed__0));
v___x_1111_ = l_Lean_PersistentHashMap_foldl___redArg(v_d_1108_, v___f_1109_, v___x_1110_);
v_snd_1112_ = lean_ctor_get(v___x_1111_, 1);
lean_inc(v_snd_1112_);
lean_dec(v___x_1111_);
v___x_1113_ = 0;
v___x_1114_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_1114_, 0, v_snd_1112_);
lean_ctor_set_uint8(v___x_1114_, sizeof(void*)*1, v___x_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_format(lean_object* v_00_u03b1_1115_, lean_object* v_inst_1116_, lean_object* v_d_1117_){
_start:
{
lean_object* v___x_1118_; 
v___x_1118_ = l_Lean_Meta_DiscrTree_format___redArg(v_inst_1116_, v_d_1117_);
return v___x_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormat___redArg(lean_object* v_inst_1119_){
_start:
{
lean_object* v___x_1120_; 
v___x_1120_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_format), 3, 2);
lean_closure_set(v___x_1120_, 0, lean_box(0));
lean_closure_set(v___x_1120_, 1, v_inst_1119_);
return v___x_1120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_instToFormat(lean_object* v_00_u03b1_1121_, lean_object* v_inst_1122_){
_start:
{
lean_object* v___x_1123_; 
v___x_1123_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_format), 3, 2);
lean_closure_set(v___x_1123_, 0, lean_box(0));
lean_closure_set(v___x_1123_, 1, v_inst_1122_);
return v___x_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___redArg(lean_object* v_a_1124_){
_start:
{
lean_object* v___x_1126_; 
v___x_1126_ = lean_st_ref_get(v_a_1124_);
if (lean_obj_tag(v___x_1126_) == 1)
{
lean_object* v_head_1127_; lean_object* v_tail_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v_head_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_head_1127_);
v_tail_1128_ = lean_ctor_get(v___x_1126_, 1);
lean_inc(v_tail_1128_);
lean_dec_ref_known(v___x_1126_, 2);
v___x_1129_ = lean_st_ref_swap(v_a_1124_, v_tail_1128_);
lean_dec(v___x_1129_);
v___x_1130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1130_, 0, v_head_1127_);
v___x_1131_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
return v___x_1131_;
}
else
{
lean_object* v___x_1132_; lean_object* v___x_1133_; 
lean_dec(v___x_1126_);
v___x_1132_ = lean_box(0);
v___x_1133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
return v___x_1133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___redArg___boxed(lean_object* v_a_1134_, lean_object* v_a_1135_){
_start:
{
lean_object* v_res_1136_; 
v_res_1136_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___redArg(v_a_1134_);
lean_dec(v_a_1134_);
return v_res_1136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f(lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_){
_start:
{
lean_object* v___x_1141_; 
v___x_1141_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___redArg(v_a_1137_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___boxed(lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f(v_a_1142_, v_a_1143_, v_a_1144_);
lean_dec(v_a_1144_);
lean_dec_ref(v_a_1143_);
lean_dec(v_a_1142_);
return v_res_1146_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = lean_box(1);
v___x_1148_ = l_Lean_MessageData_ofFormat(v___x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg(lean_object* v_as_1149_, size_t v_sz_1150_, size_t v_i_1151_, lean_object* v_b_1152_){
_start:
{
uint8_t v___x_1154_; 
v___x_1154_ = lean_usize_dec_lt(v_i_1151_, v_sz_1150_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; 
v___x_1155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1155_, 0, v_b_1152_);
return v___x_1155_;
}
else
{
lean_object* v_a_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; size_t v___x_1160_; size_t v___x_1161_; 
v_a_1156_ = lean_array_uget_borrowed(v_as_1149_, v_i_1151_);
v___x_1157_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___closed__0);
v___x_1158_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1158_, 0, v_b_1152_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
lean_inc(v_a_1156_);
v___x_1159_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v_a_1156_);
v___x_1160_ = ((size_t)1ULL);
v___x_1161_ = lean_usize_add(v_i_1151_, v___x_1160_);
v_i_1151_ = v___x_1161_;
v_b_1152_ = v___x_1159_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg___boxed(lean_object* v_as_1163_, lean_object* v_sz_1164_, lean_object* v_i_1165_, lean_object* v_b_1166_, lean_object* v___y_1167_){
_start:
{
size_t v_sz_boxed_1168_; size_t v_i_boxed_1169_; lean_object* v_res_1170_; 
v_sz_boxed_1168_ = lean_unbox_usize(v_sz_1164_);
lean_dec(v_sz_1164_);
v_i_boxed_1169_ = lean_unbox_usize(v_i_1165_);
lean_dec(v_i_1165_);
v_res_1170_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg(v_as_1163_, v_sz_boxed_1168_, v_i_boxed_1169_, v_b_1166_);
lean_dec_ref(v_as_1163_);
return v_res_1170_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__1(void){
_start:
{
lean_object* v___x_1172_; lean_object* v_r_1173_; 
v___x_1172_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__0));
v_r_1173_ = l_Lean_stringToMessageData(v___x_1172_);
return v_r_1173_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp(lean_object* v_f_1174_, lean_object* v_args_1175_, uint8_t v_parenIfNonAtomic_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_){
_start:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1180_ = lean_array_get_size(v_args_1175_);
v___x_1181_ = lean_unsigned_to_nat(0u);
v___x_1182_ = lean_nat_dec_eq(v___x_1180_, v___x_1181_);
if (v___x_1182_ == 0)
{
lean_object* v_r_1183_; size_t v_sz_1184_; size_t v___x_1185_; lean_object* v___x_1186_; 
v_r_1183_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__1, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__1_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___closed__1);
v_sz_1184_ = lean_array_size(v_args_1175_);
v___x_1185_ = ((size_t)0ULL);
v___x_1186_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg(v_args_1175_, v_sz_1184_, v___x_1185_, v_r_1183_);
if (lean_ptr_tag(v___x_1186_) == 0)
{
lean_object* v_a_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1202_; 
v_a_1187_ = lean_ctor_get(v___x_1186_, 0);
v_isSharedCheck_1202_ = !lean_is_exclusive(v___x_1186_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1189_ = v___x_1186_;
v_isShared_1190_ = v_isSharedCheck_1202_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_a_1187_);
lean_dec(v___x_1186_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1202_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; 
v___x_1191_ = lean_unsigned_to_nat(2u);
v___x_1192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1191_);
lean_ctor_set(v___x_1192_, 1, v_a_1187_);
v___x_1193_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1193_, 0, v_f_1174_);
lean_ctor_set(v___x_1193_, 1, v___x_1192_);
if (v_parenIfNonAtomic_1176_ == 0)
{
lean_object* v___x_1194_; lean_object* v___x_1196_; 
v___x_1194_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1193_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 0, v___x_1194_);
v___x_1196_ = v___x_1189_;
goto v_reusejp_1195_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v___x_1194_);
v___x_1196_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1195_;
}
v_reusejp_1195_:
{
return v___x_1196_;
}
}
else
{
lean_object* v___x_1198_; lean_object* v___x_1200_; 
v___x_1198_ = l_Lean_MessageData_paren(v___x_1193_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 0, v___x_1198_);
v___x_1200_ = v___x_1189_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
}
}
}
}
else
{
lean_dec_ref(v_f_1174_);
return v___x_1186_;
}
}
else
{
lean_object* v___x_1203_; 
v___x_1203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1203_, 0, v_f_1174_);
return v___x_1203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp___boxed(lean_object* v_f_1204_, lean_object* v_args_1205_, lean_object* v_parenIfNonAtomic_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_){
_start:
{
uint8_t v_parenIfNonAtomic_boxed_1210_; lean_object* v_res_1211_; 
v_parenIfNonAtomic_boxed_1210_ = lean_unbox(v_parenIfNonAtomic_1206_);
v_res_1211_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp(v_f_1204_, v_args_1205_, v_parenIfNonAtomic_boxed_1210_, v_a_1207_, v_a_1208_);
lean_dec(v_a_1208_);
lean_dec_ref(v_a_1207_);
lean_dec_ref(v_args_1205_);
return v_res_1211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0(lean_object* v_as_1212_, size_t v_sz_1213_, size_t v_i_1214_, lean_object* v_b_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v___x_1219_; 
v___x_1219_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___redArg(v_as_1212_, v_sz_1213_, v_i_1214_, v_b_1215_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0___boxed(lean_object* v_as_1220_, lean_object* v_sz_1221_, lean_object* v_i_1222_, lean_object* v_b_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
size_t v_sz_boxed_1227_; size_t v_i_boxed_1228_; lean_object* v_res_1229_; 
v_sz_boxed_1227_ = lean_unbox_usize(v_sz_1221_);
lean_dec(v_sz_1221_);
v_i_boxed_1228_ = lean_unbox_usize(v_i_1222_);
lean_dec(v_i_1222_);
v_res_1229_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp_spec__0(v_as_1220_, v_sz_boxed_1227_, v_i_boxed_1228_, v_b_1223_, v___y_1224_, v___y_1225_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
lean_dec_ref(v_as_1220_);
return v_res_1229_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0(void){
_start:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1230_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0, &l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__0);
v___x_1231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
return v___x_1231_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1232_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0);
v___x_1233_ = lean_unsigned_to_nat(0u);
v___x_1234_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
lean_ctor_set(v___x_1234_, 1, v___x_1233_);
lean_ctor_set(v___x_1234_, 2, v___x_1233_);
lean_ctor_set(v___x_1234_, 3, v___x_1233_);
lean_ctor_set(v___x_1234_, 4, v___x_1232_);
lean_ctor_set(v___x_1234_, 5, v___x_1232_);
lean_ctor_set(v___x_1234_, 6, v___x_1232_);
lean_ctor_set(v___x_1234_, 7, v___x_1232_);
lean_ctor_set(v___x_1234_, 8, v___x_1232_);
lean_ctor_set(v___x_1234_, 9, v___x_1232_);
lean_ctor_set(v___x_1234_, 10, v___x_1232_);
return v___x_1234_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__2(void){
_start:
{
lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1235_ = lean_unsigned_to_nat(32u);
v___x_1236_ = lean_mk_empty_array_with_capacity(v___x_1235_);
v___x_1237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1237_, 0, v___x_1236_);
return v___x_1237_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__3(void){
_start:
{
size_t v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v___x_1238_ = ((size_t)5ULL);
v___x_1239_ = lean_unsigned_to_nat(0u);
v___x_1240_ = lean_unsigned_to_nat(32u);
v___x_1241_ = lean_mk_empty_array_with_capacity(v___x_1240_);
v___x_1242_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__2);
v___x_1243_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1243_, 0, v___x_1242_);
lean_ctor_set(v___x_1243_, 1, v___x_1241_);
lean_ctor_set(v___x_1243_, 2, v___x_1239_);
lean_ctor_set(v___x_1243_, 3, v___x_1239_);
lean_ctor_set_usize(v___x_1243_, 4, v___x_1238_);
return v___x_1243_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4(void){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1244_ = lean_box(1);
v___x_1245_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__3);
v___x_1246_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__0);
v___x_1247_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1246_);
lean_ctor_set(v___x_1247_, 1, v___x_1245_);
lean_ctor_set(v___x_1247_, 2, v___x_1244_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11(lean_object* v_msgData_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v___x_1252_; lean_object* v_toCold_1253_; lean_object* v_env_1254_; lean_object* v_options_1255_; uint8_t v___x_1256_; lean_object* v_env_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1252_ = lean_st_ref_get(v___y_1250_);
v_toCold_1253_ = lean_ctor_get(v___y_1249_, 0);
v_env_1254_ = lean_ctor_get(v___x_1252_, 0);
lean_inc_ref(v_env_1254_);
lean_dec(v___x_1252_);
v_options_1255_ = lean_ctor_get(v_toCold_1253_, 2);
v___x_1256_ = 0;
v_env_1257_ = l_Lean_Environment_setRecordingDeps(v_env_1254_, v___x_1256_);
v___x_1258_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1);
v___x_1259_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4);
lean_inc_ref(v_options_1255_);
v___x_1260_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1260_, 0, v_env_1257_);
lean_ctor_set(v___x_1260_, 1, v___x_1258_);
lean_ctor_set(v___x_1260_, 2, v___x_1259_);
lean_ctor_set(v___x_1260_, 3, v_options_1255_);
v___x_1261_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1260_);
lean_ctor_set(v___x_1261_, 1, v_msgData_1248_);
v___x_1262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___boxed(lean_object* v_msgData_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11(v_msgData_1263_, v___y_1264_, v___y_1265_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___redArg(lean_object* v_msg_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_ref_1272_; lean_object* v___x_1273_; lean_object* v_a_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1282_; 
v_ref_1272_ = lean_ctor_get(v___y_1269_, 2);
v___x_1273_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11(v_msg_1268_, v___y_1269_, v___y_1270_);
v_a_1274_ = lean_ctor_get(v___x_1273_, 0);
v_isSharedCheck_1282_ = !lean_is_exclusive(v___x_1273_);
if (v_isSharedCheck_1282_ == 0)
{
v___x_1276_ = v___x_1273_;
v_isShared_1277_ = v_isSharedCheck_1282_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_a_1274_);
lean_dec(v___x_1273_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1282_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1278_; lean_object* v___x_1280_; 
lean_inc(v_ref_1272_);
v___x_1278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1278_, 0, v_ref_1272_);
lean_ctor_set(v___x_1278_, 1, v_a_1274_);
if (v_isShared_1277_ == 0)
{
lean_ctor_set_tag(v___x_1276_, 1);
lean_ctor_set(v___x_1276_, 0, v___x_1278_);
v___x_1280_ = v___x_1276_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v___x_1278_);
v___x_1280_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
return v___x_1280_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___redArg___boxed(lean_object* v_msg_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v_res_1287_; 
v_res_1287_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___redArg(v_msg_1283_, v___y_1284_, v___y_1285_);
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
return v_res_1287_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___redArg(lean_object* v_ref_1288_, lean_object* v_msg_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
lean_object* v_toCold_1294_; lean_object* v_currRecDepth_1295_; lean_object* v_ref_1296_; uint16_t v_optionFlags_1297_; uint8_t v_suppressElabErrors_1298_; uint8_t v_checkDeprecated_1299_; uint8_t v_isRecordingDeps_1300_; lean_object* v_ref_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; 
v_toCold_1294_ = lean_ctor_get(v___y_1291_, 0);
v_currRecDepth_1295_ = lean_ctor_get(v___y_1291_, 1);
v_ref_1296_ = lean_ctor_get(v___y_1291_, 2);
v_optionFlags_1297_ = lean_ctor_get_uint16(v___y_1291_, sizeof(void*)*3);
v_suppressElabErrors_1298_ = lean_ctor_get_uint8(v___y_1291_, sizeof(void*)*3 + 2);
v_checkDeprecated_1299_ = lean_ctor_get_uint8(v___y_1291_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1300_ = lean_ctor_get_uint8(v___y_1291_, sizeof(void*)*3 + 4);
v_ref_1301_ = l_Lean_replaceRef(v_ref_1288_, v_ref_1296_);
lean_inc(v_currRecDepth_1295_);
lean_inc_ref(v_toCold_1294_);
v___x_1302_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1302_, 0, v_toCold_1294_);
lean_ctor_set(v___x_1302_, 1, v_currRecDepth_1295_);
lean_ctor_set(v___x_1302_, 2, v_ref_1301_);
lean_ctor_set_uint16(v___x_1302_, sizeof(void*)*3, v_optionFlags_1297_);
lean_ctor_set_uint8(v___x_1302_, sizeof(void*)*3 + 2, v_suppressElabErrors_1298_);
lean_ctor_set_uint8(v___x_1302_, sizeof(void*)*3 + 3, v_checkDeprecated_1299_);
lean_ctor_set_uint8(v___x_1302_, sizeof(void*)*3 + 4, v_isRecordingDeps_1300_);
v___x_1303_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___redArg(v_msg_1289_, v___x_1302_, v___y_1292_);
lean_dec_ref_known(v___x_1302_, 3);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_ref_1304_, lean_object* v_msg_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_){
_start:
{
lean_object* v_res_1310_; 
v_res_1310_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___redArg(v_ref_1304_, v_msg_1305_, v___y_1306_, v___y_1307_, v___y_1308_);
lean_dec(v___y_1308_);
lean_dec_ref(v___y_1307_);
lean_dec(v___y_1306_);
lean_dec(v_ref_1304_);
return v_res_1310_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1312_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__0));
v___x_1313_ = l_Lean_stringToMessageData(v___x_1312_);
return v___x_1313_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__2));
v___x_1316_ = l_Lean_stringToMessageData(v___x_1315_);
return v___x_1316_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; 
v___x_1318_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__4));
v___x_1319_ = l_Lean_stringToMessageData(v___x_1318_);
return v___x_1319_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__7(void){
_start:
{
lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__6));
v___x_1322_ = l_Lean_stringToMessageData(v___x_1321_);
return v___x_1322_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__9(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__8));
v___x_1325_ = l_Lean_stringToMessageData(v___x_1324_);
return v___x_1325_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__11(void){
_start:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1327_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__10));
v___x_1328_ = l_Lean_stringToMessageData(v___x_1327_);
return v___x_1328_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__13(void){
_start:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1330_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__12));
v___x_1331_ = l_Lean_stringToMessageData(v___x_1330_);
return v___x_1331_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__15(void){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1333_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__14));
v___x_1334_ = l_Lean_stringToMessageData(v___x_1333_);
return v___x_1334_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__17(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1336_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__16));
v___x_1337_ = l_Lean_stringToMessageData(v___x_1336_);
return v___x_1337_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__19(void){
_start:
{
lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1339_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__18));
v___x_1340_ = l_Lean_stringToMessageData(v___x_1339_);
return v___x_1340_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__21(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__20));
v___x_1343_ = l_Lean_stringToMessageData(v___x_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg(lean_object* v_msg_1344_, lean_object* v_declHint_1345_, lean_object* v___y_1346_){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v_env_1350_; uint8_t v___x_1351_; 
v___x_1348_ = lean_box(0);
v___x_1349_ = lean_st_ref_get(v___y_1346_);
v_env_1350_ = lean_ctor_get(v___x_1349_, 0);
lean_inc_ref(v_env_1350_);
lean_dec(v___x_1349_);
v___x_1351_ = l_Lean_Name_isAnonymous(v_declHint_1345_);
if (v___x_1351_ == 0)
{
uint8_t v_isExporting_1352_; 
v_isExporting_1352_ = lean_ctor_get_uint8(v_env_1350_, sizeof(void*)*13);
if (v_isExporting_1352_ == 0)
{
lean_object* v___x_1353_; 
lean_dec_ref(v_env_1350_);
lean_dec(v_declHint_1345_);
v___x_1353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1353_, 0, v_msg_1344_);
return v___x_1353_;
}
else
{
lean_object* v___x_1354_; uint8_t v___x_1355_; 
lean_inc_ref(v_env_1350_);
v___x_1354_ = l_Lean_Environment_setExporting(v_env_1350_, v___x_1351_);
v___x_1355_ = l_Lean_Environment_contains(v___x_1354_, v_declHint_1345_, v_isExporting_1352_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; 
lean_dec_ref(v___x_1354_);
lean_dec_ref(v_env_1350_);
lean_dec(v_declHint_1345_);
v___x_1356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1356_, 0, v_msg_1344_);
return v___x_1356_;
}
else
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v_c_1362_; lean_object* v___x_1363_; 
v___x_1357_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__1);
v___x_1358_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10_spec__11___closed__4);
v___x_1359_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1354_);
v___x_1360_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1354_);
lean_ctor_set(v___x_1360_, 1, v___x_1357_);
lean_ctor_set(v___x_1360_, 2, v___x_1358_);
lean_ctor_set(v___x_1360_, 3, v___x_1359_);
lean_inc(v_declHint_1345_);
v___x_1361_ = l_Lean_MessageData_ofConstName(v_declHint_1345_, v___x_1351_);
v_c_1362_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_1362_, 0, v___x_1360_);
lean_ctor_set(v_c_1362_, 1, v___x_1361_);
v___x_1363_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1354_, v_declHint_1345_);
lean_dec_ref(v___x_1354_);
if (!lean_is_scalar(v___x_1363_))
{
lean_object* v_val_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1424_; 
v_val_1371_ = lean_ctor_get(v___x_1363_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1363_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1373_ = v___x_1363_;
v_isShared_1374_ = v_isSharedCheck_1424_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_val_1371_);
lean_dec(v___x_1363_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1424_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1375_; lean_object* v_modules_1376_; lean_object* v_moduleNames_1377_; lean_object* v_mod_1378_; uint8_t v___x_1393_; 
v___x_1375_ = l_Lean_Environment_header(v_env_1350_);
lean_dec_ref(v_env_1350_);
v_modules_1376_ = lean_ctor_get(v___x_1375_, 3);
lean_inc_ref(v_modules_1376_);
v_moduleNames_1377_ = lean_ctor_get(v___x_1375_, 4);
lean_inc_ref(v_moduleNames_1377_);
lean_dec_ref(v___x_1375_);
v_mod_1378_ = lean_array_get(v___x_1348_, v_moduleNames_1377_, v_val_1371_);
lean_dec_ref(v_moduleNames_1377_);
v___x_1393_ = l_Lean_isPrivateName(v_declHint_1345_);
lean_dec(v_declHint_1345_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1394_; uint8_t v___x_1395_; 
v___x_1394_ = lean_array_get_size(v_modules_1376_);
v___x_1395_ = lean_nat_dec_lt(v_val_1371_, v___x_1394_);
if (v___x_1395_ == 0)
{
lean_dec_ref(v_modules_1376_);
lean_dec(v_val_1371_);
goto v___jp_1379_;
}
else
{
lean_object* v___x_1396_; lean_object* v_toImport_1397_; uint8_t v_isExported_1398_; 
v___x_1396_ = lean_array_fget(v_modules_1376_, v_val_1371_);
lean_dec(v_val_1371_);
lean_dec_ref(v_modules_1376_);
v_toImport_1397_ = lean_ctor_get(v___x_1396_, 0);
lean_inc_ref(v_toImport_1397_);
lean_dec(v___x_1396_);
v_isExported_1398_ = lean_ctor_get_uint8(v_toImport_1397_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1397_);
if (v_isExported_1398_ == 0)
{
goto v___jp_1379_;
}
else
{
lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; 
lean_del_object(v___x_1373_);
v___x_1399_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__11);
v___x_1400_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
lean_ctor_set(v___x_1400_, 1, v_c_1362_);
v___x_1401_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__13);
v___x_1402_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1402_, 0, v___x_1400_);
lean_ctor_set(v___x_1402_, 1, v___x_1401_);
v___x_1403_ = l_Lean_MessageData_ofName(v_mod_1378_);
lean_inc_ref(v___x_1403_);
v___x_1404_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1402_);
lean_ctor_set(v___x_1404_, 1, v___x_1403_);
v___x_1405_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__15);
v___x_1406_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1404_);
lean_ctor_set(v___x_1406_, 1, v___x_1405_);
v___x_1407_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1407_, 0, v___x_1406_);
lean_ctor_set(v___x_1407_, 1, v___x_1403_);
v___x_1408_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__17);
v___x_1409_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1407_);
lean_ctor_set(v___x_1409_, 1, v___x_1408_);
v___x_1410_ = l_Lean_MessageData_note(v___x_1409_);
v___x_1411_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1411_, 0, v_msg_1344_);
lean_ctor_set(v___x_1411_, 1, v___x_1410_);
v___x_1412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1412_, 0, v___x_1411_);
return v___x_1412_;
}
}
}
else
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; 
lean_dec_ref(v_modules_1376_);
lean_del_object(v___x_1373_);
lean_dec(v_val_1371_);
v___x_1413_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1);
v___x_1414_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
lean_ctor_set(v___x_1414_, 1, v_c_1362_);
v___x_1415_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__19);
v___x_1416_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1414_);
lean_ctor_set(v___x_1416_, 1, v___x_1415_);
v___x_1417_ = l_Lean_MessageData_ofName(v_mod_1378_);
v___x_1418_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1418_, 0, v___x_1416_);
lean_ctor_set(v___x_1418_, 1, v___x_1417_);
v___x_1419_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__21);
v___x_1420_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1418_);
lean_ctor_set(v___x_1420_, 1, v___x_1419_);
v___x_1421_ = l_Lean_MessageData_note(v___x_1420_);
v___x_1422_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1422_, 0, v_msg_1344_);
lean_ctor_set(v___x_1422_, 1, v___x_1421_);
v___x_1423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1422_);
return v___x_1423_;
}
v___jp_1379_:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1391_; 
v___x_1380_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__5);
v___x_1381_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1381_, 0, v___x_1380_);
lean_ctor_set(v___x_1381_, 1, v_c_1362_);
v___x_1382_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__7);
v___x_1383_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1381_);
lean_ctor_set(v___x_1383_, 1, v___x_1382_);
v___x_1384_ = l_Lean_MessageData_ofName(v_mod_1378_);
v___x_1385_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1383_);
lean_ctor_set(v___x_1385_, 1, v___x_1384_);
v___x_1386_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__9);
v___x_1387_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1385_);
lean_ctor_set(v___x_1387_, 1, v___x_1386_);
v___x_1388_ = l_Lean_MessageData_note(v___x_1387_);
v___x_1389_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1389_, 0, v_msg_1344_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
if (v_isShared_1374_ == 0)
{
lean_ctor_set_tag(v___x_1373_, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1389_);
v___x_1391_ = v___x_1373_;
goto v_reusejp_1390_;
}
else
{
lean_object* v_reuseFailAlloc_1392_; 
v_reuseFailAlloc_1392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1392_, 0, v___x_1389_);
v___x_1391_ = v_reuseFailAlloc_1392_;
goto v_reusejp_1390_;
}
v_reusejp_1390_:
{
return v___x_1391_;
}
}
}
}
else
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; 
lean_dec_ref(v_env_1350_);
lean_dec(v_declHint_1345_);
v___x_1364_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__1);
v___x_1365_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1364_);
lean_ctor_set(v___x_1365_, 1, v_c_1362_);
v___x_1366_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___closed__3);
v___x_1367_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1365_);
lean_ctor_set(v___x_1367_, 1, v___x_1366_);
v___x_1368_ = l_Lean_MessageData_note(v___x_1367_);
v___x_1369_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1369_, 0, v_msg_1344_);
lean_ctor_set(v___x_1369_, 1, v___x_1368_);
v___x_1370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
return v___x_1370_;
}
}
}
}
else
{
lean_object* v___x_1425_; 
lean_dec_ref(v_env_1350_);
lean_dec(v_declHint_1345_);
v___x_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1425_, 0, v_msg_1344_);
return v___x_1425_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg___boxed(lean_object* v_msg_1426_, lean_object* v_declHint_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg(v_msg_1426_, v_declHint_1427_, v___y_1428_);
lean_dec(v___y_1428_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7(lean_object* v_msg_1431_, lean_object* v_declHint_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
lean_object* v___x_1437_; lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1447_; 
v___x_1437_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg(v_msg_1431_, v_declHint_1432_, v___y_1435_);
v_a_1438_ = lean_ctor_get(v___x_1437_, 0);
v_isSharedCheck_1447_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1440_ = v___x_1437_;
v_isShared_1441_ = v_isSharedCheck_1447_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_dec(v___x_1437_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1447_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1445_; 
v___x_1442_ = l_Lean_unknownIdentifierMessageTag;
v___x_1443_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1443_, 0, v___x_1442_);
lean_ctor_set(v___x_1443_, 1, v_a_1438_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 0, v___x_1443_);
v___x_1445_ = v___x_1440_;
goto v_reusejp_1444_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___x_1443_);
v___x_1445_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1444_;
}
v_reusejp_1444_:
{
return v___x_1445_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7___boxed(lean_object* v_msg_1448_, lean_object* v_declHint_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7(v_msg_1448_, v_declHint_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
lean_dec(v___y_1452_);
lean_dec_ref(v___y_1451_);
lean_dec(v___y_1450_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(lean_object* v_ref_1455_, lean_object* v_msg_1456_, lean_object* v_declHint_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_){
_start:
{
lean_object* v___x_1462_; lean_object* v_a_1463_; lean_object* v___x_1464_; 
v___x_1462_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7(v_msg_1456_, v_declHint_1457_, v___y_1458_, v___y_1459_, v___y_1460_);
v_a_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc(v_a_1463_);
lean_dec_ref(v___x_1462_);
v___x_1464_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___redArg(v_ref_1455_, v_a_1463_, v___y_1458_, v___y_1459_, v___y_1460_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1465_, lean_object* v_msg_1466_, lean_object* v_declHint_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(v_ref_1465_, v_msg_1466_, v_declHint_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
lean_dec(v___y_1470_);
lean_dec_ref(v___y_1469_);
lean_dec(v___y_1468_);
lean_dec(v_ref_1465_);
return v_res_1472_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1474_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__0));
v___x_1475_ = l_Lean_stringToMessageData(v___x_1474_);
return v___x_1475_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1477_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__2));
v___x_1478_ = l_Lean_stringToMessageData(v___x_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_ref_1479_, lean_object* v_constName_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_){
_start:
{
lean_object* v___x_1485_; uint8_t v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1485_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__1);
v___x_1486_ = 0;
lean_inc(v_constName_1480_);
v___x_1487_ = l_Lean_MessageData_ofConstName(v_constName_1480_, v___x_1486_);
v___x_1488_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1488_, 0, v___x_1485_);
lean_ctor_set(v___x_1488_, 1, v___x_1487_);
v___x_1489_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___closed__3);
v___x_1490_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1488_);
lean_ctor_set(v___x_1490_, 1, v___x_1489_);
v___x_1491_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(v_ref_1479_, v___x_1490_, v_constName_1480_, v___y_1481_, v___y_1482_, v___y_1483_);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1492_, lean_object* v_constName_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_1492_, v_constName_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec(v_ref_1492_);
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg(lean_object* v_constName_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
lean_object* v_ref_1504_; lean_object* v___x_1505_; 
v_ref_1504_ = lean_ctor_get(v___y_1501_, 2);
v___x_1505_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_1504_, v_constName_1499_, v___y_1500_, v___y_1501_, v___y_1502_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg(v_constName_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v___y_1507_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0(lean_object* v_constName_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___x_1517_; lean_object* v_env_1518_; uint8_t v___x_1519_; lean_object* v___x_1520_; 
v___x_1517_ = lean_st_ref_get(v___y_1515_);
v_env_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc_ref(v_env_1518_);
lean_dec(v___x_1517_);
v___x_1519_ = 0;
v___x_1520_ = l_Lean_Environment_findConstVal_x3f(v_env_1518_, v_constName_1512_, v___x_1519_);
lean_dec_ref(v_env_1518_);
if (!lean_is_scalar(v___x_1520_))
{
lean_object* v_val_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1529_; 
lean_dec(v_constName_1512_);
v_val_1522_ = lean_ctor_get(v___x_1520_, 0);
v_isSharedCheck_1529_ = !lean_is_exclusive(v___x_1520_);
if (v_isSharedCheck_1529_ == 0)
{
v___x_1524_ = v___x_1520_;
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_val_1522_);
lean_dec(v___x_1520_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1527_; 
if (v_isShared_1525_ == 0)
{
lean_ctor_set_tag(v___x_1524_, 0);
v___x_1527_ = v___x_1524_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v_val_1522_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
return v___x_1527_;
}
}
}
else
{
lean_object* v___x_1521_; 
v___x_1521_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg(v_constName_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
return v___x_1521_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0___boxed(lean_object* v_constName_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0(v_constName_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
lean_dec(v___y_1531_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__1(lean_object* v_a_1536_, lean_object* v_a_1537_){
_start:
{
if (!lean_is_scalar(v_a_1536_))
{
lean_object* v_head_1539_; lean_object* v_tail_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1549_; 
v_head_1539_ = lean_ctor_get(v_a_1536_, 0);
v_tail_1540_ = lean_ctor_get(v_a_1536_, 1);
v_isSharedCheck_1549_ = !lean_is_exclusive(v_a_1536_);
if (v_isSharedCheck_1549_ == 0)
{
v___x_1542_ = v_a_1536_;
v_isShared_1543_ = v_isSharedCheck_1549_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_tail_1540_);
lean_inc(v_head_1539_);
lean_dec(v_a_1536_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1549_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1544_; lean_object* v___x_1546_; 
v___x_1544_ = l_Lean_mkLevelParam(v_head_1539_);
if (v_isShared_1543_ == 0)
{
lean_ctor_set(v___x_1542_, 1, v_a_1537_);
lean_ctor_set(v___x_1542_, 0, v___x_1544_);
v___x_1546_ = v___x_1542_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1548_; 
v_reuseFailAlloc_1548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1548_, 0, v___x_1544_);
lean_ctor_set(v_reuseFailAlloc_1548_, 1, v_a_1537_);
v___x_1546_ = v_reuseFailAlloc_1548_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
v_a_1536_ = v_tail_1540_;
v_a_1537_ = v___x_1546_;
goto _start;
}
}
}
else
{
lean_object* v___x_1538_; 
v___x_1538_ = l_List_reverse___redArg(v_a_1537_);
return v___x_1538_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0(lean_object* v_constName_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
lean_object* v___x_1555_; 
lean_inc(v_constName_1550_);
v___x_1555_ = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0(v_constName_1550_, v___y_1551_, v___y_1552_, v___y_1553_);
if (lean_ptr_tag(v___x_1555_) == 0)
{
lean_object* v_a_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1567_; 
v_a_1556_ = lean_ctor_get(v___x_1555_, 0);
v_isSharedCheck_1567_ = !lean_is_exclusive(v___x_1555_);
if (v_isSharedCheck_1567_ == 0)
{
v___x_1558_ = v___x_1555_;
v_isShared_1559_ = v_isSharedCheck_1567_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_a_1556_);
lean_dec(v___x_1555_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1567_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v_levelParams_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1565_; 
v_levelParams_1560_ = lean_ctor_get(v_a_1556_, 1);
lean_inc(v_levelParams_1560_);
lean_dec(v_a_1556_);
v___x_1561_ = lean_box(0);
v___x_1562_ = l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__1(v_levelParams_1560_, v___x_1561_);
v___x_1563_ = l_Lean_mkConst(v_constName_1550_, v___x_1562_);
if (v_isShared_1559_ == 0)
{
lean_ctor_set(v___x_1558_, 0, v___x_1563_);
v___x_1565_ = v___x_1558_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v___x_1563_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
return v___x_1565_;
}
}
}
else
{
lean_object* v_a_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1575_; 
lean_dec(v_constName_1550_);
v_a_1568_ = lean_ctor_get(v___x_1555_, 0);
v_isSharedCheck_1575_ = !lean_is_exclusive(v___x_1555_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1570_ = v___x_1555_;
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_a_1568_);
lean_dec(v___x_1555_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1575_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1573_; 
if (v_isShared_1571_ == 0)
{
v___x_1573_ = v___x_1570_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_a_1568_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0___boxed(lean_object* v_constName_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
lean_object* v_res_1581_; 
v_res_1581_ = l_Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0(v_constName_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
return v_res_1581_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__2(void){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__1));
v___x_1588_ = l_Lean_MessageData_ofFormat(v___x_1587_);
return v___x_1588_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__5(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1592_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__4));
v___x_1593_ = l_Lean_MessageData_ofFormat(v___x_1592_);
return v___x_1593_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__6(void){
_start:
{
lean_object* v___x_1594_; lean_object* v___x_1595_; 
v___x_1594_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Key_format___closed__4));
v___x_1595_ = l_Lean_stringToMessageData(v___x_1594_);
return v___x_1595_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__7(void){
_start:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; 
v___x_1596_ = ((lean_object*)(l_Lean_Meta_DiscrTree_Key_format___closed__6));
v___x_1597_ = l_Lean_stringToMessageData(v___x_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go(uint8_t v_parenIfNonAtomic_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_){
_start:
{
lean_object* v___x_1603_; 
v___x_1603_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_next_x3f___redArg(v_a_1599_);
if (lean_ptr_tag(v___x_1603_) == 0)
{
lean_object* v_a_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1729_; 
v_a_1604_ = lean_ctor_get(v___x_1603_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1603_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1606_ = v___x_1603_;
v_isShared_1607_ = v_isSharedCheck_1729_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_a_1604_);
lean_dec(v___x_1603_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1729_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
if (lean_obj_tag(v_a_1604_) == 1)
{
lean_object* v_val_1608_; 
v_val_1608_ = lean_ctor_get(v_a_1604_, 0);
lean_inc(v_val_1608_);
lean_dec_ref_known(v_a_1604_, 1);
switch(lean_obj_tag(v_val_1608_))
{
case 0:
{
lean_object* v___x_1609_; lean_object* v___x_1611_; 
v___x_1609_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__2, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__2_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__2);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1609_);
v___x_1611_ = v___x_1606_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v___x_1609_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
case 1:
{
lean_object* v___x_1613_; lean_object* v___x_1615_; 
v___x_1613_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__5, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__5_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__5);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1613_);
v___x_1615_ = v___x_1606_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v___x_1613_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
case 2:
{
lean_object* v_a_1617_; 
v_a_1617_ = lean_ctor_get(v_val_1608_, 0);
lean_inc_ref(v_a_1617_);
lean_dec_ref_known(v_val_1608_, 1);
switch(lean_ptr_tag(v_a_1617_))
{
case 0:
{
lean_object* v_val_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1630_; 
v_val_1618_ = lean_ctor_get(v_a_1617_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v_a_1617_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1620_ = v_a_1617_;
v_isShared_1621_ = v_isSharedCheck_1630_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_val_1618_);
lean_dec(v_a_1617_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1630_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1622_; lean_object* v___x_1624_; 
v___x_1622_ = l_Nat_reprFast(v_val_1618_);
lean_dec(v_val_1618_);
if (v_isShared_1621_ == 0)
{
lean_ctor_set_tag(v___x_1620_, 3);
lean_ctor_set(v___x_1620_, 0, v___x_1622_);
v___x_1624_ = v___x_1620_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1622_);
v___x_1624_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
lean_object* v___x_1625_; lean_object* v___x_1627_; 
v___x_1625_ = l_Lean_MessageData_ofFormat(v___x_1624_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1625_);
v___x_1627_ = v___x_1606_;
goto v_reusejp_1626_;
}
else
{
lean_object* v_reuseFailAlloc_1628_; 
v_reuseFailAlloc_1628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1628_, 0, v___x_1625_);
v___x_1627_ = v_reuseFailAlloc_1628_;
goto v_reusejp_1626_;
}
v_reusejp_1626_:
{
return v___x_1627_;
}
}
}
}
case 1:
{
lean_object* v_val_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1635_; 
v_val_1631_ = lean_ctor_get(v_a_1617_, 0);
lean_inc_ref(v_val_1631_);
lean_dec_ref_known(v_a_1617_, 1);
v___x_1632_ = l_String_quote(v_val_1631_);
v___x_1633_ = l_Lean_stringToMessageData(v___x_1632_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1633_);
v___x_1635_ = v___x_1606_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v___x_1633_);
v___x_1635_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
return v___x_1635_;
}
}
default: 
{
lean_object* v_val_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1641_; 
v_val_1637_ = lean_ctor_get(v_a_1617_, 0);
lean_inc_ref(v_val_1637_);
lean_dec_ref_known(v_a_1617_, 1);
v___x_1638_ = l_ByteArray_quote(v_val_1637_);
lean_dec_ref(v_val_1637_);
v___x_1639_ = l_Lean_stringToMessageData(v___x_1638_);
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1639_);
v___x_1641_ = v___x_1606_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v___x_1639_);
v___x_1641_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
return v___x_1641_;
}
}
}
}
case 3:
{
lean_object* v_a_1643_; lean_object* v_a_1644_; lean_object* v___x_1645_; 
lean_del_object(v___x_1606_);
v_a_1643_ = lean_ctor_get(v_val_1608_, 0);
lean_inc(v_a_1643_);
v_a_1644_ = lean_ctor_get(v_val_1608_, 1);
lean_inc(v_a_1644_);
lean_dec_ref_known(v_val_1608_, 2);
v___x_1645_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN(v_a_1644_, v_a_1599_, v_a_1600_, v_a_1601_);
lean_dec(v_a_1644_);
if (lean_ptr_tag(v___x_1645_) == 0)
{
lean_object* v_a_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; 
v_a_1646_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_a_1646_);
lean_dec_ref_known(v___x_1645_, 1);
v___x_1647_ = l_Lean_mkFVar(v_a_1643_);
v___x_1648_ = l_Lean_MessageData_ofExpr(v___x_1647_);
v___x_1649_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp(v___x_1648_, v_a_1646_, v_parenIfNonAtomic_1598_, v_a_1600_, v_a_1601_);
lean_dec(v_a_1646_);
return v___x_1649_;
}
else
{
lean_object* v_a_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1657_; 
lean_dec(v_a_1643_);
v_a_1650_ = lean_ctor_get(v___x_1645_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1645_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1652_ = v___x_1645_;
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_a_1650_);
lean_dec(v___x_1645_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1657_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v___x_1655_; 
if (v_isShared_1653_ == 0)
{
v___x_1655_ = v___x_1652_;
goto v_reusejp_1654_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_a_1650_);
v___x_1655_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1654_;
}
v_reusejp_1654_:
{
return v___x_1655_;
}
}
}
}
case 4:
{
lean_object* v_a_1658_; lean_object* v_a_1659_; lean_object* v___x_1660_; 
lean_del_object(v___x_1606_);
v_a_1658_ = lean_ctor_get(v_val_1608_, 0);
lean_inc(v_a_1658_);
v_a_1659_ = lean_ctor_get(v_val_1608_, 1);
lean_inc(v_a_1659_);
lean_dec_ref_known(v_val_1608_, 2);
v___x_1660_ = l_Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0(v_a_1658_, v_a_1599_, v_a_1600_, v_a_1601_);
if (lean_ptr_tag(v___x_1660_) == 0)
{
lean_object* v_a_1661_; lean_object* v___x_1662_; 
v_a_1661_ = lean_ctor_get(v___x_1660_, 0);
lean_inc(v_a_1661_);
lean_dec_ref_known(v___x_1660_, 1);
v___x_1662_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN(v_a_1659_, v_a_1599_, v_a_1600_, v_a_1601_);
lean_dec(v_a_1659_);
if (lean_ptr_tag(v___x_1662_) == 0)
{
lean_object* v_a_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
v_a_1663_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_a_1663_);
lean_dec_ref_known(v___x_1662_, 1);
v___x_1664_ = l_Lean_MessageData_ofExpr(v_a_1661_);
v___x_1665_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp(v___x_1664_, v_a_1663_, v_parenIfNonAtomic_1598_, v_a_1600_, v_a_1601_);
lean_dec(v_a_1663_);
return v___x_1665_;
}
else
{
lean_object* v_a_1666_; lean_object* v___x_1668_; uint8_t v_isShared_1669_; uint8_t v_isSharedCheck_1673_; 
lean_dec(v_a_1661_);
v_a_1666_ = lean_ctor_get(v___x_1662_, 0);
v_isSharedCheck_1673_ = !lean_is_exclusive(v___x_1662_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1668_ = v___x_1662_;
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
else
{
lean_inc(v_a_1666_);
lean_dec(v___x_1662_);
v___x_1668_ = lean_box(0);
v_isShared_1669_ = v_isSharedCheck_1673_;
goto v_resetjp_1667_;
}
v_resetjp_1667_:
{
lean_object* v___x_1671_; 
if (v_isShared_1669_ == 0)
{
v___x_1671_ = v___x_1668_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v_a_1666_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
return v___x_1671_;
}
}
}
}
else
{
lean_object* v_a_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1681_; 
lean_dec(v_a_1659_);
v_a_1674_ = lean_ctor_get(v___x_1660_, 0);
v_isSharedCheck_1681_ = !lean_is_exclusive(v___x_1660_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1676_ = v___x_1660_;
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_a_1674_);
lean_dec(v___x_1660_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1679_; 
if (v_isShared_1677_ == 0)
{
v___x_1679_ = v___x_1676_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_a_1674_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
}
}
case 5:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
lean_del_object(v___x_1606_);
v___x_1682_ = lean_unsigned_to_nat(1u);
v___x_1683_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN(v___x_1682_, v_a_1599_, v_a_1600_, v_a_1601_);
if (lean_ptr_tag(v___x_1683_) == 0)
{
lean_object* v_a_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v_a_1684_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_a_1684_);
lean_dec_ref_known(v___x_1683_, 1);
v___x_1685_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__6, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__6_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__6);
v___x_1686_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp(v___x_1685_, v_a_1684_, v_parenIfNonAtomic_1598_, v_a_1600_, v_a_1601_);
lean_dec(v_a_1684_);
return v___x_1686_;
}
else
{
lean_object* v_a_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1694_; 
v_a_1687_ = lean_ctor_get(v___x_1683_, 0);
v_isSharedCheck_1694_ = !lean_is_exclusive(v___x_1683_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1689_ = v___x_1683_;
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_a_1687_);
lean_dec(v___x_1683_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1694_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1692_; 
if (v_isShared_1690_ == 0)
{
v___x_1692_ = v___x_1689_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_a_1687_);
v___x_1692_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
return v___x_1692_;
}
}
}
}
default: 
{
lean_object* v_a_1695_; lean_object* v_a_1696_; lean_object* v___x_1697_; 
lean_del_object(v___x_1606_);
v_a_1695_ = lean_ctor_get(v_val_1608_, 1);
lean_inc(v_a_1695_);
v_a_1696_ = lean_ctor_get(v_val_1608_, 2);
lean_inc(v_a_1696_);
lean_dec_ref_known(v_val_1608_, 3);
v___x_1697_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN(v_a_1696_, v_a_1599_, v_a_1600_, v_a_1601_);
lean_dec(v_a_1696_);
if (lean_ptr_tag(v___x_1697_) == 0)
{
lean_object* v_a_1698_; uint8_t v___x_1699_; lean_object* v___x_1700_; 
v_a_1698_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_a_1698_);
lean_dec_ref_known(v___x_1697_, 1);
v___x_1699_ = 1;
v___x_1700_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go(v___x_1699_, v_a_1599_, v_a_1600_, v_a_1601_);
if (lean_ptr_tag(v___x_1700_) == 0)
{
lean_object* v_a_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1716_; 
v_a_1701_ = lean_ctor_get(v___x_1700_, 0);
v_isSharedCheck_1716_ = !lean_is_exclusive(v___x_1700_);
if (v_isSharedCheck_1716_ == 0)
{
v___x_1703_ = v___x_1700_;
v_isShared_1704_ = v_isSharedCheck_1716_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_a_1701_);
lean_dec(v___x_1700_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1716_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1711_; 
v___x_1705_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__7, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__7_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___closed__7);
v___x_1706_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1706_, 0, v_a_1701_);
lean_ctor_set(v___x_1706_, 1, v___x_1705_);
v___x_1707_ = lean_unsigned_to_nat(1u);
v___x_1708_ = lean_nat_add(v_a_1695_, v___x_1707_);
lean_dec(v_a_1695_);
v___x_1709_ = l_Nat_reprFast(v___x_1708_);
lean_dec(v___x_1708_);
if (v_isShared_1704_ == 0)
{
lean_ctor_set_tag(v___x_1703_, 3);
lean_ctor_set(v___x_1703_, 0, v___x_1709_);
v___x_1711_ = v___x_1703_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1715_; 
v_reuseFailAlloc_1715_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1715_, 0, v___x_1709_);
v___x_1711_ = v_reuseFailAlloc_1715_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1712_ = l_Lean_MessageData_ofFormat(v___x_1711_);
v___x_1713_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1706_);
lean_ctor_set(v___x_1713_, 1, v___x_1712_);
v___x_1714_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_mkApp(v___x_1713_, v_a_1698_, v_parenIfNonAtomic_1598_, v_a_1600_, v_a_1601_);
lean_dec(v_a_1698_);
return v___x_1714_;
}
}
}
else
{
lean_dec(v_a_1698_);
lean_dec(v_a_1695_);
return v___x_1700_;
}
}
else
{
lean_object* v_a_1717_; lean_object* v___x_1719_; uint8_t v_isShared_1720_; uint8_t v_isSharedCheck_1724_; 
lean_dec(v_a_1695_);
v_a_1717_ = lean_ctor_get(v___x_1697_, 0);
v_isSharedCheck_1724_ = !lean_is_exclusive(v___x_1697_);
if (v_isSharedCheck_1724_ == 0)
{
v___x_1719_ = v___x_1697_;
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
else
{
lean_inc(v_a_1717_);
lean_dec(v___x_1697_);
v___x_1719_ = lean_box(0);
v_isShared_1720_ = v_isSharedCheck_1724_;
goto v_resetjp_1718_;
}
v_resetjp_1718_:
{
lean_object* v___x_1722_; 
if (v_isShared_1720_ == 0)
{
v___x_1722_ = v___x_1719_;
goto v_reusejp_1721_;
}
else
{
lean_object* v_reuseFailAlloc_1723_; 
v_reuseFailAlloc_1723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1723_, 0, v_a_1717_);
v___x_1722_ = v_reuseFailAlloc_1723_;
goto v_reusejp_1721_;
}
v_reusejp_1721_:
{
return v___x_1722_;
}
}
}
}
}
}
else
{
lean_object* v___x_1725_; lean_object* v___x_1727_; 
lean_dec(v_a_1604_);
v___x_1725_ = l_Lean_MessageData_nil;
if (v_isShared_1607_ == 0)
{
lean_ctor_set(v___x_1606_, 0, v___x_1725_);
v___x_1727_ = v___x_1606_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v___x_1725_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
else
{
lean_object* v_a_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1737_; 
v_a_1730_ = lean_ctor_get(v___x_1603_, 0);
v_isSharedCheck_1737_ = !lean_is_exclusive(v___x_1603_);
if (v_isSharedCheck_1737_ == 0)
{
v___x_1732_ = v___x_1603_;
v_isShared_1733_ = v_isSharedCheck_1737_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_a_1730_);
lean_dec(v___x_1603_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1737_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v___x_1735_; 
if (v_isShared_1733_ == 0)
{
v___x_1735_ = v___x_1732_;
goto v_reusejp_1734_;
}
else
{
lean_object* v_reuseFailAlloc_1736_; 
v_reuseFailAlloc_1736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1736_, 0, v_a_1730_);
v___x_1735_ = v_reuseFailAlloc_1736_;
goto v_reusejp_1734_;
}
v_reusejp_1734_:
{
return v___x_1735_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___redArg(lean_object* v_upperBound_1738_, lean_object* v_a_1739_, lean_object* v_b_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
uint8_t v___x_1745_; 
v___x_1745_ = lean_nat_dec_lt(v_a_1739_, v_upperBound_1738_);
if (v___x_1745_ == 0)
{
lean_object* v___x_1746_; 
lean_dec(v_a_1739_);
v___x_1746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1746_, 0, v_b_1740_);
return v___x_1746_;
}
else
{
lean_object* v___x_1747_; 
v___x_1747_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go(v___x_1745_, v___y_1741_, v___y_1742_, v___y_1743_);
if (lean_ptr_tag(v___x_1747_) == 0)
{
lean_object* v_a_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
v_a_1748_ = lean_ctor_get(v___x_1747_, 0);
lean_inc(v_a_1748_);
lean_dec_ref_known(v___x_1747_, 1);
v___x_1749_ = lean_array_push(v_b_1740_, v_a_1748_);
v___x_1750_ = lean_unsigned_to_nat(1u);
v___x_1751_ = lean_nat_add(v_a_1739_, v___x_1750_);
lean_dec(v_a_1739_);
v_a_1739_ = v___x_1751_;
v_b_1740_ = v___x_1749_;
goto _start;
}
else
{
lean_object* v_a_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1760_; 
lean_dec_ref(v_b_1740_);
lean_dec(v_a_1739_);
v_a_1753_ = lean_ctor_get(v___x_1747_, 0);
v_isSharedCheck_1760_ = !lean_is_exclusive(v___x_1747_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1755_ = v___x_1747_;
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_a_1753_);
lean_dec(v___x_1747_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_a_1753_);
v___x_1758_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
return v___x_1758_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN(lean_object* v_num_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_){
_start:
{
lean_object* v___x_1766_; lean_object* v_r_1767_; lean_object* v___x_1768_; 
v___x_1766_ = lean_unsigned_to_nat(0u);
v_r_1767_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN___closed__0));
v___x_1768_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___redArg(v_num_1761_, v___x_1766_, v_r_1767_, v_a_1762_, v_a_1763_, v_a_1764_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN___boxed(lean_object* v_num_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_){
_start:
{
lean_object* v_res_1774_; 
v_res_1774_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN(v_num_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
lean_dec(v_a_1772_);
lean_dec_ref(v_a_1771_);
lean_dec(v_a_1770_);
lean_dec(v_num_1769_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___redArg___boxed(lean_object* v_upperBound_1775_, lean_object* v_a_1776_, lean_object* v_b_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___redArg(v_upperBound_1775_, v_a_1776_, v_b_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec(v_upperBound_1775_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go___boxed(lean_object* v_parenIfNonAtomic_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_){
_start:
{
uint8_t v_parenIfNonAtomic_boxed_1788_; lean_object* v_res_1789_; 
v_parenIfNonAtomic_boxed_1788_ = lean_unbox(v_parenIfNonAtomic_1783_);
v_res_1789_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go(v_parenIfNonAtomic_boxed_1788_, v_a_1784_, v_a_1785_, v_a_1786_);
lean_dec(v_a_1786_);
lean_dec_ref(v_a_1785_);
lean_dec(v_a_1784_);
return v_res_1789_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2(lean_object* v_upperBound_1790_, lean_object* v_inst_1791_, lean_object* v_R_1792_, lean_object* v_a_1793_, lean_object* v_b_1794_, lean_object* v_c_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v___x_1800_; 
v___x_1800_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___redArg(v_upperBound_1790_, v_a_1793_, v_b_1794_, v___y_1796_, v___y_1797_, v___y_1798_);
return v___x_1800_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2___boxed(lean_object* v_upperBound_1801_, lean_object* v_inst_1802_, lean_object* v_R_1803_, lean_object* v_a_1804_, lean_object* v_b_1805_, lean_object* v_c_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_goN_spec__2(v_upperBound_1801_, v_inst_1802_, v_R_1803_, v_a_1804_, v_b_1805_, v_c_1806_, v___y_1807_, v___y_1808_, v___y_1809_);
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec(v_upperBound_1801_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_1812_, lean_object* v_constName_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___redArg(v_constName_1813_, v___y_1814_, v___y_1815_, v___y_1816_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1819_, lean_object* v_constName_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2(v_00_u03b1_1819_, v_constName_1820_, v___y_1821_, v___y_1822_, v___y_1823_);
lean_dec(v___y_1823_);
lean_dec_ref(v___y_1822_);
lean_dec(v___y_1821_);
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b1_1826_, lean_object* v_ref_1827_, lean_object* v_constName_1828_, lean_object* v___y_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_){
_start:
{
lean_object* v___x_1833_; 
v___x_1833_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_1827_, v_constName_1828_, v___y_1829_, v___y_1830_, v___y_1831_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1834_, lean_object* v_ref_1835_, lean_object* v_constName_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
lean_object* v_res_1841_; 
v_res_1841_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4(v_00_u03b1_1834_, v_ref_1835_, v_constName_1836_, v___y_1837_, v___y_1838_, v___y_1839_);
lean_dec(v___y_1839_);
lean_dec_ref(v___y_1838_);
lean_dec(v___y_1837_);
lean_dec(v_ref_1835_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_1842_, lean_object* v_ref_1843_, lean_object* v_msg_1844_, lean_object* v_declHint_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
lean_object* v___x_1850_; 
v___x_1850_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(v_ref_1843_, v_msg_1844_, v_declHint_1845_, v___y_1846_, v___y_1847_, v___y_1848_);
return v___x_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1851_, lean_object* v_ref_1852_, lean_object* v_msg_1853_, lean_object* v_declHint_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v_res_1859_; 
v_res_1859_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6(v_00_u03b1_1851_, v_ref_1852_, v_msg_1853_, v_declHint_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
lean_dec(v___y_1857_);
lean_dec_ref(v___y_1856_);
lean_dec(v___y_1855_);
lean_dec(v_ref_1852_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8(lean_object* v_msg_1860_, lean_object* v_declHint_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v___x_1866_; 
v___x_1866_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___redArg(v_msg_1860_, v_declHint_1861_, v___y_1864_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8___boxed(lean_object* v_msg_1867_, lean_object* v_declHint_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_){
_start:
{
lean_object* v_res_1873_; 
v_res_1873_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__7_spec__8(v_msg_1867_, v_declHint_1868_, v___y_1869_, v___y_1870_, v___y_1871_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___y_1869_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_1874_, lean_object* v_ref_1875_, lean_object* v_msg_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v___x_1881_; 
v___x_1881_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___redArg(v_ref_1875_, v_msg_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_1882_, lean_object* v_ref_1883_, lean_object* v_msg_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
lean_object* v_res_1889_; 
v_res_1889_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8(v_00_u03b1_1882_, v_ref_1883_, v_msg_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec(v_ref_1883_);
return v_res_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10(lean_object* v_00_u03b1_1890_, lean_object* v_msg_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___redArg(v_msg_1891_, v___y_1893_, v___y_1894_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10___boxed(lean_object* v_00_u03b1_1897_, lean_object* v_msg_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go_spec__0_spec__0_spec__2_spec__4_spec__6_spec__8_spec__10(v_00_u03b1_1897_, v_msg_1898_, v___y_1899_, v___y_1900_, v___y_1901_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v___y_1899_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_keysAsPattern(lean_object* v_keys_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_){
_start:
{
uint8_t v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
v___x_1908_ = 0;
v___x_1909_ = lean_array_to_list(v_keys_1904_);
v___x_1910_ = lean_st_mk_ref(v___x_1909_);
v___x_1911_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_keysAsPattern_go(v___x_1908_, v___x_1910_, v_a_1905_, v_a_1906_);
if (lean_ptr_tag(v___x_1911_) == 0)
{
lean_object* v_a_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1920_; 
v_a_1912_ = lean_ctor_get(v___x_1911_, 0);
v_isSharedCheck_1920_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1920_ == 0)
{
v___x_1914_ = v___x_1911_;
v_isShared_1915_ = v_isSharedCheck_1920_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_a_1912_);
lean_dec(v___x_1911_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1920_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1918_; 
v___x_1916_ = lean_st_ref_get(v___x_1910_);
lean_dec(v___x_1910_);
lean_dec(v___x_1916_);
if (v_isShared_1915_ == 0)
{
v___x_1918_ = v___x_1914_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v_a_1912_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
}
}
}
else
{
lean_dec(v___x_1910_);
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_keysAsPattern___boxed(lean_object* v_keys_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_){
_start:
{
lean_object* v_res_1925_; 
v_res_1925_ = l_Lean_Meta_DiscrTree_keysAsPattern(v_keys_1921_, v_a_1922_, v_a_1923_);
lean_dec(v_a_1923_);
lean_dec_ref(v_a_1922_);
return v_res_1925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_createNodes___redArg(lean_object* v_keys_1926_, lean_object* v_v_1927_, lean_object* v_i_1928_){
_start:
{
lean_object* v___x_1929_; 
v___x_1929_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1929_, 0, v_keys_1926_);
lean_ctor_set(v___x_1929_, 1, v_i_1928_);
lean_ctor_set(v___x_1929_, 2, v_v_1927_);
return v___x_1929_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_createNodes(lean_object* v_00_u03b1_1930_, lean_object* v_keys_1931_, lean_object* v_v_1932_, lean_object* v_i_1933_){
_start:
{
lean_object* v___x_1934_; 
v___x_1934_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_1934_, 0, v_keys_1931_);
lean_ctor_set(v___x_1934_, 1, v_i_1933_);
lean_ctor_set(v___x_1934_, 2, v_v_1932_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal_loop___redArg(lean_object* v_inst_1935_, lean_object* v_vs_1936_, lean_object* v_v_1937_, lean_object* v_i_1938_){
_start:
{
lean_object* v___x_1939_; uint8_t v___x_1940_; 
v___x_1939_ = lean_array_get_size(v_vs_1936_);
v___x_1940_ = lean_nat_dec_lt(v_i_1938_, v___x_1939_);
if (v___x_1940_ == 0)
{
lean_object* v___x_1941_; 
lean_dec(v_i_1938_);
lean_dec_ref(v_inst_1935_);
v___x_1941_ = lean_array_push(v_vs_1936_, v_v_1937_);
return v___x_1941_;
}
else
{
lean_object* v___x_1942_; lean_object* v___x_1943_; uint8_t v___x_1944_; 
v___x_1942_ = lean_array_fget_borrowed(v_vs_1936_, v_i_1938_);
lean_inc_ref(v_inst_1935_);
lean_inc(v___x_1942_);
lean_inc(v_v_1937_);
v___x_1943_ = lean_apply_2(v_inst_1935_, v_v_1937_, v___x_1942_);
v___x_1944_ = lean_unbox(v___x_1943_);
if (v___x_1944_ == 0)
{
lean_object* v___x_1945_; lean_object* v___x_1946_; 
v___x_1945_ = lean_unsigned_to_nat(1u);
v___x_1946_ = lean_nat_add(v_i_1938_, v___x_1945_);
lean_dec(v_i_1938_);
v_i_1938_ = v___x_1946_;
goto _start;
}
else
{
lean_object* v___x_1948_; 
lean_dec_ref(v_inst_1935_);
v___x_1948_ = lean_array_fset(v_vs_1936_, v_i_1938_, v_v_1937_);
lean_dec(v_i_1938_);
return v___x_1948_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal_loop(lean_object* v_00_u03b1_1949_, lean_object* v_inst_1950_, lean_object* v_vs_1951_, lean_object* v_v_1952_, lean_object* v_i_1953_){
_start:
{
lean_object* v___x_1954_; 
v___x_1954_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal_loop___redArg(v_inst_1950_, v_vs_1951_, v_v_1952_, v_i_1953_);
return v___x_1954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal___redArg(lean_object* v_inst_1955_, lean_object* v_vs_1956_, lean_object* v_v_1957_){
_start:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1958_ = lean_unsigned_to_nat(0u);
v___x_1959_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal_loop___redArg(v_inst_1955_, v_vs_1956_, v_v_1957_, v___x_1958_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal(lean_object* v_00_u03b1_1960_, lean_object* v_inst_1961_, lean_object* v_vs_1962_, lean_object* v_v_1963_){
_start:
{
lean_object* v___x_1964_; 
v___x_1964_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal___redArg(v_inst_1961_, v_vs_1962_, v_v_1963_);
return v___x_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__4(lean_object* v___x_1965_, lean_object* v_x_1966_){
_start:
{
lean_inc_ref(v___x_1965_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__4___boxed(lean_object* v___x_1967_, lean_object* v_x_1968_){
_start:
{
lean_object* v_res_1969_; 
v_res_1969_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__4(v___x_1967_, v_x_1968_);
lean_dec_ref(v_x_1968_);
lean_dec_ref(v___x_1967_);
return v_res_1969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__2(lean_object* v_i_1970_, lean_object* v_keys_1971_, lean_object* v_v_1972_, lean_object* v_k_1973_, lean_object* v_x_1974_){
_start:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v_c_1977_; lean_object* v___x_1978_; 
v___x_1975_ = lean_unsigned_to_nat(1u);
v___x_1976_ = lean_nat_add(v_i_1970_, v___x_1975_);
v_c_1977_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_c_1977_, 0, v_keys_1971_);
lean_ctor_set(v_c_1977_, 1, v___x_1976_);
lean_ctor_set(v_c_1977_, 2, v_v_1972_);
v___x_1978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1978_, 0, v_k_1973_);
lean_ctor_set(v___x_1978_, 1, v_c_1977_);
return v___x_1978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__2___boxed(lean_object* v_i_1979_, lean_object* v_keys_1980_, lean_object* v_v_1981_, lean_object* v_k_1982_, lean_object* v_x_1983_){
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__2(v_i_1979_, v_keys_1980_, v_v_1981_, v_k_1982_, v_x_1983_);
lean_dec(v_i_1979_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__5(lean_object* v___x_1985_, lean_object* v_x_1986_){
_start:
{
lean_inc_ref(v___x_1985_);
return v___x_1985_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__5___boxed(lean_object* v___x_1987_, lean_object* v_x_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__5(v___x_1987_, v_x_1988_);
lean_dec_ref(v___x_1987_);
return v_res_1989_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1(lean_object* v_a_1990_, lean_object* v_b_1991_){
_start:
{
lean_object* v_fst_1992_; lean_object* v_fst_1993_; uint8_t v___x_1994_; 
v_fst_1992_ = lean_ctor_get(v_a_1990_, 0);
v_fst_1993_ = lean_ctor_get(v_b_1991_, 0);
v___x_1994_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_1992_, v_fst_1993_);
return v___x_1994_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1___boxed(lean_object* v_a_1995_, lean_object* v_b_1996_){
_start:
{
uint8_t v_res_1997_; lean_object* v_r_1998_; 
v_res_1997_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1(v_a_1995_, v_b_1996_);
lean_dec_ref(v_b_1996_);
lean_dec_ref(v_a_1995_);
v_r_1998_ = lean_box(v_res_1997_);
return v_r_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__0(lean_object* v_i_1999_, lean_object* v_keys_2000_, lean_object* v_v_2001_, lean_object* v_inst_2002_, uint8_t v_persistent_2003_, lean_object* v_x_2004_){
_start:
{
if (!lean_is_scalar(v_x_2004_))
{
lean_object* v_val_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; 
v_val_2008_ = lean_ctor_get(v_x_2004_, 0);
lean_inc(v_val_2008_);
lean_dec_ref_known(v_x_2004_, 1);
v___x_2009_ = lean_unsigned_to_nat(1u);
v___x_2010_ = lean_nat_add(v_i_1999_, v___x_2009_);
v___x_2011_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(v_inst_2002_, v_keys_2000_, v_v_2001_, v___x_2010_, v_val_2008_, v_persistent_2003_);
return v___x_2011_;
}
else
{
lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; 
lean_dec_ref(v_inst_2002_);
v___x_2005_ = lean_unsigned_to_nat(1u);
v___x_2006_ = lean_nat_add(v_i_1999_, v___x_2005_);
v___x_2007_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2007_, 0, v_keys_2000_);
lean_ctor_set(v___x_2007_, 1, v___x_2006_);
lean_ctor_set(v___x_2007_, 2, v_v_2001_);
return v___x_2007_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__0___boxed(lean_object* v_i_2012_, lean_object* v_keys_2013_, lean_object* v_v_2014_, lean_object* v_inst_2015_, lean_object* v_persistent_2016_, lean_object* v_x_2017_){
_start:
{
uint8_t v_persistent_boxed_2018_; lean_object* v_res_2019_; 
v_persistent_boxed_2018_ = lean_unbox(v_persistent_2016_);
v_res_2019_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__0(v_i_2012_, v_keys_2013_, v_v_2014_, v_inst_2015_, v_persistent_boxed_2018_, v_x_2017_);
lean_dec(v_i_2012_);
return v_res_2019_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__3___boxed(lean_object* v_i_2040_, lean_object* v_inst_2041_, lean_object* v_keys_2042_, lean_object* v_v_2043_, lean_object* v_persistent_2044_, lean_object* v_k_2045_, lean_object* v_x_2046_){
_start:
{
uint8_t v_persistent_boxed_2047_; lean_object* v_res_2048_; 
v_persistent_boxed_2047_ = lean_unbox(v_persistent_2044_);
v_res_2048_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__3(v_i_2040_, v_inst_2041_, v_keys_2042_, v_v_2043_, v_persistent_boxed_2047_, v_k_2045_, v_x_2046_);
lean_dec(v_i_2040_);
return v_res_2048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(lean_object* v_inst_2049_, lean_object* v_keys_2050_, lean_object* v_v_2051_, lean_object* v_i_2052_, lean_object* v_t_2053_, uint8_t v_persistent_2054_){
_start:
{
lean_object* v___x_2055_; lean_object* v___f_2056_; lean_object* v___f_2057_; lean_object* v___x_2058_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___x_2070_; lean_object* v_vs_2072_; lean_object* v_cs_2073_; lean_object* v_val_2078_; 
v___x_2055_ = lean_box(v_persistent_2054_);
lean_inc_ref(v_inst_2049_);
lean_inc(v_v_2051_);
lean_inc_ref(v_keys_2050_);
lean_inc(v_i_2052_);
v___f_2056_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2056_, 0, v_i_2052_);
lean_closure_set(v___f_2056_, 1, v_keys_2050_);
lean_closure_set(v___f_2056_, 2, v_v_2051_);
lean_closure_set(v___f_2056_, 3, v_inst_2049_);
lean_closure_set(v___f_2056_, 4, v___x_2055_);
v___f_2057_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__0));
v___x_2058_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10));
v___x_2070_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0, &l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0);
switch(lean_ptr_tag(v_t_2053_))
{
case 2:
{
lean_object* v___x_2146_; 
v___x_2146_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_2053_);
v_val_2078_ = v___x_2146_;
goto v___jp_2077_;
}
case 3:
{
lean_object* v___x_2147_; 
v___x_2147_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_2053_);
v_val_2078_ = v___x_2147_;
goto v___jp_2077_;
}
default: 
{
v_val_2078_ = v_t_2053_;
goto v___jp_2077_;
}
}
v___jp_2059_:
{
lean_object* v_k_2062_; lean_object* v___x_2063_; lean_object* v___f_2064_; lean_object* v___f_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v_c_2068_; lean_object* v___x_2069_; 
v_k_2062_ = lean_array_fget(v_keys_2050_, v_i_2052_);
v___x_2063_ = lean_box(v_persistent_2054_);
lean_inc_n(v_k_2062_, 2);
lean_inc(v_v_2051_);
lean_inc_ref(v_keys_2050_);
lean_inc(v_i_2052_);
v___f_2064_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_2064_, 0, v_i_2052_);
lean_closure_set(v___f_2064_, 1, v_inst_2049_);
lean_closure_set(v___f_2064_, 2, v_keys_2050_);
lean_closure_set(v___f_2064_, 3, v_v_2051_);
lean_closure_set(v___f_2064_, 4, v___x_2063_);
lean_closure_set(v___f_2064_, 5, v_k_2062_);
v___f_2065_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_2065_, 0, v_i_2052_);
lean_closure_set(v___f_2065_, 1, v_keys_2050_);
lean_closure_set(v___f_2065_, 2, v_v_2051_);
lean_closure_set(v___f_2065_, 3, v_k_2062_);
v___x_2066_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1));
v___x_2067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2067_, 0, v_k_2062_);
lean_ctor_set(v___x_2067_, 1, v___x_2066_);
v_c_2068_ = l_Array_binInsertM___redArg(v___x_2058_, v___f_2057_, v___f_2064_, v___f_2065_, v___y_2061_, v___x_2067_);
v___x_2069_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___y_2060_);
lean_ctor_set(v___x_2069_, 1, v_c_2068_);
return v___x_2069_;
}
v___jp_2071_:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; 
v___x_2074_ = lean_array_fget(v_keys_2050_, v_i_2052_);
lean_dec(v_i_2052_);
lean_dec_ref(v_keys_2050_);
v___x_2075_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_WideChildren_update___redArg(v___x_2070_, v_cs_2073_, v___x_2074_, v___f_2056_);
v___x_2076_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2076_, 0, v_vs_2072_);
lean_ctor_set(v___x_2076_, 1, v___x_2075_);
return v___x_2076_;
}
v___jp_2077_:
{
switch(lean_ptr_tag(v_val_2078_))
{
case 0:
{
lean_object* v_key_2079_; lean_object* v_child_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2116_; 
lean_dec_ref(v___f_2056_);
v_key_2079_ = lean_ctor_get(v_val_2078_, 0);
v_child_2080_ = lean_ctor_get(v_val_2078_, 1);
v_isSharedCheck_2116_ = !lean_is_exclusive(v_val_2078_);
if (v_isSharedCheck_2116_ == 0)
{
v___x_2082_ = v_val_2078_;
v_isShared_2083_ = v_isSharedCheck_2116_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_child_2080_);
lean_inc(v_key_2079_);
lean_dec(v_val_2078_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2116_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2084_ = lean_array_get_size(v_keys_2050_);
v___x_2085_ = lean_nat_dec_lt(v_i_2052_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2092_; 
lean_dec(v_i_2052_);
lean_dec_ref(v_keys_2050_);
lean_dec_ref(v_inst_2049_);
v___x_2086_ = lean_unsigned_to_nat(1u);
v___x_2087_ = lean_mk_empty_array_with_capacity(v___x_2086_);
lean_inc_ref(v___x_2087_);
v___x_2088_ = lean_array_push(v___x_2087_, v_v_2051_);
v___x_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2089_, 0, v_key_2079_);
lean_ctor_set(v___x_2089_, 1, v_child_2080_);
v___x_2090_ = lean_array_push(v___x_2087_, v___x_2089_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set_tag(v___x_2082_, 1);
lean_ctor_set(v___x_2082_, 1, v___x_2090_);
lean_ctor_set(v___x_2082_, 0, v___x_2088_);
v___x_2092_ = v___x_2082_;
goto v_reusejp_2091_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v___x_2088_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v___x_2090_);
v___x_2092_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2091_;
}
v_reusejp_2091_:
{
return v___x_2092_;
}
}
else
{
lean_object* v___x_2094_; uint8_t v___x_2095_; 
v___x_2094_ = lean_array_fget_borrowed(v_keys_2050_, v_i_2052_);
v___x_2095_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_2094_, v_key_2079_);
if (v___x_2095_ == 0)
{
lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___f_2104_; lean_object* v___f_2105_; lean_object* v___x_2106_; lean_object* v___x_2108_; 
lean_inc(v___x_2094_);
lean_dec_ref(v_inst_2049_);
v___x_2096_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
v___x_2097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2097_, 0, v_key_2079_);
lean_ctor_set(v___x_2097_, 1, v_child_2080_);
v___x_2098_ = lean_unsigned_to_nat(1u);
v___x_2099_ = lean_mk_empty_array_with_capacity(v___x_2098_);
v___x_2100_ = lean_array_push(v___x_2099_, v___x_2097_);
v___x_2101_ = lean_nat_add(v_i_2052_, v___x_2098_);
lean_dec(v_i_2052_);
v___x_2102_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2102_, 0, v_keys_2050_);
lean_ctor_set(v___x_2102_, 1, v___x_2101_);
lean_ctor_set(v___x_2102_, 2, v_v_2051_);
v___x_2103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2094_);
lean_ctor_set(v___x_2103_, 1, v___x_2102_);
lean_inc_ref_n(v___x_2103_, 2);
v___f_2104_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__4___boxed), 2, 1);
lean_closure_set(v___f_2104_, 0, v___x_2103_);
v___f_2105_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__5___boxed), 2, 1);
lean_closure_set(v___f_2105_, 0, v___x_2103_);
v___x_2106_ = l_Array_binInsertM___redArg(v___x_2058_, v___f_2057_, v___f_2104_, v___f_2105_, v___x_2100_, v___x_2103_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set_tag(v___x_2082_, 1);
lean_ctor_set(v___x_2082_, 1, v___x_2106_);
lean_ctor_set(v___x_2082_, 0, v___x_2096_);
v___x_2108_ = v___x_2082_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2109_; 
v_reuseFailAlloc_2109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2109_, 0, v___x_2096_);
lean_ctor_set(v_reuseFailAlloc_2109_, 1, v___x_2106_);
v___x_2108_ = v_reuseFailAlloc_2109_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
return v___x_2108_;
}
}
else
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2114_; 
v___x_2110_ = lean_unsigned_to_nat(1u);
v___x_2111_ = lean_nat_add(v_i_2052_, v___x_2110_);
lean_dec(v_i_2052_);
v___x_2112_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(v_inst_2049_, v_keys_2050_, v_v_2051_, v___x_2111_, v_child_2080_, v_persistent_2054_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 1, v___x_2112_);
v___x_2114_ = v___x_2082_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v_key_2079_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v___x_2112_);
v___x_2114_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
return v___x_2114_;
}
}
}
}
}
case 1:
{
lean_object* v_vs_2117_; lean_object* v_children_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2133_; 
v_vs_2117_ = lean_ctor_get(v_val_2078_, 0);
v_children_2118_ = lean_ctor_get(v_val_2078_, 1);
v_isSharedCheck_2133_ = !lean_is_exclusive(v_val_2078_);
if (v_isSharedCheck_2133_ == 0)
{
v___x_2120_ = v_val_2078_;
v_isShared_2121_ = v_isSharedCheck_2133_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_children_2118_);
lean_inc(v_vs_2117_);
lean_dec(v_val_2078_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2133_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___x_2122_; uint8_t v___x_2123_; 
v___x_2122_ = lean_array_get_size(v_keys_2050_);
v___x_2123_ = lean_nat_dec_lt(v_i_2052_, v___x_2122_);
if (v___x_2123_ == 0)
{
lean_object* v___x_2124_; lean_object* v___x_2126_; 
lean_dec_ref(v___f_2056_);
lean_dec(v_i_2052_);
lean_dec_ref(v_keys_2050_);
v___x_2124_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal___redArg(v_inst_2049_, v_vs_2117_, v_v_2051_);
if (v_isShared_2121_ == 0)
{
lean_ctor_set(v___x_2120_, 0, v___x_2124_);
v___x_2126_ = v___x_2120_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v___x_2124_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_children_2118_);
v___x_2126_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
return v___x_2126_;
}
}
else
{
lean_del_object(v___x_2120_);
if (v_persistent_2054_ == 0)
{
lean_dec_ref(v___f_2056_);
v___y_2060_ = v_vs_2117_;
v___y_2061_ = v_children_2118_;
goto v___jp_2059_;
}
else
{
lean_object* v___x_2128_; lean_object* v___x_2129_; uint8_t v___x_2130_; 
v___x_2128_ = lean_unsigned_to_nat(256u);
v___x_2129_ = lean_array_get_size(v_children_2118_);
v___x_2130_ = lean_nat_dec_le(v___x_2128_, v___x_2129_);
if (v___x_2130_ == 0)
{
lean_dec_ref(v___f_2056_);
v___y_2060_ = v_vs_2117_;
v___y_2061_ = v_children_2118_;
goto v___jp_2059_;
}
else
{
lean_object* v___x_2131_; lean_object* v___x_2132_; 
lean_dec(v_v_2051_);
lean_dec_ref(v_inst_2049_);
v___x_2131_ = lean_box(1);
v___x_2132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2132_, 0, v_children_2118_);
lean_ctor_set(v___x_2132_, 1, v___x_2131_);
v_vs_2072_ = v_vs_2117_;
v_cs_2073_ = v___x_2132_;
goto v___jp_2071_;
}
}
}
}
}
default: 
{
lean_object* v_vs_2134_; lean_object* v_children_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2145_; 
v_vs_2134_ = lean_ctor_get(v_val_2078_, 0);
v_children_2135_ = lean_ctor_get(v_val_2078_, 1);
v_isSharedCheck_2145_ = !lean_is_exclusive(v_val_2078_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2137_ = v_val_2078_;
v_isShared_2138_ = v_isSharedCheck_2145_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_children_2135_);
lean_inc(v_vs_2134_);
lean_dec(v_val_2078_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2145_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
lean_object* v___x_2139_; uint8_t v___x_2140_; 
v___x_2139_ = lean_array_get_size(v_keys_2050_);
v___x_2140_ = lean_nat_dec_lt(v_i_2052_, v___x_2139_);
if (v___x_2140_ == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2143_; 
lean_dec_ref(v___f_2056_);
lean_dec(v_i_2052_);
lean_dec_ref(v_keys_2050_);
v___x_2141_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal___redArg(v_inst_2049_, v_vs_2134_, v_v_2051_);
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 0, v___x_2141_);
v___x_2143_ = v___x_2137_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v___x_2141_);
lean_ctor_set(v_reuseFailAlloc_2144_, 1, v_children_2135_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
return v___x_2143_;
}
}
else
{
lean_del_object(v___x_2137_);
lean_dec(v_v_2051_);
lean_dec_ref(v_inst_2049_);
v_vs_2072_ = v_vs_2134_;
v_cs_2073_ = v_children_2135_;
goto v___jp_2071_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__3(lean_object* v_i_2148_, lean_object* v_inst_2149_, lean_object* v_keys_2150_, lean_object* v_v_2151_, uint8_t v_persistent_2152_, lean_object* v_k_2153_, lean_object* v_x_2154_){
_start:
{
lean_object* v_snd_2155_; lean_object* v___x_2157_; uint8_t v_isShared_2158_; uint8_t v_isSharedCheck_2165_; 
v_snd_2155_ = lean_ctor_get(v_x_2154_, 1);
v_isSharedCheck_2165_ = !lean_is_exclusive(v_x_2154_);
if (v_isSharedCheck_2165_ == 0)
{
lean_object* v_unused_2166_; 
v_unused_2166_ = lean_ctor_get(v_x_2154_, 0);
lean_dec(v_unused_2166_);
v___x_2157_ = v_x_2154_;
v_isShared_2158_ = v_isSharedCheck_2165_;
goto v_resetjp_2156_;
}
else
{
lean_inc(v_snd_2155_);
lean_dec(v_x_2154_);
v___x_2157_ = lean_box(0);
v_isShared_2158_ = v_isSharedCheck_2165_;
goto v_resetjp_2156_;
}
v_resetjp_2156_:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v_c_2161_; lean_object* v___x_2163_; 
v___x_2159_ = lean_unsigned_to_nat(1u);
v___x_2160_ = lean_nat_add(v_i_2148_, v___x_2159_);
v_c_2161_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(v_inst_2149_, v_keys_2150_, v_v_2151_, v___x_2160_, v_snd_2155_, v_persistent_2152_);
if (v_isShared_2158_ == 0)
{
lean_ctor_set(v___x_2157_, 1, v_c_2161_);
lean_ctor_set(v___x_2157_, 0, v_k_2153_);
v___x_2163_ = v___x_2157_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v_k_2153_);
lean_ctor_set(v_reuseFailAlloc_2164_, 1, v_c_2161_);
v___x_2163_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
return v___x_2163_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___boxed(lean_object* v_inst_2167_, lean_object* v_keys_2168_, lean_object* v_v_2169_, lean_object* v_i_2170_, lean_object* v_t_2171_, lean_object* v_persistent_2172_){
_start:
{
uint8_t v_persistent_boxed_2173_; lean_object* v_res_2174_; 
v_persistent_boxed_2173_ = lean_unbox(v_persistent_2172_);
v_res_2174_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(v_inst_2167_, v_keys_2168_, v_v_2169_, v_i_2170_, v_t_2171_, v_persistent_boxed_2173_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux(lean_object* v_00_u03b1_2175_, lean_object* v_inst_2176_, lean_object* v_keys_2177_, lean_object* v_v_2178_, lean_object* v_i_2179_, lean_object* v_t_2180_, uint8_t v_persistent_2181_){
_start:
{
lean_object* v___x_2182_; 
v___x_2182_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(v_inst_2176_, v_keys_2177_, v_v_2178_, v_i_2179_, v_t_2180_, v_persistent_2181_);
return v___x_2182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___boxed(lean_object* v_00_u03b1_2183_, lean_object* v_inst_2184_, lean_object* v_keys_2185_, lean_object* v_v_2186_, lean_object* v_i_2187_, lean_object* v_t_2188_, lean_object* v_persistent_2189_){
_start:
{
uint8_t v_persistent_boxed_2190_; lean_object* v_res_2191_; 
v_persistent_boxed_2190_ = lean_unbox(v_persistent_2189_);
v_res_2191_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux(v_00_u03b1_2183_, v_inst_2184_, v_keys_2185_, v_v_2186_, v_i_2187_, v_t_2188_, v_persistent_boxed_2190_);
return v_res_2191_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___lam__0(lean_object* v_keys_2192_, lean_object* v_v_2193_, lean_object* v_inst_2194_, uint8_t v_persistent_2195_, lean_object* v_x_2196_){
_start:
{
if (!lean_is_scalar(v_x_2196_))
{
lean_object* v_val_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2209_; 
v_val_2200_ = lean_ctor_get(v_x_2196_, 0);
v_isSharedCheck_2209_ = !lean_is_exclusive(v_x_2196_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2202_ = v_x_2196_;
v_isShared_2203_ = v_isSharedCheck_2209_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_val_2200_);
lean_dec(v_x_2196_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2209_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2207_; 
v___x_2204_ = lean_unsigned_to_nat(1u);
v___x_2205_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg(v_inst_2194_, v_keys_2192_, v_v_2193_, v___x_2204_, v_val_2200_, v_persistent_2195_);
if (v_isShared_2203_ == 0)
{
lean_ctor_set(v___x_2202_, 0, v___x_2205_);
v___x_2207_ = v___x_2202_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2205_);
v___x_2207_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
return v___x_2207_;
}
}
}
else
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; 
lean_dec_ref(v_inst_2194_);
v___x_2197_ = lean_unsigned_to_nat(1u);
v___x_2198_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_2198_, 0, v_keys_2192_);
lean_ctor_set(v___x_2198_, 1, v___x_2197_);
lean_ctor_set(v___x_2198_, 2, v_v_2193_);
v___x_2199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2199_, 0, v___x_2198_);
return v___x_2199_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___lam__0___boxed(lean_object* v_keys_2210_, lean_object* v_v_2211_, lean_object* v_inst_2212_, lean_object* v_persistent_2213_, lean_object* v_x_2214_){
_start:
{
uint8_t v_persistent_boxed_2215_; lean_object* v_res_2216_; 
v_persistent_boxed_2215_ = lean_unbox(v_persistent_2213_);
v_res_2216_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___lam__0(v_keys_2210_, v_v_2211_, v_inst_2212_, v_persistent_boxed_2215_, v_x_2214_);
return v_res_2216_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__4(void){
_start:
{
lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; 
v___x_2221_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__3));
v___x_2222_ = lean_unsigned_to_nat(23u);
v___x_2223_ = lean_unsigned_to_nat(274u);
v___x_2224_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__2));
v___x_2225_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__0));
v___x_2226_ = l_mkPanicMessageWithDecl(v___x_2225_, v___x_2224_, v___x_2223_, v___x_2222_, v___x_2221_);
return v___x_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg(lean_object* v_inst_2227_, lean_object* v_d_2228_, lean_object* v_keys_2229_, lean_object* v_v_2230_, uint8_t v_persistent_2231_){
_start:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; uint8_t v___x_2234_; 
v___x_2232_ = lean_array_get_size(v_keys_2229_);
v___x_2233_ = lean_unsigned_to_nat(0u);
v___x_2234_ = lean_nat_dec_eq(v___x_2232_, v___x_2233_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; lean_object* v___f_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v_k_2240_; uint64_t v___x_2241_; size_t v_h_2242_; size_t v___x_2243_; lean_object* v___x_2244_; 
v___x_2235_ = lean_box(v_persistent_2231_);
lean_inc_ref(v_keys_2229_);
v___f_2236_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2236_, 0, v_keys_2229_);
lean_closure_set(v___f_2236_, 1, v_v_2230_);
lean_closure_set(v___f_2236_, 2, v_inst_2227_);
lean_closure_set(v___f_2236_, 3, v___x_2235_);
v___x_2237_ = lean_box(0);
v___x_2238_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__0));
v___x_2239_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__1));
v_k_2240_ = lean_array_get(v___x_2237_, v_keys_2229_, v___x_2233_);
lean_dec_ref(v_keys_2229_);
v___x_2241_ = l_Lean_Meta_DiscrTree_Key_hash(v_k_2240_);
v_h_2242_ = lean_uint64_to_usize(v___x_2241_);
v___x_2243_ = ((size_t)1ULL);
v___x_2244_ = l_Lean_PersistentHashMap_alterAux___redArg(v___x_2238_, v___x_2239_, v___f_2236_, v_d_2228_, v_h_2242_, v___x_2243_, v_k_2240_);
return v___x_2244_;
}
else
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; 
lean_dec(v_v_2230_);
lean_dec_ref(v_keys_2229_);
lean_dec_ref(v_d_2228_);
lean_dec_ref(v_inst_2227_);
v___x_2245_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___closed__0, &l_Lean_Meta_DiscrTree_instInhabited___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabited___closed__0);
v___x_2246_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__4, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__4_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__4);
v___x_2247_ = l_panic___redArg(v___x_2245_, v___x_2246_);
return v___x_2247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___boxed(lean_object* v_inst_2248_, lean_object* v_d_2249_, lean_object* v_keys_2250_, lean_object* v_v_2251_, lean_object* v_persistent_2252_){
_start:
{
uint8_t v_persistent_boxed_2253_; lean_object* v_res_2254_; 
v_persistent_boxed_2253_ = lean_unbox(v_persistent_2252_);
v_res_2254_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg(v_inst_2248_, v_d_2249_, v_keys_2250_, v_v_2251_, v_persistent_boxed_2253_);
return v_res_2254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore(lean_object* v_00_u03b1_2255_, lean_object* v_inst_2256_, lean_object* v_d_2257_, lean_object* v_keys_2258_, lean_object* v_v_2259_, uint8_t v_persistent_2260_){
_start:
{
lean_object* v___x_2261_; 
v___x_2261_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg(v_inst_2256_, v_d_2257_, v_keys_2258_, v_v_2259_, v_persistent_2260_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___boxed(lean_object* v_00_u03b1_2262_, lean_object* v_inst_2263_, lean_object* v_d_2264_, lean_object* v_keys_2265_, lean_object* v_v_2266_, lean_object* v_persistent_2267_){
_start:
{
uint8_t v_persistent_boxed_2268_; lean_object* v_res_2269_; 
v_persistent_boxed_2268_ = lean_unbox(v_persistent_2267_);
v_res_2269_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore(v_00_u03b1_2262_, v_inst_2263_, v_d_2264_, v_keys_2265_, v_v_2266_, v_persistent_boxed_2268_);
return v_res_2269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValue___redArg(lean_object* v_inst_2270_, lean_object* v_d_2271_, lean_object* v_keys_2272_, lean_object* v_v_2273_){
_start:
{
uint8_t v___x_2274_; lean_object* v___x_2275_; 
v___x_2274_ = 0;
v___x_2275_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg(v_inst_2270_, v_d_2271_, v_keys_2272_, v_v_2273_, v___x_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValue(lean_object* v_00_u03b1_2276_, lean_object* v_inst_2277_, lean_object* v_d_2278_, lean_object* v_keys_2279_, lean_object* v_v_2280_){
_start:
{
lean_object* v___x_2281_; 
v___x_2281_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_2277_, v_d_2278_, v_keys_2279_, v_v_2280_);
return v___x_2281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValuePersistent___redArg(lean_object* v_inst_2282_, lean_object* v_d_2283_, lean_object* v_keys_2284_, lean_object* v_v_2285_){
_start:
{
uint8_t v___x_2286_; lean_object* v___x_2287_; 
v___x_2286_ = 1;
v___x_2287_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg(v_inst_2282_, v_d_2283_, v_keys_2284_, v_v_2285_, v___x_2286_);
return v___x_2287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertKeyValuePersistent(lean_object* v_00_u03b1_2288_, lean_object* v_inst_2289_, lean_object* v_d_2290_, lean_object* v_keys_2291_, lean_object* v_v_2292_){
_start:
{
lean_object* v___x_2293_; 
v___x_2293_ = l_Lean_Meta_DiscrTree_insertKeyValuePersistent___redArg(v_inst_2289_, v_d_2290_, v_keys_2291_, v_v_2292_);
return v___x_2293_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2294_; 
v___x_2294_ = l_Array_instInhabited___redArg();
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg(lean_object* v_msg_2295_){
_start:
{
lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; 
v___x_2296_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0, &l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0);
v___x_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2296_);
lean_ctor_set(v___x_2297_, 1, v___x_2296_);
v___x_2298_ = lean_panic_fn_borrowed(v___x_2297_, v_msg_2295_);
lean_dec_ref_known(v___x_2297_, 2);
return v___x_2298_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0(lean_object* v_00_u03b1_2299_, lean_object* v_msg_2300_){
_start:
{
lean_object* v___x_2301_; 
v___x_2301_ = l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg(v_msg_2300_);
return v___x_2301_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__2(void){
_start:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v___x_2304_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__1));
v___x_2305_ = lean_unsigned_to_nat(26u);
v___x_2306_ = lean_unsigned_to_nat(319u);
v___x_2307_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__0));
v___x_2308_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__0));
v___x_2309_ = l_mkPanicMessageWithDecl(v___x_2308_, v___x_2307_, v___x_2306_, v___x_2305_, v___x_2304_);
return v___x_2309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg(lean_object* v_x_2310_){
_start:
{
switch(lean_ptr_tag(v_x_2310_))
{
case 0:
{
lean_object* v_key_2311_; lean_object* v_child_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; 
v_key_2311_ = lean_ctor_get(v_x_2310_, 0);
lean_inc(v_key_2311_);
v_child_2312_ = lean_ctor_get(v_x_2310_, 1);
lean_inc_ref(v_child_2312_);
lean_dec_ref_known(v_x_2310_, 2);
v___x_2313_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
v___x_2314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2314_, 0, v_key_2311_);
lean_ctor_set(v___x_2314_, 1, v_child_2312_);
v___x_2315_ = lean_unsigned_to_nat(1u);
v___x_2316_ = lean_mk_empty_array_with_capacity(v___x_2315_);
v___x_2317_ = lean_array_push(v___x_2316_, v___x_2314_);
v___x_2318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2313_);
lean_ctor_set(v___x_2318_, 1, v___x_2317_);
return v___x_2318_;
}
case 1:
{
lean_object* v_vs_2319_; lean_object* v_children_2320_; lean_object* v___x_2321_; 
v_vs_2319_ = lean_ctor_get(v_x_2310_, 0);
lean_inc_ref(v_vs_2319_);
v_children_2320_ = lean_ctor_get(v_x_2310_, 1);
lean_inc_ref(v_children_2320_);
lean_dec_ref_known(v_x_2310_, 2);
v___x_2321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2321_, 0, v_vs_2319_);
lean_ctor_set(v___x_2321_, 1, v_children_2320_);
return v___x_2321_;
}
case 3:
{
lean_object* v_keys_2322_; lean_object* v_i_2323_; lean_object* v_v_2324_; lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2346_; 
v_keys_2322_ = lean_ctor_get(v_x_2310_, 0);
v_i_2323_ = lean_ctor_get(v_x_2310_, 1);
v_v_2324_ = lean_ctor_get(v_x_2310_, 2);
v_isSharedCheck_2346_ = !lean_is_exclusive(v_x_2310_);
if (v_isSharedCheck_2346_ == 0)
{
v___x_2326_ = v_x_2310_;
v_isShared_2327_ = v_isSharedCheck_2346_;
goto v_resetjp_2325_;
}
else
{
lean_inc(v_v_2324_);
lean_inc(v_i_2323_);
lean_inc(v_keys_2322_);
lean_dec(v_x_2310_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2346_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2328_; uint8_t v___x_2329_; 
v___x_2328_ = lean_array_get_size(v_keys_2322_);
v___x_2329_ = lean_nat_dec_lt(v_i_2323_, v___x_2328_);
if (v___x_2329_ == 0)
{
lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; 
lean_del_object(v___x_2326_);
lean_dec(v_i_2323_);
lean_dec_ref(v_keys_2322_);
v___x_2330_ = lean_unsigned_to_nat(1u);
v___x_2331_ = lean_mk_empty_array_with_capacity(v___x_2330_);
v___x_2332_ = lean_array_push(v___x_2331_, v_v_2324_);
v___x_2333_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfoldSuffix___redArg___closed__0));
v___x_2334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2334_, 0, v___x_2332_);
lean_ctor_set(v___x_2334_, 1, v___x_2333_);
return v___x_2334_;
}
else
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2340_; 
v___x_2335_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
v___x_2336_ = lean_array_fget(v_keys_2322_, v_i_2323_);
v___x_2337_ = lean_unsigned_to_nat(1u);
v___x_2338_ = lean_nat_add(v_i_2323_, v___x_2337_);
lean_dec(v_i_2323_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 1, v___x_2338_);
v___x_2340_ = v___x_2326_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_keys_2322_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v___x_2338_);
lean_ctor_set(v_reuseFailAlloc_2345_, 2, v_v_2324_);
v___x_2340_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; 
v___x_2341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2341_, 0, v___x_2336_);
lean_ctor_set(v___x_2341_, 1, v___x_2340_);
v___x_2342_ = lean_mk_empty_array_with_capacity(v___x_2337_);
v___x_2343_ = lean_array_push(v___x_2342_, v___x_2341_);
v___x_2344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2335_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
return v___x_2344_;
}
}
}
}
default: 
{
lean_object* v___x_2347_; lean_object* v___x_2348_; 
lean_dec_ref(v_x_2310_);
v___x_2347_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__2, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__2_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg___closed__2);
v___x_2348_ = l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg(v___x_2347_);
return v___x_2348_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold(lean_object* v_00_u03b1_2349_, lean_object* v_x_2350_){
_start:
{
lean_object* v___x_2351_; 
v___x_2351_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold___redArg(v_x_2350_);
return v___x_2351_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0(lean_object* v_x1_2352_, lean_object* v_x2_2353_){
_start:
{
lean_object* v_snd_2354_; lean_object* v_snd_2355_; lean_object* v_snd_2356_; lean_object* v_snd_2357_; uint8_t v___x_2358_; 
v_snd_2354_ = lean_ctor_get(v_x1_2352_, 1);
v_snd_2355_ = lean_ctor_get(v_x2_2353_, 1);
v_snd_2356_ = lean_ctor_get(v_snd_2354_, 1);
v_snd_2357_ = lean_ctor_get(v_snd_2355_, 1);
v___x_2358_ = lean_nat_dec_lt(v_snd_2356_, v_snd_2357_);
return v___x_2358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0___boxed(lean_object* v_x1_2359_, lean_object* v_x2_2360_){
_start:
{
uint8_t v_res_2361_; lean_object* v_r_2362_; 
v_res_2361_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0(v_x1_2359_, v_x2_2360_);
lean_dec_ref(v_x2_2360_);
lean_dec_ref(v_x1_2359_);
v_r_2362_ = lean_box(v_res_2361_);
return v_r_2362_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___redArg(lean_object* v_hi_2363_, lean_object* v_pivot_2364_, lean_object* v_as_2365_, lean_object* v_i_2366_, lean_object* v_k_2367_){
_start:
{
uint8_t v___x_2368_; 
v___x_2368_ = lean_nat_dec_lt(v_k_2367_, v_hi_2363_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; lean_object* v___x_2370_; 
lean_dec(v_k_2367_);
v___x_2369_ = lean_array_fswap(v_as_2365_, v_i_2366_, v_hi_2363_);
v___x_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2370_, 0, v_i_2366_);
lean_ctor_set(v___x_2370_, 1, v___x_2369_);
return v___x_2370_;
}
else
{
lean_object* v___x_2371_; lean_object* v_snd_2372_; lean_object* v_snd_2373_; lean_object* v_snd_2374_; lean_object* v_snd_2375_; uint8_t v___x_2376_; 
v___x_2371_ = lean_array_fget_borrowed(v_as_2365_, v_k_2367_);
v_snd_2372_ = lean_ctor_get(v___x_2371_, 1);
v_snd_2373_ = lean_ctor_get(v_pivot_2364_, 1);
v_snd_2374_ = lean_ctor_get(v_snd_2372_, 1);
v_snd_2375_ = lean_ctor_get(v_snd_2373_, 1);
v___x_2376_ = lean_nat_dec_lt(v_snd_2374_, v_snd_2375_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; lean_object* v___x_2378_; 
v___x_2377_ = lean_unsigned_to_nat(1u);
v___x_2378_ = lean_nat_add(v_k_2367_, v___x_2377_);
lean_dec(v_k_2367_);
v_k_2367_ = v___x_2378_;
goto _start;
}
else
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; 
v___x_2380_ = lean_array_fswap(v_as_2365_, v_i_2366_, v_k_2367_);
v___x_2381_ = lean_unsigned_to_nat(1u);
v___x_2382_ = lean_nat_add(v_i_2366_, v___x_2381_);
lean_dec(v_i_2366_);
v___x_2383_ = lean_nat_add(v_k_2367_, v___x_2381_);
lean_dec(v_k_2367_);
v_as_2365_ = v___x_2380_;
v_i_2366_ = v___x_2382_;
v_k_2367_ = v___x_2383_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___redArg___boxed(lean_object* v_hi_2385_, lean_object* v_pivot_2386_, lean_object* v_as_2387_, lean_object* v_i_2388_, lean_object* v_k_2389_){
_start:
{
lean_object* v_res_2390_; 
v_res_2390_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___redArg(v_hi_2385_, v_pivot_2386_, v_as_2387_, v_i_2388_, v_k_2389_);
lean_dec_ref(v_pivot_2386_);
lean_dec(v_hi_2385_);
return v_res_2390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg(lean_object* v_n_2391_, lean_object* v_as_2392_, lean_object* v_lo_2393_, lean_object* v_hi_2394_){
_start:
{
lean_object* v___y_2396_; uint8_t v___x_2406_; 
v___x_2406_ = lean_nat_dec_lt(v_lo_2393_, v_hi_2394_);
if (v___x_2406_ == 0)
{
lean_dec(v_lo_2393_);
return v_as_2392_;
}
else
{
lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v_mid_2409_; lean_object* v___y_2411_; lean_object* v___y_2417_; lean_object* v___x_2422_; lean_object* v___x_2423_; uint8_t v___x_2424_; 
v___x_2407_ = lean_nat_add(v_lo_2393_, v_hi_2394_);
v___x_2408_ = lean_unsigned_to_nat(1u);
v_mid_2409_ = lean_nat_shiftr(v___x_2407_, v___x_2408_);
lean_dec(v___x_2407_);
v___x_2422_ = lean_array_fget_borrowed(v_as_2392_, v_mid_2409_);
v___x_2423_ = lean_array_fget_borrowed(v_as_2392_, v_lo_2393_);
v___x_2424_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0(v___x_2422_, v___x_2423_);
if (v___x_2424_ == 0)
{
v___y_2417_ = v_as_2392_;
goto v___jp_2416_;
}
else
{
lean_object* v___x_2425_; 
v___x_2425_ = lean_array_fswap(v_as_2392_, v_lo_2393_, v_mid_2409_);
v___y_2417_ = v___x_2425_;
goto v___jp_2416_;
}
v___jp_2410_:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; uint8_t v___x_2414_; 
v___x_2412_ = lean_array_fget_borrowed(v___y_2411_, v_mid_2409_);
v___x_2413_ = lean_array_fget_borrowed(v___y_2411_, v_hi_2394_);
v___x_2414_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0(v___x_2412_, v___x_2413_);
if (v___x_2414_ == 0)
{
lean_dec(v_mid_2409_);
v___y_2396_ = v___y_2411_;
goto v___jp_2395_;
}
else
{
lean_object* v___x_2415_; 
v___x_2415_ = lean_array_fswap(v___y_2411_, v_mid_2409_, v_hi_2394_);
lean_dec(v_mid_2409_);
v___y_2396_ = v___x_2415_;
goto v___jp_2395_;
}
}
v___jp_2416_:
{
lean_object* v___x_2418_; lean_object* v___x_2419_; uint8_t v___x_2420_; 
v___x_2418_ = lean_array_fget_borrowed(v___y_2417_, v_hi_2394_);
v___x_2419_ = lean_array_fget_borrowed(v___y_2417_, v_lo_2393_);
v___x_2420_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___lam__0(v___x_2418_, v___x_2419_);
if (v___x_2420_ == 0)
{
v___y_2411_ = v___y_2417_;
goto v___jp_2410_;
}
else
{
lean_object* v___x_2421_; 
v___x_2421_ = lean_array_fswap(v___y_2417_, v_lo_2393_, v_hi_2394_);
v___y_2411_ = v___x_2421_;
goto v___jp_2410_;
}
}
}
v___jp_2395_:
{
lean_object* v_pivot_2397_; lean_object* v___x_2398_; lean_object* v_fst_2399_; lean_object* v_snd_2400_; uint8_t v___x_2401_; 
v_pivot_2397_ = lean_array_fget(v___y_2396_, v_hi_2394_);
lean_inc_n(v_lo_2393_, 2);
v___x_2398_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___redArg(v_hi_2394_, v_pivot_2397_, v___y_2396_, v_lo_2393_, v_lo_2393_);
lean_dec(v_pivot_2397_);
v_fst_2399_ = lean_ctor_get(v___x_2398_, 0);
lean_inc(v_fst_2399_);
v_snd_2400_ = lean_ctor_get(v___x_2398_, 1);
lean_inc(v_snd_2400_);
lean_dec_ref(v___x_2398_);
v___x_2401_ = lean_nat_dec_le(v_hi_2394_, v_fst_2399_);
if (v___x_2401_ == 0)
{
lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v___x_2402_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg(v_n_2391_, v_snd_2400_, v_lo_2393_, v_fst_2399_);
v___x_2403_ = lean_unsigned_to_nat(1u);
v___x_2404_ = lean_nat_add(v_fst_2399_, v___x_2403_);
lean_dec(v_fst_2399_);
v_as_2392_ = v___x_2402_;
v_lo_2393_ = v___x_2404_;
goto _start;
}
else
{
lean_dec(v_fst_2399_);
lean_dec(v_lo_2393_);
return v_snd_2400_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg___boxed(lean_object* v_n_2426_, lean_object* v_as_2427_, lean_object* v_lo_2428_, lean_object* v_hi_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg(v_n_2426_, v_as_2427_, v_lo_2428_, v_hi_2429_);
lean_dec(v_hi_2429_);
lean_dec(v_n_2426_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__5___redArg(lean_object* v_a_2431_, lean_object* v_b_2432_, lean_object* v_x_2433_){
_start:
{
if (!lean_is_scalar(v_x_2433_))
{
lean_object* v_key_2434_; lean_object* v_value_2435_; lean_object* v_tail_2436_; lean_object* v___x_2438_; uint8_t v_isShared_2439_; uint8_t v_isSharedCheck_2448_; 
v_key_2434_ = lean_ctor_get(v_x_2433_, 0);
v_value_2435_ = lean_ctor_get(v_x_2433_, 1);
v_tail_2436_ = lean_ctor_get(v_x_2433_, 2);
v_isSharedCheck_2448_ = !lean_is_exclusive(v_x_2433_);
if (v_isSharedCheck_2448_ == 0)
{
v___x_2438_ = v_x_2433_;
v_isShared_2439_ = v_isSharedCheck_2448_;
goto v_resetjp_2437_;
}
else
{
lean_inc(v_tail_2436_);
lean_inc(v_value_2435_);
lean_inc(v_key_2434_);
lean_dec(v_x_2433_);
v___x_2438_ = lean_box(0);
v_isShared_2439_ = v_isSharedCheck_2448_;
goto v_resetjp_2437_;
}
v_resetjp_2437_:
{
uint8_t v___x_2440_; 
v___x_2440_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2434_, v_a_2431_);
if (v___x_2440_ == 0)
{
lean_object* v___x_2441_; lean_object* v___x_2443_; 
v___x_2441_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__5___redArg(v_a_2431_, v_b_2432_, v_tail_2436_);
if (v_isShared_2439_ == 0)
{
lean_ctor_set(v___x_2438_, 2, v___x_2441_);
v___x_2443_ = v___x_2438_;
goto v_reusejp_2442_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v_key_2434_);
lean_ctor_set(v_reuseFailAlloc_2444_, 1, v_value_2435_);
lean_ctor_set(v_reuseFailAlloc_2444_, 2, v___x_2441_);
v___x_2443_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2442_;
}
v_reusejp_2442_:
{
return v___x_2443_;
}
}
else
{
lean_object* v___x_2446_; 
lean_dec(v_value_2435_);
lean_dec(v_key_2434_);
if (v_isShared_2439_ == 0)
{
lean_ctor_set(v___x_2438_, 1, v_b_2432_);
lean_ctor_set(v___x_2438_, 0, v_a_2431_);
v___x_2446_ = v___x_2438_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2447_; 
v_reuseFailAlloc_2447_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2447_, 0, v_a_2431_);
lean_ctor_set(v_reuseFailAlloc_2447_, 1, v_b_2432_);
lean_ctor_set(v_reuseFailAlloc_2447_, 2, v_tail_2436_);
v___x_2446_ = v_reuseFailAlloc_2447_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
return v___x_2446_;
}
}
}
}
else
{
lean_dec(v_b_2432_);
lean_dec(v_a_2431_);
return v_x_2433_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5_spec__9___redArg(lean_object* v_x_2449_, lean_object* v_x_2450_){
_start:
{
if (!lean_is_scalar(v_x_2450_))
{
lean_object* v_key_2451_; lean_object* v_value_2452_; lean_object* v_tail_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2476_; 
v_key_2451_ = lean_ctor_get(v_x_2450_, 0);
v_value_2452_ = lean_ctor_get(v_x_2450_, 1);
v_tail_2453_ = lean_ctor_get(v_x_2450_, 2);
v_isSharedCheck_2476_ = !lean_is_exclusive(v_x_2450_);
if (v_isSharedCheck_2476_ == 0)
{
v___x_2455_ = v_x_2450_;
v_isShared_2456_ = v_isSharedCheck_2476_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_tail_2453_);
lean_inc(v_value_2452_);
lean_inc(v_key_2451_);
lean_dec(v_x_2450_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2476_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v___x_2457_; uint64_t v___x_2458_; uint64_t v___x_2459_; uint64_t v___x_2460_; uint64_t v_fold_2461_; uint64_t v___x_2462_; uint64_t v___x_2463_; uint64_t v___x_2464_; size_t v___x_2465_; size_t v___x_2466_; size_t v___x_2467_; size_t v___x_2468_; size_t v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2472_; 
v___x_2457_ = lean_array_get_size(v_x_2449_);
v___x_2458_ = l_Lean_Meta_DiscrTree_Key_hash(v_key_2451_);
v___x_2459_ = 32ULL;
v___x_2460_ = lean_uint64_shift_right(v___x_2458_, v___x_2459_);
v_fold_2461_ = lean_uint64_xor(v___x_2458_, v___x_2460_);
v___x_2462_ = 16ULL;
v___x_2463_ = lean_uint64_shift_right(v_fold_2461_, v___x_2462_);
v___x_2464_ = lean_uint64_xor(v_fold_2461_, v___x_2463_);
v___x_2465_ = lean_uint64_to_usize(v___x_2464_);
v___x_2466_ = lean_usize_of_nat(v___x_2457_);
v___x_2467_ = ((size_t)1ULL);
v___x_2468_ = lean_usize_sub(v___x_2466_, v___x_2467_);
v___x_2469_ = lean_usize_land(v___x_2465_, v___x_2468_);
v___x_2470_ = lean_array_uget_borrowed(v_x_2449_, v___x_2469_);
lean_inc(v___x_2470_);
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 2, v___x_2470_);
v___x_2472_ = v___x_2455_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v_key_2451_);
lean_ctor_set(v_reuseFailAlloc_2475_, 1, v_value_2452_);
lean_ctor_set(v_reuseFailAlloc_2475_, 2, v___x_2470_);
v___x_2472_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
lean_object* v___x_2473_; 
v___x_2473_ = lean_array_uset(v_x_2449_, v___x_2469_, v___x_2472_);
v_x_2449_ = v___x_2473_;
v_x_2450_ = v_tail_2453_;
goto _start;
}
}
}
else
{
return v_x_2449_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5___redArg(lean_object* v_i_2477_, lean_object* v_source_2478_, lean_object* v_target_2479_){
_start:
{
lean_object* v___x_2480_; uint8_t v___x_2481_; 
v___x_2480_ = lean_array_get_size(v_source_2478_);
v___x_2481_ = lean_nat_dec_lt(v_i_2477_, v___x_2480_);
if (v___x_2481_ == 0)
{
lean_dec_ref(v_source_2478_);
lean_dec(v_i_2477_);
return v_target_2479_;
}
else
{
lean_object* v_xs_2482_; lean_object* v_es_2483_; lean_object* v___x_2484_; lean_object* v_source_2485_; lean_object* v_target_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; 
v_xs_2482_ = lean_ensure_exclusive_array(v_source_2478_);
v_es_2483_ = lean_array_fget_borrowed(v_xs_2482_, v_i_2477_);
v___x_2484_ = lean_box(0);
v_source_2485_ = lean_array_fset_exclusive_no_dec(v_xs_2482_, v_i_2477_, v___x_2484_);
v_target_2486_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5_spec__9___redArg(v_target_2479_, v_es_2483_);
v___x_2487_ = lean_unsigned_to_nat(1u);
v___x_2488_ = lean_nat_add(v_i_2477_, v___x_2487_);
lean_dec(v_i_2477_);
v_i_2477_ = v___x_2488_;
v_source_2478_ = v_source_2485_;
v_target_2479_ = v_target_2486_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4___redArg(lean_object* v_data_2490_){
_start:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v_nbuckets_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2491_ = lean_array_get_size(v_data_2490_);
v___x_2492_ = lean_unsigned_to_nat(2u);
v_nbuckets_2493_ = lean_nat_mul(v___x_2491_, v___x_2492_);
v___x_2494_ = lean_unsigned_to_nat(0u);
v___x_2495_ = lean_box(0);
v___x_2496_ = lean_mk_array(v_nbuckets_2493_, v___x_2495_);
v___x_2497_ = lean_array_propagate_mark(v_data_2490_, v___x_2496_);
v___x_2498_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5___redArg(v___x_2494_, v_data_2490_, v___x_2497_);
return v___x_2498_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___redArg(lean_object* v_a_2499_, lean_object* v_x_2500_){
_start:
{
if (!lean_is_scalar(v_x_2500_))
{
lean_object* v_key_2502_; lean_object* v_tail_2503_; uint8_t v___x_2504_; 
v_key_2502_ = lean_ctor_get(v_x_2500_, 0);
v_tail_2503_ = lean_ctor_get(v_x_2500_, 2);
v___x_2504_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2502_, v_a_2499_);
if (v___x_2504_ == 0)
{
v_x_2500_ = v_tail_2503_;
goto _start;
}
else
{
return v___x_2504_;
}
}
else
{
uint8_t v___x_2501_; 
v___x_2501_ = 0;
return v___x_2501_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___redArg___boxed(lean_object* v_a_2506_, lean_object* v_x_2507_){
_start:
{
uint8_t v_res_2508_; lean_object* v_r_2509_; 
v_res_2508_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___redArg(v_a_2506_, v_x_2507_);
lean_dec(v_x_2507_);
lean_dec(v_a_2506_);
v_r_2509_ = lean_box(v_res_2508_);
return v_r_2509_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2___redArg(lean_object* v_m_2510_, lean_object* v_a_2511_, lean_object* v_b_2512_){
_start:
{
lean_object* v_size_2513_; lean_object* v_buckets_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2557_; 
v_size_2513_ = lean_ctor_get(v_m_2510_, 0);
v_buckets_2514_ = lean_ctor_get(v_m_2510_, 1);
v_isSharedCheck_2557_ = !lean_is_exclusive(v_m_2510_);
if (v_isSharedCheck_2557_ == 0)
{
v___x_2516_ = v_m_2510_;
v_isShared_2517_ = v_isSharedCheck_2557_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_buckets_2514_);
lean_inc(v_size_2513_);
lean_dec(v_m_2510_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2557_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v___x_2518_; uint64_t v___x_2519_; uint64_t v___x_2520_; uint64_t v___x_2521_; uint64_t v_fold_2522_; uint64_t v___x_2523_; uint64_t v___x_2524_; uint64_t v___x_2525_; size_t v___x_2526_; size_t v___x_2527_; size_t v___x_2528_; size_t v___x_2529_; size_t v___x_2530_; lean_object* v_bkt_2531_; uint8_t v___x_2532_; 
v___x_2518_ = lean_array_get_size(v_buckets_2514_);
v___x_2519_ = l_Lean_Meta_DiscrTree_Key_hash(v_a_2511_);
v___x_2520_ = 32ULL;
v___x_2521_ = lean_uint64_shift_right(v___x_2519_, v___x_2520_);
v_fold_2522_ = lean_uint64_xor(v___x_2519_, v___x_2521_);
v___x_2523_ = 16ULL;
v___x_2524_ = lean_uint64_shift_right(v_fold_2522_, v___x_2523_);
v___x_2525_ = lean_uint64_xor(v_fold_2522_, v___x_2524_);
v___x_2526_ = lean_uint64_to_usize(v___x_2525_);
v___x_2527_ = lean_usize_of_nat(v___x_2518_);
v___x_2528_ = ((size_t)1ULL);
v___x_2529_ = lean_usize_sub(v___x_2527_, v___x_2528_);
v___x_2530_ = lean_usize_land(v___x_2526_, v___x_2529_);
v_bkt_2531_ = lean_array_uget_borrowed(v_buckets_2514_, v___x_2530_);
v___x_2532_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___redArg(v_a_2511_, v_bkt_2531_);
if (v___x_2532_ == 0)
{
lean_object* v___x_2533_; lean_object* v_size_x27_2534_; lean_object* v___x_2535_; lean_object* v_buckets_x27_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; uint8_t v___x_2542_; 
v___x_2533_ = lean_unsigned_to_nat(1u);
v_size_x27_2534_ = lean_nat_add(v_size_2513_, v___x_2533_);
lean_dec(v_size_2513_);
lean_inc(v_bkt_2531_);
v___x_2535_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2535_, 0, v_a_2511_);
lean_ctor_set(v___x_2535_, 1, v_b_2512_);
lean_ctor_set(v___x_2535_, 2, v_bkt_2531_);
v_buckets_x27_2536_ = lean_array_uset(v_buckets_2514_, v___x_2530_, v___x_2535_);
v___x_2537_ = lean_unsigned_to_nat(4u);
v___x_2538_ = lean_nat_mul(v_size_x27_2534_, v___x_2537_);
v___x_2539_ = lean_unsigned_to_nat(3u);
v___x_2540_ = lean_nat_div(v___x_2538_, v___x_2539_);
lean_dec(v___x_2538_);
v___x_2541_ = lean_array_get_size(v_buckets_x27_2536_);
v___x_2542_ = lean_nat_dec_le(v___x_2540_, v___x_2541_);
lean_dec(v___x_2540_);
if (v___x_2542_ == 0)
{
lean_object* v_val_2543_; lean_object* v___x_2545_; 
v_val_2543_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4___redArg(v_buckets_x27_2536_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 1, v_val_2543_);
lean_ctor_set(v___x_2516_, 0, v_size_x27_2534_);
v___x_2545_ = v___x_2516_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v_size_x27_2534_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v_val_2543_);
v___x_2545_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
return v___x_2545_;
}
}
else
{
lean_object* v___x_2548_; 
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 1, v_buckets_x27_2536_);
lean_ctor_set(v___x_2516_, 0, v_size_x27_2534_);
v___x_2548_ = v___x_2516_;
goto v_reusejp_2547_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v_size_x27_2534_);
lean_ctor_set(v_reuseFailAlloc_2549_, 1, v_buckets_x27_2536_);
v___x_2548_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2547_;
}
v_reusejp_2547_:
{
return v___x_2548_;
}
}
}
else
{
lean_object* v___x_2550_; lean_object* v_buckets_x27_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2555_; 
lean_inc(v_bkt_2531_);
v___x_2550_ = lean_box(0);
v_buckets_x27_2551_ = lean_array_uset(v_buckets_2514_, v___x_2530_, v___x_2550_);
v___x_2552_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__5___redArg(v_a_2511_, v_b_2512_, v_bkt_2531_);
v___x_2553_ = lean_array_uset(v_buckets_x27_2551_, v___x_2530_, v___x_2552_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 1, v___x_2553_);
v___x_2555_ = v___x_2516_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v_size_2513_);
lean_ctor_set(v_reuseFailAlloc_2556_, 1, v___x_2553_);
v___x_2555_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
return v___x_2555_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___redArg(lean_object* v_a_2558_, lean_object* v_x_2559_){
_start:
{
if (!lean_is_scalar(v_x_2559_))
{
lean_object* v_key_2561_; lean_object* v_value_2562_; lean_object* v_tail_2563_; uint8_t v___x_2564_; 
v_key_2561_ = lean_ctor_get(v_x_2559_, 0);
v_value_2562_ = lean_ctor_get(v_x_2559_, 1);
v_tail_2563_ = lean_ctor_get(v_x_2559_, 2);
v___x_2564_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_key_2561_, v_a_2558_);
if (v___x_2564_ == 0)
{
v_x_2559_ = v_tail_2563_;
goto _start;
}
else
{
lean_object* v___x_2566_; 
lean_inc(v_value_2562_);
v___x_2566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2566_, 0, v_value_2562_);
return v___x_2566_;
}
}
else
{
lean_object* v___x_2560_; 
v___x_2560_ = lean_box(0);
return v___x_2560_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___redArg___boxed(lean_object* v_a_2567_, lean_object* v_x_2568_){
_start:
{
lean_object* v_res_2569_; 
v_res_2569_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___redArg(v_a_2567_, v_x_2568_);
lean_dec(v_x_2568_);
lean_dec(v_a_2567_);
return v_res_2569_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___redArg(lean_object* v_m_2570_, lean_object* v_a_2571_){
_start:
{
lean_object* v_buckets_2572_; lean_object* v___x_2573_; uint64_t v___x_2574_; uint64_t v___x_2575_; uint64_t v___x_2576_; uint64_t v_fold_2577_; uint64_t v___x_2578_; uint64_t v___x_2579_; uint64_t v___x_2580_; size_t v___x_2581_; size_t v___x_2582_; size_t v___x_2583_; size_t v___x_2584_; size_t v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; 
v_buckets_2572_ = lean_ctor_get(v_m_2570_, 1);
v___x_2573_ = lean_array_get_size(v_buckets_2572_);
v___x_2574_ = l_Lean_Meta_DiscrTree_Key_hash(v_a_2571_);
v___x_2575_ = 32ULL;
v___x_2576_ = lean_uint64_shift_right(v___x_2574_, v___x_2575_);
v_fold_2577_ = lean_uint64_xor(v___x_2574_, v___x_2576_);
v___x_2578_ = 16ULL;
v___x_2579_ = lean_uint64_shift_right(v_fold_2577_, v___x_2578_);
v___x_2580_ = lean_uint64_xor(v_fold_2577_, v___x_2579_);
v___x_2581_ = lean_uint64_to_usize(v___x_2580_);
v___x_2582_ = lean_usize_of_nat(v___x_2573_);
v___x_2583_ = ((size_t)1ULL);
v___x_2584_ = lean_usize_sub(v___x_2582_, v___x_2583_);
v___x_2585_ = lean_usize_land(v___x_2581_, v___x_2584_);
v___x_2586_ = lean_array_uget_borrowed(v_buckets_2572_, v___x_2585_);
v___x_2587_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___redArg(v_a_2571_, v___x_2586_);
return v___x_2587_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___redArg___boxed(lean_object* v_m_2588_, lean_object* v_a_2589_){
_start:
{
lean_object* v_res_2590_; 
v_res_2590_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___redArg(v_m_2588_, v_a_2589_);
lean_dec(v_a_2589_);
lean_dec_ref(v_m_2588_);
return v_res_2590_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___redArg(lean_object* v_as_2591_, size_t v_sz_2592_, size_t v_i_2593_, lean_object* v_b_2594_){
_start:
{
uint8_t v___x_2595_; 
v___x_2595_ = lean_usize_dec_lt(v_i_2593_, v_sz_2592_);
if (v___x_2595_ == 0)
{
return v_b_2594_;
}
else
{
lean_object* v_snd_2596_; lean_object* v_fst_2597_; lean_object* v___x_2599_; uint8_t v_isShared_2600_; uint8_t v_isSharedCheck_2665_; 
v_snd_2596_ = lean_ctor_get(v_b_2594_, 1);
v_fst_2597_ = lean_ctor_get(v_b_2594_, 0);
v_isSharedCheck_2665_ = !lean_is_exclusive(v_b_2594_);
if (v_isSharedCheck_2665_ == 0)
{
v___x_2599_ = v_b_2594_;
v_isShared_2600_ = v_isSharedCheck_2665_;
goto v_resetjp_2598_;
}
else
{
lean_inc(v_snd_2596_);
lean_inc(v_fst_2597_);
lean_dec(v_b_2594_);
v___x_2599_ = lean_box(0);
v_isShared_2600_ = v_isSharedCheck_2665_;
goto v_resetjp_2598_;
}
v_resetjp_2598_:
{
lean_object* v_fst_2601_; lean_object* v_snd_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2664_; 
v_fst_2601_ = lean_ctor_get(v_snd_2596_, 0);
v_snd_2602_ = lean_ctor_get(v_snd_2596_, 1);
v_isSharedCheck_2664_ = !lean_is_exclusive(v_snd_2596_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2604_ = v_snd_2596_;
v_isShared_2605_ = v_isSharedCheck_2664_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_snd_2602_);
lean_inc(v_fst_2601_);
lean_dec(v_snd_2596_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2664_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
lean_object* v_idx_2607_; lean_object* v_groups_2608_; lean_object* v_a_2620_; lean_object* v_fst_2621_; lean_object* v_snd_2622_; lean_object* v___x_2624_; uint8_t v_isShared_2625_; uint8_t v_isSharedCheck_2663_; 
v_a_2620_ = lean_array_uget(v_as_2591_, v_i_2593_);
v_fst_2621_ = lean_ctor_get(v_a_2620_, 0);
v_snd_2622_ = lean_ctor_get(v_a_2620_, 1);
v_isSharedCheck_2663_ = !lean_is_exclusive(v_a_2620_);
if (v_isSharedCheck_2663_ == 0)
{
v___x_2624_ = v_a_2620_;
v_isShared_2625_ = v_isSharedCheck_2663_;
goto v_resetjp_2623_;
}
else
{
lean_inc(v_snd_2622_);
lean_inc(v_fst_2621_);
lean_dec(v_a_2620_);
v___x_2624_ = lean_box(0);
v_isShared_2625_ = v_isSharedCheck_2663_;
goto v_resetjp_2623_;
}
v___jp_2606_:
{
lean_object* v___x_2609_; lean_object* v_pos_2610_; lean_object* v___x_2612_; 
v___x_2609_ = lean_unsigned_to_nat(1u);
v_pos_2610_ = lean_nat_add(v_snd_2602_, v___x_2609_);
lean_dec(v_snd_2602_);
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 1, v_pos_2610_);
lean_ctor_set(v___x_2604_, 0, v_groups_2608_);
v___x_2612_ = v___x_2604_;
goto v_reusejp_2611_;
}
else
{
lean_object* v_reuseFailAlloc_2619_; 
v_reuseFailAlloc_2619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2619_, 0, v_groups_2608_);
lean_ctor_set(v_reuseFailAlloc_2619_, 1, v_pos_2610_);
v___x_2612_ = v_reuseFailAlloc_2619_;
goto v_reusejp_2611_;
}
v_reusejp_2611_:
{
lean_object* v___x_2614_; 
if (v_isShared_2600_ == 0)
{
lean_ctor_set(v___x_2599_, 1, v___x_2612_);
lean_ctor_set(v___x_2599_, 0, v_idx_2607_);
v___x_2614_ = v___x_2599_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_idx_2607_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v___x_2612_);
v___x_2614_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
size_t v___x_2615_; size_t v___x_2616_; 
v___x_2615_ = ((size_t)1ULL);
v___x_2616_ = lean_usize_add(v_i_2593_, v___x_2615_);
v_i_2593_ = v___x_2616_;
v_b_2594_ = v___x_2614_;
goto _start;
}
}
}
v_resetjp_2623_:
{
lean_object* v___x_2626_; 
v___x_2626_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___redArg(v_fst_2597_, v_fst_2621_);
if (!lean_is_scalar(v___x_2626_))
{
lean_object* v_val_2637_; lean_object* v___x_2638_; uint8_t v___x_2639_; 
lean_del_object(v___x_2624_);
lean_dec(v_fst_2621_);
v_val_2637_ = lean_ctor_get(v___x_2626_, 0);
lean_inc(v_val_2637_);
lean_dec_ref_known(v___x_2626_, 1);
v___x_2638_ = lean_array_get_size(v_fst_2601_);
v___x_2639_ = lean_nat_dec_lt(v_val_2637_, v___x_2638_);
if (v___x_2639_ == 0)
{
lean_dec(v_val_2637_);
lean_dec(v_snd_2622_);
v_idx_2607_ = v_fst_2597_;
v_groups_2608_ = v_fst_2601_;
goto v___jp_2606_;
}
else
{
lean_object* v_v_2640_; lean_object* v_snd_2641_; lean_object* v_fst_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2662_; 
v_v_2640_ = lean_array_fget(v_fst_2601_, v_val_2637_);
v_snd_2641_ = lean_ctor_get(v_v_2640_, 1);
v_fst_2642_ = lean_ctor_get(v_v_2640_, 0);
v_isSharedCheck_2662_ = !lean_is_exclusive(v_v_2640_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2644_ = v_v_2640_;
v_isShared_2645_ = v_isSharedCheck_2662_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_snd_2641_);
lean_inc(v_fst_2642_);
lean_dec(v_v_2640_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2662_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v_fst_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2660_; 
v_fst_2646_ = lean_ctor_get(v_snd_2641_, 0);
v_isSharedCheck_2660_ = !lean_is_exclusive(v_snd_2641_);
if (v_isSharedCheck_2660_ == 0)
{
lean_object* v_unused_2661_; 
v_unused_2661_ = lean_ctor_get(v_snd_2641_, 1);
lean_dec(v_unused_2661_);
v___x_2648_ = v_snd_2641_;
v_isShared_2649_ = v_isSharedCheck_2660_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_fst_2646_);
lean_dec(v_snd_2641_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2660_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___x_2650_; lean_object* v_xs_x27_2651_; lean_object* v___x_2652_; lean_object* v___x_2654_; 
v___x_2650_ = lean_box(0);
v_xs_x27_2651_ = lean_array_fset(v_fst_2601_, v_val_2637_, v___x_2650_);
v___x_2652_ = lean_array_push(v_fst_2646_, v_snd_2622_);
lean_inc(v_snd_2602_);
if (v_isShared_2649_ == 0)
{
lean_ctor_set(v___x_2648_, 1, v_snd_2602_);
lean_ctor_set(v___x_2648_, 0, v___x_2652_);
v___x_2654_ = v___x_2648_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2659_, 1, v_snd_2602_);
v___x_2654_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2656_; 
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 1, v___x_2654_);
v___x_2656_ = v___x_2644_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v_fst_2642_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v___x_2654_);
v___x_2656_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
lean_object* v___x_2657_; 
v___x_2657_ = lean_array_fset(v_xs_x27_2651_, v_val_2637_, v___x_2656_);
lean_dec(v_val_2637_);
v_idx_2607_ = v_fst_2597_;
v_groups_2608_ = v___x_2657_;
goto v___jp_2606_;
}
}
}
}
}
}
else
{
lean_object* v___x_2627_; lean_object* v_idx_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2633_; 
v___x_2627_ = lean_array_get_size(v_fst_2601_);
lean_inc(v_fst_2621_);
v_idx_2628_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2___redArg(v_fst_2597_, v_fst_2621_, v___x_2627_);
v___x_2629_ = lean_unsigned_to_nat(1u);
v___x_2630_ = lean_mk_empty_array_with_capacity(v___x_2629_);
v___x_2631_ = lean_array_push(v___x_2630_, v_snd_2622_);
lean_inc(v_snd_2602_);
if (v_isShared_2625_ == 0)
{
lean_ctor_set(v___x_2624_, 1, v_snd_2602_);
lean_ctor_set(v___x_2624_, 0, v___x_2631_);
v___x_2633_ = v___x_2624_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2636_, 1, v_snd_2602_);
v___x_2633_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
lean_object* v___x_2634_; lean_object* v_groups_2635_; 
v___x_2634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2634_, 0, v_fst_2621_);
lean_ctor_set(v___x_2634_, 1, v___x_2633_);
v_groups_2635_ = lean_array_push(v_fst_2601_, v___x_2634_);
v_idx_2607_ = v_idx_2628_;
v_groups_2608_ = v_groups_2635_;
goto v___jp_2606_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___redArg___boxed(lean_object* v_as_2666_, lean_object* v_sz_2667_, lean_object* v_i_2668_, lean_object* v_b_2669_){
_start:
{
size_t v_sz_boxed_2670_; size_t v_i_boxed_2671_; lean_object* v_res_2672_; 
v_sz_boxed_2670_ = lean_unbox_usize(v_sz_2667_);
lean_dec(v_sz_2667_);
v_i_boxed_2671_ = lean_unbox_usize(v_i_2668_);
lean_dec(v_i_2668_);
v_res_2672_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___redArg(v_as_2666_, v_sz_boxed_2670_, v_i_boxed_2671_, v_b_2669_);
lean_dec_ref(v_as_2666_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___redArg(lean_object* v_as_2673_, size_t v_sz_2674_, size_t v_i_2675_, lean_object* v_b_2676_){
_start:
{
uint8_t v___x_2677_; 
v___x_2677_ = lean_usize_dec_lt(v_i_2675_, v_sz_2674_);
if (v___x_2677_ == 0)
{
return v_b_2676_;
}
else
{
lean_object* v_snd_2678_; lean_object* v_fst_2679_; lean_object* v___x_2681_; uint8_t v_isShared_2682_; uint8_t v_isSharedCheck_2720_; 
v_snd_2678_ = lean_ctor_get(v_b_2676_, 1);
v_fst_2679_ = lean_ctor_get(v_b_2676_, 0);
v_isSharedCheck_2720_ = !lean_is_exclusive(v_b_2676_);
if (v_isSharedCheck_2720_ == 0)
{
v___x_2681_ = v_b_2676_;
v_isShared_2682_ = v_isSharedCheck_2720_;
goto v_resetjp_2680_;
}
else
{
lean_inc(v_snd_2678_);
lean_inc(v_fst_2679_);
lean_dec(v_b_2676_);
v___x_2681_ = lean_box(0);
v_isShared_2682_ = v_isSharedCheck_2720_;
goto v_resetjp_2680_;
}
v_resetjp_2680_:
{
lean_object* v_fst_2683_; lean_object* v_snd_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2719_; 
v_fst_2683_ = lean_ctor_get(v_snd_2678_, 0);
v_snd_2684_ = lean_ctor_get(v_snd_2678_, 1);
v_isSharedCheck_2719_ = !lean_is_exclusive(v_snd_2678_);
if (v_isSharedCheck_2719_ == 0)
{
v___x_2686_ = v_snd_2678_;
v_isShared_2687_ = v_isSharedCheck_2719_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_snd_2684_);
lean_inc(v_fst_2683_);
lean_dec(v_snd_2678_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2719_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v_a_2688_; lean_object* v___x_2690_; 
v_a_2688_ = lean_array_uget_borrowed(v_as_2673_, v_i_2675_);
if (v_isShared_2687_ == 0)
{
v___x_2690_ = v___x_2686_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2718_; 
v_reuseFailAlloc_2718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2718_, 0, v_fst_2683_);
lean_ctor_set(v_reuseFailAlloc_2718_, 1, v_snd_2684_);
v___x_2690_ = v_reuseFailAlloc_2718_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
lean_object* v___x_2692_; 
if (v_isShared_2682_ == 0)
{
lean_ctor_set(v___x_2681_, 1, v___x_2690_);
v___x_2692_ = v___x_2681_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2717_; 
v_reuseFailAlloc_2717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2717_, 0, v_fst_2679_);
lean_ctor_set(v_reuseFailAlloc_2717_, 1, v___x_2690_);
v___x_2692_ = v_reuseFailAlloc_2717_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
size_t v_sz_2693_; size_t v___x_2694_; lean_object* v___x_2695_; lean_object* v_snd_2696_; lean_object* v_fst_2697_; lean_object* v___x_2699_; uint8_t v_isShared_2700_; uint8_t v_isSharedCheck_2716_; 
v_sz_2693_ = lean_array_size(v_a_2688_);
v___x_2694_ = ((size_t)0ULL);
v___x_2695_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___redArg(v_a_2688_, v_sz_2693_, v___x_2694_, v___x_2692_);
v_snd_2696_ = lean_ctor_get(v___x_2695_, 1);
v_fst_2697_ = lean_ctor_get(v___x_2695_, 0);
v_isSharedCheck_2716_ = !lean_is_exclusive(v___x_2695_);
if (v_isSharedCheck_2716_ == 0)
{
v___x_2699_ = v___x_2695_;
v_isShared_2700_ = v_isSharedCheck_2716_;
goto v_resetjp_2698_;
}
else
{
lean_inc(v_snd_2696_);
lean_inc(v_fst_2697_);
lean_dec(v___x_2695_);
v___x_2699_ = lean_box(0);
v_isShared_2700_ = v_isSharedCheck_2716_;
goto v_resetjp_2698_;
}
v_resetjp_2698_:
{
lean_object* v_fst_2701_; lean_object* v_snd_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2715_; 
v_fst_2701_ = lean_ctor_get(v_snd_2696_, 0);
v_snd_2702_ = lean_ctor_get(v_snd_2696_, 1);
v_isSharedCheck_2715_ = !lean_is_exclusive(v_snd_2696_);
if (v_isSharedCheck_2715_ == 0)
{
v___x_2704_ = v_snd_2696_;
v_isShared_2705_ = v_isSharedCheck_2715_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_snd_2702_);
lean_inc(v_fst_2701_);
lean_dec(v_snd_2696_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2715_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2707_; 
if (v_isShared_2705_ == 0)
{
v___x_2707_ = v___x_2704_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2714_; 
v_reuseFailAlloc_2714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2714_, 0, v_fst_2701_);
lean_ctor_set(v_reuseFailAlloc_2714_, 1, v_snd_2702_);
v___x_2707_ = v_reuseFailAlloc_2714_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
lean_object* v___x_2709_; 
if (v_isShared_2700_ == 0)
{
lean_ctor_set(v___x_2699_, 1, v___x_2707_);
v___x_2709_ = v___x_2699_;
goto v_reusejp_2708_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_fst_2697_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v___x_2707_);
v___x_2709_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2708_;
}
v_reusejp_2708_:
{
size_t v___x_2710_; size_t v___x_2711_; 
v___x_2710_ = ((size_t)1ULL);
v___x_2711_ = lean_usize_add(v_i_2675_, v___x_2710_);
v_i_2675_ = v___x_2711_;
v_b_2676_ = v___x_2709_;
goto _start;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___redArg___boxed(lean_object* v_as_2721_, lean_object* v_sz_2722_, lean_object* v_i_2723_, lean_object* v_b_2724_){
_start:
{
size_t v_sz_boxed_2725_; size_t v_i_boxed_2726_; lean_object* v_res_2727_; 
v_sz_boxed_2725_ = lean_unbox_usize(v_sz_2722_);
lean_dec(v_sz_2722_);
v_i_boxed_2726_ = lean_unbox_usize(v_i_2723_);
lean_dec(v_i_2723_);
v_res_2727_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___redArg(v_as_2721_, v_sz_boxed_2725_, v_i_boxed_2726_, v_b_2724_);
lean_dec_ref(v_as_2721_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___redArg(size_t v_sz_2728_, size_t v_i_2729_, lean_object* v_bs_2730_){
_start:
{
uint8_t v___x_2731_; 
v___x_2731_ = lean_usize_dec_lt(v_i_2729_, v_sz_2728_);
if (v___x_2731_ == 0)
{
return v_bs_2730_;
}
else
{
lean_object* v_v_2732_; lean_object* v_snd_2733_; lean_object* v_fst_2734_; lean_object* v_fst_2735_; lean_object* v___x_2737_; uint8_t v_isShared_2738_; uint8_t v_isSharedCheck_2748_; 
v_v_2732_ = lean_array_uget_borrowed(v_bs_2730_, v_i_2729_);
v_snd_2733_ = lean_ctor_get(v_v_2732_, 1);
lean_inc(v_snd_2733_);
v_fst_2734_ = lean_ctor_get(v_v_2732_, 0);
lean_inc(v_fst_2734_);
v_fst_2735_ = lean_ctor_get(v_snd_2733_, 0);
v_isSharedCheck_2748_ = !lean_is_exclusive(v_snd_2733_);
if (v_isSharedCheck_2748_ == 0)
{
lean_object* v_unused_2749_; 
v_unused_2749_ = lean_ctor_get(v_snd_2733_, 1);
lean_dec(v_unused_2749_);
v___x_2737_ = v_snd_2733_;
v_isShared_2738_ = v_isSharedCheck_2748_;
goto v_resetjp_2736_;
}
else
{
lean_inc(v_fst_2735_);
lean_dec(v_snd_2733_);
v___x_2737_ = lean_box(0);
v_isShared_2738_ = v_isSharedCheck_2748_;
goto v_resetjp_2736_;
}
v_resetjp_2736_:
{
lean_object* v___x_2739_; lean_object* v_bs_x27_2740_; lean_object* v___x_2742_; 
v___x_2739_ = lean_unsigned_to_nat(0u);
v_bs_x27_2740_ = lean_array_uset(v_bs_2730_, v_i_2729_, v___x_2739_);
if (v_isShared_2738_ == 0)
{
lean_ctor_set(v___x_2737_, 1, v_fst_2735_);
lean_ctor_set(v___x_2737_, 0, v_fst_2734_);
v___x_2742_ = v___x_2737_;
goto v_reusejp_2741_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v_fst_2734_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_fst_2735_);
v___x_2742_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2741_;
}
v_reusejp_2741_:
{
size_t v___x_2743_; size_t v___x_2744_; lean_object* v___x_2745_; 
v___x_2743_ = ((size_t)1ULL);
v___x_2744_ = lean_usize_add(v_i_2729_, v___x_2743_);
v___x_2745_ = lean_array_uset(v_bs_x27_2740_, v_i_2729_, v___x_2742_);
v_i_2729_ = v___x_2744_;
v_bs_2730_ = v___x_2745_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___redArg___boxed(lean_object* v_sz_2750_, lean_object* v_i_2751_, lean_object* v_bs_2752_){
_start:
{
size_t v_sz_boxed_2753_; size_t v_i_boxed_2754_; lean_object* v_res_2755_; 
v_sz_boxed_2753_ = lean_unbox_usize(v_sz_2750_);
lean_dec(v_sz_2750_);
v_i_boxed_2754_ = lean_unbox_usize(v_i_2751_);
lean_dec(v_i_2751_);
v_res_2755_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___redArg(v_sz_boxed_2753_, v_i_boxed_2754_, v_bs_2752_);
return v_res_2755_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__0(void){
_start:
{
lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; 
v___x_2756_ = lean_box(0);
v___x_2757_ = lean_unsigned_to_nat(16u);
v___x_2758_ = lean_mk_array(v___x_2757_, v___x_2756_);
return v___x_2758_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1(void){
_start:
{
lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v_idx_2761_; 
v___x_2759_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__0, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__0_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__0);
v___x_2760_ = lean_unsigned_to_nat(0u);
v_idx_2761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_idx_2761_, 0, v___x_2760_);
lean_ctor_set(v_idx_2761_, 1, v___x_2759_);
return v_idx_2761_;
}
}
static lean_object* _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__4(void){
_start:
{
lean_object* v___x_2767_; lean_object* v_idx_2768_; lean_object* v___x_2769_; 
v___x_2767_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__3));
v_idx_2768_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1);
v___x_2769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2769_, 0, v_idx_2768_);
lean_ctor_set(v___x_2769_, 1, v___x_2767_);
return v___x_2769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg(lean_object* v_ts_2770_){
_start:
{
lean_object* v___y_2772_; lean_object* v___x_2776_; lean_object* v___x_2777_; size_t v_sz_2778_; size_t v___x_2779_; lean_object* v___x_2780_; lean_object* v_snd_2781_; lean_object* v_fst_2782_; lean_object* v___x_2783_; lean_object* v___y_2785_; lean_object* v___y_2786_; uint8_t v___x_2788_; 
v___x_2776_ = lean_unsigned_to_nat(0u);
v___x_2777_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__4, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__4_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__4);
v_sz_2778_ = lean_array_size(v_ts_2770_);
v___x_2779_ = ((size_t)0ULL);
v___x_2780_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___redArg(v_ts_2770_, v_sz_2778_, v___x_2779_, v___x_2777_);
v_snd_2781_ = lean_ctor_get(v___x_2780_, 1);
lean_inc(v_snd_2781_);
lean_dec_ref(v___x_2780_);
v_fst_2782_ = lean_ctor_get(v_snd_2781_, 0);
lean_inc(v_fst_2782_);
lean_dec(v_snd_2781_);
v___x_2783_ = lean_array_get_size(v_fst_2782_);
v___x_2788_ = lean_nat_dec_eq(v___x_2783_, v___x_2776_);
if (v___x_2788_ == 0)
{
lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___y_2792_; uint8_t v___x_2794_; 
v___x_2789_ = lean_unsigned_to_nat(1u);
v___x_2790_ = lean_nat_sub(v___x_2783_, v___x_2789_);
v___x_2794_ = lean_nat_dec_le(v___x_2776_, v___x_2790_);
if (v___x_2794_ == 0)
{
lean_inc(v___x_2790_);
v___y_2792_ = v___x_2790_;
goto v___jp_2791_;
}
else
{
v___y_2792_ = v___x_2776_;
goto v___jp_2791_;
}
v___jp_2791_:
{
uint8_t v___x_2793_; 
v___x_2793_ = lean_nat_dec_le(v___y_2792_, v___x_2790_);
if (v___x_2793_ == 0)
{
lean_dec(v___x_2790_);
lean_inc(v___y_2792_);
v___y_2785_ = v___y_2792_;
v___y_2786_ = v___y_2792_;
goto v___jp_2784_;
}
else
{
v___y_2785_ = v___y_2792_;
v___y_2786_ = v___x_2790_;
goto v___jp_2784_;
}
}
}
else
{
v___y_2772_ = v_fst_2782_;
goto v___jp_2771_;
}
v___jp_2771_:
{
size_t v_sz_2773_; size_t v___x_2774_; lean_object* v___x_2775_; 
v_sz_2773_ = lean_array_size(v___y_2772_);
v___x_2774_ = ((size_t)0ULL);
v___x_2775_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___redArg(v_sz_2773_, v___x_2774_, v___y_2772_);
return v___x_2775_;
}
v___jp_2784_:
{
lean_object* v___x_2787_; 
v___x_2787_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg(v___x_2783_, v_fst_2782_, v___y_2785_, v___y_2786_);
lean_dec(v___y_2786_);
v___y_2772_ = v___x_2787_;
goto v___jp_2771_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___boxed(lean_object* v_ts_2795_){
_start:
{
lean_object* v_res_2796_; 
v_res_2796_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg(v_ts_2795_);
lean_dec_ref(v_ts_2795_);
return v_res_2796_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey(lean_object* v_00_u03b1_2797_, lean_object* v_ts_2798_, lean_object* v_P_2799_, lean_object* v_hP_2800_){
_start:
{
lean_object* v___x_2801_; 
v___x_2801_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg(v_ts_2798_);
return v___x_2801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___boxed(lean_object* v_00_u03b1_2802_, lean_object* v_ts_2803_, lean_object* v_P_2804_, lean_object* v_hP_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey(v_00_u03b1_2802_, v_ts_2803_, v_P_2804_, v_hP_2805_);
lean_dec_ref(v_ts_2803_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0(lean_object* v_00_u03b1_2807_, size_t v_sz_2808_, size_t v_i_2809_, lean_object* v_bs_2810_){
_start:
{
lean_object* v___x_2811_; 
v___x_2811_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___redArg(v_sz_2808_, v_i_2809_, v_bs_2810_);
return v___x_2811_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0___boxed(lean_object* v_00_u03b1_2812_, lean_object* v_sz_2813_, lean_object* v_i_2814_, lean_object* v_bs_2815_){
_start:
{
size_t v_sz_boxed_2816_; size_t v_i_boxed_2817_; lean_object* v_res_2818_; 
v_sz_boxed_2816_ = lean_unbox_usize(v_sz_2813_);
lean_dec(v_sz_2813_);
v_i_boxed_2817_ = lean_unbox_usize(v_i_2814_);
lean_dec(v_i_2814_);
v_res_2818_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__0(v_00_u03b1_2812_, v_sz_boxed_2816_, v_i_boxed_2817_, v_bs_2815_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1(lean_object* v_00_u03b2_2819_, lean_object* v_m_2820_, lean_object* v_a_2821_){
_start:
{
lean_object* v___x_2822_; 
v___x_2822_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___redArg(v_m_2820_, v_a_2821_);
return v___x_2822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1___boxed(lean_object* v_00_u03b2_2823_, lean_object* v_m_2824_, lean_object* v_a_2825_){
_start:
{
lean_object* v_res_2826_; 
v_res_2826_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1(v_00_u03b2_2823_, v_m_2824_, v_a_2825_);
lean_dec(v_a_2825_);
lean_dec_ref(v_m_2824_);
return v_res_2826_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2(lean_object* v_00_u03b2_2827_, lean_object* v_m_2828_, lean_object* v_a_2829_, lean_object* v_b_2830_){
_start:
{
lean_object* v___x_2831_; 
v___x_2831_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2___redArg(v_m_2828_, v_a_2829_, v_b_2830_);
return v___x_2831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3(lean_object* v_00_u03b1_2832_, lean_object* v_as_2833_, size_t v_sz_2834_, size_t v_i_2835_, lean_object* v_b_2836_){
_start:
{
lean_object* v___x_2837_; 
v___x_2837_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___redArg(v_as_2833_, v_sz_2834_, v_i_2835_, v_b_2836_);
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3___boxed(lean_object* v_00_u03b1_2838_, lean_object* v_as_2839_, lean_object* v_sz_2840_, lean_object* v_i_2841_, lean_object* v_b_2842_){
_start:
{
size_t v_sz_boxed_2843_; size_t v_i_boxed_2844_; lean_object* v_res_2845_; 
v_sz_boxed_2843_ = lean_unbox_usize(v_sz_2840_);
lean_dec(v_sz_2840_);
v_i_boxed_2844_ = lean_unbox_usize(v_i_2841_);
lean_dec(v_i_2841_);
v_res_2845_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__3(v_00_u03b1_2838_, v_as_2839_, v_sz_boxed_2843_, v_i_boxed_2844_, v_b_2842_);
lean_dec_ref(v_as_2839_);
return v_res_2845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4(lean_object* v_00_u03b1_2846_, lean_object* v_as_2847_, size_t v_sz_2848_, size_t v_i_2849_, lean_object* v_b_2850_){
_start:
{
lean_object* v___x_2851_; 
v___x_2851_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___redArg(v_as_2847_, v_sz_2848_, v_i_2849_, v_b_2850_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4___boxed(lean_object* v_00_u03b1_2852_, lean_object* v_as_2853_, lean_object* v_sz_2854_, lean_object* v_i_2855_, lean_object* v_b_2856_){
_start:
{
size_t v_sz_boxed_2857_; size_t v_i_boxed_2858_; lean_object* v_res_2859_; 
v_sz_boxed_2857_ = lean_unbox_usize(v_sz_2854_);
lean_dec(v_sz_2854_);
v_i_boxed_2858_ = lean_unbox_usize(v_i_2855_);
lean_dec(v_i_2855_);
v_res_2859_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__4(v_00_u03b1_2852_, v_as_2853_, v_sz_boxed_2857_, v_i_boxed_2858_, v_b_2856_);
lean_dec_ref(v_as_2853_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5(lean_object* v_00_u03b1_2860_, lean_object* v_n_2861_, lean_object* v_as_2862_, lean_object* v_lo_2863_, lean_object* v_hi_2864_, lean_object* v_w_2865_, lean_object* v_hlo_2866_, lean_object* v_hhi_2867_){
_start:
{
lean_object* v___x_2868_; 
v___x_2868_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___redArg(v_n_2861_, v_as_2862_, v_lo_2863_, v_hi_2864_);
return v___x_2868_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5___boxed(lean_object* v_00_u03b1_2869_, lean_object* v_n_2870_, lean_object* v_as_2871_, lean_object* v_lo_2872_, lean_object* v_hi_2873_, lean_object* v_w_2874_, lean_object* v_hlo_2875_, lean_object* v_hhi_2876_){
_start:
{
lean_object* v_res_2877_; 
v_res_2877_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5(v_00_u03b1_2869_, v_n_2870_, v_as_2871_, v_lo_2872_, v_hi_2873_, v_w_2874_, v_hlo_2875_, v_hhi_2876_);
lean_dec(v_hi_2873_);
lean_dec(v_n_2870_);
return v_res_2877_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1(lean_object* v_00_u03b2_2878_, lean_object* v_a_2879_, lean_object* v_x_2880_){
_start:
{
lean_object* v___x_2881_; 
v___x_2881_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___redArg(v_a_2879_, v_x_2880_);
return v___x_2881_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2882_, lean_object* v_a_2883_, lean_object* v_x_2884_){
_start:
{
lean_object* v_res_2885_; 
v_res_2885_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__1_spec__1(v_00_u03b2_2882_, v_a_2883_, v_x_2884_);
lean_dec(v_x_2884_);
lean_dec(v_a_2883_);
return v_res_2885_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3(lean_object* v_00_u03b2_2886_, lean_object* v_a_2887_, lean_object* v_x_2888_){
_start:
{
uint8_t v___x_2889_; 
v___x_2889_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___redArg(v_a_2887_, v_x_2888_);
return v___x_2889_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2890_, lean_object* v_a_2891_, lean_object* v_x_2892_){
_start:
{
uint8_t v_res_2893_; lean_object* v_r_2894_; 
v_res_2893_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__3(v_00_u03b2_2890_, v_a_2891_, v_x_2892_);
lean_dec(v_x_2892_);
lean_dec(v_a_2891_);
v_r_2894_ = lean_box(v_res_2893_);
return v_r_2894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4(lean_object* v_00_u03b2_2895_, lean_object* v_data_2896_){
_start:
{
lean_object* v___x_2897_; 
v___x_2897_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4___redArg(v_data_2896_);
return v___x_2897_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__5(lean_object* v_00_u03b2_2898_, lean_object* v_a_2899_, lean_object* v_b_2900_, lean_object* v_x_2901_){
_start:
{
lean_object* v___x_2902_; 
v___x_2902_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__5___redArg(v_a_2899_, v_b_2900_, v_x_2901_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9(lean_object* v_00_u03b1_2903_, lean_object* v_n_2904_, lean_object* v_lo_2905_, lean_object* v_hi_2906_, lean_object* v_hhi_2907_, lean_object* v_pivot_2908_, lean_object* v_as_2909_, lean_object* v_i_2910_, lean_object* v_k_2911_, lean_object* v_ilo_2912_, lean_object* v_ik_2913_, lean_object* v_w_2914_){
_start:
{
lean_object* v___x_2915_; 
v___x_2915_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___redArg(v_hi_2906_, v_pivot_2908_, v_as_2909_, v_i_2910_, v_k_2911_);
return v___x_2915_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9___boxed(lean_object* v_00_u03b1_2916_, lean_object* v_n_2917_, lean_object* v_lo_2918_, lean_object* v_hi_2919_, lean_object* v_hhi_2920_, lean_object* v_pivot_2921_, lean_object* v_as_2922_, lean_object* v_i_2923_, lean_object* v_k_2924_, lean_object* v_ilo_2925_, lean_object* v_ik_2926_, lean_object* v_w_2927_){
_start:
{
lean_object* v_res_2928_; 
v_res_2928_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__5_spec__9(v_00_u03b1_2916_, v_n_2917_, v_lo_2918_, v_hi_2919_, v_hhi_2920_, v_pivot_2921_, v_as_2922_, v_i_2923_, v_k_2924_, v_ilo_2925_, v_ik_2926_, v_w_2927_);
lean_dec_ref(v_pivot_2921_);
lean_dec(v_hi_2919_);
lean_dec(v_lo_2918_);
lean_dec(v_n_2917_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_2929_, lean_object* v_i_2930_, lean_object* v_source_2931_, lean_object* v_target_2932_){
_start:
{
lean_object* v___x_2933_; 
v___x_2933_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5___redArg(v_i_2930_, v_source_2931_, v_target_2932_);
return v___x_2933_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5_spec__9(lean_object* v_00_u03b2_2934_, lean_object* v_x_2935_, lean_object* v_x_2936_){
_start:
{
lean_object* v___x_2937_; 
v___x_2937_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey_spec__2_spec__4_spec__5_spec__9___redArg(v_x_2935_, v_x_2936_);
return v___x_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__0(lean_object* v_x_2938_){
_start:
{
lean_object* v_snd_2939_; 
v_snd_2939_ = lean_ctor_get(v_x_2938_, 1);
lean_inc(v_snd_2939_);
return v_snd_2939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__0___boxed(lean_object* v_x_2940_){
_start:
{
lean_object* v_res_2941_; 
v_res_2941_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__0(v_x_2940_);
lean_dec_ref(v_x_2940_);
return v_res_2941_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__4(lean_object* v___f_2942_, lean_object* v_x1_2943_, lean_object* v_x2_2944_){
_start:
{
lean_object* v_fst_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; uint8_t v___x_2948_; 
v_fst_2945_ = lean_ctor_get(v_x2_2944_, 0);
lean_inc(v_fst_2945_);
lean_dec_ref(v_x2_2944_);
v___x_2946_ = lean_array_get_size(v_x1_2943_);
v___x_2947_ = lean_unsigned_to_nat(0u);
v___x_2948_ = lean_nat_dec_eq(v___x_2946_, v___x_2947_);
if (v___x_2948_ == 0)
{
lean_object* v___x_2949_; lean_object* v___x_2950_; uint8_t v___x_2951_; 
v___x_2949_ = lean_array_get_size(v_fst_2945_);
v___x_2950_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10));
v___x_2951_ = lean_nat_dec_lt(v___x_2947_, v___x_2949_);
if (v___x_2951_ == 0)
{
lean_dec(v_fst_2945_);
lean_dec_ref(v___f_2942_);
return v_x1_2943_;
}
else
{
size_t v___x_2952_; size_t v___x_2953_; lean_object* v___x_2954_; 
v___x_2952_ = ((size_t)0ULL);
v___x_2953_ = lean_usize_of_nat(v___x_2949_);
v___x_2954_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2950_, v___f_2942_, v_fst_2945_, v___x_2952_, v___x_2953_, v_x1_2943_);
return v___x_2954_;
}
}
else
{
lean_dec_ref(v_x1_2943_);
lean_dec_ref(v___f_2942_);
return v_fst_2945_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__3(lean_object* v_inst_2955_, lean_object* v_x1_2956_, lean_object* v_x2_2957_){
_start:
{
lean_object* v___x_2958_; 
v___x_2958_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertVal___redArg(v_inst_2955_, v_x1_2956_, v_x2_2957_);
return v___x_2958_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__2(lean_object* v_x1_2959_, lean_object* v_x2_2960_){
_start:
{
lean_object* v_fst_2961_; lean_object* v_fst_2962_; uint8_t v___x_2963_; 
v_fst_2961_ = lean_ctor_get(v_x1_2959_, 0);
v_fst_2962_ = lean_ctor_get(v_x2_2960_, 0);
v___x_2963_ = l_Lean_Meta_DiscrTree_Key_lt(v_fst_2961_, v_fst_2962_);
return v___x_2963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__2___boxed(lean_object* v_x1_2964_, lean_object* v_x2_2965_){
_start:
{
uint8_t v_res_2966_; lean_object* v_r_2967_; 
v_res_2966_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__2(v_x1_2964_, v_x2_2965_);
lean_dec_ref(v_x2_2965_);
lean_dec_ref(v_x1_2964_);
v_r_2967_ = lean_box(v_res_2966_);
return v_r_2967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg(lean_object* v_inst_2970_, lean_object* v_g_2971_){
_start:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; uint8_t v___x_2974_; 
v___x_2972_ = lean_array_get_size(v_g_2971_);
v___x_2973_ = lean_unsigned_to_nat(1u);
v___x_2974_ = lean_nat_dec_eq(v___x_2972_, v___x_2973_);
if (v___x_2974_ == 0)
{
lean_object* v___f_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; 
v___f_2975_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2975_, 0, v_inst_2970_);
lean_closure_set(v___f_2975_, 1, v_g_2971_);
v___x_2976_ = lean_mk_thunk(v___f_2975_);
v___x_2977_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2977_, 0, v___x_2976_);
return v___x_2977_;
}
else
{
lean_object* v___x_2978_; lean_object* v___x_2979_; 
lean_dec_ref(v_inst_2970_);
v___x_2978_ = lean_unsigned_to_nat(0u);
v___x_2979_ = lean_array_fget(v_g_2971_, v___x_2978_);
lean_dec_ref(v_g_2971_);
return v___x_2979_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__1(lean_object* v_inst_2980_, lean_object* v_x_2981_){
_start:
{
lean_object* v_fst_2982_; lean_object* v_snd_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_2991_; 
v_fst_2982_ = lean_ctor_get(v_x_2981_, 0);
v_snd_2983_ = lean_ctor_get(v_x_2981_, 1);
v_isSharedCheck_2991_ = !lean_is_exclusive(v_x_2981_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2985_ = v_x_2981_;
v_isShared_2986_ = v_isSharedCheck_2991_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_snd_2983_);
lean_inc(v_fst_2982_);
lean_dec(v_x_2981_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_2991_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v___x_2987_; lean_object* v___x_2989_; 
v___x_2987_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg(v_inst_2980_, v_snd_2983_);
if (v_isShared_2986_ == 0)
{
lean_ctor_set(v___x_2985_, 1, v___x_2987_);
v___x_2989_ = v___x_2985_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v_fst_2982_);
lean_ctor_set(v_reuseFailAlloc_2990_, 1, v___x_2987_);
v___x_2989_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
return v___x_2989_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg(lean_object* v_inst_2993_, lean_object* v_ts_2994_){
_start:
{
lean_object* v___f_2995_; lean_object* v___f_2996_; lean_object* v___f_2997_; lean_object* v___f_2998_; lean_object* v___x_2999_; size_t v_sz_3000_; size_t v___x_3001_; lean_object* v_nodes_3002_; lean_object* v___x_3003_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3027_; lean_object* v___y_3028_; lean_object* v___y_3029_; lean_object* v___y_3030_; lean_object* v___y_3031_; lean_object* v___y_3032_; lean_object* v___y_3035_; lean_object* v___y_3036_; lean_object* v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3043_; lean_object* v___x_3052_; lean_object* v___x_3053_; uint8_t v___x_3054_; 
v___f_2995_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__0));
v___f_2996_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__1));
lean_inc_ref(v_inst_2993_);
v___f_2997_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__1), 2, 1);
lean_closure_set(v___f_2997_, 0, v_inst_2993_);
v___f_2998_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___closed__2));
v___x_2999_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10));
v_sz_3000_ = lean_array_size(v_ts_2994_);
v___x_3001_ = ((size_t)0ULL);
v_nodes_3002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2999_, v___f_2995_, v_sz_3000_, v___x_3001_, v_ts_2994_);
v___x_3003_ = lean_unsigned_to_nat(0u);
v___x_3052_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
v___x_3053_ = lean_array_get_size(v_nodes_3002_);
v___x_3054_ = lean_nat_dec_lt(v___x_3003_, v___x_3053_);
if (v___x_3054_ == 0)
{
lean_dec_ref(v_inst_2993_);
v___y_3043_ = v___x_3052_;
goto v___jp_3042_;
}
else
{
lean_object* v___f_3055_; lean_object* v___f_3056_; size_t v___x_3057_; lean_object* v___x_3058_; 
v___f_3055_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__3), 3, 1);
lean_closure_set(v___f_3055_, 0, v_inst_2993_);
v___f_3056_ = lean_alloc_closure((void*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg___lam__4), 3, 1);
lean_closure_set(v___f_3056_, 0, v___f_3055_);
v___x_3057_ = lean_usize_of_nat(v___x_3053_);
lean_inc(v_nodes_3002_);
v___x_3058_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2999_, v___f_3056_, v_nodes_3002_, v___x_3001_, v___x_3057_, v___x_3052_);
v___y_3043_ = v___x_3058_;
goto v___jp_3042_;
}
v___jp_3004_:
{
size_t v_sz_3008_; lean_object* v_cs_3009_; lean_object* v___x_3010_; uint8_t v___x_3011_; 
v_sz_3008_ = lean_array_size(v___y_3007_);
v_cs_3009_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2999_, v___f_2997_, v_sz_3008_, v___x_3001_, v___y_3007_);
v___x_3010_ = lean_array_get_size(v___y_3006_);
v___x_3011_ = lean_nat_dec_eq(v___x_3010_, v___x_3003_);
if (v___x_3011_ == 0)
{
lean_object* v___x_3012_; 
v___x_3012_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3012_, 0, v___y_3006_);
lean_ctor_set(v___x_3012_, 1, v_cs_3009_);
return v___x_3012_;
}
else
{
lean_object* v___x_3013_; uint8_t v___x_3014_; 
v___x_3013_ = lean_array_get_size(v_cs_3009_);
v___x_3014_ = lean_nat_dec_eq(v___x_3013_, v___y_3005_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; 
v___x_3015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3015_, 0, v___y_3006_);
lean_ctor_set(v___x_3015_, 1, v_cs_3009_);
return v___x_3015_;
}
else
{
lean_object* v___x_3016_; lean_object* v_fst_3017_; lean_object* v_snd_3018_; lean_object* v___x_3020_; uint8_t v_isShared_3021_; uint8_t v_isSharedCheck_3025_; 
lean_dec_ref(v___y_3006_);
v___x_3016_ = lean_array_fget(v_cs_3009_, v___x_3003_);
lean_dec(v_cs_3009_);
v_fst_3017_ = lean_ctor_get(v___x_3016_, 0);
v_snd_3018_ = lean_ctor_get(v___x_3016_, 1);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___x_3016_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_3020_ = v___x_3016_;
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
else
{
lean_inc(v_snd_3018_);
lean_inc(v_fst_3017_);
lean_dec(v___x_3016_);
v___x_3020_ = lean_box(0);
v_isShared_3021_ = v_isSharedCheck_3025_;
goto v_resetjp_3019_;
}
v_resetjp_3019_:
{
lean_object* v___x_3023_; 
if (v_isShared_3021_ == 0)
{
v___x_3023_ = v___x_3020_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v_fst_3017_);
lean_ctor_set(v_reuseFailAlloc_3024_, 1, v_snd_3018_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
return v___x_3023_;
}
}
}
}
}
v___jp_3026_:
{
lean_object* v___x_3033_; 
v___x_3033_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2998_, v___y_3028_, v___y_3031_, v___y_3030_, v___y_3032_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3032_);
lean_dec(v___y_3028_);
v___y_3005_ = v___y_3027_;
v___y_3006_ = v___y_3029_;
v___y_3007_ = v___x_3033_;
goto v___jp_3004_;
}
v___jp_3034_:
{
uint8_t v___x_3041_; 
v___x_3041_ = lean_nat_dec_le(v___y_3040_, v___y_3039_);
if (v___x_3041_ == 0)
{
lean_dec(v___y_3039_);
lean_inc(v___y_3040_);
v___y_3027_ = v___y_3035_;
v___y_3028_ = v___y_3036_;
v___y_3029_ = v___y_3038_;
v___y_3030_ = v___y_3040_;
v___y_3031_ = v___y_3037_;
v___y_3032_ = v___y_3040_;
goto v___jp_3026_;
}
else
{
v___y_3027_ = v___y_3035_;
v___y_3028_ = v___y_3036_;
v___y_3029_ = v___y_3038_;
v___y_3030_ = v___y_3040_;
v___y_3031_ = v___y_3037_;
v___y_3032_ = v___y_3039_;
goto v___jp_3026_;
}
}
v___jp_3042_:
{
size_t v_sz_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; uint8_t v___x_3049_; 
v_sz_3044_ = lean_array_size(v_nodes_3002_);
v___x_3045_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2999_, v___f_2996_, v_sz_3044_, v___x_3001_, v_nodes_3002_);
v___x_3046_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg(v___x_3045_);
lean_dec(v___x_3045_);
v___x_3047_ = lean_unsigned_to_nat(1u);
v___x_3048_ = lean_array_get_size(v___x_3046_);
v___x_3049_ = lean_nat_dec_eq(v___x_3048_, v___x_3003_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3050_; uint8_t v___x_3051_; 
v___x_3050_ = lean_nat_sub(v___x_3048_, v___x_3047_);
v___x_3051_ = lean_nat_dec_le(v___x_3003_, v___x_3050_);
if (v___x_3051_ == 0)
{
lean_inc(v___x_3050_);
v___y_3035_ = v___x_3047_;
v___y_3036_ = v___x_3048_;
v___y_3037_ = v___x_3046_;
v___y_3038_ = v___y_3043_;
v___y_3039_ = v___x_3050_;
v___y_3040_ = v___x_3050_;
goto v___jp_3034_;
}
else
{
v___y_3035_ = v___x_3047_;
v___y_3036_ = v___x_3048_;
v___y_3037_ = v___x_3046_;
v___y_3038_ = v___y_3043_;
v___y_3039_ = v___x_3050_;
v___y_3040_ = v___x_3003_;
goto v___jp_3034_;
}
}
else
{
v___y_3005_ = v___x_3047_;
v___y_3006_ = v___y_3043_;
v___y_3007_ = v___x_3046_;
goto v___jp_3004_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg___lam__0(lean_object* v_inst_3059_, lean_object* v_g_3060_, lean_object* v_x_3061_){
_start:
{
lean_object* v___x_3062_; 
v___x_3062_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg(v_inst_3059_, v_g_3060_);
return v___x_3062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries(lean_object* v_00_u03b1_3063_, lean_object* v_inst_3064_, lean_object* v_ts_3065_){
_start:
{
lean_object* v___x_3066_; 
v___x_3066_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeTries___redArg(v_inst_3064_, v_ts_3065_);
return v___x_3066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup(lean_object* v_00_u03b1_3067_, lean_object* v_inst_3068_, lean_object* v_g_3069_){
_start:
{
lean_object* v___x_3070_; 
v___x_3070_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg(v_inst_3068_, v_g_3069_);
return v___x_3070_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__0(lean_object* v_inst_3071_, lean_object* v___x_3072_, lean_object* v___x_3073_, lean_object* v___x_3074_, lean_object* v_a_3075_, lean_object* v_x_3076_, lean_object* v___y_3077_){
_start:
{
lean_object* v_snd_3078_; lean_object* v_fst_3079_; lean_object* v_snd_3080_; lean_object* v_fst_3081_; lean_object* v___x_3083_; uint8_t v_isShared_3084_; uint8_t v_isSharedCheck_3107_; 
v_snd_3078_ = lean_ctor_get(v___y_3077_, 1);
lean_inc(v_snd_3078_);
v_fst_3079_ = lean_ctor_get(v_a_3075_, 0);
lean_inc(v_fst_3079_);
v_snd_3080_ = lean_ctor_get(v_a_3075_, 1);
lean_inc(v_snd_3080_);
lean_dec_ref(v_a_3075_);
v_fst_3081_ = lean_ctor_get(v___y_3077_, 0);
v_isSharedCheck_3107_ = !lean_is_exclusive(v___y_3077_);
if (v_isSharedCheck_3107_ == 0)
{
lean_object* v_unused_3108_; 
v_unused_3108_ = lean_ctor_get(v___y_3077_, 1);
lean_dec(v_unused_3108_);
v___x_3083_ = v___y_3077_;
v_isShared_3084_ = v_isSharedCheck_3107_;
goto v_resetjp_3082_;
}
else
{
lean_inc(v_fst_3081_);
lean_dec(v___y_3077_);
v___x_3083_ = lean_box(0);
v_isShared_3084_ = v_isSharedCheck_3107_;
goto v_resetjp_3082_;
}
v_resetjp_3082_:
{
lean_object* v_fst_3085_; lean_object* v_snd_3086_; lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3106_; 
v_fst_3085_ = lean_ctor_get(v_snd_3078_, 0);
v_snd_3086_ = lean_ctor_get(v_snd_3078_, 1);
v_isSharedCheck_3106_ = !lean_is_exclusive(v_snd_3078_);
if (v_isSharedCheck_3106_ == 0)
{
v___x_3088_ = v_snd_3078_;
v_isShared_3089_ = v_isSharedCheck_3106_;
goto v_resetjp_3087_;
}
else
{
lean_inc(v_snd_3086_);
lean_inc(v_fst_3085_);
lean_dec(v_snd_3078_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3106_;
goto v_resetjp_3087_;
}
v_resetjp_3087_:
{
lean_object* v_last_3091_; lean_object* v___x_3102_; uint8_t v___x_3103_; 
v___x_3102_ = lean_array_get_size(v_fst_3079_);
v___x_3103_ = lean_nat_dec_lt(v___x_3072_, v___x_3102_);
if (v___x_3103_ == 0)
{
lean_dec_ref(v___x_3074_);
lean_dec_ref(v___x_3073_);
v_last_3091_ = v_fst_3085_;
goto v___jp_3090_;
}
else
{
lean_object* v___x_3104_; lean_object* v___x_3105_; 
v___x_3104_ = lean_array_fget_borrowed(v_fst_3079_, v___x_3072_);
lean_inc(v_snd_3086_);
lean_inc(v___x_3104_);
v___x_3105_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_3073_, v___x_3074_, v_fst_3085_, v___x_3104_, v_snd_3086_);
v_last_3091_ = v___x_3105_;
goto v___jp_3090_;
}
v___jp_3090_:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3096_; 
v___x_3092_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_3071_, v_fst_3081_, v_fst_3079_, v_snd_3080_);
v___x_3093_ = lean_unsigned_to_nat(1u);
v___x_3094_ = lean_nat_add(v_snd_3086_, v___x_3093_);
lean_dec(v_snd_3086_);
if (v_isShared_3089_ == 0)
{
lean_ctor_set(v___x_3088_, 1, v___x_3094_);
lean_ctor_set(v___x_3088_, 0, v_last_3091_);
v___x_3096_ = v___x_3088_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v_last_3091_);
lean_ctor_set(v_reuseFailAlloc_3101_, 1, v___x_3094_);
v___x_3096_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
lean_object* v___x_3098_; 
if (v_isShared_3084_ == 0)
{
lean_ctor_set(v___x_3083_, 1, v___x_3096_);
lean_ctor_set(v___x_3083_, 0, v___x_3092_);
v___x_3098_ = v___x_3083_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v___x_3092_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v___x_3096_);
v___x_3098_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
lean_object* v___x_3099_; 
v___x_3099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3099_, 0, v___x_3098_);
return v___x_3099_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__0___boxed(lean_object* v_inst_3109_, lean_object* v___x_3110_, lean_object* v___x_3111_, lean_object* v___x_3112_, lean_object* v_a_3113_, lean_object* v_x_3114_, lean_object* v___y_3115_){
_start:
{
lean_object* v_res_3116_; 
v_res_3116_ = l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__0(v_inst_3109_, v___x_3110_, v___x_3111_, v___x_3112_, v_a_3113_, v_x_3114_, v___y_3115_);
lean_dec(v___x_3110_);
return v_res_3116_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__1(lean_object* v_x1_3117_, lean_object* v_x2_3118_){
_start:
{
lean_object* v_snd_3119_; lean_object* v_snd_3120_; uint8_t v___x_3121_; 
v_snd_3119_ = lean_ctor_get(v_x1_3117_, 1);
v_snd_3120_ = lean_ctor_get(v_x2_3118_, 1);
v___x_3121_ = lean_nat_dec_lt(v_snd_3119_, v_snd_3120_);
return v___x_3121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__1___boxed(lean_object* v_x1_3122_, lean_object* v_x2_3123_){
_start:
{
uint8_t v_res_3124_; lean_object* v_r_3125_; 
v_res_3124_ = l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__1(v_x1_3122_, v_x2_3123_);
lean_dec_ref(v_x2_3123_);
lean_dec_ref(v_x1_3122_);
v_r_3125_ = lean_box(v_res_3124_);
return v_r_3125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__2(lean_object* v___x_3126_, lean_object* v___x_3127_, lean_object* v_fst_3128_, lean_object* v___x_3129_, lean_object* v_x_3130_){
_start:
{
lean_object* v_fst_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3145_; 
v_fst_3131_ = lean_ctor_get(v_x_3130_, 0);
v_isSharedCheck_3145_ = !lean_is_exclusive(v_x_3130_);
if (v_isSharedCheck_3145_ == 0)
{
lean_object* v_unused_3146_; 
v_unused_3146_ = lean_ctor_get(v_x_3130_, 1);
lean_dec(v_unused_3146_);
v___x_3133_ = v_x_3130_;
v_isShared_3134_ = v_isSharedCheck_3145_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_fst_3131_);
lean_dec(v_x_3130_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3145_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
lean_object* v___x_3135_; 
lean_inc(v_fst_3131_);
v___x_3135_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_3126_, v___x_3127_, v_fst_3128_, v_fst_3131_);
if (!lean_is_scalar(v___x_3135_))
{
lean_object* v_val_3141_; lean_object* v___x_3143_; 
v_val_3141_ = lean_ctor_get(v___x_3135_, 0);
lean_inc(v_val_3141_);
lean_dec_ref_known(v___x_3135_, 1);
if (v_isShared_3134_ == 0)
{
lean_ctor_set(v___x_3133_, 1, v_val_3141_);
v___x_3143_ = v___x_3133_;
goto v_reusejp_3142_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v_fst_3131_);
lean_ctor_set(v_reuseFailAlloc_3144_, 1, v_val_3141_);
v___x_3143_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3142_;
}
v_reusejp_3142_:
{
return v___x_3143_;
}
}
else
{
lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3139_; 
v___x_3136_ = lean_mk_empty_array_with_capacity(v___x_3129_);
lean_inc_ref(v___x_3136_);
v___x_3137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
lean_ctor_set(v___x_3137_, 1, v___x_3136_);
if (v_isShared_3134_ == 0)
{
lean_ctor_set(v___x_3133_, 1, v___x_3137_);
v___x_3139_ = v___x_3133_;
goto v_reusejp_3138_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_fst_3131_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v___x_3137_);
v___x_3139_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3138_;
}
v_reusejp_3138_:
{
return v___x_3139_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__2___boxed(lean_object* v___x_3147_, lean_object* v___x_3148_, lean_object* v_fst_3149_, lean_object* v___x_3150_, lean_object* v_x_3151_){
_start:
{
lean_object* v_res_3152_; 
v_res_3152_ = l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__2(v___x_3147_, v___x_3148_, v_fst_3149_, v___x_3150_, v_x_3151_);
lean_dec(v___x_3150_);
lean_dec(v_fst_3149_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__3(lean_object* v_x1_3153_, lean_object* v_x2_3154_, lean_object* v_x3_3155_){
_start:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3156_, 0, v_x2_3154_);
lean_ctor_set(v___x_3156_, 1, v_x3_3155_);
v___x_3157_ = lean_array_push(v_x1_3153_, v___x_3156_);
return v___x_3157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__4(lean_object* v___x_3158_, lean_object* v___f_3159_, lean_object* v_acc_3160_, lean_object* v_l_3161_){
_start:
{
lean_object* v___x_3162_; 
v___x_3162_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_3158_, v___f_3159_, v_acc_3160_, v_l_3161_);
return v___x_3162_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__0(void){
_start:
{
lean_object* v___x_3163_; lean_object* v_last_3164_; lean_object* v___x_3165_; 
v___x_3163_ = lean_unsigned_to_nat(0u);
v_last_3164_ = lean_obj_once(&l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1, &l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1_once, _init_l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg___closed__1);
v___x_3165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3165_, 0, v_last_3164_);
lean_ctor_set(v___x_3165_, 1, v___x_3163_);
return v___x_3165_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__1(void){
_start:
{
lean_object* v___x_3166_; lean_object* v_d_3167_; lean_object* v___x_3168_; 
v___x_3166_ = lean_obj_once(&l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__0, &l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__0_once, _init_l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__0);
v_d_3167_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1, &l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1);
v___x_3168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3168_, 0, v_d_3167_);
lean_ctor_set(v___x_3168_, 1, v___x_3166_);
return v___x_3168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf___redArg(lean_object* v_inst_3174_, lean_object* v_entries_3175_){
_start:
{
lean_object* v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___f_3180_; lean_object* v___x_3181_; size_t v_sz_3182_; size_t v___x_3183_; lean_object* v___x_3184_; lean_object* v_snd_3185_; lean_object* v_fst_3186_; lean_object* v_fst_3187_; lean_object* v_size_3188_; lean_object* v_buckets_3189_; lean_object* v___f_3190_; lean_object* v___f_3191_; lean_object* v___y_3193_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; lean_object* v___y_3203_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3209_; lean_object* v___x_3215_; lean_object* v___x_3216_; uint8_t v___x_3217_; 
v___x_3176_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__0));
v___x_3177_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__1));
v___x_3178_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10));
v___x_3179_ = lean_unsigned_to_nat(0u);
v___f_3180_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_3180_, 0, v_inst_3174_);
lean_closure_set(v___f_3180_, 1, v___x_3179_);
lean_closure_set(v___f_3180_, 2, v___x_3176_);
lean_closure_set(v___f_3180_, 3, v___x_3177_);
v___x_3181_ = lean_obj_once(&l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__1, &l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__1);
v_sz_3182_ = lean_array_size(v_entries_3175_);
v___x_3183_ = ((size_t)0ULL);
v___x_3184_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_3178_, v_entries_3175_, v___f_3180_, v_sz_3182_, v___x_3183_, v___x_3181_);
v_snd_3185_ = lean_ctor_get(v___x_3184_, 1);
v_fst_3186_ = lean_ctor_get(v_snd_3185_, 0);
lean_inc(v_fst_3186_);
v_fst_3187_ = lean_ctor_get(v___x_3184_, 0);
lean_inc(v_fst_3187_);
lean_dec(v___x_3184_);
v_size_3188_ = lean_ctor_get(v_fst_3186_, 0);
lean_inc(v_size_3188_);
v_buckets_3189_ = lean_ctor_get(v_fst_3186_, 1);
lean_inc_ref(v_buckets_3189_);
lean_dec(v_fst_3186_);
v___f_3190_ = ((lean_object*)(l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__2));
v___f_3191_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_3191_, 0, v___x_3176_);
lean_closure_set(v___f_3191_, 1, v___x_3177_);
lean_closure_set(v___f_3191_, 2, v_fst_3187_);
lean_closure_set(v___f_3191_, 3, v___x_3179_);
v___x_3215_ = lean_mk_empty_array_with_capacity(v_size_3188_);
lean_dec(v_size_3188_);
v___x_3216_ = lean_array_get_size(v_buckets_3189_);
v___x_3217_ = lean_nat_dec_lt(v___x_3179_, v___x_3216_);
if (v___x_3217_ == 0)
{
lean_dec_ref(v_buckets_3189_);
v___y_3209_ = v___x_3215_;
goto v___jp_3208_;
}
else
{
lean_object* v___f_3218_; size_t v___x_3219_; lean_object* v___x_3220_; 
v___f_3218_ = ((lean_object*)(l_Lean_Meta_DiscrTree_moduleRootsOf___redArg___closed__4));
v___x_3219_ = lean_usize_of_nat(v___x_3216_);
v___x_3220_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3178_, v___f_3218_, v_buckets_3189_, v___x_3183_, v___x_3219_, v___x_3215_);
v___y_3209_ = v___x_3220_;
goto v___jp_3208_;
}
v___jp_3192_:
{
size_t v_sz_3194_; lean_object* v___x_3195_; 
v_sz_3194_ = lean_array_size(v___y_3193_);
v___x_3195_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_3178_, v___f_3191_, v_sz_3194_, v___x_3183_, v___y_3193_);
return v___x_3195_;
}
v___jp_3196_:
{
lean_object* v___x_3201_; 
v___x_3201_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_3190_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_3200_);
lean_dec(v___y_3197_);
v___y_3193_ = v___x_3201_;
goto v___jp_3192_;
}
v___jp_3202_:
{
uint8_t v___x_3207_; 
v___x_3207_ = lean_nat_dec_le(v___y_3206_, v___y_3205_);
if (v___x_3207_ == 0)
{
lean_dec(v___y_3205_);
lean_inc(v___y_3206_);
v___y_3197_ = v___y_3203_;
v___y_3198_ = v___y_3204_;
v___y_3199_ = v___y_3206_;
v___y_3200_ = v___y_3206_;
goto v___jp_3196_;
}
else
{
v___y_3197_ = v___y_3203_;
v___y_3198_ = v___y_3204_;
v___y_3199_ = v___y_3206_;
v___y_3200_ = v___y_3205_;
goto v___jp_3196_;
}
}
v___jp_3208_:
{
lean_object* v___x_3210_; uint8_t v___x_3211_; 
v___x_3210_ = lean_array_get_size(v___y_3209_);
v___x_3211_ = lean_nat_dec_eq(v___x_3210_, v___x_3179_);
if (v___x_3211_ == 0)
{
lean_object* v___x_3212_; lean_object* v___x_3213_; uint8_t v___x_3214_; 
v___x_3212_ = lean_unsigned_to_nat(1u);
v___x_3213_ = lean_nat_sub(v___x_3210_, v___x_3212_);
v___x_3214_ = lean_nat_dec_le(v___x_3179_, v___x_3213_);
if (v___x_3214_ == 0)
{
lean_inc(v___x_3213_);
v___y_3203_ = v___x_3210_;
v___y_3204_ = v___y_3209_;
v___y_3205_ = v___x_3213_;
v___y_3206_ = v___x_3213_;
goto v___jp_3202_;
}
else
{
v___y_3203_ = v___x_3210_;
v___y_3204_ = v___y_3209_;
v___y_3205_ = v___x_3213_;
v___y_3206_ = v___x_3179_;
goto v___jp_3202_;
}
}
else
{
v___y_3193_ = v___y_3209_;
goto v___jp_3192_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_moduleRootsOf(lean_object* v_00_u03b1_3221_, lean_object* v_inst_3222_, lean_object* v_entries_3223_){
_start:
{
lean_object* v___x_3224_; 
v___x_3224_ = l_Lean_Meta_DiscrTree_moduleRootsOf___redArg(v_inst_3222_, v_entries_3223_);
return v___x_3224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___redArg___lam__0(lean_object* v_inst_3225_, lean_object* v___x_3226_, lean_object* v___x_3227_, lean_object* v_x1_3228_, lean_object* v_x2_3229_){
_start:
{
lean_object* v_fst_3230_; lean_object* v_snd_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; 
v_fst_3230_ = lean_ctor_get(v_x2_3229_, 0);
lean_inc(v_fst_3230_);
v_snd_3231_ = lean_ctor_get(v_x2_3229_, 1);
lean_inc(v_snd_3231_);
lean_dec_ref(v_x2_3229_);
v___x_3232_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_mergeGroup___redArg(v_inst_3225_, v_snd_3231_);
v___x_3233_ = l_Lean_PersistentHashMap_insert___redArg(v___x_3226_, v___x_3227_, v_x1_3228_, v_fst_3230_, v___x_3232_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___redArg(lean_object* v_inst_3234_, lean_object* v_mods_3235_){
_start:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; uint8_t v___x_3241_; 
v___x_3236_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1, &l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_instInhabited___redArg___closed__1);
v___x_3237_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_groupByKey___redArg(v_mods_3235_);
v___x_3238_ = lean_unsigned_to_nat(0u);
v___x_3239_ = lean_array_get_size(v___x_3237_);
v___x_3240_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___closed__10));
v___x_3241_ = lean_nat_dec_lt(v___x_3238_, v___x_3239_);
if (v___x_3241_ == 0)
{
lean_dec_ref(v___x_3237_);
lean_dec_ref(v_inst_3234_);
return v___x_3236_;
}
else
{
lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___f_3244_; size_t v___x_3245_; size_t v___x_3246_; lean_object* v___x_3247_; 
v___x_3242_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__0));
v___x_3243_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__1));
v___f_3244_ = lean_alloc_closure((void*)(l_Lean_Meta_DiscrTree_ofModuleRoots___redArg___lam__0), 5, 3);
lean_closure_set(v___f_3244_, 0, v_inst_3234_);
lean_closure_set(v___f_3244_, 1, v___x_3242_);
lean_closure_set(v___f_3244_, 2, v___x_3243_);
v___x_3245_ = ((size_t)0ULL);
v___x_3246_ = lean_usize_of_nat(v___x_3239_);
v___x_3247_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3240_, v___f_3244_, v___x_3237_, v___x_3245_, v___x_3246_, v___x_3236_);
return v___x_3247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___redArg___boxed(lean_object* v_inst_3248_, lean_object* v_mods_3249_){
_start:
{
lean_object* v_res_3250_; 
v_res_3250_ = l_Lean_Meta_DiscrTree_ofModuleRoots___redArg(v_inst_3248_, v_mods_3249_);
lean_dec_ref(v_mods_3249_);
return v_res_3250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots(lean_object* v_00_u03b1_3251_, lean_object* v_inst_3252_, lean_object* v_mods_3253_){
_start:
{
lean_object* v___x_3254_; 
v___x_3254_ = l_Lean_Meta_DiscrTree_ofModuleRoots___redArg(v_inst_3252_, v_mods_3253_);
return v___x_3254_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_ofModuleRoots___boxed(lean_object* v_00_u03b1_3255_, lean_object* v_inst_3256_, lean_object* v_mods_3257_){
_start:
{
lean_object* v_res_3258_; 
v_res_3258_ = l_Lean_Meta_DiscrTree_ofModuleRoots(v_00_u03b1_3255_, v_inst_3256_, v_mods_3257_);
lean_dec_ref(v_mods_3257_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertCore___redArg(lean_object* v_inst_3259_, lean_object* v_d_3260_, lean_object* v_keys_3261_, lean_object* v_v_3262_){
_start:
{
lean_object* v___x_3263_; 
v___x_3263_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_3259_, v_d_3260_, v_keys_3261_, v_v_3262_);
return v___x_3263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_insertCore(lean_object* v_00_u03b1_3264_, lean_object* v_inst_3265_, lean_object* v_d_3266_, lean_object* v_keys_3267_, lean_object* v_v_3268_){
_start:
{
lean_object* v___x_3269_; 
v___x_3269_ = l_Lean_Meta_DiscrTree_insertKeyValue___redArg(v_inst_3265_, v_d_3266_, v_keys_3267_, v_v_3268_);
return v___x_3269_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___redArg(lean_object* v_as_3270_, lean_object* v_k_3271_, lean_object* v_x_3272_, lean_object* v_x_3273_){
_start:
{
lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v_m_3276_; lean_object* v_a_3277_; uint8_t v___x_3278_; 
v___x_3274_ = lean_nat_add(v_x_3272_, v_x_3273_);
v___x_3275_ = lean_unsigned_to_nat(1u);
v_m_3276_ = lean_nat_shiftr(v___x_3274_, v___x_3275_);
lean_dec(v___x_3274_);
v_a_3277_ = lean_array_fget_borrowed(v_as_3270_, v_m_3276_);
v___x_3278_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1(v_a_3277_, v_k_3271_);
if (v___x_3278_ == 0)
{
uint8_t v___x_3279_; 
lean_dec(v_x_3273_);
v___x_3279_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertAux___redArg___lam__1(v_k_3271_, v_a_3277_);
if (v___x_3279_ == 0)
{
lean_object* v___x_3280_; 
lean_dec(v_m_3276_);
lean_dec(v_x_3272_);
lean_inc(v_a_3277_);
v___x_3280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3280_, 0, v_a_3277_);
return v___x_3280_;
}
else
{
lean_object* v___x_3281_; uint8_t v___x_3282_; 
v___x_3281_ = lean_unsigned_to_nat(0u);
v___x_3282_ = lean_nat_dec_eq(v_m_3276_, v___x_3281_);
if (v___x_3282_ == 0)
{
lean_object* v___x_3283_; uint8_t v___x_3284_; 
v___x_3283_ = lean_nat_sub(v_m_3276_, v___x_3275_);
lean_dec(v_m_3276_);
v___x_3284_ = lean_nat_dec_lt(v___x_3283_, v_x_3272_);
if (v___x_3284_ == 0)
{
v_x_3273_ = v___x_3283_;
goto _start;
}
else
{
lean_object* v___x_3286_; 
lean_dec(v___x_3283_);
lean_dec(v_x_3272_);
v___x_3286_ = lean_box(0);
return v___x_3286_;
}
}
else
{
lean_object* v___x_3287_; 
lean_dec(v_m_3276_);
lean_dec(v_x_3272_);
v___x_3287_ = lean_box(0);
return v___x_3287_;
}
}
}
else
{
uint8_t v___x_3288_; 
lean_dec(v_x_3272_);
v___x_3288_ = lean_nat_dec_lt(v_m_3276_, v_x_3273_);
if (v___x_3288_ == 0)
{
lean_object* v___x_3289_; 
lean_dec(v_m_3276_);
lean_dec(v_x_3273_);
v___x_3289_ = lean_box(0);
return v___x_3289_;
}
else
{
lean_object* v___x_3290_; 
v___x_3290_ = lean_nat_add(v_m_3276_, v___x_3275_);
lean_dec(v_m_3276_);
v_x_3272_ = v___x_3290_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___redArg___boxed(lean_object* v_as_3292_, lean_object* v_k_3293_, lean_object* v_x_3294_, lean_object* v_x_3295_){
_start:
{
lean_object* v_res_3296_; 
v_res_3296_ = l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___redArg(v_as_3292_, v_k_3293_, v_x_3294_, v_x_3295_);
lean_dec_ref(v_k_3293_);
lean_dec_ref(v_as_3292_);
return v_res_3296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___redArg(lean_object* v_keys_3297_, lean_object* v_i_3298_, lean_object* v_t_3299_){
_start:
{
lean_object* v___x_3302_; lean_object* v_val_3304_; 
v___x_3302_ = lean_obj_once(&l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0, &l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0_once, _init_l_Lean_Meta_DiscrTree_instInhabitedTrie___closed__0);
switch(lean_ptr_tag(v_t_3299_))
{
case 2:
{
lean_object* v___x_3351_; 
v___x_3351_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_3299_);
v_val_3304_ = v___x_3351_;
goto v___jp_3303_;
}
case 3:
{
lean_object* v___x_3352_; 
v___x_3352_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg(v_t_3299_);
v_val_3304_ = v___x_3352_;
goto v___jp_3303_;
}
default: 
{
v_val_3304_ = v_t_3299_;
goto v___jp_3303_;
}
}
v___jp_3300_:
{
lean_object* v___x_3301_; 
v___x_3301_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
return v___x_3301_;
}
v___jp_3303_:
{
switch(lean_ptr_tag(v_val_3304_))
{
case 0:
{
lean_object* v_key_3305_; lean_object* v_child_3306_; lean_object* v___x_3307_; uint8_t v___x_3308_; 
v_key_3305_ = lean_ctor_get(v_val_3304_, 0);
lean_inc(v_key_3305_);
v_child_3306_ = lean_ctor_get(v_val_3304_, 1);
lean_inc_ref(v_child_3306_);
lean_dec_ref_known(v_val_3304_, 2);
v___x_3307_ = lean_array_get_size(v_keys_3297_);
v___x_3308_ = lean_nat_dec_lt(v_i_3298_, v___x_3307_);
if (v___x_3308_ == 0)
{
lean_object* v___x_3309_; 
lean_dec_ref(v_child_3306_);
lean_dec(v_key_3305_);
lean_dec(v_i_3298_);
v___x_3309_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
return v___x_3309_;
}
else
{
lean_object* v___x_3310_; uint8_t v___x_3311_; 
v___x_3310_ = lean_array_fget_borrowed(v_keys_3297_, v_i_3298_);
v___x_3311_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v___x_3310_, v_key_3305_);
lean_dec(v_key_3305_);
if (v___x_3311_ == 0)
{
lean_object* v___x_3312_; 
lean_dec_ref(v_child_3306_);
lean_dec(v_i_3298_);
v___x_3312_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
return v___x_3312_;
}
else
{
lean_object* v___x_3313_; lean_object* v___x_3314_; 
v___x_3313_ = lean_unsigned_to_nat(1u);
v___x_3314_ = lean_nat_add(v_i_3298_, v___x_3313_);
lean_dec(v_i_3298_);
v_i_3298_ = v___x_3314_;
v_t_3299_ = v_child_3306_;
goto _start;
}
}
}
case 1:
{
lean_object* v_vs_3316_; lean_object* v_children_3317_; lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3339_; 
v_vs_3316_ = lean_ctor_get(v_val_3304_, 0);
v_children_3317_ = lean_ctor_get(v_val_3304_, 1);
v_isSharedCheck_3339_ = !lean_is_exclusive(v_val_3304_);
if (v_isSharedCheck_3339_ == 0)
{
v___x_3319_ = v_val_3304_;
v_isShared_3320_ = v_isSharedCheck_3339_;
goto v_resetjp_3318_;
}
else
{
lean_inc(v_children_3317_);
lean_inc(v_vs_3316_);
lean_dec(v_val_3304_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3339_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
lean_object* v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = lean_array_get_size(v_keys_3297_);
v___x_3322_ = lean_nat_dec_lt(v_i_3298_, v___x_3321_);
if (v___x_3322_ == 0)
{
lean_del_object(v___x_3319_);
lean_dec_ref(v_children_3317_);
lean_dec(v_i_3298_);
return v_vs_3316_;
}
else
{
lean_object* v___x_3323_; lean_object* v___x_3324_; uint8_t v___x_3325_; 
lean_dec_ref(v_vs_3316_);
v___x_3323_ = lean_unsigned_to_nat(0u);
v___x_3324_ = lean_array_get_size(v_children_3317_);
v___x_3325_ = lean_nat_dec_lt(v___x_3323_, v___x_3324_);
if (v___x_3325_ == 0)
{
lean_del_object(v___x_3319_);
lean_dec_ref(v_children_3317_);
lean_dec(v_i_3298_);
goto v___jp_3300_;
}
else
{
lean_object* v___x_3326_; lean_object* v___x_3327_; uint8_t v___x_3328_; 
v___x_3326_ = lean_unsigned_to_nat(1u);
v___x_3327_ = lean_nat_sub(v___x_3324_, v___x_3326_);
v___x_3328_ = lean_nat_dec_le(v___x_3323_, v___x_3327_);
if (v___x_3328_ == 0)
{
lean_dec(v___x_3327_);
lean_del_object(v___x_3319_);
lean_dec_ref(v_children_3317_);
lean_dec(v_i_3298_);
goto v___jp_3300_;
}
else
{
lean_object* v_k_3329_; lean_object* v___x_3330_; lean_object* v___x_3332_; 
v_k_3329_ = lean_array_fget_borrowed(v_keys_3297_, v_i_3298_);
v___x_3330_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__1));
lean_inc(v_k_3329_);
if (v_isShared_3320_ == 0)
{
lean_ctor_set_tag(v___x_3319_, 0);
lean_ctor_set(v___x_3319_, 1, v___x_3330_);
lean_ctor_set(v___x_3319_, 0, v_k_3329_);
v___x_3332_ = v___x_3319_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3338_; 
v_reuseFailAlloc_3338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3338_, 0, v_k_3329_);
lean_ctor_set(v_reuseFailAlloc_3338_, 1, v___x_3330_);
v___x_3332_ = v_reuseFailAlloc_3338_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
lean_object* v___x_3333_; 
v___x_3333_ = l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___redArg(v_children_3317_, v___x_3332_, v___x_3323_, v___x_3327_);
lean_dec_ref(v___x_3332_);
lean_dec_ref(v_children_3317_);
if (!lean_is_scalar(v___x_3333_))
{
lean_object* v_val_3334_; lean_object* v_snd_3335_; lean_object* v___x_3336_; 
v_val_3334_ = lean_ctor_get(v___x_3333_, 0);
lean_inc(v_val_3334_);
lean_dec_ref_known(v___x_3333_, 1);
v_snd_3335_ = lean_ctor_get(v_val_3334_, 1);
lean_inc(v_snd_3335_);
lean_dec(v_val_3334_);
v___x_3336_ = lean_nat_add(v_i_3298_, v___x_3326_);
lean_dec(v_i_3298_);
v_i_3298_ = v___x_3336_;
v_t_3299_ = v_snd_3335_;
goto _start;
}
else
{
lean_dec(v_i_3298_);
goto v___jp_3300_;
}
}
}
}
}
}
}
default: 
{
lean_object* v_vs_3340_; lean_object* v_children_3341_; lean_object* v___x_3342_; uint8_t v___x_3343_; 
v_vs_3340_ = lean_ctor_get(v_val_3304_, 0);
lean_inc_ref(v_vs_3340_);
v_children_3341_ = lean_ctor_get(v_val_3304_, 1);
lean_inc_ref(v_children_3341_);
lean_dec_ref_known(v_val_3304_, 2);
v___x_3342_ = lean_array_get_size(v_keys_3297_);
v___x_3343_ = lean_nat_dec_lt(v_i_3298_, v___x_3342_);
if (v___x_3343_ == 0)
{
lean_dec_ref(v_children_3341_);
lean_dec(v_i_3298_);
return v_vs_3340_;
}
else
{
lean_object* v___x_3344_; lean_object* v___x_3345_; 
lean_dec_ref(v_vs_3340_);
v___x_3344_ = lean_array_fget_borrowed(v_keys_3297_, v_i_3298_);
lean_inc(v___x_3344_);
v___x_3345_ = l_Lean_Meta_DiscrTree_WideChildren_get_x3f___redArg(v___x_3302_, v_children_3341_, v___x_3344_);
if (!lean_is_scalar(v___x_3345_))
{
lean_object* v_val_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; 
v_val_3347_ = lean_ctor_get(v___x_3345_, 0);
lean_inc(v_val_3347_);
lean_dec_ref_known(v___x_3345_, 1);
v___x_3348_ = lean_unsigned_to_nat(1u);
v___x_3349_ = lean_nat_add(v_i_3298_, v___x_3348_);
lean_dec(v_i_3298_);
v_i_3298_ = v___x_3349_;
v_t_3299_ = v_val_3347_;
goto _start;
}
else
{
lean_object* v___x_3346_; 
lean_dec(v_i_3298_);
v___x_3346_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
return v___x_3346_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___redArg___boxed(lean_object* v_keys_3353_, lean_object* v_i_3354_, lean_object* v_t_3355_){
_start:
{
lean_object* v_res_3356_; 
v_res_3356_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___redArg(v_keys_3353_, v_i_3354_, v_t_3355_);
lean_dec_ref(v_keys_3353_);
return v_res_3356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux(lean_object* v_00_u03b1_3357_, lean_object* v_keys_3358_, lean_object* v_i_3359_, lean_object* v_t_3360_){
_start:
{
lean_object* v___x_3361_; 
v___x_3361_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___redArg(v_keys_3358_, v_i_3359_, v_t_3360_);
return v___x_3361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___boxed(lean_object* v_00_u03b1_3362_, lean_object* v_keys_3363_, lean_object* v_i_3364_, lean_object* v_t_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux(v_00_u03b1_3362_, v_keys_3363_, v_i_3364_, v_t_3365_);
lean_dec_ref(v_keys_3363_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0(lean_object* v_00_u03b1_3367_, lean_object* v_as_3368_, lean_object* v_k_3369_, lean_object* v_x_3370_, lean_object* v_x_3371_, lean_object* v_x_3372_){
_start:
{
lean_object* v___x_3373_; 
v___x_3373_ = l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___redArg(v_as_3368_, v_k_3369_, v_x_3370_, v_x_3371_);
return v___x_3373_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0___boxed(lean_object* v_00_u03b1_3374_, lean_object* v_as_3375_, lean_object* v_k_3376_, lean_object* v_x_3377_, lean_object* v_x_3378_, lean_object* v_x_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l_Array_binSearchAux___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux_spec__0(v_00_u03b1_3374_, v_as_3375_, v_k_3376_, v_x_3377_, v_x_3378_, v_x_3379_);
lean_dec_ref(v_k_3376_);
lean_dec_ref(v_as_3375_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__1___redArg(lean_object* v_msg_3381_){
_start:
{
lean_object* v___x_3382_; lean_object* v___x_3383_; 
v___x_3382_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0, &l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_unfold_spec__0___redArg___closed__0);
v___x_3383_ = lean_panic_fn_borrowed(v___x_3382_, v_msg_3381_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__1(lean_object* v_00_u03b1_3384_, lean_object* v_msg_3385_){
_start:
{
lean_object* v___x_3386_; 
v___x_3386_ = l_panic___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__1___redArg(v_msg_3385_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___redArg(lean_object* v_keys_3387_, lean_object* v_vals_3388_, lean_object* v_i_3389_, lean_object* v_k_3390_){
_start:
{
lean_object* v___x_3391_; uint8_t v___x_3392_; 
v___x_3391_ = lean_array_get_size(v_keys_3387_);
v___x_3392_ = lean_nat_dec_lt(v_i_3389_, v___x_3391_);
if (v___x_3392_ == 0)
{
lean_object* v___x_3393_; 
lean_dec(v_i_3389_);
v___x_3393_ = lean_box(0);
return v___x_3393_;
}
else
{
lean_object* v_k_x27_3394_; uint8_t v___x_3395_; 
v_k_x27_3394_ = lean_array_fget_borrowed(v_keys_3387_, v_i_3389_);
v___x_3395_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_k_3390_, v_k_x27_3394_);
if (v___x_3395_ == 0)
{
lean_object* v___x_3396_; lean_object* v___x_3397_; 
v___x_3396_ = lean_unsigned_to_nat(1u);
v___x_3397_ = lean_nat_add(v_i_3389_, v___x_3396_);
lean_dec(v_i_3389_);
v_i_3389_ = v___x_3397_;
goto _start;
}
else
{
lean_object* v___x_3399_; lean_object* v___x_3400_; 
v___x_3399_ = lean_array_fget_borrowed(v_vals_3388_, v_i_3389_);
lean_dec(v_i_3389_);
lean_inc(v___x_3399_);
v___x_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3400_, 0, v___x_3399_);
return v___x_3400_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_keys_3401_, lean_object* v_vals_3402_, lean_object* v_i_3403_, lean_object* v_k_3404_){
_start:
{
lean_object* v_res_3405_; 
v_res_3405_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___redArg(v_keys_3401_, v_vals_3402_, v_i_3403_, v_k_3404_);
lean_dec(v_k_3404_);
lean_dec_ref(v_vals_3402_);
lean_dec_ref(v_keys_3401_);
return v_res_3405_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___redArg(lean_object* v_x_3406_, size_t v_x_3407_, lean_object* v_x_3408_){
_start:
{
if (lean_ptr_tag(v_x_3406_) == 0)
{
lean_object* v_es_3409_; lean_object* v___x_3410_; size_t v___x_3411_; size_t v___x_3412_; lean_object* v_j_3413_; lean_object* v___x_3414_; 
v_es_3409_ = lean_ctor_get(v_x_3406_, 0);
v___x_3410_ = lean_box(2);
v___x_3411_ = ((size_t)31ULL);
v___x_3412_ = lean_usize_land(v_x_3407_, v___x_3411_);
v_j_3413_ = lean_usize_to_nat(v___x_3412_);
v___x_3414_ = lean_array_get_borrowed(v___x_3410_, v_es_3409_, v_j_3413_);
lean_dec(v_j_3413_);
switch(lean_obj_tag(v___x_3414_))
{
case 0:
{
lean_object* v_key_3415_; lean_object* v_val_3416_; uint8_t v___x_3417_; 
v_key_3415_ = lean_ctor_get(v___x_3414_, 0);
v_val_3416_ = lean_ctor_get(v___x_3414_, 1);
v___x_3417_ = l_Lean_Meta_DiscrTree_instBEqKey_beq(v_x_3408_, v_key_3415_);
if (v___x_3417_ == 0)
{
lean_object* v___x_3418_; 
v___x_3418_ = lean_box(0);
return v___x_3418_;
}
else
{
lean_object* v___x_3419_; 
lean_inc(v_val_3416_);
v___x_3419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3419_, 0, v_val_3416_);
return v___x_3419_;
}
}
case 1:
{
lean_object* v_node_3420_; size_t v___x_3421_; size_t v___x_3422_; 
v_node_3420_ = lean_ctor_get(v___x_3414_, 0);
v___x_3421_ = ((size_t)5ULL);
v___x_3422_ = lean_usize_shift_right(v_x_3407_, v___x_3421_);
v_x_3406_ = v_node_3420_;
v_x_3407_ = v___x_3422_;
goto _start;
}
default: 
{
lean_object* v___x_3424_; 
v___x_3424_ = lean_box(0);
return v___x_3424_;
}
}
}
else
{
lean_object* v_ks_3425_; lean_object* v_vs_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; 
v_ks_3425_ = lean_ctor_get(v_x_3406_, 0);
v_vs_3426_ = lean_ctor_get(v_x_3406_, 1);
v___x_3427_ = lean_unsigned_to_nat(0u);
v___x_3428_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___redArg(v_ks_3425_, v_vs_3426_, v___x_3427_, v_x_3408_);
return v___x_3428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___redArg___boxed(lean_object* v_x_3429_, lean_object* v_x_3430_, lean_object* v_x_3431_){
_start:
{
size_t v_x_225__boxed_3432_; lean_object* v_res_3433_; 
v_x_225__boxed_3432_ = lean_unbox_usize(v_x_3430_);
lean_dec(v_x_3430_);
v_res_3433_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___redArg(v_x_3429_, v_x_225__boxed_3432_, v_x_3431_);
lean_dec(v_x_3431_);
lean_dec_ref(v_x_3429_);
return v_res_3433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___redArg(lean_object* v_x_3434_, lean_object* v_x_3435_){
_start:
{
uint64_t v___x_3436_; size_t v___x_3437_; lean_object* v___x_3438_; 
v___x_3436_ = l_Lean_Meta_DiscrTree_Key_hash(v_x_3435_);
v___x_3437_ = lean_uint64_to_usize(v___x_3436_);
v___x_3438_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___redArg(v_x_3434_, v___x_3437_, v_x_3435_);
return v___x_3438_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___redArg___boxed(lean_object* v_x_3439_, lean_object* v_x_3440_){
_start:
{
lean_object* v_res_3441_; 
v_res_3441_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___redArg(v_x_3439_, v_x_3440_);
lean_dec(v_x_3440_);
lean_dec_ref(v_x_3439_);
return v_res_3441_;
}
}
static lean_object* _init_l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__1(void){
_start:
{
lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3443_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_insertKeyValueCore___redArg___closed__3));
v___x_3444_ = lean_unsigned_to_nat(23u);
v___x_3445_ = lean_unsigned_to_nat(474u);
v___x_3446_ = ((lean_object*)(l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__0));
v___x_3447_ = ((lean_object*)(l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_Trie_forceSlow___redArg___closed__0));
v___x_3448_ = l_mkPanicMessageWithDecl(v___x_3447_, v___x_3446_, v___x_3445_, v___x_3444_, v___x_3443_);
return v___x_3448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg(lean_object* v_d_3449_, lean_object* v_keys_3450_){
_start:
{
lean_object* v___x_3451_; lean_object* v___x_3452_; uint8_t v___x_3453_; 
v___x_3451_ = lean_array_get_size(v_keys_3450_);
v___x_3452_ = lean_unsigned_to_nat(0u);
v___x_3453_ = lean_nat_dec_eq(v___x_3451_, v___x_3452_);
if (v___x_3453_ == 0)
{
lean_object* v___x_3454_; lean_object* v_k_3455_; lean_object* v___x_3456_; 
v___x_3454_ = lean_box(0);
v_k_3455_ = lean_array_get_borrowed(v___x_3454_, v_keys_3450_, v___x_3452_);
v___x_3456_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___redArg(v_d_3449_, v_k_3455_);
if (!lean_is_scalar(v___x_3456_))
{
lean_object* v_val_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; 
v_val_3458_ = lean_ctor_get(v___x_3456_, 0);
lean_inc(v_val_3458_);
lean_dec_ref_known(v___x_3456_, 1);
v___x_3459_ = lean_unsigned_to_nat(1u);
v___x_3460_ = l___private_Lean_Meta_DiscrTree_Basic_0__Lean_Meta_DiscrTree_getEntriesWithKeysAux___redArg(v_keys_3450_, v___x_3459_, v_val_3458_);
return v___x_3460_;
}
else
{
lean_object* v___x_3457_; 
v___x_3457_ = ((lean_object*)(l_Lean_Meta_DiscrTree_instInhabitedTrie___redArg___closed__0));
return v___x_3457_;
}
}
else
{
lean_object* v___x_3461_; lean_object* v___x_3462_; 
v___x_3461_ = lean_obj_once(&l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__1, &l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__1_once, _init_l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___closed__1);
v___x_3462_ = l_panic___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__1___redArg(v___x_3461_);
return v___x_3462_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg___boxed(lean_object* v_d_3463_, lean_object* v_keys_3464_){
_start:
{
lean_object* v_res_3465_; 
v_res_3465_ = l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg(v_d_3463_, v_keys_3464_);
lean_dec_ref(v_keys_3464_);
lean_dec_ref(v_d_3463_);
return v_res_3465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys(lean_object* v_00_u03b1_3466_, lean_object* v_d_3467_, lean_object* v_keys_3468_){
_start:
{
lean_object* v___x_3469_; 
v___x_3469_ = l_Lean_Meta_DiscrTree_getEntriesWithKeys___redArg(v_d_3467_, v_keys_3468_);
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_DiscrTree_getEntriesWithKeys___boxed(lean_object* v_00_u03b1_3470_, lean_object* v_d_3471_, lean_object* v_keys_3472_){
_start:
{
lean_object* v_res_3473_; 
v_res_3473_ = l_Lean_Meta_DiscrTree_getEntriesWithKeys(v_00_u03b1_3470_, v_d_3471_, v_keys_3472_);
lean_dec_ref(v_keys_3472_);
lean_dec_ref(v_d_3471_);
return v_res_3473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0(lean_object* v_00_u03b2_3474_, lean_object* v_x_3475_, lean_object* v_x_3476_){
_start:
{
lean_object* v___x_3477_; 
v___x_3477_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___redArg(v_x_3475_, v_x_3476_);
return v___x_3477_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0___boxed(lean_object* v_00_u03b2_3478_, lean_object* v_x_3479_, lean_object* v_x_3480_){
_start:
{
lean_object* v_res_3481_; 
v_res_3481_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0(v_00_u03b2_3478_, v_x_3479_, v_x_3480_);
lean_dec(v_x_3480_);
lean_dec_ref(v_x_3479_);
return v_res_3481_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0(lean_object* v_00_u03b2_3482_, lean_object* v_x_3483_, size_t v_x_3484_, lean_object* v_x_3485_){
_start:
{
lean_object* v___x_3486_; 
v___x_3486_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___redArg(v_x_3483_, v_x_3484_, v_x_3485_);
return v___x_3486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3487_, lean_object* v_x_3488_, lean_object* v_x_3489_, lean_object* v_x_3490_){
_start:
{
size_t v_x_341__boxed_3491_; lean_object* v_res_3492_; 
v_x_341__boxed_3491_ = lean_unbox_usize(v_x_3489_);
lean_dec(v_x_3489_);
v_res_3492_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0(v_00_u03b2_3487_, v_x_3488_, v_x_341__boxed_3491_, v_x_3490_);
lean_dec(v_x_3490_);
lean_dec_ref(v_x_3488_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_3493_, lean_object* v_keys_3494_, lean_object* v_vals_3495_, lean_object* v_heq_3496_, lean_object* v_i_3497_, lean_object* v_k_3498_){
_start:
{
lean_object* v___x_3499_; 
v___x_3499_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___redArg(v_keys_3494_, v_vals_3495_, v_i_3497_, v_k_3498_);
return v___x_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_3500_, lean_object* v_keys_3501_, lean_object* v_vals_3502_, lean_object* v_heq_3503_, lean_object* v_i_3504_, lean_object* v_k_3505_){
_start:
{
lean_object* v_res_3506_; 
v_res_3506_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_DiscrTree_getEntriesWithKeys_spec__0_spec__0_spec__2(v_00_u03b2_3500_, v_keys_3501_, v_vals_3502_, v_heq_3503_, v_i_3504_, v_k_3505_);
lean_dec(v_k_3505_);
lean_dec_ref(v_vals_3502_);
lean_dec_ref(v_keys_3501_);
return v_res_3506_;
}
}
lean_object* runtime_initialize_Lean_Meta_DiscrTree_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_DiscrTree_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_DiscrTree_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_DiscrTree_instToExprKey = _init_l_Lean_Meta_DiscrTree_instToExprKey();
lean_mark_persistent(l_Lean_Meta_DiscrTree_instToExprKey);
l_Lean_Meta_DiscrTree_instLTKey = _init_l_Lean_Meta_DiscrTree_instLTKey();
lean_mark_persistent(l_Lean_Meta_DiscrTree_instLTKey);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_DiscrTree_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_DiscrTree_Types(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_DiscrTree_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_DiscrTree_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_DiscrTree_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_DiscrTree_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_DiscrTree_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
