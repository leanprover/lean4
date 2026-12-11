// Lean compiler output
// Module: Lean.ConstTrie
// Imports: public import Init.System.IO public import Init.Data.Option.BasicAux import Lean.Data.Name import Std.Data.HashMap.Basic import Std.Data.HashSet.Basic import Init.Data.Array.QSort import Init.While import Init.Omega import Init.Data.Array.Lemmas import Init.Data.Array.Monadic import Init.Data.Array.Mem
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
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* l_Lean_Name_getNumParts(lean_object*);
uint64_t lean_uint64_land(uint64_t, uint64_t);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_leaf_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_leaf_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_inner_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_inner_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_node_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_node_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedConstTrie___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedConstTrie___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedConstTrie___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedConstTrie___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedConstTrie___redArg___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedConstTrie___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedConstTrie___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstTrie___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstTrie___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedConstTrie___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstTrie___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstTrie(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_lastPartEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_lastPartEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___redArg(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_prefixesOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___redArg(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___redArg(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ConstTrie_ofArrays___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ConstTrie_ofArrays___redArg___closed__0;
static lean_once_cell_t l_Lean_ConstTrie_ofArrays___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ConstTrie_ofArrays___redArg___closed__1;
static lean_once_cell_t l_Lean_ConstTrie_ofArrays___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ConstTrie_ofArrays___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_ConstTrie_ofNames___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ConstTrie_ofNames___closed__0;
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl;
lean_object* lean_imported_consts_cache_new();
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_instInhabitedImportedTree___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_instInhabitedImportedTree___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedImportedTree___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedImportedTree___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedImportedTree___redArg___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedImportedTree___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedImportedTree___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedImportedTree___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedImportedTree___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object*);
static const lean_ctor_object l_Lean_instInhabitedImportedConsts___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedImportedTree___redArg___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedImportedConsts___redArg___closed__0 = (const lean_object*)&l_Lean_instInhabitedImportedConsts___redArg___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedImportedConsts___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedImportedConsts___redArg___closed__0_value)}};
static const lean_object* l_Lean_instInhabitedImportedConsts___redArg___closed__1 = (const lean_object*)&l_Lean_instInhabitedImportedConsts___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedImportedConsts___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedImportedConsts___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg();
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_ImportedConsts_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ImportedConsts_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object*, lean_object*);
lean_object* lean_imported_extra_consts_find_entry_cached(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object*, lean_object*);
lean_object* lean_imported_extra_consts_find_mod_idx_cached(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object*, uint64_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__1_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__2_value)}};
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8_value;
static const lean_ctor_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__8_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__3_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__4_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__5_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__6_value)}};
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9_value;
static const lean_ctor_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__9_value),((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__7_value)}};
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10_value)} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11_value;
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12_value;
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
LEAN_EXPORT const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1_value;
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object*, lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0 = (const lean_object*)&l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0 = (const lean_object*)&l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object*, lean_object*);
static const lean_array_object l_Lean_ImportedConsts_toArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_ImportedConsts_toArray___redArg___closed__0 = (const lean_object*)&l_Lean_ImportedConsts_toArray___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ImportedConsts_find_x3f___redArg, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0 = (const lean_object*)&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0_value;
static const lean_closure_object l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1 = (const lean_object*)&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_ConstTrie_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_x_6_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_tag_nat(v_x_6_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorIdx___impl___boxed(lean_object* v_00_u03b1_8_, lean_object* v_x_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_ConstTrie_ctorIdx___impl(v_00_u03b1_8_, v_x_9_);
lean_dec_ref(v_x_9_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorElim___redArg(lean_object* v_t_11_, lean_object* v_k_12_){
_start:
{
switch(lean_obj_tag(v_t_11_))
{
case 0:
{
lean_object* v_key_13_; lean_object* v_val_14_; lean_object* v___x_15_; 
v_key_13_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_key_13_);
v_val_14_ = lean_ctor_get(v_t_11_, 1);
lean_inc(v_val_14_);
lean_dec_ref_known(v_t_11_, 2);
v___x_15_ = lean_apply_2(v_k_12_, v_key_13_, v_val_14_);
return v___x_15_;
}
case 1:
{
lean_object* v_key_16_; lean_object* v_children_17_; lean_object* v___x_18_; 
v_key_16_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_key_16_);
v_children_17_ = lean_ctor_get(v_t_11_, 1);
lean_inc_ref(v_children_17_);
lean_dec_ref_known(v_t_11_, 2);
v___x_18_ = lean_apply_2(v_k_12_, v_key_16_, v_children_17_);
return v___x_18_;
}
default: 
{
lean_object* v_key_19_; lean_object* v_val_20_; lean_object* v_children_21_; lean_object* v___x_22_; 
v_key_19_ = lean_ctor_get(v_t_11_, 0);
lean_inc(v_key_19_);
v_val_20_ = lean_ctor_get(v_t_11_, 1);
lean_inc(v_val_20_);
v_children_21_ = lean_ctor_get(v_t_11_, 2);
lean_inc_ref(v_children_21_);
lean_dec_ref_known(v_t_11_, 3);
v___x_22_ = lean_apply_3(v_k_12_, v_key_19_, v_val_20_, v_children_21_);
return v___x_22_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorElim(lean_object* v_00_u03b1_23_, lean_object* v_motive__1_24_, lean_object* v_ctorIdx_25_, lean_object* v_t_26_, lean_object* v_h_27_, lean_object* v_k_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Lean_ConstTrie_ctorElim___redArg(v_t_26_, v_k_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ctorElim___boxed(lean_object* v_00_u03b1_30_, lean_object* v_motive__1_31_, lean_object* v_ctorIdx_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_k_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Lean_ConstTrie_ctorElim(v_00_u03b1_30_, v_motive__1_31_, v_ctorIdx_32_, v_t_33_, v_h_34_, v_k_35_);
lean_dec(v_ctorIdx_32_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_leaf_elim___redArg(lean_object* v_t_37_, lean_object* v_leaf_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_ConstTrie_ctorElim___redArg(v_t_37_, v_leaf_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_leaf_elim(lean_object* v_00_u03b1_40_, lean_object* v_motive__1_41_, lean_object* v_t_42_, lean_object* v_h_43_, lean_object* v_leaf_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_ConstTrie_ctorElim___redArg(v_t_42_, v_leaf_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_inner_elim___redArg(lean_object* v_t_46_, lean_object* v_inner_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Lean_ConstTrie_ctorElim___redArg(v_t_46_, v_inner_47_);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_inner_elim(lean_object* v_00_u03b1_49_, lean_object* v_motive__1_50_, lean_object* v_t_51_, lean_object* v_h_52_, lean_object* v_inner_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_Lean_ConstTrie_ctorElim___redArg(v_t_51_, v_inner_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_node_elim___redArg(lean_object* v_t_55_, lean_object* v_node_56_){
_start:
{
lean_object* v___x_57_; 
v___x_57_ = l_Lean_ConstTrie_ctorElim___redArg(v_t_55_, v_node_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_node_elim(lean_object* v_00_u03b1_58_, lean_object* v_motive__1_59_, lean_object* v_t_60_, lean_object* v_h_61_, lean_object* v_node_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_ConstTrie_ctorElim___redArg(v_t_60_, v_node_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstTrie___redArg(){
_start:
{
lean_object* v___x_70_; 
v___x_70_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__1));
return v___x_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstTrie___redArg___boxed(lean_object* v___dummy_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Lean_instInhabitedConstTrie___redArg();
return v_res_72_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstTrie___closed__0(void){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = l_Lean_instInhabitedConstTrie___redArg();
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstTrie(lean_object* v_00_u03b1_74_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
return v___x_75_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_lastPartEq(lean_object* v_x_76_, lean_object* v_x_77_){
_start:
{
switch(lean_obj_tag(v_x_76_))
{
case 0:
{
if (lean_obj_tag(v_x_77_) == 0)
{
uint8_t v___x_78_; 
v___x_78_ = 1;
return v___x_78_;
}
else
{
uint8_t v___x_79_; 
v___x_79_ = 0;
return v___x_79_;
}
}
case 1:
{
if (lean_obj_tag(v_x_77_) == 1)
{
lean_object* v_str_80_; lean_object* v_str_81_; uint8_t v___x_82_; 
v_str_80_ = lean_ctor_get(v_x_76_, 1);
v_str_81_ = lean_ctor_get(v_x_77_, 1);
v___x_82_ = lean_string_dec_eq(v_str_80_, v_str_81_);
return v___x_82_;
}
else
{
uint8_t v___x_83_; 
v___x_83_ = 0;
return v___x_83_;
}
}
default: 
{
if (lean_obj_tag(v_x_77_) == 2)
{
lean_object* v_i_84_; lean_object* v_i_85_; uint8_t v___x_86_; 
v_i_84_ = lean_ctor_get(v_x_76_, 1);
v_i_85_ = lean_ctor_get(v_x_77_, 1);
v___x_86_ = lean_nat_dec_eq(v_i_84_, v_i_85_);
return v___x_86_;
}
else
{
uint8_t v___x_87_; 
v___x_87_ = 0;
return v___x_87_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_lastPartEq___boxed(lean_object* v_x_88_, lean_object* v_x_89_){
_start:
{
uint8_t v_res_90_; lean_object* v_r_91_; 
v_res_90_ = l___private_Lean_ConstTrie_0__Lean_lastPartEq(v_x_88_, v_x_89_);
lean_dec(v_x_89_);
lean_dec(v_x_88_);
v_r_91_ = lean_box(v_res_90_);
return v_r_91_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___redArg(lean_object* v_inst_92_, lean_object* v_cs_93_, lean_object* v_keyOf_94_, uint64_t v_h_95_, lean_object* v_lo_96_, lean_object* v_hi_97_){
_start:
{
uint8_t v___x_98_; 
v___x_98_ = lean_nat_dec_lt(v_lo_96_, v_hi_97_);
if (v___x_98_ == 0)
{
lean_dec(v_hi_97_);
lean_dec_ref(v_keyOf_94_);
return v_lo_96_;
}
else
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v_mid_101_; uint64_t v___y_103_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_99_ = lean_nat_add(v_lo_96_, v_hi_97_);
v___x_100_ = lean_unsigned_to_nat(1u);
v_mid_101_ = lean_nat_shiftr(v___x_99_, v___x_100_);
lean_dec(v___x_99_);
v___x_108_ = lean_array_get_borrowed(v_inst_92_, v_cs_93_, v_mid_101_);
lean_inc_ref(v_keyOf_94_);
lean_inc(v___x_108_);
v___x_109_ = lean_apply_1(v_keyOf_94_, v___x_108_);
if (lean_obj_tag(v___x_109_) == 0)
{
uint64_t v___x_110_; 
v___x_110_ = 1723ULL;
v___y_103_ = v___x_110_;
goto v___jp_102_;
}
else
{
uint64_t v_hash_111_; 
v_hash_111_ = lean_ctor_get_uint64(v___x_109_, sizeof(void*)*2);
lean_dec(v___x_109_);
v___y_103_ = v_hash_111_;
goto v___jp_102_;
}
v___jp_102_:
{
uint8_t v___x_104_; 
v___x_104_ = lean_uint64_dec_lt(v___y_103_, v_h_95_);
if (v___x_104_ == 0)
{
lean_dec(v_hi_97_);
v_hi_97_ = v_mid_101_;
goto _start;
}
else
{
lean_object* v___x_106_; 
lean_dec(v_lo_96_);
v___x_106_ = lean_nat_add(v_mid_101_, v___x_100_);
lean_dec(v_mid_101_);
v_lo_96_ = v___x_106_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___redArg___boxed(lean_object* v_inst_112_, lean_object* v_cs_113_, lean_object* v_keyOf_114_, lean_object* v_h_115_, lean_object* v_lo_116_, lean_object* v_hi_117_){
_start:
{
uint64_t v_h_boxed_118_; lean_object* v_res_119_; 
v_h_boxed_118_ = lean_unbox_uint64(v_h_115_);
lean_dec_ref(v_h_115_);
v_res_119_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___redArg(v_inst_112_, v_cs_113_, v_keyOf_114_, v_h_boxed_118_, v_lo_116_, v_hi_117_);
lean_dec_ref(v_cs_113_);
lean_dec(v_inst_112_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound(lean_object* v_00_u03b2_120_, lean_object* v_inst_121_, lean_object* v_cs_122_, lean_object* v_keyOf_123_, uint64_t v_h_124_, lean_object* v_lo_125_, lean_object* v_hi_126_){
_start:
{
lean_object* v___x_127_; 
v___x_127_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___redArg(v_inst_121_, v_cs_122_, v_keyOf_123_, v_h_124_, v_lo_125_, v_hi_126_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___boxed(lean_object* v_00_u03b2_128_, lean_object* v_inst_129_, lean_object* v_cs_130_, lean_object* v_keyOf_131_, lean_object* v_h_132_, lean_object* v_lo_133_, lean_object* v_hi_134_){
_start:
{
uint64_t v_h_boxed_135_; lean_object* v_res_136_; 
v_h_boxed_135_ = lean_unbox_uint64(v_h_132_);
lean_dec_ref(v_h_132_);
v_res_136_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound(v_00_u03b2_128_, v_inst_129_, v_cs_130_, v_keyOf_131_, v_h_boxed_135_, v_lo_133_, v_hi_134_);
lean_dec_ref(v_cs_130_);
lean_dec(v_inst_129_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___redArg(lean_object* v_inst_137_, lean_object* v_cs_138_, lean_object* v_keyOf_139_, lean_object* v_k_140_, uint64_t v_h_141_, lean_object* v_j_142_){
_start:
{
uint8_t v___y_148_; lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_150_ = lean_array_get_size(v_cs_138_);
v___x_151_ = lean_nat_dec_lt(v_j_142_, v___x_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
lean_dec(v_j_142_);
lean_dec_ref(v_keyOf_139_);
v___x_152_ = lean_box(0);
return v___x_152_;
}
else
{
lean_object* v___x_153_; lean_object* v_c_154_; uint64_t v___y_156_; 
v___x_153_ = lean_array_get_borrowed(v_inst_137_, v_cs_138_, v_j_142_);
lean_inc_ref(v_keyOf_139_);
lean_inc(v___x_153_);
v_c_154_ = lean_apply_1(v_keyOf_139_, v___x_153_);
if (lean_obj_tag(v_c_154_) == 0)
{
uint64_t v___x_166_; 
v___x_166_ = 1723ULL;
v___y_156_ = v___x_166_;
goto v___jp_155_;
}
else
{
uint64_t v_hash_167_; 
v_hash_167_ = lean_ctor_get_uint64(v_c_154_, sizeof(void*)*2);
v___y_156_ = v_hash_167_;
goto v___jp_155_;
}
v___jp_155_:
{
uint8_t v___x_157_; 
v___x_157_ = lean_uint64_dec_eq(v___y_156_, v_h_141_);
if (v___x_157_ == 0)
{
lean_object* v___x_158_; 
lean_dec(v_c_154_);
lean_dec(v_j_142_);
lean_dec_ref(v_keyOf_139_);
v___x_158_ = lean_box(0);
return v___x_158_;
}
else
{
switch(lean_obj_tag(v_c_154_))
{
case 0:
{
if (lean_obj_tag(v_k_140_) == 0)
{
lean_object* v___x_159_; 
lean_dec_ref(v_keyOf_139_);
v___x_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_159_, 0, v_j_142_);
return v___x_159_;
}
else
{
goto v___jp_143_;
}
}
case 1:
{
if (lean_obj_tag(v_k_140_) == 1)
{
lean_object* v_str_160_; lean_object* v_str_161_; uint8_t v___x_162_; 
v_str_160_ = lean_ctor_get(v_c_154_, 1);
lean_inc_ref(v_str_160_);
lean_dec_ref_known(v_c_154_, 2);
v_str_161_ = lean_ctor_get(v_k_140_, 1);
v___x_162_ = lean_string_dec_eq(v_str_160_, v_str_161_);
lean_dec_ref(v_str_160_);
v___y_148_ = v___x_162_;
goto v___jp_147_;
}
else
{
lean_dec_ref_known(v_c_154_, 2);
goto v___jp_143_;
}
}
default: 
{
if (lean_obj_tag(v_k_140_) == 2)
{
lean_object* v_i_163_; lean_object* v_i_164_; uint8_t v___x_165_; 
v_i_163_ = lean_ctor_get(v_c_154_, 1);
lean_inc(v_i_163_);
lean_dec_ref_known(v_c_154_, 2);
v_i_164_ = lean_ctor_get(v_k_140_, 1);
v___x_165_ = lean_nat_dec_eq(v_i_163_, v_i_164_);
lean_dec(v_i_163_);
v___y_148_ = v___x_165_;
goto v___jp_147_;
}
else
{
lean_dec_ref_known(v_c_154_, 2);
goto v___jp_143_;
}
}
}
}
}
}
v___jp_143_:
{
lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_144_ = lean_unsigned_to_nat(1u);
v___x_145_ = lean_nat_add(v_j_142_, v___x_144_);
lean_dec(v_j_142_);
v_j_142_ = v___x_145_;
goto _start;
}
v___jp_147_:
{
if (v___y_148_ == 0)
{
goto v___jp_143_;
}
else
{
lean_object* v___x_149_; 
lean_dec_ref(v_keyOf_139_);
v___x_149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_149_, 0, v_j_142_);
return v___x_149_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___redArg___boxed(lean_object* v_inst_168_, lean_object* v_cs_169_, lean_object* v_keyOf_170_, lean_object* v_k_171_, lean_object* v_h_172_, lean_object* v_j_173_){
_start:
{
uint64_t v_h_boxed_174_; lean_object* v_res_175_; 
v_h_boxed_174_ = lean_unbox_uint64(v_h_172_);
lean_dec_ref(v_h_172_);
v_res_175_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___redArg(v_inst_168_, v_cs_169_, v_keyOf_170_, v_k_171_, v_h_boxed_174_, v_j_173_);
lean_dec(v_k_171_);
lean_dec_ref(v_cs_169_);
lean_dec(v_inst_168_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun(lean_object* v_00_u03b2_176_, lean_object* v_inst_177_, lean_object* v_cs_178_, lean_object* v_keyOf_179_, lean_object* v_k_180_, uint64_t v_h_181_, lean_object* v_j_182_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___redArg(v_inst_177_, v_cs_178_, v_keyOf_179_, v_k_180_, v_h_181_, v_j_182_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___boxed(lean_object* v_00_u03b2_184_, lean_object* v_inst_185_, lean_object* v_cs_186_, lean_object* v_keyOf_187_, lean_object* v_k_188_, lean_object* v_h_189_, lean_object* v_j_190_){
_start:
{
uint64_t v_h_boxed_191_; lean_object* v_res_192_; 
v_h_boxed_191_ = lean_unbox_uint64(v_h_189_);
lean_dec_ref(v_h_189_);
v_res_192_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun(v_00_u03b2_184_, v_inst_185_, v_cs_186_, v_keyOf_187_, v_k_188_, v_h_boxed_191_, v_j_190_);
lean_dec(v_k_188_);
lean_dec_ref(v_cs_186_);
lean_dec(v_inst_185_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(lean_object* v_inst_193_, lean_object* v_cs_194_, lean_object* v_keyOf_195_, lean_object* v_k_196_){
_start:
{
uint64_t v___y_198_; 
if (lean_obj_tag(v_k_196_) == 0)
{
uint64_t v___x_203_; 
v___x_203_ = 1723ULL;
v___y_198_ = v___x_203_;
goto v___jp_197_;
}
else
{
uint64_t v_hash_204_; 
v_hash_204_ = lean_ctor_get_uint64(v_k_196_, sizeof(void*)*2);
v___y_198_ = v_hash_204_;
goto v___jp_197_;
}
v___jp_197_:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_199_ = lean_unsigned_to_nat(0u);
v___x_200_ = lean_array_get_size(v_cs_194_);
lean_inc_ref(v_keyOf_195_);
v___x_201_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___redArg(v_inst_193_, v_cs_194_, v_keyOf_195_, v___y_198_, v___x_199_, v___x_200_);
v___x_202_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___redArg(v_inst_193_, v_cs_194_, v_keyOf_195_, v_k_196_, v___y_198_, v___x_201_);
return v___x_202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg___boxed(lean_object* v_inst_205_, lean_object* v_cs_206_, lean_object* v_keyOf_207_, lean_object* v_k_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v_inst_205_, v_cs_206_, v_keyOf_207_, v_k_208_);
lean_dec(v_k_208_);
lean_dec_ref(v_cs_206_);
lean_dec(v_inst_205_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f(lean_object* v_00_u03b2_210_, lean_object* v_inst_211_, lean_object* v_cs_212_, lean_object* v_keyOf_213_, lean_object* v_k_214_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v_inst_211_, v_cs_212_, v_keyOf_213_, v_k_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___boxed(lean_object* v_00_u03b2_216_, lean_object* v_inst_217_, lean_object* v_cs_218_, lean_object* v_keyOf_219_, lean_object* v_k_220_){
_start:
{
lean_object* v_res_221_; 
v_res_221_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f(v_00_u03b2_216_, v_inst_217_, v_cs_218_, v_keyOf_219_, v_k_220_);
lean_dec(v_k_220_);
lean_dec_ref(v_cs_218_);
lean_dec(v_inst_217_);
return v_res_221_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_prefixesOf(lean_object* v_n_222_, lean_object* v_acc_223_){
_start:
{
if (lean_obj_tag(v_n_222_) == 0)
{
return v_acc_223_;
}
else
{
lean_object* v_pre_224_; lean_object* v___x_225_; 
v_pre_224_ = lean_ctor_get(v_n_222_, 0);
lean_inc(v_pre_224_);
v___x_225_ = lean_array_push(v_acc_223_, v_n_222_);
v_n_222_ = v_pre_224_;
v_acc_223_ = v___x_225_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key___redArg(lean_object* v_x_227_){
_start:
{
lean_object* v_key_228_; 
v_key_228_ = lean_ctor_get(v_x_227_, 0);
lean_inc(v_key_228_);
return v_key_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key___redArg___boxed(lean_object* v_x_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l_Lean_ConstTrie_key___redArg(v_x_229_);
lean_dec_ref(v_x_229_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key(lean_object* v_00_u03b1_231_, lean_object* v_x_232_){
_start:
{
lean_object* v_key_233_; 
v_key_233_ = lean_ctor_get(v_x_232_, 0);
lean_inc(v_key_233_);
return v_key_233_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_key___boxed(lean_object* v_00_u03b1_234_, lean_object* v_x_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l_Lean_ConstTrie_key(v_00_u03b1_234_, v_x_235_);
lean_dec_ref(v_x_235_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f___redArg(lean_object* v_x_237_){
_start:
{
if (lean_obj_tag(v_x_237_) == 1)
{
lean_object* v___x_238_; 
v___x_238_ = lean_box(0);
return v___x_238_;
}
else
{
lean_object* v_val_239_; lean_object* v___x_240_; 
v_val_239_ = lean_ctor_get(v_x_237_, 1);
lean_inc(v_val_239_);
v___x_240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_240_, 0, v_val_239_);
return v___x_240_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f___redArg___boxed(lean_object* v_x_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_Lean_ConstTrie_val_x3f___redArg(v_x_241_);
lean_dec_ref(v_x_241_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f(lean_object* v_00_u03b1_243_, lean_object* v_x_244_){
_start:
{
if (lean_obj_tag(v_x_244_) == 1)
{
lean_object* v___x_245_; 
v___x_245_ = lean_box(0);
return v___x_245_;
}
else
{
lean_object* v_val_246_; lean_object* v___x_247_; 
v_val_246_ = lean_ctor_get(v_x_244_, 1);
lean_inc(v_val_246_);
v___x_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_247_, 0, v_val_246_);
return v___x_247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_val_x3f___boxed(lean_object* v_00_u03b1_248_, lean_object* v_x_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lean_ConstTrie_val_x3f(v_00_u03b1_248_, v_x_249_);
lean_dec_ref(v_x_249_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children___redArg(lean_object* v_x_251_){
_start:
{
switch(lean_obj_tag(v_x_251_))
{
case 0:
{
lean_object* v___x_252_; 
v___x_252_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
return v___x_252_;
}
case 1:
{
lean_object* v_children_253_; 
v_children_253_ = lean_ctor_get(v_x_251_, 1);
lean_inc_ref(v_children_253_);
return v_children_253_;
}
default: 
{
lean_object* v_children_254_; 
v_children_254_ = lean_ctor_get(v_x_251_, 2);
lean_inc_ref(v_children_254_);
return v_children_254_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children___redArg___boxed(lean_object* v_x_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l_Lean_ConstTrie_children___redArg(v_x_255_);
lean_dec_ref(v_x_255_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children(lean_object* v_00_u03b1_257_, lean_object* v_x_258_){
_start:
{
switch(lean_obj_tag(v_x_258_))
{
case 0:
{
lean_object* v___x_259_; 
v___x_259_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
return v___x_259_;
}
case 1:
{
lean_object* v_children_260_; 
v_children_260_ = lean_ctor_get(v_x_258_, 1);
lean_inc_ref(v_children_260_);
return v_children_260_;
}
default: 
{
lean_object* v_children_261_; 
v_children_261_ = lean_ctor_get(v_x_258_, 2);
lean_inc_ref(v_children_261_);
return v_children_261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_children___boxed(lean_object* v_00_u03b1_262_, lean_object* v_x_263_){
_start:
{
lean_object* v_res_264_; 
v_res_264_ = l_Lean_ConstTrie_children(v_00_u03b1_262_, v_x_263_);
lean_dec_ref(v_x_263_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk___redArg(lean_object* v_key_265_, lean_object* v_val_x3f_266_, lean_object* v_children_267_){
_start:
{
if (lean_obj_tag(v_val_x3f_266_) == 0)
{
lean_object* v___x_268_; 
v___x_268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_268_, 0, v_key_265_);
lean_ctor_set(v___x_268_, 1, v_children_267_);
return v___x_268_;
}
else
{
lean_object* v_val_269_; lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v_val_269_ = lean_ctor_get(v_val_x3f_266_, 0);
v___x_270_ = lean_array_get_size(v_children_267_);
v___x_271_ = lean_unsigned_to_nat(0u);
v___x_272_ = lean_nat_dec_eq(v___x_270_, v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; 
lean_inc(v_val_269_);
v___x_273_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_273_, 0, v_key_265_);
lean_ctor_set(v___x_273_, 1, v_val_269_);
lean_ctor_set(v___x_273_, 2, v_children_267_);
return v___x_273_;
}
else
{
lean_object* v___x_274_; 
lean_dec_ref(v_children_267_);
lean_inc(v_val_269_);
v___x_274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_274_, 0, v_key_265_);
lean_ctor_set(v___x_274_, 1, v_val_269_);
return v___x_274_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk___redArg___boxed(lean_object* v_key_275_, lean_object* v_val_x3f_276_, lean_object* v_children_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Lean_ConstTrie_mk___redArg(v_key_275_, v_val_x3f_276_, v_children_277_);
lean_dec(v_val_x3f_276_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk(lean_object* v_00_u03b1_279_, lean_object* v_key_280_, lean_object* v_val_x3f_281_, lean_object* v_children_282_){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = l_Lean_ConstTrie_mk___redArg(v_key_280_, v_val_x3f_281_, v_children_282_);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_mk___boxed(lean_object* v_00_u03b1_284_, lean_object* v_key_285_, lean_object* v_val_x3f_286_, lean_object* v_children_287_){
_start:
{
lean_object* v_res_288_; 
v_res_288_ = l_Lean_ConstTrie_mk(v_00_u03b1_284_, v_key_285_, v_val_x3f_286_, v_children_287_);
lean_dec(v_val_x3f_286_);
return v_res_288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___redArg(lean_object* v_cs_289_, uint64_t v_h_290_, lean_object* v_lo_291_, lean_object* v_hi_292_){
_start:
{
uint8_t v___x_293_; 
v___x_293_ = lean_nat_dec_lt(v_lo_291_, v_hi_292_);
if (v___x_293_ == 0)
{
lean_dec(v_hi_292_);
return v_lo_291_;
}
else
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v_mid_297_; uint64_t v___y_299_; lean_object* v___y_305_; lean_object* v___x_308_; lean_object* v_key_309_; 
v___x_294_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_295_ = lean_nat_add(v_lo_291_, v_hi_292_);
v___x_296_ = lean_unsigned_to_nat(1u);
v_mid_297_ = lean_nat_shiftr(v___x_295_, v___x_296_);
lean_dec(v___x_295_);
v___x_308_ = lean_array_get_borrowed(v___x_294_, v_cs_289_, v_mid_297_);
v_key_309_ = lean_ctor_get(v___x_308_, 0);
v___y_305_ = v_key_309_;
goto v___jp_304_;
v___jp_298_:
{
uint8_t v___x_300_; 
v___x_300_ = lean_uint64_dec_lt(v___y_299_, v_h_290_);
if (v___x_300_ == 0)
{
lean_dec(v_hi_292_);
v_hi_292_ = v_mid_297_;
goto _start;
}
else
{
lean_object* v___x_302_; 
lean_dec(v_lo_291_);
v___x_302_ = lean_nat_add(v_mid_297_, v___x_296_);
lean_dec(v_mid_297_);
v_lo_291_ = v___x_302_;
goto _start;
}
}
v___jp_304_:
{
if (lean_obj_tag(v___y_305_) == 0)
{
uint64_t v___x_306_; 
v___x_306_ = 1723ULL;
v___y_299_ = v___x_306_;
goto v___jp_298_;
}
else
{
uint64_t v_hash_307_; 
v_hash_307_ = lean_ctor_get_uint64(v___y_305_, sizeof(void*)*2);
v___y_299_ = v_hash_307_;
goto v___jp_298_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_310_, lean_object* v_h_311_, lean_object* v_lo_312_, lean_object* v_hi_313_){
_start:
{
uint64_t v_h_boxed_314_; lean_object* v_res_315_; 
v_h_boxed_314_ = lean_unbox_uint64(v_h_311_);
lean_dec_ref(v_h_311_);
v_res_315_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___redArg(v_cs_310_, v_h_boxed_314_, v_lo_312_, v_hi_313_);
lean_dec_ref(v_cs_310_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___redArg(lean_object* v_cs_316_, lean_object* v_k_317_, uint64_t v_h_318_, lean_object* v_j_319_){
_start:
{
uint8_t v___y_325_; lean_object* v___y_328_; uint64_t v___y_329_; lean_object* v___y_340_; lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_343_ = lean_array_get_size(v_cs_316_);
v___x_344_ = lean_nat_dec_lt(v_j_319_, v___x_343_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; 
lean_dec(v_j_319_);
v___x_345_ = lean_box(0);
return v___x_345_;
}
else
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v_key_348_; 
v___x_346_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_347_ = lean_array_get_borrowed(v___x_346_, v_cs_316_, v_j_319_);
v_key_348_ = lean_ctor_get(v___x_347_, 0);
v___y_340_ = v_key_348_;
goto v___jp_339_;
}
v___jp_320_:
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = lean_unsigned_to_nat(1u);
v___x_322_ = lean_nat_add(v_j_319_, v___x_321_);
lean_dec(v_j_319_);
v_j_319_ = v___x_322_;
goto _start;
}
v___jp_324_:
{
if (v___y_325_ == 0)
{
goto v___jp_320_;
}
else
{
lean_object* v___x_326_; 
v___x_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_326_, 0, v_j_319_);
return v___x_326_;
}
}
v___jp_327_:
{
uint8_t v___x_330_; 
v___x_330_ = lean_uint64_dec_eq(v___y_329_, v_h_318_);
if (v___x_330_ == 0)
{
lean_object* v___x_331_; 
lean_dec(v_j_319_);
v___x_331_ = lean_box(0);
return v___x_331_;
}
else
{
switch(lean_obj_tag(v___y_328_))
{
case 0:
{
if (lean_obj_tag(v_k_317_) == 0)
{
lean_object* v___x_332_; 
v___x_332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_332_, 0, v_j_319_);
return v___x_332_;
}
else
{
goto v___jp_320_;
}
}
case 1:
{
if (lean_obj_tag(v_k_317_) == 1)
{
lean_object* v_str_333_; lean_object* v_str_334_; uint8_t v___x_335_; 
v_str_333_ = lean_ctor_get(v___y_328_, 1);
v_str_334_ = lean_ctor_get(v_k_317_, 1);
v___x_335_ = lean_string_dec_eq(v_str_333_, v_str_334_);
v___y_325_ = v___x_335_;
goto v___jp_324_;
}
else
{
goto v___jp_320_;
}
}
default: 
{
if (lean_obj_tag(v_k_317_) == 2)
{
lean_object* v_i_336_; lean_object* v_i_337_; uint8_t v___x_338_; 
v_i_336_ = lean_ctor_get(v___y_328_, 1);
v_i_337_ = lean_ctor_get(v_k_317_, 1);
v___x_338_ = lean_nat_dec_eq(v_i_336_, v_i_337_);
v___y_325_ = v___x_338_;
goto v___jp_324_;
}
else
{
goto v___jp_320_;
}
}
}
}
}
v___jp_339_:
{
if (lean_obj_tag(v___y_340_) == 0)
{
uint64_t v___x_341_; 
v___x_341_ = 1723ULL;
v___y_328_ = v___y_340_;
v___y_329_ = v___x_341_;
goto v___jp_327_;
}
else
{
uint64_t v_hash_342_; 
v_hash_342_ = lean_ctor_get_uint64(v___y_340_, sizeof(void*)*2);
v___y_328_ = v___y_340_;
v___y_329_ = v_hash_342_;
goto v___jp_327_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_349_, lean_object* v_k_350_, lean_object* v_h_351_, lean_object* v_j_352_){
_start:
{
uint64_t v_h_boxed_353_; lean_object* v_res_354_; 
v_h_boxed_353_ = lean_unbox_uint64(v_h_351_);
lean_dec_ref(v_h_351_);
v_res_354_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___redArg(v_cs_349_, v_k_350_, v_h_boxed_353_, v_j_352_);
lean_dec(v_k_350_);
lean_dec_ref(v_cs_349_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___redArg(lean_object* v_cs_355_, lean_object* v_k_356_){
_start:
{
uint64_t v___y_358_; 
if (lean_obj_tag(v_k_356_) == 0)
{
uint64_t v___x_363_; 
v___x_363_ = 1723ULL;
v___y_358_ = v___x_363_;
goto v___jp_357_;
}
else
{
uint64_t v_hash_364_; 
v_hash_364_ = lean_ctor_get_uint64(v_k_356_, sizeof(void*)*2);
v___y_358_ = v_hash_364_;
goto v___jp_357_;
}
v___jp_357_:
{
lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v___x_359_ = lean_unsigned_to_nat(0u);
v___x_360_ = lean_array_get_size(v_cs_355_);
v___x_361_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___redArg(v_cs_355_, v___y_358_, v___x_359_, v___x_360_);
v___x_362_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___redArg(v_cs_355_, v_k_356_, v___y_358_, v___x_361_);
return v___x_362_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___redArg___boxed(lean_object* v_cs_365_, lean_object* v_k_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___redArg(v_cs_365_, v_k_366_);
lean_dec(v_k_366_);
lean_dec_ref(v_cs_365_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(lean_object* v_t_368_, lean_object* v_path_369_, lean_object* v_i_370_){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v_cs_374_; 
v___x_371_ = lean_box(0);
v___x_372_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
switch(lean_obj_tag(v_t_368_))
{
case 0:
{
lean_object* v_val_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v_val_383_ = lean_ctor_get(v_t_368_, 1);
v___x_384_ = lean_unsigned_to_nat(0u);
v___x_385_ = lean_nat_dec_eq(v_i_370_, v___x_384_);
lean_dec(v_i_370_);
if (v___x_385_ == 0)
{
lean_object* v___x_386_; 
v___x_386_ = lean_box(0);
return v___x_386_;
}
else
{
lean_object* v___x_387_; 
lean_inc(v_val_383_);
v___x_387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_387_, 0, v_val_383_);
return v___x_387_;
}
}
case 1:
{
lean_object* v_children_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v_children_388_ = lean_ctor_get(v_t_368_, 1);
v___x_389_ = lean_unsigned_to_nat(0u);
v___x_390_ = lean_nat_dec_eq(v_i_370_, v___x_389_);
if (v___x_390_ == 0)
{
v_cs_374_ = v_children_388_;
goto v___jp_373_;
}
else
{
lean_object* v___x_391_; 
lean_dec(v_i_370_);
v___x_391_ = lean_box(0);
return v___x_391_;
}
}
default: 
{
lean_object* v_val_392_; lean_object* v_children_393_; lean_object* v___x_394_; uint8_t v___x_395_; 
v_val_392_ = lean_ctor_get(v_t_368_, 1);
v_children_393_ = lean_ctor_get(v_t_368_, 2);
v___x_394_ = lean_unsigned_to_nat(0u);
v___x_395_ = lean_nat_dec_eq(v_i_370_, v___x_394_);
if (v___x_395_ == 0)
{
v_cs_374_ = v_children_393_;
goto v___jp_373_;
}
else
{
lean_object* v___x_396_; 
lean_dec(v_i_370_);
lean_inc(v_val_392_);
v___x_396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_396_, 0, v_val_392_);
return v___x_396_;
}
}
}
v___jp_373_:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_375_ = lean_unsigned_to_nat(1u);
v___x_376_ = lean_nat_sub(v_i_370_, v___x_375_);
lean_dec(v_i_370_);
v___x_377_ = lean_array_get_borrowed(v___x_371_, v_path_369_, v___x_376_);
v___x_378_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___redArg(v_cs_374_, v___x_377_);
if (lean_obj_tag(v___x_378_) == 0)
{
lean_object* v___x_379_; 
lean_dec(v___x_376_);
v___x_379_ = lean_box(0);
return v___x_379_;
}
else
{
lean_object* v_val_380_; lean_object* v___x_381_; 
v_val_380_ = lean_ctor_get(v___x_378_, 0);
lean_inc(v_val_380_);
lean_dec_ref_known(v___x_378_, 1);
v___x_381_ = lean_array_get_borrowed(v___x_372_, v_cs_374_, v_val_380_);
lean_dec(v_val_380_);
v_t_368_ = v___x_381_;
v_i_370_ = v___x_376_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg___boxed(lean_object* v_t_397_, lean_object* v_path_398_, lean_object* v_i_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_t_397_, v_path_398_, v_i_399_);
lean_dec_ref(v_path_398_);
lean_dec_ref(v_t_397_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux(lean_object* v_00_u03b1_401_, lean_object* v_t_402_, lean_object* v_path_403_, lean_object* v_i_404_){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_t_402_, v_path_403_, v_i_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___boxed(lean_object* v_00_u03b1_406_, lean_object* v_t_407_, lean_object* v_path_408_, lean_object* v_i_409_){
_start:
{
lean_object* v_res_410_; 
v_res_410_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux(v_00_u03b1_406_, v_t_407_, v_path_408_, v_i_409_);
lean_dec_ref(v_path_408_);
lean_dec_ref(v_t_407_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0(lean_object* v_00_u03b1_411_, lean_object* v_cs_412_, lean_object* v_k_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___redArg(v_cs_412_, v_k_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0___boxed(lean_object* v_00_u03b1_415_, lean_object* v_cs_416_, lean_object* v_k_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0(v_00_u03b1_415_, v_cs_416_, v_k_417_);
lean_dec(v_k_417_);
lean_dec_ref(v_cs_416_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0(lean_object* v_00_u03b1_419_, lean_object* v_cs_420_, uint64_t v_h_421_, lean_object* v_lo_422_, lean_object* v_hi_423_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___redArg(v_cs_420_, v_h_421_, v_lo_422_, v_hi_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_425_, lean_object* v_cs_426_, lean_object* v_h_427_, lean_object* v_lo_428_, lean_object* v_hi_429_){
_start:
{
uint64_t v_h_boxed_430_; lean_object* v_res_431_; 
v_h_boxed_430_ = lean_unbox_uint64(v_h_427_);
lean_dec_ref(v_h_427_);
v_res_431_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__0(v_00_u03b1_425_, v_cs_426_, v_h_boxed_430_, v_lo_428_, v_hi_429_);
lean_dec_ref(v_cs_426_);
return v_res_431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1(lean_object* v_00_u03b1_432_, lean_object* v_cs_433_, lean_object* v_k_434_, uint64_t v_h_435_, lean_object* v_j_436_){
_start:
{
lean_object* v___x_437_; 
v___x_437_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___redArg(v_cs_433_, v_k_434_, v_h_435_, v_j_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_438_, lean_object* v_cs_439_, lean_object* v_k_440_, lean_object* v_h_441_, lean_object* v_j_442_){
_start:
{
uint64_t v_h_boxed_443_; lean_object* v_res_444_; 
v_h_boxed_443_ = lean_unbox_uint64(v_h_441_);
lean_dec_ref(v_h_441_);
v_res_444_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_spec__0_spec__1(v_00_u03b1_438_, v_cs_439_, v_k_440_, v_h_boxed_443_, v_j_442_);
lean_dec(v_k_440_);
lean_dec_ref(v_cs_439_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter___redArg(lean_object* v_x_445_, lean_object* v_h__1_446_, lean_object* v_h__2_447_, lean_object* v_h__3_448_){
_start:
{
switch(lean_obj_tag(v_x_445_))
{
case 0:
{
lean_object* v_key_449_; lean_object* v_val_450_; lean_object* v___x_451_; 
lean_dec(v_h__3_448_);
lean_dec(v_h__2_447_);
v_key_449_ = lean_ctor_get(v_x_445_, 0);
lean_inc(v_key_449_);
v_val_450_ = lean_ctor_get(v_x_445_, 1);
lean_inc(v_val_450_);
lean_dec_ref_known(v_x_445_, 2);
v___x_451_ = lean_apply_2(v_h__1_446_, v_key_449_, v_val_450_);
return v___x_451_;
}
case 1:
{
lean_object* v_key_452_; lean_object* v_children_453_; lean_object* v___x_454_; 
lean_dec(v_h__3_448_);
lean_dec(v_h__1_446_);
v_key_452_ = lean_ctor_get(v_x_445_, 0);
lean_inc(v_key_452_);
v_children_453_ = lean_ctor_get(v_x_445_, 1);
lean_inc_ref(v_children_453_);
lean_dec_ref_known(v_x_445_, 2);
v___x_454_ = lean_apply_2(v_h__2_447_, v_key_452_, v_children_453_);
return v___x_454_;
}
default: 
{
lean_object* v_key_455_; lean_object* v_val_456_; lean_object* v_children_457_; lean_object* v___x_458_; 
lean_dec(v_h__2_447_);
lean_dec(v_h__1_446_);
v_key_455_ = lean_ctor_get(v_x_445_, 0);
lean_inc(v_key_455_);
v_val_456_ = lean_ctor_get(v_x_445_, 1);
lean_inc(v_val_456_);
v_children_457_ = lean_ctor_get(v_x_445_, 2);
lean_inc_ref(v_children_457_);
lean_dec_ref_known(v_x_445_, 3);
v___x_458_ = lean_apply_3(v_h__3_448_, v_key_455_, v_val_456_, v_children_457_);
return v___x_458_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter(lean_object* v_00_u03b1_459_, lean_object* v_motive_460_, lean_object* v_x_461_, lean_object* v_h__1_462_, lean_object* v_h__2_463_, lean_object* v_h__3_464_){
_start:
{
switch(lean_obj_tag(v_x_461_))
{
case 0:
{
lean_object* v_key_465_; lean_object* v_val_466_; lean_object* v___x_467_; 
lean_dec(v_h__3_464_);
lean_dec(v_h__2_463_);
v_key_465_ = lean_ctor_get(v_x_461_, 0);
lean_inc(v_key_465_);
v_val_466_ = lean_ctor_get(v_x_461_, 1);
lean_inc(v_val_466_);
lean_dec_ref_known(v_x_461_, 2);
v___x_467_ = lean_apply_2(v_h__1_462_, v_key_465_, v_val_466_);
return v___x_467_;
}
case 1:
{
lean_object* v_key_468_; lean_object* v_children_469_; lean_object* v___x_470_; 
lean_dec(v_h__3_464_);
lean_dec(v_h__1_462_);
v_key_468_ = lean_ctor_get(v_x_461_, 0);
lean_inc(v_key_468_);
v_children_469_ = lean_ctor_get(v_x_461_, 1);
lean_inc_ref(v_children_469_);
lean_dec_ref_known(v_x_461_, 2);
v___x_470_ = lean_apply_2(v_h__2_463_, v_key_468_, v_children_469_);
return v___x_470_;
}
default: 
{
lean_object* v_key_471_; lean_object* v_val_472_; lean_object* v_children_473_; lean_object* v___x_474_; 
lean_dec(v_h__2_463_);
lean_dec(v_h__1_462_);
v_key_471_ = lean_ctor_get(v_x_461_, 0);
lean_inc(v_key_471_);
v_val_472_ = lean_ctor_get(v_x_461_, 1);
lean_inc(v_val_472_);
v_children_473_ = lean_ctor_get(v_x_461_, 2);
lean_inc_ref(v_children_473_);
lean_dec_ref_known(v_x_461_, 3);
v___x_474_ = lean_apply_3(v_h__3_464_, v_key_471_, v_val_472_, v_children_473_);
return v___x_474_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_match__1_splitter___redArg(lean_object* v_x_475_, lean_object* v_h__1_476_, lean_object* v_h__2_477_){
_start:
{
if (lean_obj_tag(v_x_475_) == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; 
lean_dec(v_h__1_476_);
v___x_478_ = lean_box(0);
v___x_479_ = lean_apply_1(v_h__2_477_, v___x_478_);
return v___x_479_;
}
else
{
lean_object* v_val_480_; lean_object* v___x_481_; 
lean_dec(v_h__2_477_);
v_val_480_ = lean_ctor_get(v_x_475_, 0);
lean_inc(v_val_480_);
lean_dec_ref_known(v_x_475_, 1);
v___x_481_ = lean_apply_1(v_h__1_476_, v_val_480_);
return v___x_481_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux_match__1_splitter(lean_object* v_motive_482_, lean_object* v_x_483_, lean_object* v_h__1_484_, lean_object* v_h__2_485_){
_start:
{
if (lean_obj_tag(v_x_483_) == 0)
{
lean_object* v___x_486_; lean_object* v___x_487_; 
lean_dec(v_h__1_484_);
v___x_486_ = lean_box(0);
v___x_487_ = lean_apply_1(v_h__2_485_, v___x_486_);
return v___x_487_;
}
else
{
lean_object* v_val_488_; lean_object* v___x_489_; 
lean_dec(v_h__2_485_);
v_val_488_ = lean_ctor_get(v_x_483_, 0);
lean_inc(v_val_488_);
lean_dec_ref_known(v_x_483_, 1);
v___x_489_ = lean_apply_1(v_h__1_484_, v_val_488_);
return v___x_489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg(lean_object* v_t_490_, lean_object* v_n_491_){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v_path_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_492_ = lean_unsigned_to_nat(8u);
v___x_493_ = lean_mk_empty_array_with_capacity(v___x_492_);
v_path_494_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_491_, v___x_493_);
v___x_495_ = lean_array_get_size(v_path_494_);
v___x_496_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_t_490_, v_path_494_, v___x_495_);
lean_dec_ref(v_path_494_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg___boxed(lean_object* v_t_497_, lean_object* v_n_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_Lean_ConstTrie_find_x3f___redArg(v_t_497_, v_n_498_);
lean_dec_ref(v_t_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f(lean_object* v_00_u03b1_500_, lean_object* v_t_501_, lean_object* v_n_502_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l_Lean_ConstTrie_find_x3f___redArg(v_t_501_, v_n_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___boxed(lean_object* v_00_u03b1_504_, lean_object* v_t_505_, lean_object* v_n_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Lean_ConstTrie_find_x3f(v_00_u03b1_504_, v_t_505_, v_n_506_);
lean_dec_ref(v_t_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__2(lean_object* v_toApplicative_508_, lean_object* v_children_509_, lean_object* v_inst_510_, lean_object* v___f_511_, lean_object* v_____do__lift_512_){
_start:
{
lean_object* v_toPure_513_; lean_object* v___x_514_; lean_object* v___x_515_; uint8_t v___x_516_; 
v_toPure_513_ = lean_ctor_get(v_toApplicative_508_, 1);
lean_inc(v_toPure_513_);
lean_dec_ref(v_toApplicative_508_);
v___x_514_ = lean_unsigned_to_nat(0u);
v___x_515_ = lean_array_get_size(v_children_509_);
v___x_516_ = lean_nat_dec_lt(v___x_514_, v___x_515_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; 
lean_dec(v___f_511_);
lean_dec_ref(v_inst_510_);
lean_dec_ref(v_children_509_);
v___x_517_ = lean_apply_2(v_toPure_513_, lean_box(0), v_____do__lift_512_);
return v___x_517_;
}
else
{
size_t v___x_518_; size_t v___x_519_; lean_object* v___x_520_; 
lean_dec(v_toPure_513_);
v___x_518_ = ((size_t)0ULL);
v___x_519_ = lean_usize_of_nat(v___x_515_);
v___x_520_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_510_, v___f_511_, v_children_509_, v___x_518_, v___x_519_, v_____do__lift_512_);
return v___x_520_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg(lean_object* v_inst_521_, lean_object* v_t_522_, lean_object* v_f_523_, lean_object* v_init_524_){
_start:
{
switch(lean_obj_tag(v_t_522_))
{
case 0:
{
lean_object* v_key_525_; lean_object* v_val_526_; lean_object* v___x_527_; 
lean_dec_ref(v_inst_521_);
v_key_525_ = lean_ctor_get(v_t_522_, 0);
lean_inc(v_key_525_);
v_val_526_ = lean_ctor_get(v_t_522_, 1);
lean_inc(v_val_526_);
lean_dec_ref_known(v_t_522_, 2);
v___x_527_ = lean_apply_3(v_f_523_, v_init_524_, v_key_525_, v_val_526_);
return v___x_527_;
}
case 1:
{
lean_object* v_toApplicative_528_; lean_object* v_children_529_; lean_object* v_toPure_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v_toApplicative_528_ = lean_ctor_get(v_inst_521_, 0);
v_children_529_ = lean_ctor_get(v_t_522_, 1);
lean_inc_ref(v_children_529_);
lean_dec_ref_known(v_t_522_, 2);
v_toPure_530_ = lean_ctor_get(v_toApplicative_528_, 1);
v___x_531_ = lean_unsigned_to_nat(0u);
v___x_532_ = lean_array_get_size(v_children_529_);
v___x_533_ = lean_nat_dec_lt(v___x_531_, v___x_532_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; 
lean_inc(v_toPure_530_);
lean_dec_ref(v_children_529_);
lean_dec(v_f_523_);
lean_dec_ref(v_inst_521_);
v___x_534_ = lean_apply_2(v_toPure_530_, lean_box(0), v_init_524_);
return v___x_534_;
}
else
{
lean_object* v___f_535_; size_t v___x_536_; size_t v___x_537_; lean_object* v___x_538_; 
lean_inc_ref(v_inst_521_);
v___f_535_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_535_, 0, v_inst_521_);
lean_closure_set(v___f_535_, 1, v_f_523_);
v___x_536_ = ((size_t)0ULL);
v___x_537_ = lean_usize_of_nat(v___x_532_);
v___x_538_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_521_, v___f_535_, v_children_529_, v___x_536_, v___x_537_, v_init_524_);
return v___x_538_;
}
}
default: 
{
lean_object* v_toApplicative_539_; lean_object* v_toBind_540_; lean_object* v_key_541_; lean_object* v_val_542_; lean_object* v_children_543_; lean_object* v___f_544_; lean_object* v___f_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v_toApplicative_539_ = lean_ctor_get(v_inst_521_, 0);
lean_inc_ref(v_toApplicative_539_);
v_toBind_540_ = lean_ctor_get(v_inst_521_, 1);
lean_inc(v_toBind_540_);
v_key_541_ = lean_ctor_get(v_t_522_, 0);
lean_inc(v_key_541_);
v_val_542_ = lean_ctor_get(v_t_522_, 1);
lean_inc(v_val_542_);
v_children_543_ = lean_ctor_get(v_t_522_, 2);
lean_inc_ref(v_children_543_);
lean_dec_ref_known(v_t_522_, 3);
lean_inc(v_f_523_);
lean_inc_ref(v_inst_521_);
v___f_544_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_544_, 0, v_inst_521_);
lean_closure_set(v___f_544_, 1, v_f_523_);
v___f_545_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_545_, 0, v_toApplicative_539_);
lean_closure_set(v___f_545_, 1, v_children_543_);
lean_closure_set(v___f_545_, 2, v_inst_521_);
lean_closure_set(v___f_545_, 3, v___f_544_);
v___x_546_ = lean_apply_3(v_f_523_, v_init_524_, v_key_541_, v_val_542_);
v___x_547_ = lean_apply_4(v_toBind_540_, lean_box(0), lean_box(0), v___x_546_, v___f_545_);
return v___x_547_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__0(lean_object* v_inst_548_, lean_object* v_f_549_, lean_object* v_s_550_, lean_object* v_c_551_){
_start:
{
lean_object* v___x_552_; 
v___x_552_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_548_, v_c_551_, v_f_549_, v_s_550_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM(lean_object* v_m_553_, lean_object* v_00_u03b1_554_, lean_object* v_00_u03c3_555_, lean_object* v_inst_556_, lean_object* v_t_557_, lean_object* v_f_558_, lean_object* v_init_559_){
_start:
{
lean_object* v___x_560_; 
v___x_560_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_556_, v_t_557_, v_f_558_, v_init_559_);
return v___x_560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(lean_object* v_x_561_){
_start:
{
if (lean_obj_tag(v_x_561_) == 0)
{
return v_x_561_;
}
else
{
lean_object* v_pre_562_; 
v_pre_562_ = lean_ctor_get(v_x_561_, 0);
lean_inc(v_pre_562_);
return v_pre_562_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf___boxed(lean_object* v_x_563_){
_start:
{
lean_object* v_res_564_; 
v_res_564_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(v_x_563_);
lean_dec(v_x_563_);
return v_res_564_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(lean_object* v_a_565_, lean_object* v_x_566_){
_start:
{
if (lean_obj_tag(v_x_566_) == 0)
{
uint8_t v___x_567_; 
v___x_567_ = 0;
return v___x_567_;
}
else
{
lean_object* v_key_568_; lean_object* v_tail_569_; uint8_t v___x_570_; 
v_key_568_ = lean_ctor_get(v_x_566_, 0);
v_tail_569_ = lean_ctor_get(v_x_566_, 2);
v___x_570_ = lean_name_eq(v_key_568_, v_a_565_);
if (v___x_570_ == 0)
{
v_x_566_ = v_tail_569_;
goto _start;
}
else
{
return v___x_570_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg___boxed(lean_object* v_a_572_, lean_object* v_x_573_){
_start:
{
uint8_t v_res_574_; lean_object* v_r_575_; 
v_res_574_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_572_, v_x_573_);
lean_dec(v_x_573_);
lean_dec(v_a_572_);
v_r_575_ = lean_box(v_res_574_);
return v_r_575_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(lean_object* v_m_576_, lean_object* v_a_577_){
_start:
{
lean_object* v_buckets_578_; lean_object* v___x_579_; uint64_t v___y_581_; 
v_buckets_578_ = lean_ctor_get(v_m_576_, 1);
v___x_579_ = lean_array_get_size(v_buckets_578_);
if (lean_obj_tag(v_a_577_) == 0)
{
uint64_t v___x_595_; 
v___x_595_ = 1723ULL;
v___y_581_ = v___x_595_;
goto v___jp_580_;
}
else
{
uint64_t v_hash_596_; 
v_hash_596_ = lean_ctor_get_uint64(v_a_577_, sizeof(void*)*2);
v___y_581_ = v_hash_596_;
goto v___jp_580_;
}
v___jp_580_:
{
uint64_t v___x_582_; uint64_t v___x_583_; uint64_t v_fold_584_; uint64_t v___x_585_; uint64_t v___x_586_; uint64_t v___x_587_; size_t v___x_588_; size_t v___x_589_; size_t v___x_590_; size_t v___x_591_; size_t v___x_592_; lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_582_ = 32ULL;
v___x_583_ = lean_uint64_shift_right(v___y_581_, v___x_582_);
v_fold_584_ = lean_uint64_xor(v___y_581_, v___x_583_);
v___x_585_ = 16ULL;
v___x_586_ = lean_uint64_shift_right(v_fold_584_, v___x_585_);
v___x_587_ = lean_uint64_xor(v_fold_584_, v___x_586_);
v___x_588_ = lean_uint64_to_usize(v___x_587_);
v___x_589_ = lean_usize_of_nat(v___x_579_);
v___x_590_ = ((size_t)1ULL);
v___x_591_ = lean_usize_sub(v___x_589_, v___x_590_);
v___x_592_ = lean_usize_land(v___x_588_, v___x_591_);
v___x_593_ = lean_array_uget_borrowed(v_buckets_578_, v___x_592_);
v___x_594_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_577_, v___x_593_);
return v___x_594_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg___boxed(lean_object* v_m_597_, lean_object* v_a_598_){
_start:
{
uint8_t v_res_599_; lean_object* v_r_600_; 
v_res_599_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_597_, v_a_598_);
lean_dec(v_a_598_);
lean_dec_ref(v_m_597_);
v_r_600_ = lean_box(v_res_599_);
return v_r_600_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_601_, lean_object* v_x_602_){
_start:
{
if (lean_obj_tag(v_x_602_) == 0)
{
return v_x_601_;
}
else
{
lean_object* v_key_603_; lean_object* v_value_604_; lean_object* v_tail_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_631_; 
v_key_603_ = lean_ctor_get(v_x_602_, 0);
v_value_604_ = lean_ctor_get(v_x_602_, 1);
v_tail_605_ = lean_ctor_get(v_x_602_, 2);
v_isSharedCheck_631_ = !lean_is_exclusive(v_x_602_);
if (v_isSharedCheck_631_ == 0)
{
v___x_607_ = v_x_602_;
v_isShared_608_ = v_isSharedCheck_631_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_tail_605_);
lean_inc(v_value_604_);
lean_inc(v_key_603_);
lean_dec(v_x_602_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_631_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; uint64_t v___y_611_; 
v___x_609_ = lean_array_get_size(v_x_601_);
if (lean_obj_tag(v_key_603_) == 0)
{
uint64_t v___x_629_; 
v___x_629_ = 1723ULL;
v___y_611_ = v___x_629_;
goto v___jp_610_;
}
else
{
uint64_t v_hash_630_; 
v_hash_630_ = lean_ctor_get_uint64(v_key_603_, sizeof(void*)*2);
v___y_611_ = v_hash_630_;
goto v___jp_610_;
}
v___jp_610_:
{
uint64_t v___x_612_; uint64_t v___x_613_; uint64_t v_fold_614_; uint64_t v___x_615_; uint64_t v___x_616_; uint64_t v___x_617_; size_t v___x_618_; size_t v___x_619_; size_t v___x_620_; size_t v___x_621_; size_t v___x_622_; lean_object* v___x_623_; lean_object* v___x_625_; 
v___x_612_ = 32ULL;
v___x_613_ = lean_uint64_shift_right(v___y_611_, v___x_612_);
v_fold_614_ = lean_uint64_xor(v___y_611_, v___x_613_);
v___x_615_ = 16ULL;
v___x_616_ = lean_uint64_shift_right(v_fold_614_, v___x_615_);
v___x_617_ = lean_uint64_xor(v_fold_614_, v___x_616_);
v___x_618_ = lean_uint64_to_usize(v___x_617_);
v___x_619_ = lean_usize_of_nat(v___x_609_);
v___x_620_ = ((size_t)1ULL);
v___x_621_ = lean_usize_sub(v___x_619_, v___x_620_);
v___x_622_ = lean_usize_land(v___x_618_, v___x_621_);
v___x_623_ = lean_array_uget_borrowed(v_x_601_, v___x_622_);
lean_inc(v___x_623_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 2, v___x_623_);
v___x_625_ = v___x_607_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v_key_603_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v_value_604_);
lean_ctor_set(v_reuseFailAlloc_628_, 2, v___x_623_);
v___x_625_ = v_reuseFailAlloc_628_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
lean_object* v___x_626_; 
v___x_626_ = lean_array_uset(v_x_601_, v___x_622_, v___x_625_);
v_x_601_ = v___x_626_;
v_x_602_ = v_tail_605_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(lean_object* v_i_632_, lean_object* v_source_633_, lean_object* v_target_634_){
_start:
{
lean_object* v___x_635_; uint8_t v___x_636_; 
v___x_635_ = lean_array_get_size(v_source_633_);
v___x_636_ = lean_nat_dec_lt(v_i_632_, v___x_635_);
if (v___x_636_ == 0)
{
lean_dec_ref(v_source_633_);
lean_dec(v_i_632_);
return v_target_634_;
}
else
{
lean_object* v_es_637_; lean_object* v___x_638_; lean_object* v_source_639_; lean_object* v_target_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v_es_637_ = lean_array_fget(v_source_633_, v_i_632_);
v___x_638_ = lean_box(0);
v_source_639_ = lean_array_fset(v_source_633_, v_i_632_, v___x_638_);
v_target_640_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_target_634_, v_es_637_);
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_add(v_i_632_, v___x_641_);
lean_dec(v_i_632_);
v_i_632_ = v___x_642_;
v_source_633_ = v_source_639_;
v_target_634_ = v_target_640_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(lean_object* v_data_644_){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v_nbuckets_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_645_ = lean_array_get_size(v_data_644_);
v___x_646_ = lean_unsigned_to_nat(2u);
v_nbuckets_647_ = lean_nat_mul(v___x_645_, v___x_646_);
v___x_648_ = lean_unsigned_to_nat(0u);
v___x_649_ = lean_box(0);
v___x_650_ = lean_mk_array(v_nbuckets_647_, v___x_649_);
v___x_651_ = lean_array_propagate_mark(v_data_644_, v___x_650_);
v___x_652_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v___x_648_, v_data_644_, v___x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(lean_object* v_m_653_, lean_object* v_a_654_, lean_object* v_b_655_){
_start:
{
lean_object* v_size_656_; lean_object* v_buckets_657_; lean_object* v___x_658_; uint64_t v___y_660_; 
v_size_656_ = lean_ctor_get(v_m_653_, 0);
v_buckets_657_ = lean_ctor_get(v_m_653_, 1);
v___x_658_ = lean_array_get_size(v_buckets_657_);
if (lean_obj_tag(v_a_654_) == 0)
{
uint64_t v___x_697_; 
v___x_697_ = 1723ULL;
v___y_660_ = v___x_697_;
goto v___jp_659_;
}
else
{
uint64_t v_hash_698_; 
v_hash_698_ = lean_ctor_get_uint64(v_a_654_, sizeof(void*)*2);
v___y_660_ = v_hash_698_;
goto v___jp_659_;
}
v___jp_659_:
{
uint64_t v___x_661_; uint64_t v___x_662_; uint64_t v_fold_663_; uint64_t v___x_664_; uint64_t v___x_665_; uint64_t v___x_666_; size_t v___x_667_; size_t v___x_668_; size_t v___x_669_; size_t v___x_670_; size_t v___x_671_; lean_object* v_bkt_672_; uint8_t v___x_673_; 
v___x_661_ = 32ULL;
v___x_662_ = lean_uint64_shift_right(v___y_660_, v___x_661_);
v_fold_663_ = lean_uint64_xor(v___y_660_, v___x_662_);
v___x_664_ = 16ULL;
v___x_665_ = lean_uint64_shift_right(v_fold_663_, v___x_664_);
v___x_666_ = lean_uint64_xor(v_fold_663_, v___x_665_);
v___x_667_ = lean_uint64_to_usize(v___x_666_);
v___x_668_ = lean_usize_of_nat(v___x_658_);
v___x_669_ = ((size_t)1ULL);
v___x_670_ = lean_usize_sub(v___x_668_, v___x_669_);
v___x_671_ = lean_usize_land(v___x_667_, v___x_670_);
v_bkt_672_ = lean_array_uget_borrowed(v_buckets_657_, v___x_671_);
v___x_673_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_654_, v_bkt_672_);
if (v___x_673_ == 0)
{
lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_694_; 
lean_inc_ref(v_buckets_657_);
lean_inc(v_size_656_);
v_isSharedCheck_694_ = !lean_is_exclusive(v_m_653_);
if (v_isSharedCheck_694_ == 0)
{
lean_object* v_unused_695_; lean_object* v_unused_696_; 
v_unused_695_ = lean_ctor_get(v_m_653_, 1);
lean_dec(v_unused_695_);
v_unused_696_ = lean_ctor_get(v_m_653_, 0);
lean_dec(v_unused_696_);
v___x_675_ = v_m_653_;
v_isShared_676_ = v_isSharedCheck_694_;
goto v_resetjp_674_;
}
else
{
lean_dec(v_m_653_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_694_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_677_; lean_object* v_size_x27_678_; lean_object* v___x_679_; lean_object* v_buckets_x27_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_677_ = lean_unsigned_to_nat(1u);
v_size_x27_678_ = lean_nat_add(v_size_656_, v___x_677_);
lean_dec(v_size_656_);
lean_inc(v_bkt_672_);
v___x_679_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_679_, 0, v_a_654_);
lean_ctor_set(v___x_679_, 1, v_b_655_);
lean_ctor_set(v___x_679_, 2, v_bkt_672_);
v_buckets_x27_680_ = lean_array_uset(v_buckets_657_, v___x_671_, v___x_679_);
v___x_681_ = lean_unsigned_to_nat(4u);
v___x_682_ = lean_nat_mul(v_size_x27_678_, v___x_681_);
v___x_683_ = lean_unsigned_to_nat(3u);
v___x_684_ = lean_nat_div(v___x_682_, v___x_683_);
lean_dec(v___x_682_);
v___x_685_ = lean_array_get_size(v_buckets_x27_680_);
v___x_686_ = lean_nat_dec_le(v___x_684_, v___x_685_);
lean_dec(v___x_684_);
if (v___x_686_ == 0)
{
lean_object* v_val_687_; lean_object* v___x_689_; 
v_val_687_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_680_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 1, v_val_687_);
lean_ctor_set(v___x_675_, 0, v_size_x27_678_);
v___x_689_ = v___x_675_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_size_x27_678_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v_val_687_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
else
{
lean_object* v___x_692_; 
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 1, v_buckets_x27_680_);
lean_ctor_set(v___x_675_, 0, v_size_x27_678_);
v___x_692_ = v___x_675_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_size_x27_678_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_buckets_x27_680_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
}
else
{
lean_dec(v_b_655_);
lean_dec(v_a_654_);
return v_m_653_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(lean_object* v_cur_701_, lean_object* v_cs_x3f_702_){
_start:
{
lean_object* v___y_704_; 
if (lean_obj_tag(v_cs_x3f_702_) == 0)
{
lean_object* v___x_707_; 
v___x_707_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_704_ = v___x_707_;
goto v___jp_703_;
}
else
{
lean_object* v_val_708_; 
v_val_708_ = lean_ctor_get(v_cs_x3f_702_, 0);
lean_inc(v_val_708_);
lean_dec_ref_known(v_cs_x3f_702_, 1);
v___y_704_ = v_val_708_;
goto v___jp_703_;
}
v___jp_703_:
{
lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_705_ = lean_array_push(v___y_704_, v_cur_701_);
v___x_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_706_, 0, v___x_705_);
return v___x_706_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(lean_object* v_cur_709_, lean_object* v_a_710_, lean_object* v_x_711_){
_start:
{
if (lean_obj_tag(v_x_711_) == 0)
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v_val_714_; lean_object* v___x_715_; 
v___x_712_ = lean_box(0);
v___x_713_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_709_, v___x_712_);
v_val_714_ = lean_ctor_get(v___x_713_, 0);
lean_inc(v_val_714_);
lean_dec(v___x_713_);
v___x_715_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_715_, 0, v_a_710_);
lean_ctor_set(v___x_715_, 1, v_val_714_);
lean_ctor_set(v___x_715_, 2, v_x_711_);
return v___x_715_;
}
else
{
lean_object* v_key_716_; lean_object* v_value_717_; lean_object* v_tail_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_733_; 
v_key_716_ = lean_ctor_get(v_x_711_, 0);
v_value_717_ = lean_ctor_get(v_x_711_, 1);
v_tail_718_ = lean_ctor_get(v_x_711_, 2);
v_isSharedCheck_733_ = !lean_is_exclusive(v_x_711_);
if (v_isSharedCheck_733_ == 0)
{
v___x_720_ = v_x_711_;
v_isShared_721_ = v_isSharedCheck_733_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_tail_718_);
lean_inc(v_value_717_);
lean_inc(v_key_716_);
lean_dec(v_x_711_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_733_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
uint8_t v___x_722_; 
v___x_722_ = lean_name_eq(v_key_716_, v_a_710_);
if (v___x_722_ == 0)
{
lean_object* v_tail_723_; lean_object* v___x_725_; 
v_tail_723_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_709_, v_a_710_, v_tail_718_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 2, v_tail_723_);
v___x_725_ = v___x_720_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v_key_716_);
lean_ctor_set(v_reuseFailAlloc_726_, 1, v_value_717_);
lean_ctor_set(v_reuseFailAlloc_726_, 2, v_tail_723_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return v___x_725_;
}
}
else
{
lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v_val_729_; lean_object* v___x_731_; 
lean_dec(v_key_716_);
v___x_727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_727_, 0, v_value_717_);
v___x_728_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_709_, v___x_727_);
v_val_729_ = lean_ctor_get(v___x_728_, 0);
lean_inc(v_val_729_);
lean_dec(v___x_728_);
if (v_isShared_721_ == 0)
{
lean_ctor_set(v___x_720_, 1, v_val_729_);
lean_ctor_set(v___x_720_, 0, v_a_710_);
v___x_731_ = v___x_720_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_a_710_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_val_729_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v_tail_718_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(lean_object* v_cur_734_, lean_object* v_m_735_, lean_object* v_a_736_){
_start:
{
size_t v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; lean_object* v___y_741_; lean_object* v_size_744_; lean_object* v_buckets_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_792_; 
v_size_744_ = lean_ctor_get(v_m_735_, 0);
v_buckets_745_ = lean_ctor_get(v_m_735_, 1);
v_isSharedCheck_792_ = !lean_is_exclusive(v_m_735_);
if (v_isSharedCheck_792_ == 0)
{
v___x_747_ = v_m_735_;
v_isShared_748_ = v_isSharedCheck_792_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_buckets_745_);
lean_inc(v_size_744_);
lean_dec(v_m_735_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_792_;
goto v_resetjp_746_;
}
v___jp_737_:
{
lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_742_ = lean_array_uset(v___y_740_, v___y_738_, v___y_739_);
v___x_743_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_743_, 0, v___y_741_);
lean_ctor_set(v___x_743_, 1, v___x_742_);
return v___x_743_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; uint64_t v___y_751_; 
v___x_749_ = lean_array_get_size(v_buckets_745_);
if (lean_obj_tag(v_a_736_) == 0)
{
uint64_t v___x_790_; 
v___x_790_ = 1723ULL;
v___y_751_ = v___x_790_;
goto v___jp_750_;
}
else
{
uint64_t v_hash_791_; 
v_hash_791_ = lean_ctor_get_uint64(v_a_736_, sizeof(void*)*2);
v___y_751_ = v_hash_791_;
goto v___jp_750_;
}
v___jp_750_:
{
uint64_t v___x_752_; uint64_t v___x_753_; uint64_t v_fold_754_; uint64_t v___x_755_; uint64_t v___x_756_; uint64_t v___x_757_; size_t v___x_758_; size_t v___x_759_; size_t v___x_760_; size_t v___x_761_; size_t v___x_762_; lean_object* v_bkt_763_; uint8_t v___x_764_; 
v___x_752_ = 32ULL;
v___x_753_ = lean_uint64_shift_right(v___y_751_, v___x_752_);
v_fold_754_ = lean_uint64_xor(v___y_751_, v___x_753_);
v___x_755_ = 16ULL;
v___x_756_ = lean_uint64_shift_right(v_fold_754_, v___x_755_);
v___x_757_ = lean_uint64_xor(v_fold_754_, v___x_756_);
v___x_758_ = lean_uint64_to_usize(v___x_757_);
v___x_759_ = lean_usize_of_nat(v___x_749_);
v___x_760_ = ((size_t)1ULL);
v___x_761_ = lean_usize_sub(v___x_759_, v___x_760_);
v___x_762_ = lean_usize_land(v___x_758_, v___x_761_);
v_bkt_763_ = lean_array_uget_borrowed(v_buckets_745_, v___x_762_);
v___x_764_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_736_, v_bkt_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v_size_x27_768_; lean_object* v___x_769_; lean_object* v_buckets_x27_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_765_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___x_766_ = lean_array_push(v___x_765_, v_cur_734_);
v___x_767_ = lean_unsigned_to_nat(1u);
v_size_x27_768_ = lean_nat_add(v_size_744_, v___x_767_);
lean_dec(v_size_744_);
lean_inc(v_bkt_763_);
v___x_769_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_769_, 0, v_a_736_);
lean_ctor_set(v___x_769_, 1, v___x_766_);
lean_ctor_set(v___x_769_, 2, v_bkt_763_);
v_buckets_x27_770_ = lean_array_uset(v_buckets_745_, v___x_762_, v___x_769_);
v___x_771_ = lean_unsigned_to_nat(4u);
v___x_772_ = lean_nat_mul(v_size_x27_768_, v___x_771_);
v___x_773_ = lean_unsigned_to_nat(3u);
v___x_774_ = lean_nat_div(v___x_772_, v___x_773_);
lean_dec(v___x_772_);
v___x_775_ = lean_array_get_size(v_buckets_x27_770_);
v___x_776_ = lean_nat_dec_le(v___x_774_, v___x_775_);
lean_dec(v___x_774_);
if (v___x_776_ == 0)
{
lean_object* v_val_777_; lean_object* v___x_779_; 
v_val_777_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_770_);
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 1, v_val_777_);
lean_ctor_set(v___x_747_, 0, v_size_x27_768_);
v___x_779_ = v___x_747_;
goto v_reusejp_778_;
}
else
{
lean_object* v_reuseFailAlloc_780_; 
v_reuseFailAlloc_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_780_, 0, v_size_x27_768_);
lean_ctor_set(v_reuseFailAlloc_780_, 1, v_val_777_);
v___x_779_ = v_reuseFailAlloc_780_;
goto v_reusejp_778_;
}
v_reusejp_778_:
{
return v___x_779_;
}
}
else
{
lean_object* v___x_782_; 
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 1, v_buckets_x27_770_);
lean_ctor_set(v___x_747_, 0, v_size_x27_768_);
v___x_782_ = v___x_747_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_783_; 
v_reuseFailAlloc_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_783_, 0, v_size_x27_768_);
lean_ctor_set(v_reuseFailAlloc_783_, 1, v_buckets_x27_770_);
v___x_782_ = v_reuseFailAlloc_783_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
return v___x_782_;
}
}
}
else
{
lean_object* v___x_784_; lean_object* v_buckets_x27_785_; lean_object* v_bkt_x27_786_; uint8_t v___x_787_; 
lean_inc(v_bkt_763_);
lean_del_object(v___x_747_);
v___x_784_ = lean_box(0);
v_buckets_x27_785_ = lean_array_uset(v_buckets_745_, v___x_762_, v___x_784_);
lean_inc(v_a_736_);
v_bkt_x27_786_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_734_, v_a_736_, v_bkt_763_);
v___x_787_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_736_, v_bkt_x27_786_);
lean_dec(v_a_736_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_788_ = lean_unsigned_to_nat(1u);
v___x_789_ = lean_nat_sub(v_size_744_, v___x_788_);
lean_dec(v_size_744_);
v___y_738_ = v___x_762_;
v___y_739_ = v_bkt_x27_786_;
v___y_740_ = v_buckets_x27_785_;
v___y_741_ = v___x_789_;
goto v___jp_737_;
}
else
{
v___y_738_ = v___x_762_;
v___y_739_ = v_bkt_x27_786_;
v___y_740_ = v_buckets_x27_785_;
v___y_741_ = v_size_744_;
goto v___jp_737_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(lean_object* v_b_793_, lean_object* v_cur_794_){
_start:
{
lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_795_ = lean_box(0);
v___x_796_ = lean_name_eq(v_cur_794_, v___x_795_);
if (v___x_796_ == 0)
{
lean_object* v_values_797_; lean_object* v_seen_798_; lean_object* v_children_799_; uint8_t v___x_800_; 
v_values_797_ = lean_ctor_get(v_b_793_, 0);
v_seen_798_ = lean_ctor_get(v_b_793_, 1);
v_children_799_ = lean_ctor_get(v_b_793_, 2);
v___x_800_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_seen_798_, v_cur_794_);
if (v___x_800_ == 0)
{
lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_814_; 
lean_inc_ref(v_children_799_);
lean_inc_ref(v_seen_798_);
lean_inc_ref(v_values_797_);
v_isSharedCheck_814_ = !lean_is_exclusive(v_b_793_);
if (v_isSharedCheck_814_ == 0)
{
lean_object* v_unused_815_; lean_object* v_unused_816_; lean_object* v_unused_817_; 
v_unused_815_ = lean_ctor_get(v_b_793_, 2);
lean_dec(v_unused_815_);
v_unused_816_ = lean_ctor_get(v_b_793_, 1);
lean_dec(v_unused_816_);
v_unused_817_ = lean_ctor_get(v_b_793_, 0);
lean_dec(v_unused_817_);
v___x_802_ = v_b_793_;
v_isShared_803_ = v_isSharedCheck_814_;
goto v_resetjp_801_;
}
else
{
lean_dec(v_b_793_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_814_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___y_807_; 
v___x_804_ = lean_box(0);
lean_inc(v_cur_794_);
v___x_805_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_seen_798_, v_cur_794_, v___x_804_);
if (lean_obj_tag(v_cur_794_) == 0)
{
v___y_807_ = v_cur_794_;
goto v___jp_806_;
}
else
{
lean_object* v_pre_813_; 
v_pre_813_ = lean_ctor_get(v_cur_794_, 0);
lean_inc(v_pre_813_);
v___y_807_ = v_pre_813_;
goto v___jp_806_;
}
v___jp_806_:
{
lean_object* v___x_808_; lean_object* v___x_810_; 
lean_inc(v___y_807_);
v___x_808_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(v_cur_794_, v_children_799_, v___y_807_);
if (v_isShared_803_ == 0)
{
lean_ctor_set(v___x_802_, 2, v___x_808_);
lean_ctor_set(v___x_802_, 1, v___x_805_);
v___x_810_ = v___x_802_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_values_797_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v___x_805_);
lean_ctor_set(v_reuseFailAlloc_812_, 2, v___x_808_);
v___x_810_ = v_reuseFailAlloc_812_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
v_b_793_ = v___x_810_;
v_cur_794_ = v___y_807_;
goto _start;
}
}
}
}
else
{
lean_dec(v_cur_794_);
return v_b_793_;
}
}
else
{
lean_dec(v_cur_794_);
return v_b_793_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName(lean_object* v_00_u03b1_818_, lean_object* v_b_819_, lean_object* v_cur_820_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_819_, v_cur_820_);
return v___x_821_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(lean_object* v_00_u03b2_822_, lean_object* v_m_823_, lean_object* v_a_824_){
_start:
{
uint8_t v___x_825_; 
v___x_825_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_823_, v_a_824_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___boxed(lean_object* v_00_u03b2_826_, lean_object* v_m_827_, lean_object* v_a_828_){
_start:
{
uint8_t v_res_829_; lean_object* v_r_830_; 
v_res_829_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(v_00_u03b2_826_, v_m_827_, v_a_828_);
lean_dec(v_a_828_);
lean_dec_ref(v_m_827_);
v_r_830_ = lean_box(v_res_829_);
return v_r_830_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1(lean_object* v_00_u03b2_831_, lean_object* v_m_832_, lean_object* v_a_833_, lean_object* v_b_834_){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_m_832_, v_a_833_, v_b_834_);
return v___x_835_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(lean_object* v_00_u03b2_836_, lean_object* v_a_837_, lean_object* v_x_838_){
_start:
{
uint8_t v___x_839_; 
v___x_839_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_837_, v_x_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_840_, lean_object* v_a_841_, lean_object* v_x_842_){
_start:
{
uint8_t v_res_843_; lean_object* v_r_844_; 
v_res_843_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(v_00_u03b2_840_, v_a_841_, v_x_842_);
lean_dec(v_x_842_);
lean_dec(v_a_841_);
v_r_844_ = lean_box(v_res_843_);
return v_r_844_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2(lean_object* v_00_u03b2_845_, lean_object* v_data_846_){
_start:
{
lean_object* v___x_847_; 
v___x_847_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_data_846_);
return v___x_847_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_848_, lean_object* v_i_849_, lean_object* v_source_850_, lean_object* v_target_851_){
_start:
{
lean_object* v___x_852_; 
v___x_852_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v_i_849_, v_source_850_, v_target_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_853_, lean_object* v_x_854_, lean_object* v_x_855_){
_start:
{
lean_object* v___x_856_; 
v___x_856_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_x_854_, v_x_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object* v_a_857_, lean_object* v_x_858_){
_start:
{
if (lean_obj_tag(v_x_858_) == 0)
{
lean_object* v___x_859_; 
v___x_859_ = lean_box(0);
return v___x_859_;
}
else
{
lean_object* v_key_860_; lean_object* v_value_861_; lean_object* v_tail_862_; uint8_t v___x_863_; 
v_key_860_ = lean_ctor_get(v_x_858_, 0);
v_value_861_ = lean_ctor_get(v_x_858_, 1);
v_tail_862_ = lean_ctor_get(v_x_858_, 2);
v___x_863_ = lean_name_eq(v_key_860_, v_a_857_);
if (v___x_863_ == 0)
{
v_x_858_ = v_tail_862_;
goto _start;
}
else
{
lean_object* v___x_865_; 
lean_inc(v_value_861_);
v___x_865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_865_, 0, v_value_861_);
return v___x_865_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object* v_a_866_, lean_object* v_x_867_){
_start:
{
lean_object* v_res_868_; 
v_res_868_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_866_, v_x_867_);
lean_dec(v_x_867_);
lean_dec(v_a_866_);
return v_res_868_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object* v_m_869_, lean_object* v_a_870_){
_start:
{
lean_object* v_buckets_871_; lean_object* v___x_872_; uint64_t v___y_874_; 
v_buckets_871_ = lean_ctor_get(v_m_869_, 1);
v___x_872_ = lean_array_get_size(v_buckets_871_);
if (lean_obj_tag(v_a_870_) == 0)
{
uint64_t v___x_888_; 
v___x_888_ = 1723ULL;
v___y_874_ = v___x_888_;
goto v___jp_873_;
}
else
{
uint64_t v_hash_889_; 
v_hash_889_ = lean_ctor_get_uint64(v_a_870_, sizeof(void*)*2);
v___y_874_ = v_hash_889_;
goto v___jp_873_;
}
v___jp_873_:
{
uint64_t v___x_875_; uint64_t v___x_876_; uint64_t v_fold_877_; uint64_t v___x_878_; uint64_t v___x_879_; uint64_t v___x_880_; size_t v___x_881_; size_t v___x_882_; size_t v___x_883_; size_t v___x_884_; size_t v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_875_ = 32ULL;
v___x_876_ = lean_uint64_shift_right(v___y_874_, v___x_875_);
v_fold_877_ = lean_uint64_xor(v___y_874_, v___x_876_);
v___x_878_ = 16ULL;
v___x_879_ = lean_uint64_shift_right(v_fold_877_, v___x_878_);
v___x_880_ = lean_uint64_xor(v_fold_877_, v___x_879_);
v___x_881_ = lean_uint64_to_usize(v___x_880_);
v___x_882_ = lean_usize_of_nat(v___x_872_);
v___x_883_ = ((size_t)1ULL);
v___x_884_ = lean_usize_sub(v___x_882_, v___x_883_);
v___x_885_ = lean_usize_land(v___x_881_, v___x_884_);
v___x_886_ = lean_array_uget_borrowed(v_buckets_871_, v___x_885_);
v___x_887_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_870_, v___x_886_);
return v___x_887_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object* v_m_890_, lean_object* v_a_891_){
_start:
{
lean_object* v_res_892_; 
v_res_892_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_890_, v_a_891_);
lean_dec(v_a_891_);
lean_dec_ref(v_m_890_);
return v_res_892_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(lean_object* v_hi_893_, lean_object* v_pivot_894_, lean_object* v_as_895_, lean_object* v_i_896_, lean_object* v_k_897_){
_start:
{
uint64_t v___y_899_; uint64_t v___y_900_; uint64_t v___y_911_; lean_object* v___y_912_; uint64_t v___y_916_; lean_object* v___y_919_; uint8_t v___x_922_; 
v___x_922_ = lean_nat_dec_lt(v_k_897_, v_hi_893_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; 
lean_dec(v_k_897_);
v___x_923_ = lean_array_fswap(v_as_895_, v_i_896_, v_hi_893_);
v___x_924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_924_, 0, v_i_896_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
return v___x_924_;
}
else
{
lean_object* v___x_925_; lean_object* v_key_926_; 
v___x_925_ = lean_array_fget_borrowed(v_as_895_, v_k_897_);
v_key_926_ = lean_ctor_get(v___x_925_, 0);
lean_inc(v_key_926_);
v___y_919_ = v_key_926_;
goto v___jp_918_;
}
v___jp_898_:
{
uint8_t v___x_901_; 
v___x_901_ = lean_uint64_dec_lt(v___y_899_, v___y_900_);
if (v___x_901_ == 0)
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_unsigned_to_nat(1u);
v___x_903_ = lean_nat_add(v_k_897_, v___x_902_);
lean_dec(v_k_897_);
v_k_897_ = v___x_903_;
goto _start;
}
else
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_905_ = lean_array_fswap(v_as_895_, v_i_896_, v_k_897_);
v___x_906_ = lean_unsigned_to_nat(1u);
v___x_907_ = lean_nat_add(v_i_896_, v___x_906_);
lean_dec(v_i_896_);
v___x_908_ = lean_nat_add(v_k_897_, v___x_906_);
lean_dec(v_k_897_);
v_as_895_ = v___x_905_;
v_i_896_ = v___x_907_;
v_k_897_ = v___x_908_;
goto _start;
}
}
v___jp_910_:
{
if (lean_obj_tag(v___y_912_) == 0)
{
uint64_t v___x_913_; 
v___x_913_ = 1723ULL;
v___y_899_ = v___y_911_;
v___y_900_ = v___x_913_;
goto v___jp_898_;
}
else
{
uint64_t v_hash_914_; 
v_hash_914_ = lean_ctor_get_uint64(v___y_912_, sizeof(void*)*2);
v___y_899_ = v___y_911_;
v___y_900_ = v_hash_914_;
goto v___jp_898_;
}
}
v___jp_915_:
{
lean_object* v_key_917_; 
v_key_917_ = lean_ctor_get(v_pivot_894_, 0);
v___y_911_ = v___y_916_;
v___y_912_ = v_key_917_;
goto v___jp_910_;
}
v___jp_918_:
{
if (lean_obj_tag(v___y_919_) == 0)
{
uint64_t v___x_920_; 
v___x_920_ = 1723ULL;
v___y_916_ = v___x_920_;
goto v___jp_915_;
}
else
{
uint64_t v_hash_921_; 
v_hash_921_ = lean_ctor_get_uint64(v___y_919_, sizeof(void*)*2);
lean_dec(v___y_919_);
v___y_916_ = v_hash_921_;
goto v___jp_915_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg___boxed(lean_object* v_hi_927_, lean_object* v_pivot_928_, lean_object* v_as_929_, lean_object* v_i_930_, lean_object* v_k_931_){
_start:
{
lean_object* v_res_932_; 
v_res_932_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_927_, v_pivot_928_, v_as_929_, v_i_930_, v_k_931_);
lean_dec_ref(v_pivot_928_);
lean_dec(v_hi_927_);
return v_res_932_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(lean_object* v_c_u2081_933_, lean_object* v_c_u2082_934_){
_start:
{
uint64_t v___y_936_; lean_object* v___y_937_; uint64_t v___y_943_; lean_object* v___y_946_; lean_object* v_key_949_; 
v_key_949_ = lean_ctor_get(v_c_u2081_933_, 0);
v___y_946_ = v_key_949_;
goto v___jp_945_;
v___jp_935_:
{
if (lean_obj_tag(v___y_937_) == 0)
{
uint64_t v___x_938_; uint8_t v___x_939_; 
v___x_938_ = 1723ULL;
v___x_939_ = lean_uint64_dec_lt(v___y_936_, v___x_938_);
return v___x_939_;
}
else
{
uint64_t v_hash_940_; uint8_t v___x_941_; 
v_hash_940_ = lean_ctor_get_uint64(v___y_937_, sizeof(void*)*2);
v___x_941_ = lean_uint64_dec_lt(v___y_936_, v_hash_940_);
return v___x_941_;
}
}
v___jp_942_:
{
lean_object* v_key_944_; 
v_key_944_ = lean_ctor_get(v_c_u2082_934_, 0);
v___y_936_ = v___y_943_;
v___y_937_ = v_key_944_;
goto v___jp_935_;
}
v___jp_945_:
{
if (lean_obj_tag(v___y_946_) == 0)
{
uint64_t v___x_947_; 
v___x_947_ = 1723ULL;
v___y_943_ = v___x_947_;
goto v___jp_942_;
}
else
{
uint64_t v_hash_948_; 
v_hash_948_ = lean_ctor_get_uint64(v___y_946_, sizeof(void*)*2);
v___y_943_ = v_hash_948_;
goto v___jp_942_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0___boxed(lean_object* v_c_u2081_950_, lean_object* v_c_u2082_951_){
_start:
{
uint8_t v_res_952_; lean_object* v_r_953_; 
v_res_952_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v_c_u2081_950_, v_c_u2082_951_);
lean_dec_ref(v_c_u2082_951_);
lean_dec_ref(v_c_u2081_950_);
v_r_953_ = lean_box(v_res_952_);
return v_r_953_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object* v_n_954_, lean_object* v_as_955_, lean_object* v_lo_956_, lean_object* v_hi_957_){
_start:
{
lean_object* v___y_959_; uint8_t v___x_969_; 
v___x_969_ = lean_nat_dec_lt(v_lo_956_, v_hi_957_);
if (v___x_969_ == 0)
{
lean_dec(v_lo_956_);
return v_as_955_;
}
else
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v_mid_972_; lean_object* v___y_974_; lean_object* v___y_980_; lean_object* v___x_985_; lean_object* v___x_986_; uint8_t v___x_987_; 
v___x_970_ = lean_nat_add(v_lo_956_, v_hi_957_);
v___x_971_ = lean_unsigned_to_nat(1u);
v_mid_972_ = lean_nat_shiftr(v___x_970_, v___x_971_);
lean_dec(v___x_970_);
v___x_985_ = lean_array_fget_borrowed(v_as_955_, v_mid_972_);
v___x_986_ = lean_array_fget_borrowed(v_as_955_, v_lo_956_);
v___x_987_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_985_, v___x_986_);
if (v___x_987_ == 0)
{
v___y_980_ = v_as_955_;
goto v___jp_979_;
}
else
{
lean_object* v___x_988_; 
v___x_988_ = lean_array_fswap(v_as_955_, v_lo_956_, v_mid_972_);
v___y_980_ = v___x_988_;
goto v___jp_979_;
}
v___jp_973_:
{
lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v___x_977_; 
v___x_975_ = lean_array_fget_borrowed(v___y_974_, v_mid_972_);
v___x_976_ = lean_array_fget_borrowed(v___y_974_, v_hi_957_);
v___x_977_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_975_, v___x_976_);
if (v___x_977_ == 0)
{
lean_dec(v_mid_972_);
v___y_959_ = v___y_974_;
goto v___jp_958_;
}
else
{
lean_object* v___x_978_; 
v___x_978_ = lean_array_fswap(v___y_974_, v_mid_972_, v_hi_957_);
lean_dec(v_mid_972_);
v___y_959_ = v___x_978_;
goto v___jp_958_;
}
}
v___jp_979_:
{
lean_object* v___x_981_; lean_object* v___x_982_; uint8_t v___x_983_; 
v___x_981_ = lean_array_fget_borrowed(v___y_980_, v_hi_957_);
v___x_982_ = lean_array_fget_borrowed(v___y_980_, v_lo_956_);
v___x_983_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_981_, v___x_982_);
if (v___x_983_ == 0)
{
v___y_974_ = v___y_980_;
goto v___jp_973_;
}
else
{
lean_object* v___x_984_; 
v___x_984_ = lean_array_fswap(v___y_980_, v_lo_956_, v_hi_957_);
v___y_974_ = v___x_984_;
goto v___jp_973_;
}
}
}
v___jp_958_:
{
lean_object* v_pivot_960_; lean_object* v___x_961_; lean_object* v_fst_962_; lean_object* v_snd_963_; uint8_t v___x_964_; 
v_pivot_960_ = lean_array_fget(v___y_959_, v_hi_957_);
lean_inc_n(v_lo_956_, 2);
v___x_961_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_957_, v_pivot_960_, v___y_959_, v_lo_956_, v_lo_956_);
lean_dec(v_pivot_960_);
v_fst_962_ = lean_ctor_get(v___x_961_, 0);
lean_inc(v_fst_962_);
v_snd_963_ = lean_ctor_get(v___x_961_, 1);
lean_inc(v_snd_963_);
lean_dec_ref(v___x_961_);
v___x_964_ = lean_nat_dec_le(v_hi_957_, v_fst_962_);
if (v___x_964_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v___x_965_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_954_, v_snd_963_, v_lo_956_, v_fst_962_);
v___x_966_ = lean_unsigned_to_nat(1u);
v___x_967_ = lean_nat_add(v_fst_962_, v___x_966_);
lean_dec(v_fst_962_);
v_as_955_ = v___x_965_;
v_lo_956_ = v___x_967_;
goto _start;
}
else
{
lean_dec(v_fst_962_);
lean_dec(v_lo_956_);
return v_snd_963_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object* v_n_989_, lean_object* v_as_990_, lean_object* v_lo_991_, lean_object* v_hi_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_989_, v_as_990_, v_lo_991_, v_hi_992_);
lean_dec(v_hi_992_);
lean_dec(v_n_989_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object* v_b_994_, lean_object* v_key_995_, lean_object* v_x_996_){
_start:
{
lean_object* v_zero_997_; uint8_t v_isZero_998_; 
v_zero_997_ = lean_unsigned_to_nat(0u);
v_isZero_998_ = lean_nat_dec_eq(v_x_996_, v_zero_997_);
if (v_isZero_998_ == 1)
{
lean_object* v_values_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v_values_999_ = lean_ctor_get(v_b_994_, 0);
v___x_1000_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_999_, v_key_995_);
v___x_1001_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___x_1002_ = l_Lean_ConstTrie_mk___redArg(v_key_995_, v___x_1000_, v___x_1001_);
lean_dec(v___x_1000_);
return v___x_1002_;
}
else
{
lean_object* v_values_1003_; lean_object* v_children_1004_; lean_object* v___y_1006_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___y_1012_; lean_object* v___y_1013_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v_one_1021_; lean_object* v_n_1022_; lean_object* v___y_1024_; lean_object* v___x_1032_; 
v_values_1003_ = lean_ctor_get(v_b_994_, 0);
v_children_1004_ = lean_ctor_get(v_b_994_, 2);
v_one_1021_ = lean_unsigned_to_nat(1u);
v_n_1022_ = lean_nat_sub(v_x_996_, v_one_1021_);
v___x_1032_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_children_1004_, v_key_995_);
if (lean_obj_tag(v___x_1032_) == 0)
{
lean_object* v___x_1033_; 
v___x_1033_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_1024_ = v___x_1033_;
goto v___jp_1023_;
}
else
{
lean_object* v_val_1034_; 
v_val_1034_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_val_1034_);
lean_dec_ref_known(v___x_1032_, 1);
v___y_1024_ = v_val_1034_;
goto v___jp_1023_;
}
v___jp_1005_:
{
lean_object* v___x_1007_; lean_object* v___x_1008_; 
v___x_1007_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1003_, v_key_995_);
v___x_1008_ = l_Lean_ConstTrie_mk___redArg(v_key_995_, v___x_1007_, v___y_1006_);
lean_dec(v___x_1007_);
return v___x_1008_;
}
v___jp_1009_:
{
lean_object* v___x_1014_; 
v___x_1014_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_);
lean_dec(v___y_1013_);
lean_dec(v___y_1010_);
v___y_1006_ = v___x_1014_;
goto v___jp_1005_;
}
v___jp_1015_:
{
uint8_t v___x_1020_; 
v___x_1020_ = lean_nat_dec_le(v___y_1019_, v___y_1018_);
if (v___x_1020_ == 0)
{
lean_dec(v___y_1018_);
lean_inc(v___y_1019_);
v___y_1010_ = v___y_1016_;
v___y_1011_ = v___y_1017_;
v___y_1012_ = v___y_1019_;
v___y_1013_ = v___y_1019_;
goto v___jp_1009_;
}
else
{
v___y_1010_ = v___y_1016_;
v___y_1011_ = v___y_1017_;
v___y_1012_ = v___y_1019_;
v___y_1013_ = v___y_1018_;
goto v___jp_1009_;
}
}
v___jp_1023_:
{
size_t v_sz_1025_; size_t v___x_1026_; lean_object* v_children_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
v_sz_1025_ = lean_array_size(v___y_1024_);
v___x_1026_ = ((size_t)0ULL);
v_children_1027_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_994_, v_n_1022_, v_sz_1025_, v___x_1026_, v___y_1024_);
lean_dec(v_n_1022_);
v___x_1028_ = lean_array_get_size(v_children_1027_);
v___x_1029_ = lean_nat_dec_eq(v___x_1028_, v_zero_997_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; uint8_t v___x_1031_; 
v___x_1030_ = lean_nat_sub(v___x_1028_, v_one_1021_);
v___x_1031_ = lean_nat_dec_le(v_zero_997_, v___x_1030_);
if (v___x_1031_ == 0)
{
lean_inc(v___x_1030_);
v___y_1016_ = v___x_1028_;
v___y_1017_ = v_children_1027_;
v___y_1018_ = v___x_1030_;
v___y_1019_ = v___x_1030_;
goto v___jp_1015_;
}
else
{
v___y_1016_ = v___x_1028_;
v___y_1017_ = v_children_1027_;
v___y_1018_ = v___x_1030_;
v___y_1019_ = v_zero_997_;
goto v___jp_1015_;
}
}
else
{
v___y_1006_ = v_children_1027_;
goto v___jp_1005_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object* v_b_1035_, lean_object* v_n_1036_, size_t v_sz_1037_, size_t v_i_1038_, lean_object* v_bs_1039_){
_start:
{
uint8_t v___x_1040_; 
v___x_1040_ = lean_usize_dec_lt(v_i_1038_, v_sz_1037_);
if (v___x_1040_ == 0)
{
return v_bs_1039_;
}
else
{
lean_object* v_v_1041_; lean_object* v___x_1042_; lean_object* v_bs_x27_1043_; lean_object* v___x_1044_; size_t v___x_1045_; size_t v___x_1046_; lean_object* v___x_1047_; 
v_v_1041_ = lean_array_uget(v_bs_1039_, v_i_1038_);
v___x_1042_ = lean_unsigned_to_nat(0u);
v_bs_x27_1043_ = lean_array_uset(v_bs_1039_, v_i_1038_, v___x_1042_);
v___x_1044_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1035_, v_v_1041_, v_n_1036_);
v___x_1045_ = ((size_t)1ULL);
v___x_1046_ = lean_usize_add(v_i_1038_, v___x_1045_);
v___x_1047_ = lean_array_uset(v_bs_x27_1043_, v_i_1038_, v___x_1044_);
v_i_1038_ = v___x_1046_;
v_bs_1039_ = v___x_1047_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object* v_b_1049_, lean_object* v_n_1050_, lean_object* v_sz_1051_, lean_object* v_i_1052_, lean_object* v_bs_1053_){
_start:
{
size_t v_sz_boxed_1054_; size_t v_i_boxed_1055_; lean_object* v_res_1056_; 
v_sz_boxed_1054_ = lean_unbox_usize(v_sz_1051_);
lean_dec(v_sz_1051_);
v_i_boxed_1055_ = lean_unbox_usize(v_i_1052_);
lean_dec(v_i_1052_);
v_res_1056_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1049_, v_n_1050_, v_sz_boxed_1054_, v_i_boxed_1055_, v_bs_1053_);
lean_dec(v_n_1050_);
lean_dec_ref(v_b_1049_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object* v_b_1057_, lean_object* v_key_1058_, lean_object* v_x_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1057_, v_key_1058_, v_x_1059_);
lean_dec(v_x_1059_);
lean_dec_ref(v_b_1057_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object* v_00_u03b1_1061_, lean_object* v_b_1062_, lean_object* v_key_1063_, lean_object* v_x_1064_){
_start:
{
lean_object* v___x_1065_; 
v___x_1065_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1062_, v_key_1063_, v_x_1064_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object* v_00_u03b1_1066_, lean_object* v_b_1067_, lean_object* v_key_1068_, lean_object* v_x_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(v_00_u03b1_1066_, v_b_1067_, v_key_1068_, v_x_1069_);
lean_dec(v_x_1069_);
lean_dec_ref(v_b_1067_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object* v_00_u03b2_1071_, lean_object* v_m_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v___x_1074_; 
v___x_1074_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_1072_, v_a_1073_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object* v_00_u03b2_1075_, lean_object* v_m_1076_, lean_object* v_a_1077_){
_start:
{
lean_object* v_res_1078_; 
v_res_1078_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(v_00_u03b2_1075_, v_m_1076_, v_a_1077_);
lean_dec(v_a_1077_);
lean_dec_ref(v_m_1076_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object* v_00_u03b1_1079_, lean_object* v_b_1080_, lean_object* v_n_1081_, size_t v_sz_1082_, size_t v_i_1083_, lean_object* v_bs_1084_){
_start:
{
lean_object* v___x_1085_; 
v___x_1085_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1080_, v_n_1081_, v_sz_1082_, v_i_1083_, v_bs_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object* v_00_u03b1_1086_, lean_object* v_b_1087_, lean_object* v_n_1088_, lean_object* v_sz_1089_, lean_object* v_i_1090_, lean_object* v_bs_1091_){
_start:
{
size_t v_sz_boxed_1092_; size_t v_i_boxed_1093_; lean_object* v_res_1094_; 
v_sz_boxed_1092_ = lean_unbox_usize(v_sz_1089_);
lean_dec(v_sz_1089_);
v_i_boxed_1093_ = lean_unbox_usize(v_i_1090_);
lean_dec(v_i_1090_);
v_res_1094_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(v_00_u03b1_1086_, v_b_1087_, v_n_1088_, v_sz_boxed_1092_, v_i_boxed_1093_, v_bs_1091_);
lean_dec(v_n_1088_);
lean_dec_ref(v_b_1087_);
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object* v_00_u03b1_1095_, lean_object* v_n_1096_, lean_object* v_as_1097_, lean_object* v_lo_1098_, lean_object* v_hi_1099_, lean_object* v_w_1100_, lean_object* v_hlo_1101_, lean_object* v_hhi_1102_){
_start:
{
lean_object* v___x_1103_; 
v___x_1103_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1096_, v_as_1097_, v_lo_1098_, v_hi_1099_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object* v_00_u03b1_1104_, lean_object* v_n_1105_, lean_object* v_as_1106_, lean_object* v_lo_1107_, lean_object* v_hi_1108_, lean_object* v_w_1109_, lean_object* v_hlo_1110_, lean_object* v_hhi_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(v_00_u03b1_1104_, v_n_1105_, v_as_1106_, v_lo_1107_, v_hi_1108_, v_w_1109_, v_hlo_1110_, v_hhi_1111_);
lean_dec(v_hi_1108_);
lean_dec(v_n_1105_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object* v_00_u03b2_1113_, lean_object* v_a_1114_, lean_object* v_x_1115_){
_start:
{
lean_object* v___x_1116_; 
v___x_1116_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_1114_, v_x_1115_);
return v___x_1116_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1117_, lean_object* v_a_1118_, lean_object* v_x_1119_){
_start:
{
lean_object* v_res_1120_; 
v_res_1120_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(v_00_u03b2_1117_, v_a_1118_, v_x_1119_);
lean_dec(v_x_1119_);
lean_dec(v_a_1118_);
return v_res_1120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(lean_object* v_00_u03b1_1121_, lean_object* v_n_1122_, lean_object* v_lo_1123_, lean_object* v_hi_1124_, lean_object* v_hhi_1125_, lean_object* v_pivot_1126_, lean_object* v_as_1127_, lean_object* v_i_1128_, lean_object* v_k_1129_, lean_object* v_ilo_1130_, lean_object* v_ik_1131_, lean_object* v_w_1132_){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1124_, v_pivot_1126_, v_as_1127_, v_i_1128_, v_k_1129_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_n_1135_, lean_object* v_lo_1136_, lean_object* v_hi_1137_, lean_object* v_hhi_1138_, lean_object* v_pivot_1139_, lean_object* v_as_1140_, lean_object* v_i_1141_, lean_object* v_k_1142_, lean_object* v_ilo_1143_, lean_object* v_ik_1144_, lean_object* v_w_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(v_00_u03b1_1134_, v_n_1135_, v_lo_1136_, v_hi_1137_, v_hhi_1138_, v_pivot_1139_, v_as_1140_, v_i_1141_, v_k_1142_, v_ilo_1143_, v_ik_1144_, v_w_1145_);
lean_dec_ref(v_pivot_1139_);
lean_dec(v_hi_1137_);
lean_dec(v_lo_1136_);
lean_dec(v_n_1135_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object* v_as_1147_, size_t v_i_1148_, size_t v_stop_1149_, lean_object* v_b_1150_){
_start:
{
lean_object* v___y_1152_; uint8_t v___x_1156_; 
v___x_1156_ = lean_usize_dec_eq(v_i_1148_, v_stop_1149_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; lean_object* v___x_1158_; uint8_t v___x_1159_; 
v___x_1157_ = lean_array_uget_borrowed(v_as_1147_, v_i_1148_);
v___x_1158_ = l_Lean_Name_getNumParts(v___x_1157_);
v___x_1159_ = lean_nat_dec_le(v_b_1150_, v___x_1158_);
if (v___x_1159_ == 0)
{
lean_dec(v___x_1158_);
v___y_1152_ = v_b_1150_;
goto v___jp_1151_;
}
else
{
lean_dec(v_b_1150_);
v___y_1152_ = v___x_1158_;
goto v___jp_1151_;
}
}
else
{
return v_b_1150_;
}
v___jp_1151_:
{
size_t v___x_1153_; size_t v___x_1154_; 
v___x_1153_ = ((size_t)1ULL);
v___x_1154_ = lean_usize_add(v_i_1148_, v___x_1153_);
v_i_1148_ = v___x_1154_;
v_b_1150_ = v___y_1152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object* v_as_1160_, lean_object* v_i_1161_, lean_object* v_stop_1162_, lean_object* v_b_1163_){
_start:
{
size_t v_i_boxed_1164_; size_t v_stop_boxed_1165_; lean_object* v_res_1166_; 
v_i_boxed_1164_ = lean_unbox_usize(v_i_1161_);
lean_dec(v_i_1161_);
v_stop_boxed_1165_ = lean_unbox_usize(v_stop_1162_);
lean_dec(v_stop_1162_);
v_res_1166_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_as_1160_, v_i_boxed_1164_, v_stop_boxed_1165_, v_b_1163_);
lean_dec_ref(v_as_1160_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object* v_names_1167_){
_start:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; uint8_t v___x_1170_; 
v___x_1168_ = lean_unsigned_to_nat(0u);
v___x_1169_ = lean_array_get_size(v_names_1167_);
v___x_1170_ = lean_nat_dec_lt(v___x_1168_, v___x_1169_);
if (v___x_1170_ == 0)
{
return v___x_1168_;
}
else
{
size_t v___x_1171_; size_t v___x_1172_; lean_object* v___x_1173_; 
v___x_1171_ = ((size_t)0ULL);
v___x_1172_ = lean_usize_of_nat(v___x_1169_);
v___x_1173_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_names_1167_, v___x_1171_, v___x_1172_, v___x_1168_);
return v___x_1173_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object* v_names_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1174_);
lean_dec_ref(v_names_1174_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object* v_a_1176_, lean_object* v_b_1177_, lean_object* v_x_1178_){
_start:
{
if (lean_obj_tag(v_x_1178_) == 0)
{
lean_dec(v_b_1177_);
lean_dec(v_a_1176_);
return v_x_1178_;
}
else
{
lean_object* v_key_1179_; lean_object* v_value_1180_; lean_object* v_tail_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1193_; 
v_key_1179_ = lean_ctor_get(v_x_1178_, 0);
v_value_1180_ = lean_ctor_get(v_x_1178_, 1);
v_tail_1181_ = lean_ctor_get(v_x_1178_, 2);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_x_1178_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1183_ = v_x_1178_;
v_isShared_1184_ = v_isSharedCheck_1193_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_tail_1181_);
lean_inc(v_value_1180_);
lean_inc(v_key_1179_);
lean_dec(v_x_1178_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1193_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
uint8_t v___x_1185_; 
v___x_1185_ = lean_name_eq(v_key_1179_, v_a_1176_);
if (v___x_1185_ == 0)
{
lean_object* v___x_1186_; lean_object* v___x_1188_; 
v___x_1186_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1176_, v_b_1177_, v_tail_1181_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 2, v___x_1186_);
v___x_1188_ = v___x_1183_;
goto v_reusejp_1187_;
}
else
{
lean_object* v_reuseFailAlloc_1189_; 
v_reuseFailAlloc_1189_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1189_, 0, v_key_1179_);
lean_ctor_set(v_reuseFailAlloc_1189_, 1, v_value_1180_);
lean_ctor_set(v_reuseFailAlloc_1189_, 2, v___x_1186_);
v___x_1188_ = v_reuseFailAlloc_1189_;
goto v_reusejp_1187_;
}
v_reusejp_1187_:
{
return v___x_1188_;
}
}
else
{
lean_object* v___x_1191_; 
lean_dec(v_value_1180_);
lean_dec(v_key_1179_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 1, v_b_1177_);
lean_ctor_set(v___x_1183_, 0, v_a_1176_);
v___x_1191_ = v___x_1183_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_a_1176_);
lean_ctor_set(v_reuseFailAlloc_1192_, 1, v_b_1177_);
lean_ctor_set(v_reuseFailAlloc_1192_, 2, v_tail_1181_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
return v___x_1191_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object* v_m_1194_, lean_object* v_a_1195_, lean_object* v_b_1196_){
_start:
{
lean_object* v_size_1197_; lean_object* v_buckets_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1244_; 
v_size_1197_ = lean_ctor_get(v_m_1194_, 0);
v_buckets_1198_ = lean_ctor_get(v_m_1194_, 1);
v_isSharedCheck_1244_ = !lean_is_exclusive(v_m_1194_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1200_ = v_m_1194_;
v_isShared_1201_ = v_isSharedCheck_1244_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_buckets_1198_);
lean_inc(v_size_1197_);
lean_dec(v_m_1194_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1244_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1202_; uint64_t v___y_1204_; 
v___x_1202_ = lean_array_get_size(v_buckets_1198_);
if (lean_obj_tag(v_a_1195_) == 0)
{
uint64_t v___x_1242_; 
v___x_1242_ = 1723ULL;
v___y_1204_ = v___x_1242_;
goto v___jp_1203_;
}
else
{
uint64_t v_hash_1243_; 
v_hash_1243_ = lean_ctor_get_uint64(v_a_1195_, sizeof(void*)*2);
v___y_1204_ = v_hash_1243_;
goto v___jp_1203_;
}
v___jp_1203_:
{
uint64_t v___x_1205_; uint64_t v___x_1206_; uint64_t v_fold_1207_; uint64_t v___x_1208_; uint64_t v___x_1209_; uint64_t v___x_1210_; size_t v___x_1211_; size_t v___x_1212_; size_t v___x_1213_; size_t v___x_1214_; size_t v___x_1215_; lean_object* v_bkt_1216_; uint8_t v___x_1217_; 
v___x_1205_ = 32ULL;
v___x_1206_ = lean_uint64_shift_right(v___y_1204_, v___x_1205_);
v_fold_1207_ = lean_uint64_xor(v___y_1204_, v___x_1206_);
v___x_1208_ = 16ULL;
v___x_1209_ = lean_uint64_shift_right(v_fold_1207_, v___x_1208_);
v___x_1210_ = lean_uint64_xor(v_fold_1207_, v___x_1209_);
v___x_1211_ = lean_uint64_to_usize(v___x_1210_);
v___x_1212_ = lean_usize_of_nat(v___x_1202_);
v___x_1213_ = ((size_t)1ULL);
v___x_1214_ = lean_usize_sub(v___x_1212_, v___x_1213_);
v___x_1215_ = lean_usize_land(v___x_1211_, v___x_1214_);
v_bkt_1216_ = lean_array_uget_borrowed(v_buckets_1198_, v___x_1215_);
v___x_1217_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_1195_, v_bkt_1216_);
if (v___x_1217_ == 0)
{
lean_object* v___x_1218_; lean_object* v_size_x27_1219_; lean_object* v___x_1220_; lean_object* v_buckets_x27_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1218_ = lean_unsigned_to_nat(1u);
v_size_x27_1219_ = lean_nat_add(v_size_1197_, v___x_1218_);
lean_dec(v_size_1197_);
lean_inc(v_bkt_1216_);
v___x_1220_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1220_, 0, v_a_1195_);
lean_ctor_set(v___x_1220_, 1, v_b_1196_);
lean_ctor_set(v___x_1220_, 2, v_bkt_1216_);
v_buckets_x27_1221_ = lean_array_uset(v_buckets_1198_, v___x_1215_, v___x_1220_);
v___x_1222_ = lean_unsigned_to_nat(4u);
v___x_1223_ = lean_nat_mul(v_size_x27_1219_, v___x_1222_);
v___x_1224_ = lean_unsigned_to_nat(3u);
v___x_1225_ = lean_nat_div(v___x_1223_, v___x_1224_);
lean_dec(v___x_1223_);
v___x_1226_ = lean_array_get_size(v_buckets_x27_1221_);
v___x_1227_ = lean_nat_dec_le(v___x_1225_, v___x_1226_);
lean_dec(v___x_1225_);
if (v___x_1227_ == 0)
{
lean_object* v_val_1228_; lean_object* v___x_1230_; 
v_val_1228_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_1221_);
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 1, v_val_1228_);
lean_ctor_set(v___x_1200_, 0, v_size_x27_1219_);
v___x_1230_ = v___x_1200_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v_size_x27_1219_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v_val_1228_);
v___x_1230_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
return v___x_1230_;
}
}
else
{
lean_object* v___x_1233_; 
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 1, v_buckets_x27_1221_);
lean_ctor_set(v___x_1200_, 0, v_size_x27_1219_);
v___x_1233_ = v___x_1200_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_size_x27_1219_);
lean_ctor_set(v_reuseFailAlloc_1234_, 1, v_buckets_x27_1221_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
else
{
lean_object* v___x_1235_; lean_object* v_buckets_x27_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1240_; 
lean_inc(v_bkt_1216_);
v___x_1235_ = lean_box(0);
v_buckets_x27_1236_ = lean_array_uset(v_buckets_1198_, v___x_1215_, v___x_1235_);
v___x_1237_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1195_, v_b_1196_, v_bkt_1216_);
v___x_1238_ = lean_array_uset(v_buckets_x27_1236_, v___x_1215_, v___x_1237_);
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 1, v___x_1238_);
v___x_1240_ = v___x_1200_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_size_1197_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v___x_1238_);
v___x_1240_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
return v___x_1240_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object* v_names_1245_, lean_object* v_vals_1246_, lean_object* v_i_1247_, lean_object* v_b_1248_){
_start:
{
lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___x_1249_ = lean_array_get_size(v_names_1245_);
v___x_1250_ = lean_nat_dec_lt(v_i_1247_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_dec(v_i_1247_);
return v_b_1248_;
}
else
{
lean_object* v___x_1251_; uint8_t v___x_1252_; 
v___x_1251_ = lean_array_get_size(v_vals_1246_);
v___x_1252_ = lean_nat_dec_lt(v_i_1247_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_dec(v_i_1247_);
return v_b_1248_;
}
else
{
lean_object* v_values_1253_; lean_object* v_seen_1254_; lean_object* v_children_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1269_; 
v_values_1253_ = lean_ctor_get(v_b_1248_, 0);
v_seen_1254_ = lean_ctor_get(v_b_1248_, 1);
v_children_1255_ = lean_ctor_get(v_b_1248_, 2);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_b_1248_);
if (v_isSharedCheck_1269_ == 0)
{
v___x_1257_ = v_b_1248_;
v_isShared_1258_ = v_isSharedCheck_1269_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_children_1255_);
lean_inc(v_seen_1254_);
lean_inc(v_values_1253_);
lean_dec(v_b_1248_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1269_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v_b_1263_; 
v___x_1259_ = lean_array_fget_borrowed(v_names_1245_, v_i_1247_);
v___x_1260_ = lean_array_fget_borrowed(v_vals_1246_, v_i_1247_);
lean_inc(v___x_1260_);
lean_inc(v___x_1259_);
v___x_1261_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1253_, v___x_1259_, v___x_1260_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 0, v___x_1261_);
v_b_1263_ = v___x_1257_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v___x_1261_);
lean_ctor_set(v_reuseFailAlloc_1268_, 1, v_seen_1254_);
lean_ctor_set(v_reuseFailAlloc_1268_, 2, v_children_1255_);
v_b_1263_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1264_ = lean_unsigned_to_nat(1u);
v___x_1265_ = lean_nat_add(v_i_1247_, v___x_1264_);
lean_dec(v_i_1247_);
lean_inc(v___x_1259_);
v___x_1266_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_1263_, v___x_1259_);
v_i_1247_ = v___x_1265_;
v_b_1248_ = v___x_1266_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object* v_names_1270_, lean_object* v_vals_1271_, lean_object* v_i_1272_, lean_object* v_b_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1270_, v_vals_1271_, v_i_1272_, v_b_1273_);
lean_dec_ref(v_vals_1271_);
lean_dec_ref(v_names_1270_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object* v_00_u03b1_1275_, lean_object* v_names_1276_, lean_object* v_vals_1277_, lean_object* v_i_1278_, lean_object* v_b_1279_){
_start:
{
lean_object* v___x_1280_; 
v___x_1280_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1276_, v_vals_1277_, v_i_1278_, v_b_1279_);
return v___x_1280_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object* v_00_u03b1_1281_, lean_object* v_names_1282_, lean_object* v_vals_1283_, lean_object* v_i_1284_, lean_object* v_b_1285_){
_start:
{
lean_object* v_res_1286_; 
v_res_1286_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(v_00_u03b1_1281_, v_names_1282_, v_vals_1283_, v_i_1284_, v_b_1285_);
lean_dec_ref(v_vals_1283_);
lean_dec_ref(v_names_1282_);
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object* v_00_u03b2_1287_, lean_object* v_m_1288_, lean_object* v_a_1289_, lean_object* v_b_1290_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_m_1288_, v_a_1289_, v_b_1290_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object* v_00_u03b2_1292_, lean_object* v_a_1293_, lean_object* v_b_1294_, lean_object* v_x_1295_){
_start:
{
lean_object* v___x_1296_; 
v___x_1296_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1293_, v_b_1294_, v_x_1295_);
return v___x_1296_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0(void){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1297_ = lean_box(0);
v___x_1298_ = lean_unsigned_to_nat(16u);
v___x_1299_ = lean_mk_array(v___x_1298_, v___x_1297_);
return v___x_1299_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1(void){
_start:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1300_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__0, &l_Lean_ConstTrie_ofArrays___redArg___closed__0_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0);
v___x_1301_ = lean_unsigned_to_nat(0u);
v___x_1302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1301_);
lean_ctor_set(v___x_1302_, 1, v___x_1300_);
return v___x_1302_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2(void){
_start:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; 
v___x_1303_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v___x_1304_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1303_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
lean_ctor_set(v___x_1304_, 2, v___x_1303_);
return v___x_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object* v_names_1305_, lean_object* v_vals_1306_){
_start:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1307_ = lean_unsigned_to_nat(0u);
v___x_1308_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__2, &l_Lean_ConstTrie_ofArrays___redArg___closed__2_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2);
v___x_1309_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1305_, v_vals_1306_, v___x_1307_, v___x_1308_);
v___x_1310_ = lean_box(0);
v___x_1311_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1305_);
v___x_1312_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1309_, v___x_1310_, v___x_1311_);
lean_dec(v___x_1311_);
lean_dec_ref(v___x_1309_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object* v_names_1313_, lean_object* v_vals_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1313_, v_vals_1314_);
lean_dec_ref(v_vals_1314_);
lean_dec_ref(v_names_1313_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object* v_00_u03b1_1316_, lean_object* v_names_1317_, lean_object* v_vals_1318_){
_start:
{
lean_object* v___x_1319_; 
v___x_1319_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1317_, v_vals_1318_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object* v_00_u03b1_1320_, lean_object* v_names_1321_, lean_object* v_vals_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_Lean_ConstTrie_ofArrays(v_00_u03b1_1320_, v_names_1321_, v_vals_1322_);
lean_dec_ref(v_vals_1322_);
lean_dec_ref(v_names_1321_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object* v_as_1324_, size_t v_sz_1325_, size_t v_i_1326_, lean_object* v_b_1327_){
_start:
{
uint8_t v___x_1328_; 
v___x_1328_ = lean_usize_dec_lt(v_i_1326_, v_sz_1325_);
if (v___x_1328_ == 0)
{
return v_b_1327_;
}
else
{
lean_object* v_values_1329_; lean_object* v_seen_1330_; lean_object* v_children_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1345_; 
v_values_1329_ = lean_ctor_get(v_b_1327_, 0);
v_seen_1330_ = lean_ctor_get(v_b_1327_, 1);
v_children_1331_ = lean_ctor_get(v_b_1327_, 2);
v_isSharedCheck_1345_ = !lean_is_exclusive(v_b_1327_);
if (v_isSharedCheck_1345_ == 0)
{
v___x_1333_ = v_b_1327_;
v_isShared_1334_ = v_isSharedCheck_1345_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_children_1331_);
lean_inc(v_seen_1330_);
lean_inc(v_values_1329_);
lean_dec(v_b_1327_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1345_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v_a_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1339_; 
v_a_1335_ = lean_array_uget_borrowed(v_as_1324_, v_i_1326_);
v___x_1336_ = lean_box(0);
lean_inc(v_a_1335_);
v___x_1337_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1329_, v_a_1335_, v___x_1336_);
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 0, v___x_1337_);
v___x_1339_ = v___x_1333_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1337_);
lean_ctor_set(v_reuseFailAlloc_1344_, 1, v_seen_1330_);
lean_ctor_set(v_reuseFailAlloc_1344_, 2, v_children_1331_);
v___x_1339_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
lean_object* v___x_1340_; size_t v___x_1341_; size_t v___x_1342_; 
lean_inc(v_a_1335_);
v___x_1340_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v___x_1339_, v_a_1335_);
v___x_1341_ = ((size_t)1ULL);
v___x_1342_ = lean_usize_add(v_i_1326_, v___x_1341_);
v_i_1326_ = v___x_1342_;
v_b_1327_ = v___x_1340_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object* v_as_1346_, lean_object* v_sz_1347_, lean_object* v_i_1348_, lean_object* v_b_1349_){
_start:
{
size_t v_sz_boxed_1350_; size_t v_i_boxed_1351_; lean_object* v_res_1352_; 
v_sz_boxed_1350_ = lean_unbox_usize(v_sz_1347_);
lean_dec(v_sz_1347_);
v_i_boxed_1351_ = lean_unbox_usize(v_i_1348_);
lean_dec(v_i_1348_);
v_res_1352_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_as_1346_, v_sz_boxed_1350_, v_i_boxed_1351_, v_b_1349_);
lean_dec_ref(v_as_1346_);
return v_res_1352_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofNames___closed__0(void){
_start:
{
lean_object* v___x_1353_; lean_object* v_b_1354_; 
v___x_1353_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v_b_1354_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_b_1354_, 0, v___x_1353_);
lean_ctor_set(v_b_1354_, 1, v___x_1353_);
lean_ctor_set(v_b_1354_, 2, v___x_1353_);
return v_b_1354_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object* v_names_1355_){
_start:
{
lean_object* v_b_1356_; size_t v_sz_1357_; size_t v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v_b_1356_ = lean_obj_once(&l_Lean_ConstTrie_ofNames___closed__0, &l_Lean_ConstTrie_ofNames___closed__0_once, _init_l_Lean_ConstTrie_ofNames___closed__0);
v_sz_1357_ = lean_array_size(v_names_1355_);
v___x_1358_ = ((size_t)0ULL);
v___x_1359_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_names_1355_, v_sz_1357_, v___x_1358_, v_b_1356_);
v___x_1360_ = lean_box(0);
v___x_1361_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1355_);
v___x_1362_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1359_, v___x_1360_, v___x_1361_);
lean_dec(v___x_1361_);
lean_dec_ref(v___x_1359_);
return v___x_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object* v_names_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l_Lean_ConstTrie_ofNames(v_names_1363_);
lean_dec_ref(v_names_1363_);
return v_res_1364_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl(void){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = lean_box(0);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object* v_a_00___x40___internal___hyg_1367_){
_start:
{
lean_object* v_res_1368_; 
v_res_1368_ = lean_imported_consts_cache_new();
return v_res_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object* v_x_1369_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = lean_obj_tag_nat(v_x_1369_);
return v___x_1370_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object* v_x_1371_){
_start:
{
lean_object* v_res_1372_; 
v_res_1372_ = l_Lean_ImportedTree_ctorIdx___impl___redArg(v_x_1371_);
lean_dec_ref(v_x_1371_);
return v_res_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object* v_00_u03b1_1373_, lean_object* v_x_1374_){
_start:
{
lean_object* v___x_1375_; 
v___x_1375_ = lean_obj_tag_nat(v_x_1374_);
return v___x_1375_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object* v_00_u03b1_1376_, lean_object* v_x_1377_){
_start:
{
lean_object* v_res_1378_; 
v_res_1378_ = l_Lean_ImportedTree_ctorIdx___impl(v_00_u03b1_1376_, v_x_1377_);
lean_dec_ref(v_x_1377_);
return v_res_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object* v_t_1379_, lean_object* v_k_1380_){
_start:
{
if (lean_obj_tag(v_t_1379_) == 0)
{
lean_object* v_modIdx_1381_; lean_object* v_tree_1382_; lean_object* v___x_1383_; 
v_modIdx_1381_ = lean_ctor_get(v_t_1379_, 0);
lean_inc(v_modIdx_1381_);
v_tree_1382_ = lean_ctor_get(v_t_1379_, 1);
lean_inc_ref(v_tree_1382_);
lean_dec_ref_known(v_t_1379_, 2);
v___x_1383_ = lean_apply_2(v_k_1380_, v_modIdx_1381_, v_tree_1382_);
return v___x_1383_;
}
else
{
lean_object* v_key_1384_; lean_object* v_entry_x3f_1385_; lean_object* v_children_1386_; lean_object* v___x_1387_; 
v_key_1384_ = lean_ctor_get(v_t_1379_, 0);
lean_inc(v_key_1384_);
v_entry_x3f_1385_ = lean_ctor_get(v_t_1379_, 1);
lean_inc(v_entry_x3f_1385_);
v_children_1386_ = lean_ctor_get(v_t_1379_, 2);
lean_inc_ref(v_children_1386_);
lean_dec_ref(v_t_1379_);
v___x_1387_ = lean_apply_3(v_k_1380_, v_key_1384_, v_entry_x3f_1385_, v_children_1386_);
return v___x_1387_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object* v_00_u03b1_1388_, lean_object* v_motive__1_1389_, lean_object* v_ctorIdx_1390_, lean_object* v_t_1391_, lean_object* v_h_1392_, lean_object* v_k_1393_){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1391_, v_k_1393_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object* v_00_u03b1_1395_, lean_object* v_motive__1_1396_, lean_object* v_ctorIdx_1397_, lean_object* v_t_1398_, lean_object* v_h_1399_, lean_object* v_k_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Lean_ImportedTree_ctorElim(v_00_u03b1_1395_, v_motive__1_1396_, v_ctorIdx_1397_, v_t_1398_, v_h_1399_, v_k_1400_);
lean_dec(v_ctorIdx_1397_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object* v_t_1402_, lean_object* v_mod_1403_){
_start:
{
lean_object* v___x_1404_; 
v___x_1404_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1402_, v_mod_1403_);
return v___x_1404_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object* v_00_u03b1_1405_, lean_object* v_motive__1_1406_, lean_object* v_t_1407_, lean_object* v_h_1408_, lean_object* v_mod_1409_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1407_, v_mod_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object* v_t_1411_, lean_object* v_merged_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1411_, v_merged_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object* v_00_u03b1_1414_, lean_object* v_motive__1_1415_, lean_object* v_t_1416_, lean_object* v_h_1417_, lean_object* v_merged_1418_){
_start:
{
lean_object* v___x_1419_; 
v___x_1419_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1416_, v_merged_1418_);
return v___x_1419_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object* v_t_1420_, lean_object* v_lazy_1421_){
_start:
{
lean_object* v___x_1422_; 
v___x_1422_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1420_, v_lazy_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object* v_00_u03b1_1423_, lean_object* v_motive__1_1424_, lean_object* v_t_1425_, lean_object* v_h_1426_, lean_object* v_lazy_1427_){
_start:
{
lean_object* v___x_1428_; 
v___x_1428_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1425_, v_lazy_1427_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg(){
_start:
{
lean_object* v___x_1436_; 
v___x_1436_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__1));
return v___x_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object* v___dummy_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_Lean_instInhabitedImportedTree___redArg();
return v_res_1438_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedTree___closed__0(void){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = l_Lean_instInhabitedImportedTree___redArg();
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object* v_00_u03b1_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg(){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object* v___dummy_1451_){
_start:
{
lean_object* v_res_1452_; 
v_res_1452_ = l_Lean_instInhabitedImportedConsts___redArg();
return v_res_1452_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedConsts___closed__0(void){
_start:
{
lean_object* v___x_1453_; 
v___x_1453_ = l_Lean_instInhabitedImportedConsts___redArg();
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object* v_00_u03b1_1454_){
_start:
{
lean_object* v___x_1455_; 
v___x_1455_ = lean_obj_once(&l_Lean_instInhabitedImportedConsts___closed__0, &l_Lean_instInhabitedImportedConsts___closed__0_once, _init_l_Lean_instInhabitedImportedConsts___closed__0);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object* v_x_1456_){
_start:
{
if (lean_obj_tag(v_x_1456_) == 0)
{
lean_object* v_tree_1457_; lean_object* v_key_1458_; 
v_tree_1457_ = lean_ctor_get(v_x_1456_, 1);
v_key_1458_ = lean_ctor_get(v_tree_1457_, 0);
lean_inc(v_key_1458_);
return v_key_1458_;
}
else
{
lean_object* v_key_1459_; 
v_key_1459_ = lean_ctor_get(v_x_1456_, 0);
lean_inc(v_key_1459_);
return v_key_1459_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object* v_x_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1460_);
lean_dec_ref(v_x_1460_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object* v_00_u03b1_1462_, lean_object* v_x_1463_){
_start:
{
lean_object* v___x_1464_; 
v___x_1464_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1463_);
return v___x_1464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object* v_00_u03b1_1465_, lean_object* v_x_1466_){
_start:
{
lean_object* v_res_1467_; 
v_res_1467_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(v_00_u03b1_1465_, v_x_1466_);
lean_dec_ref(v_x_1466_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object* v_cs_1468_, uint64_t v_h_1469_, lean_object* v_lo_1470_, lean_object* v_hi_1471_){
_start:
{
uint8_t v___x_1472_; 
v___x_1472_ = lean_nat_dec_lt(v_lo_1470_, v_hi_1471_);
if (v___x_1472_ == 0)
{
lean_dec(v_hi_1471_);
return v_lo_1470_;
}
else
{
lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v_mid_1476_; uint64_t v___y_1478_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1473_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1474_ = lean_nat_add(v_lo_1470_, v_hi_1471_);
v___x_1475_ = lean_unsigned_to_nat(1u);
v_mid_1476_ = lean_nat_shiftr(v___x_1474_, v___x_1475_);
lean_dec(v___x_1474_);
v___x_1483_ = lean_array_get_borrowed(v___x_1473_, v_cs_1468_, v_mid_1476_);
v___x_1484_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1483_);
if (lean_obj_tag(v___x_1484_) == 0)
{
uint64_t v___x_1485_; 
v___x_1485_ = 1723ULL;
v___y_1478_ = v___x_1485_;
goto v___jp_1477_;
}
else
{
uint64_t v_hash_1486_; 
v_hash_1486_ = lean_ctor_get_uint64(v___x_1484_, sizeof(void*)*2);
lean_dec(v___x_1484_);
v___y_1478_ = v_hash_1486_;
goto v___jp_1477_;
}
v___jp_1477_:
{
uint8_t v___x_1479_; 
v___x_1479_ = lean_uint64_dec_lt(v___y_1478_, v_h_1469_);
if (v___x_1479_ == 0)
{
lean_dec(v_hi_1471_);
v_hi_1471_ = v_mid_1476_;
goto _start;
}
else
{
lean_object* v___x_1481_; 
lean_dec(v_lo_1470_);
v___x_1481_ = lean_nat_add(v_mid_1476_, v___x_1475_);
lean_dec(v_mid_1476_);
v_lo_1470_ = v___x_1481_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_1487_, lean_object* v_h_1488_, lean_object* v_lo_1489_, lean_object* v_hi_1490_){
_start:
{
uint64_t v_h_boxed_1491_; lean_object* v_res_1492_; 
v_h_boxed_1491_ = lean_unbox_uint64(v_h_1488_);
lean_dec_ref(v_h_1488_);
v_res_1492_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1487_, v_h_boxed_1491_, v_lo_1489_, v_hi_1490_);
lean_dec_ref(v_cs_1487_);
return v_res_1492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object* v_cs_1493_, lean_object* v_k_1494_, uint64_t v_h_1495_, lean_object* v_j_1496_){
_start:
{
uint8_t v___y_1502_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
v___x_1504_ = lean_array_get_size(v_cs_1493_);
v___x_1505_ = lean_nat_dec_lt(v_j_1496_, v___x_1504_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; 
lean_dec(v_j_1496_);
v___x_1506_ = lean_box(0);
return v___x_1506_;
}
else
{
lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v_c_1509_; uint64_t v___y_1511_; 
v___x_1507_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1508_ = lean_array_get_borrowed(v___x_1507_, v_cs_1493_, v_j_1496_);
v_c_1509_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1508_);
if (lean_obj_tag(v_c_1509_) == 0)
{
uint64_t v___x_1521_; 
v___x_1521_ = 1723ULL;
v___y_1511_ = v___x_1521_;
goto v___jp_1510_;
}
else
{
uint64_t v_hash_1522_; 
v_hash_1522_ = lean_ctor_get_uint64(v_c_1509_, sizeof(void*)*2);
v___y_1511_ = v_hash_1522_;
goto v___jp_1510_;
}
v___jp_1510_:
{
uint8_t v___x_1512_; 
v___x_1512_ = lean_uint64_dec_eq(v___y_1511_, v_h_1495_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; 
lean_dec(v_c_1509_);
lean_dec(v_j_1496_);
v___x_1513_ = lean_box(0);
return v___x_1513_;
}
else
{
switch(lean_obj_tag(v_c_1509_))
{
case 0:
{
if (lean_obj_tag(v_k_1494_) == 0)
{
lean_object* v___x_1514_; 
v___x_1514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1514_, 0, v_j_1496_);
return v___x_1514_;
}
else
{
goto v___jp_1497_;
}
}
case 1:
{
if (lean_obj_tag(v_k_1494_) == 1)
{
lean_object* v_str_1515_; lean_object* v_str_1516_; uint8_t v___x_1517_; 
v_str_1515_ = lean_ctor_get(v_c_1509_, 1);
lean_inc_ref(v_str_1515_);
lean_dec_ref_known(v_c_1509_, 2);
v_str_1516_ = lean_ctor_get(v_k_1494_, 1);
v___x_1517_ = lean_string_dec_eq(v_str_1515_, v_str_1516_);
lean_dec_ref(v_str_1515_);
v___y_1502_ = v___x_1517_;
goto v___jp_1501_;
}
else
{
lean_dec_ref_known(v_c_1509_, 2);
goto v___jp_1497_;
}
}
default: 
{
if (lean_obj_tag(v_k_1494_) == 2)
{
lean_object* v_i_1518_; lean_object* v_i_1519_; uint8_t v___x_1520_; 
v_i_1518_ = lean_ctor_get(v_c_1509_, 1);
lean_inc(v_i_1518_);
lean_dec_ref_known(v_c_1509_, 2);
v_i_1519_ = lean_ctor_get(v_k_1494_, 1);
v___x_1520_ = lean_nat_dec_eq(v_i_1518_, v_i_1519_);
lean_dec(v_i_1518_);
v___y_1502_ = v___x_1520_;
goto v___jp_1501_;
}
else
{
lean_dec_ref_known(v_c_1509_, 2);
goto v___jp_1497_;
}
}
}
}
}
}
v___jp_1497_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1498_ = lean_unsigned_to_nat(1u);
v___x_1499_ = lean_nat_add(v_j_1496_, v___x_1498_);
lean_dec(v_j_1496_);
v_j_1496_ = v___x_1499_;
goto _start;
}
v___jp_1501_:
{
if (v___y_1502_ == 0)
{
goto v___jp_1497_;
}
else
{
lean_object* v___x_1503_; 
v___x_1503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1503_, 0, v_j_1496_);
return v___x_1503_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_1523_, lean_object* v_k_1524_, lean_object* v_h_1525_, lean_object* v_j_1526_){
_start:
{
uint64_t v_h_boxed_1527_; lean_object* v_res_1528_; 
v_h_boxed_1527_ = lean_unbox_uint64(v_h_1525_);
lean_dec_ref(v_h_1525_);
v_res_1528_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1523_, v_k_1524_, v_h_boxed_1527_, v_j_1526_);
lean_dec(v_k_1524_);
lean_dec_ref(v_cs_1523_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object* v_cs_1529_, lean_object* v_k_1530_){
_start:
{
uint64_t v___y_1532_; 
if (lean_obj_tag(v_k_1530_) == 0)
{
uint64_t v___x_1537_; 
v___x_1537_ = 1723ULL;
v___y_1532_ = v___x_1537_;
goto v___jp_1531_;
}
else
{
uint64_t v_hash_1538_; 
v_hash_1538_ = lean_ctor_get_uint64(v_k_1530_, sizeof(void*)*2);
v___y_1532_ = v_hash_1538_;
goto v___jp_1531_;
}
v___jp_1531_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1533_ = lean_unsigned_to_nat(0u);
v___x_1534_ = lean_array_get_size(v_cs_1529_);
v___x_1535_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1529_, v___y_1532_, v___x_1533_, v___x_1534_);
v___x_1536_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1529_, v_k_1530_, v___y_1532_, v___x_1535_);
return v___x_1536_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object* v_cs_1539_, lean_object* v_k_1540_){
_start:
{
lean_object* v_res_1541_; 
v_res_1541_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1539_, v_k_1540_);
lean_dec(v_k_1540_);
lean_dec_ref(v_cs_1539_);
return v_res_1541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object* v_x_1542_, lean_object* v_x_1543_, lean_object* v_x_1544_){
_start:
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1545_ = lean_box(0);
v___x_1546_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1542_))
{
case 0:
{
lean_object* v_tree_1547_; lean_object* v___x_1548_; 
v_tree_1547_ = lean_ctor_get(v_x_1542_, 1);
lean_inc_ref(v_tree_1547_);
lean_dec_ref_known(v_x_1542_, 2);
v___x_1548_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1547_, v_x_1543_, v_x_1544_);
lean_dec_ref(v_tree_1547_);
return v___x_1548_;
}
case 1:
{
lean_object* v_entry_x3f_1549_; lean_object* v_children_1550_; lean_object* v___x_1551_; uint8_t v___x_1552_; 
v_entry_x3f_1549_ = lean_ctor_get(v_x_1542_, 1);
lean_inc(v_entry_x3f_1549_);
v_children_1550_ = lean_ctor_get(v_x_1542_, 2);
lean_inc_ref(v_children_1550_);
lean_dec_ref_known(v_x_1542_, 3);
v___x_1551_ = lean_unsigned_to_nat(0u);
v___x_1552_ = lean_nat_dec_eq(v_x_1544_, v___x_1551_);
if (v___x_1552_ == 0)
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
lean_dec(v_entry_x3f_1549_);
v___x_1553_ = lean_unsigned_to_nat(1u);
v___x_1554_ = lean_nat_sub(v_x_1544_, v___x_1553_);
lean_dec(v_x_1544_);
v___x_1555_ = lean_array_get_borrowed(v___x_1545_, v_x_1543_, v___x_1554_);
v___x_1556_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1550_, v___x_1555_);
if (lean_obj_tag(v___x_1556_) == 0)
{
lean_object* v___x_1557_; 
lean_dec(v___x_1554_);
lean_dec_ref(v_children_1550_);
v___x_1557_ = lean_box(0);
return v___x_1557_;
}
else
{
lean_object* v_val_1558_; lean_object* v___x_1559_; 
v_val_1558_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_val_1558_);
lean_dec_ref_known(v___x_1556_, 1);
v___x_1559_ = lean_array_get(v___x_1546_, v_children_1550_, v_val_1558_);
lean_dec(v_val_1558_);
lean_dec_ref(v_children_1550_);
v_x_1542_ = v___x_1559_;
v_x_1544_ = v___x_1554_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1550_);
lean_dec(v_x_1544_);
if (lean_obj_tag(v_entry_x3f_1549_) == 0)
{
lean_object* v___x_1561_; 
v___x_1561_ = lean_box(0);
return v___x_1561_;
}
else
{
lean_object* v_val_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1570_; 
v_val_1562_ = lean_ctor_get(v_entry_x3f_1549_, 0);
v_isSharedCheck_1570_ = !lean_is_exclusive(v_entry_x3f_1549_);
if (v_isSharedCheck_1570_ == 0)
{
v___x_1564_ = v_entry_x3f_1549_;
v_isShared_1565_ = v_isSharedCheck_1570_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_val_1562_);
lean_dec(v_entry_x3f_1549_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1570_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v_fst_1566_; lean_object* v___x_1568_; 
v_fst_1566_ = lean_ctor_get(v_val_1562_, 0);
lean_inc(v_fst_1566_);
lean_dec(v_val_1562_);
if (v_isShared_1565_ == 0)
{
lean_ctor_set(v___x_1564_, 0, v_fst_1566_);
v___x_1568_ = v___x_1564_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v_fst_1566_);
v___x_1568_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
return v___x_1568_;
}
}
}
}
}
default: 
{
lean_object* v_entry_x3f_1571_; lean_object* v_children_1572_; lean_object* v___x_1573_; uint8_t v___x_1574_; 
v_entry_x3f_1571_ = lean_ctor_get(v_x_1542_, 1);
lean_inc(v_entry_x3f_1571_);
v_children_1572_ = lean_ctor_get(v_x_1542_, 2);
lean_inc_ref(v_children_1572_);
lean_dec_ref_known(v_x_1542_, 3);
v___x_1573_ = lean_unsigned_to_nat(0u);
v___x_1574_ = lean_nat_dec_eq(v_x_1544_, v___x_1573_);
if (v___x_1574_ == 0)
{
lean_object* v_cs_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
lean_dec(v_entry_x3f_1571_);
v_cs_1575_ = lean_thunk_get_own(v_children_1572_);
lean_dec_ref(v_children_1572_);
v___x_1576_ = lean_unsigned_to_nat(1u);
v___x_1577_ = lean_nat_sub(v_x_1544_, v___x_1576_);
lean_dec(v_x_1544_);
v___x_1578_ = lean_array_get_borrowed(v___x_1545_, v_x_1543_, v___x_1577_);
v___x_1579_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1575_, v___x_1578_);
if (lean_obj_tag(v___x_1579_) == 0)
{
lean_object* v___x_1580_; 
lean_dec(v___x_1577_);
lean_dec(v_cs_1575_);
v___x_1580_ = lean_box(0);
return v___x_1580_;
}
else
{
lean_object* v_val_1581_; lean_object* v___x_1582_; 
v_val_1581_ = lean_ctor_get(v___x_1579_, 0);
lean_inc(v_val_1581_);
lean_dec_ref_known(v___x_1579_, 1);
v___x_1582_ = lean_array_get(v___x_1546_, v_cs_1575_, v_val_1581_);
lean_dec(v_val_1581_);
lean_dec(v_cs_1575_);
v_x_1542_ = v___x_1582_;
v_x_1544_ = v___x_1577_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1572_);
lean_dec(v_x_1544_);
if (lean_obj_tag(v_entry_x3f_1571_) == 0)
{
lean_object* v___x_1584_; 
v___x_1584_ = lean_box(0);
return v___x_1584_;
}
else
{
lean_object* v_val_1585_; lean_object* v___x_1587_; uint8_t v_isShared_1588_; uint8_t v_isSharedCheck_1593_; 
v_val_1585_ = lean_ctor_get(v_entry_x3f_1571_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_entry_x3f_1571_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1587_ = v_entry_x3f_1571_;
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
else
{
lean_inc(v_val_1585_);
lean_dec(v_entry_x3f_1571_);
v___x_1587_ = lean_box(0);
v_isShared_1588_ = v_isSharedCheck_1593_;
goto v_resetjp_1586_;
}
v_resetjp_1586_:
{
lean_object* v_fst_1589_; lean_object* v___x_1591_; 
v_fst_1589_ = lean_ctor_get(v_val_1585_, 0);
lean_inc(v_fst_1589_);
lean_dec(v_val_1585_);
if (v_isShared_1588_ == 0)
{
lean_ctor_set(v___x_1587_, 0, v_fst_1589_);
v___x_1591_ = v___x_1587_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_fst_1589_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object* v_x_1594_, lean_object* v_x_1595_, lean_object* v_x_1596_){
_start:
{
lean_object* v_res_1597_; 
v_res_1597_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1594_, v_x_1595_, v_x_1596_);
lean_dec_ref(v_x_1595_);
return v_res_1597_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object* v_00_u03b1_1598_, lean_object* v_x_1599_, lean_object* v_x_1600_, lean_object* v_x_1601_){
_start:
{
lean_object* v___x_1602_; 
v___x_1602_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1599_, v_x_1600_, v_x_1601_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object* v_00_u03b1_1603_, lean_object* v_x_1604_, lean_object* v_x_1605_, lean_object* v_x_1606_){
_start:
{
lean_object* v_res_1607_; 
v_res_1607_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(v_00_u03b1_1603_, v_x_1604_, v_x_1605_, v_x_1606_);
lean_dec_ref(v_x_1605_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object* v_00_u03b1_1608_, lean_object* v_cs_1609_, lean_object* v_k_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1609_, v_k_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object* v_00_u03b1_1612_, lean_object* v_cs_1613_, lean_object* v_k_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(v_00_u03b1_1612_, v_cs_1613_, v_k_1614_);
lean_dec(v_k_1614_);
lean_dec_ref(v_cs_1613_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object* v_00_u03b1_1616_, lean_object* v_cs_1617_, uint64_t v_h_1618_, lean_object* v_lo_1619_, lean_object* v_hi_1620_){
_start:
{
lean_object* v___x_1621_; 
v___x_1621_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1617_, v_h_1618_, v_lo_1619_, v_hi_1620_);
return v___x_1621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1622_, lean_object* v_cs_1623_, lean_object* v_h_1624_, lean_object* v_lo_1625_, lean_object* v_hi_1626_){
_start:
{
uint64_t v_h_boxed_1627_; lean_object* v_res_1628_; 
v_h_boxed_1627_ = lean_unbox_uint64(v_h_1624_);
lean_dec_ref(v_h_1624_);
v_res_1628_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(v_00_u03b1_1622_, v_cs_1623_, v_h_boxed_1627_, v_lo_1625_, v_hi_1626_);
lean_dec_ref(v_cs_1623_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object* v_00_u03b1_1629_, lean_object* v_cs_1630_, lean_object* v_k_1631_, uint64_t v_h_1632_, lean_object* v_j_1633_){
_start:
{
lean_object* v___x_1634_; 
v___x_1634_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1630_, v_k_1631_, v_h_1632_, v_j_1633_);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1635_, lean_object* v_cs_1636_, lean_object* v_k_1637_, lean_object* v_h_1638_, lean_object* v_j_1639_){
_start:
{
uint64_t v_h_boxed_1640_; lean_object* v_res_1641_; 
v_h_boxed_1640_ = lean_unbox_uint64(v_h_1638_);
lean_dec_ref(v_h_1638_);
v_res_1641_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(v_00_u03b1_1635_, v_cs_1636_, v_k_1637_, v_h_boxed_1640_, v_j_1639_);
lean_dec(v_k_1637_);
lean_dec_ref(v_cs_1636_);
return v_res_1641_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter___redArg(lean_object* v_x_1642_, lean_object* v_x_1643_, lean_object* v_x_1644_, lean_object* v_h__1_1645_, lean_object* v_h__2_1646_, lean_object* v_h__3_1647_){
_start:
{
switch(lean_obj_tag(v_x_1642_))
{
case 0:
{
lean_object* v_modIdx_1648_; lean_object* v_tree_1649_; lean_object* v___x_1650_; 
lean_dec(v_h__3_1647_);
lean_dec(v_h__2_1646_);
v_modIdx_1648_ = lean_ctor_get(v_x_1642_, 0);
lean_inc(v_modIdx_1648_);
v_tree_1649_ = lean_ctor_get(v_x_1642_, 1);
lean_inc_ref(v_tree_1649_);
lean_dec_ref_known(v_x_1642_, 2);
v___x_1650_ = lean_apply_4(v_h__1_1645_, v_modIdx_1648_, v_tree_1649_, v_x_1643_, v_x_1644_);
return v___x_1650_;
}
case 1:
{
lean_object* v_key_1651_; lean_object* v_entry_x3f_1652_; lean_object* v_children_1653_; lean_object* v___x_1654_; 
lean_dec(v_h__2_1646_);
lean_dec(v_h__1_1645_);
v_key_1651_ = lean_ctor_get(v_x_1642_, 0);
lean_inc(v_key_1651_);
v_entry_x3f_1652_ = lean_ctor_get(v_x_1642_, 1);
lean_inc(v_entry_x3f_1652_);
v_children_1653_ = lean_ctor_get(v_x_1642_, 2);
lean_inc_ref(v_children_1653_);
lean_dec_ref_known(v_x_1642_, 3);
v___x_1654_ = lean_apply_5(v_h__3_1647_, v_key_1651_, v_entry_x3f_1652_, v_children_1653_, v_x_1643_, v_x_1644_);
return v___x_1654_;
}
default: 
{
lean_object* v_key_1655_; lean_object* v_entry_x3f_1656_; lean_object* v_children_1657_; lean_object* v___x_1658_; 
lean_dec(v_h__3_1647_);
lean_dec(v_h__1_1645_);
v_key_1655_ = lean_ctor_get(v_x_1642_, 0);
lean_inc(v_key_1655_);
v_entry_x3f_1656_ = lean_ctor_get(v_x_1642_, 1);
lean_inc(v_entry_x3f_1656_);
v_children_1657_ = lean_ctor_get(v_x_1642_, 2);
lean_inc_ref(v_children_1657_);
lean_dec_ref_known(v_x_1642_, 3);
v___x_1658_ = lean_apply_5(v_h__2_1646_, v_key_1655_, v_entry_x3f_1656_, v_children_1657_, v_x_1643_, v_x_1644_);
return v___x_1658_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter(lean_object* v_00_u03b1_1659_, lean_object* v_motive_1660_, lean_object* v_x_1661_, lean_object* v_x_1662_, lean_object* v_x_1663_, lean_object* v_h__1_1664_, lean_object* v_h__2_1665_, lean_object* v_h__3_1666_){
_start:
{
switch(lean_obj_tag(v_x_1661_))
{
case 0:
{
lean_object* v_modIdx_1667_; lean_object* v_tree_1668_; lean_object* v___x_1669_; 
lean_dec(v_h__3_1666_);
lean_dec(v_h__2_1665_);
v_modIdx_1667_ = lean_ctor_get(v_x_1661_, 0);
lean_inc(v_modIdx_1667_);
v_tree_1668_ = lean_ctor_get(v_x_1661_, 1);
lean_inc_ref(v_tree_1668_);
lean_dec_ref_known(v_x_1661_, 2);
v___x_1669_ = lean_apply_4(v_h__1_1664_, v_modIdx_1667_, v_tree_1668_, v_x_1662_, v_x_1663_);
return v___x_1669_;
}
case 1:
{
lean_object* v_key_1670_; lean_object* v_entry_x3f_1671_; lean_object* v_children_1672_; lean_object* v___x_1673_; 
lean_dec(v_h__2_1665_);
lean_dec(v_h__1_1664_);
v_key_1670_ = lean_ctor_get(v_x_1661_, 0);
lean_inc(v_key_1670_);
v_entry_x3f_1671_ = lean_ctor_get(v_x_1661_, 1);
lean_inc(v_entry_x3f_1671_);
v_children_1672_ = lean_ctor_get(v_x_1661_, 2);
lean_inc_ref(v_children_1672_);
lean_dec_ref_known(v_x_1661_, 3);
v___x_1673_ = lean_apply_5(v_h__3_1666_, v_key_1670_, v_entry_x3f_1671_, v_children_1672_, v_x_1662_, v_x_1663_);
return v___x_1673_;
}
default: 
{
lean_object* v_key_1674_; lean_object* v_entry_x3f_1675_; lean_object* v_children_1676_; lean_object* v___x_1677_; 
lean_dec(v_h__3_1666_);
lean_dec(v_h__1_1664_);
v_key_1674_ = lean_ctor_get(v_x_1661_, 0);
lean_inc(v_key_1674_);
v_entry_x3f_1675_ = lean_ctor_get(v_x_1661_, 1);
lean_inc(v_entry_x3f_1675_);
v_children_1676_ = lean_ctor_get(v_x_1661_, 2);
lean_inc_ref(v_children_1676_);
lean_dec_ref_known(v_x_1661_, 3);
v___x_1677_ = lean_apply_5(v_h__2_1665_, v_key_1674_, v_entry_x3f_1675_, v_children_1676_, v_x_1662_, v_x_1663_);
return v___x_1677_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object* v_x_1678_, lean_object* v_x_1679_, lean_object* v_x_1680_){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1681_ = lean_box(0);
v___x_1682_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1678_))
{
case 0:
{
lean_object* v_modIdx_1683_; lean_object* v_tree_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1701_; 
v_modIdx_1683_ = lean_ctor_get(v_x_1678_, 0);
v_tree_1684_ = lean_ctor_get(v_x_1678_, 1);
v_isSharedCheck_1701_ = !lean_is_exclusive(v_x_1678_);
if (v_isSharedCheck_1701_ == 0)
{
v___x_1686_ = v_x_1678_;
v_isShared_1687_ = v_isSharedCheck_1701_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_tree_1684_);
lean_inc(v_modIdx_1683_);
lean_dec(v_x_1678_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1701_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v___x_1688_; 
v___x_1688_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1684_, v_x_1679_, v_x_1680_);
lean_dec_ref(v_tree_1684_);
if (lean_obj_tag(v___x_1688_) == 0)
{
lean_object* v___x_1689_; 
lean_del_object(v___x_1686_);
lean_dec(v_modIdx_1683_);
v___x_1689_ = lean_box(0);
return v___x_1689_;
}
else
{
lean_object* v_val_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1700_; 
v_val_1690_ = lean_ctor_get(v___x_1688_, 0);
v_isSharedCheck_1700_ = !lean_is_exclusive(v___x_1688_);
if (v_isSharedCheck_1700_ == 0)
{
v___x_1692_ = v___x_1688_;
v_isShared_1693_ = v_isSharedCheck_1700_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_val_1690_);
lean_dec(v___x_1688_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1700_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1695_; 
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 1, v_modIdx_1683_);
lean_ctor_set(v___x_1686_, 0, v_val_1690_);
v___x_1695_ = v___x_1686_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v_val_1690_);
lean_ctor_set(v_reuseFailAlloc_1699_, 1, v_modIdx_1683_);
v___x_1695_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
lean_object* v___x_1697_; 
if (v_isShared_1693_ == 0)
{
lean_ctor_set(v___x_1692_, 0, v___x_1695_);
v___x_1697_ = v___x_1692_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v___x_1695_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
}
}
}
}
case 1:
{
lean_object* v_entry_x3f_1702_; lean_object* v_children_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; 
v_entry_x3f_1702_ = lean_ctor_get(v_x_1678_, 1);
lean_inc(v_entry_x3f_1702_);
v_children_1703_ = lean_ctor_get(v_x_1678_, 2);
lean_inc_ref(v_children_1703_);
lean_dec_ref_known(v_x_1678_, 3);
v___x_1704_ = lean_unsigned_to_nat(0u);
v___x_1705_ = lean_nat_dec_eq(v_x_1680_, v___x_1704_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
lean_dec(v_entry_x3f_1702_);
v___x_1706_ = lean_unsigned_to_nat(1u);
v___x_1707_ = lean_nat_sub(v_x_1680_, v___x_1706_);
lean_dec(v_x_1680_);
v___x_1708_ = lean_array_get_borrowed(v___x_1681_, v_x_1679_, v___x_1707_);
v___x_1709_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1703_, v___x_1708_);
if (lean_obj_tag(v___x_1709_) == 0)
{
lean_object* v___x_1710_; 
lean_dec(v___x_1707_);
lean_dec_ref(v_children_1703_);
v___x_1710_ = lean_box(0);
return v___x_1710_;
}
else
{
lean_object* v_val_1711_; lean_object* v___x_1712_; 
v_val_1711_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_val_1711_);
lean_dec_ref_known(v___x_1709_, 1);
v___x_1712_ = lean_array_get(v___x_1682_, v_children_1703_, v_val_1711_);
lean_dec(v_val_1711_);
lean_dec_ref(v_children_1703_);
v_x_1678_ = v___x_1712_;
v_x_1680_ = v___x_1707_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1703_);
lean_dec(v_x_1680_);
return v_entry_x3f_1702_;
}
}
default: 
{
lean_object* v_entry_x3f_1714_; lean_object* v_children_1715_; lean_object* v___x_1716_; uint8_t v___x_1717_; 
v_entry_x3f_1714_ = lean_ctor_get(v_x_1678_, 1);
lean_inc(v_entry_x3f_1714_);
v_children_1715_ = lean_ctor_get(v_x_1678_, 2);
lean_inc_ref(v_children_1715_);
lean_dec_ref_known(v_x_1678_, 3);
v___x_1716_ = lean_unsigned_to_nat(0u);
v___x_1717_ = lean_nat_dec_eq(v_x_1680_, v___x_1716_);
if (v___x_1717_ == 0)
{
lean_object* v_cs_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
lean_dec(v_entry_x3f_1714_);
v_cs_1718_ = lean_thunk_get_own(v_children_1715_);
lean_dec_ref(v_children_1715_);
v___x_1719_ = lean_unsigned_to_nat(1u);
v___x_1720_ = lean_nat_sub(v_x_1680_, v___x_1719_);
lean_dec(v_x_1680_);
v___x_1721_ = lean_array_get_borrowed(v___x_1681_, v_x_1679_, v___x_1720_);
v___x_1722_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1718_, v___x_1721_);
if (lean_obj_tag(v___x_1722_) == 0)
{
lean_object* v___x_1723_; 
lean_dec(v___x_1720_);
lean_dec(v_cs_1718_);
v___x_1723_ = lean_box(0);
return v___x_1723_;
}
else
{
lean_object* v_val_1724_; lean_object* v___x_1725_; 
v_val_1724_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_val_1724_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1725_ = lean_array_get(v___x_1682_, v_cs_1718_, v_val_1724_);
lean_dec(v_val_1724_);
lean_dec(v_cs_1718_);
v_x_1678_ = v___x_1725_;
v_x_1680_ = v___x_1720_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1715_);
lean_dec(v_x_1680_);
return v_entry_x3f_1714_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object* v_x_1727_, lean_object* v_x_1728_, lean_object* v_x_1729_){
_start:
{
lean_object* v_res_1730_; 
v_res_1730_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1727_, v_x_1728_, v_x_1729_);
lean_dec_ref(v_x_1728_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object* v_00_u03b1_1731_, lean_object* v_x_1732_, lean_object* v_x_1733_, lean_object* v_x_1734_){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1732_, v_x_1733_, v_x_1734_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object* v_00_u03b1_1736_, lean_object* v_x_1737_, lean_object* v_x_1738_, lean_object* v_x_1739_){
_start:
{
lean_object* v_res_1740_; 
v_res_1740_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(v_00_u03b1_1736_, v_x_1737_, v_x_1738_, v_x_1739_);
lean_dec_ref(v_x_1738_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg(){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object* v___dummy_1743_){
_start:
{
lean_object* v_res_1744_; 
v_res_1744_ = l_Lean_ImportedConsts_empty___redArg();
return v_res_1744_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_empty___closed__0(void){
_start:
{
lean_object* v___x_1745_; 
v___x_1745_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object* v_00_u03b1_1746_){
_start:
{
lean_object* v___x_1747_; 
v___x_1747_ = lean_obj_once(&l_Lean_ImportedConsts_empty___closed__0, &l_Lean_ImportedConsts_empty___closed__0_once, _init_l_Lean_ImportedConsts_empty___closed__0);
return v___x_1747_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object* v_t_1748_){
_start:
{
lean_object* v___x_1750_; lean_object* v_tree_1751_; lean_object* v___x_1753_; uint8_t v_isShared_1754_; uint8_t v_isSharedCheck_1759_; 
v___x_1750_ = lean_imported_consts_cache_new();
v_tree_1751_ = lean_ctor_get(v_t_1748_, 1);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_t_1748_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; 
v_unused_1760_ = lean_ctor_get(v_t_1748_, 0);
lean_dec(v_unused_1760_);
v___x_1753_ = v_t_1748_;
v_isShared_1754_ = v_isSharedCheck_1759_;
goto v_resetjp_1752_;
}
else
{
lean_inc(v_tree_1751_);
lean_dec(v_t_1748_);
v___x_1753_ = lean_box(0);
v_isShared_1754_ = v_isSharedCheck_1759_;
goto v_resetjp_1752_;
}
v_resetjp_1752_:
{
lean_object* v___x_1755_; lean_object* v___x_1757_; 
v___x_1755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1755_, 0, v___x_1750_);
if (v_isShared_1754_ == 0)
{
lean_ctor_set(v___x_1753_, 0, v___x_1755_);
v___x_1757_ = v___x_1753_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v___x_1755_);
lean_ctor_set(v_reuseFailAlloc_1758_, 1, v_tree_1751_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
return v___x_1757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object* v_t_1761_, lean_object* v_a_1762_){
_start:
{
lean_object* v_res_1763_; 
v_res_1763_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1761_);
return v_res_1763_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object* v_00_u03b1_1764_, lean_object* v_t_1765_){
_start:
{
lean_object* v___x_1767_; 
v___x_1767_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1765_);
return v___x_1767_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object* v_00_u03b1_1768_, lean_object* v_t_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v_res_1771_; 
v_res_1771_ = l_Lean_ImportedConsts_withCache(v_00_u03b1_1768_, v_t_1769_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object* v_t_1772_, lean_object* v_n_1773_){
_start:
{
lean_object* v_tree_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v_path_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; 
v_tree_1774_ = lean_ctor_get(v_t_1772_, 1);
lean_inc_ref(v_tree_1774_);
lean_dec_ref(v_t_1772_);
v___x_1775_ = lean_unsigned_to_nat(8u);
v___x_1776_ = lean_mk_empty_array_with_capacity(v___x_1775_);
v_path_1777_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1773_, v___x_1776_);
v___x_1778_ = lean_array_get_size(v_path_1777_);
v___x_1779_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_tree_1774_, v_path_1777_, v___x_1778_);
lean_dec_ref(v_path_1777_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object* v_00_u03b1_1780_, lean_object* v_t_1781_, lean_object* v_n_1782_){
_start:
{
lean_object* v___x_1783_; 
v___x_1783_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1781_, v_n_1782_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object* v_t_1784_, lean_object* v_n_1785_){
_start:
{
lean_object* v___x_1786_; 
v___x_1786_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1784_, v_n_1785_);
return v___x_1786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object* v_cache_x3f_1790_, lean_object* v_t_1791_, lean_object* v_n_1792_){
_start:
{
lean_object* v_res_1793_; 
v_res_1793_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1790_, v_t_1791_, v_n_1792_);
lean_dec(v_n_1792_);
lean_dec_ref(v_t_1791_);
lean_dec(v_cache_x3f_1790_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object* v_t_1794_, lean_object* v_n_1795_){
_start:
{
lean_object* v_cache_x3f_1796_; lean_object* v___x_1797_; 
v_cache_x3f_1796_ = lean_ctor_get(v_t_1794_, 0);
v___x_1797_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1796_, v_t_1794_, v_n_1795_);
return v___x_1797_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object* v_t_1798_, lean_object* v_n_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_Lean_ImportedConsts_findExtraEntryCached_x3f(v_t_1798_, v_n_1799_);
lean_dec(v_n_1799_);
lean_dec_ref(v_t_1798_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object* v_cache_x3f_1804_, lean_object* v_t_1805_, lean_object* v_n_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1804_, v_t_1805_, v_n_1806_);
lean_dec(v_n_1806_);
lean_dec_ref(v_t_1805_);
lean_dec(v_cache_x3f_1804_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object* v_t_1808_, lean_object* v_n_1809_){
_start:
{
lean_object* v_cache_x3f_1810_; lean_object* v___x_1811_; lean_object* v_zero_1812_; uint8_t v_isZero_1813_; 
v_cache_x3f_1810_ = lean_ctor_get(v_t_1808_, 0);
v___x_1811_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1810_, v_t_1808_, v_n_1809_);
v_zero_1812_ = lean_unsigned_to_nat(0u);
v_isZero_1813_ = lean_nat_dec_eq(v___x_1811_, v_zero_1812_);
if (v_isZero_1813_ == 1)
{
lean_object* v___x_1814_; 
lean_dec(v___x_1811_);
v___x_1814_ = lean_box(0);
return v___x_1814_;
}
else
{
lean_object* v_one_1815_; lean_object* v_n_1816_; lean_object* v___x_1817_; 
v_one_1815_ = lean_unsigned_to_nat(1u);
v_n_1816_ = lean_nat_sub(v___x_1811_, v_one_1815_);
lean_dec(v___x_1811_);
v___x_1817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1817_, 0, v_n_1816_);
return v___x_1817_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object* v_t_1818_, lean_object* v_n_1819_){
_start:
{
lean_object* v_res_1820_; 
v_res_1820_ = l_Lean_ImportedConsts_findExtraModIdxCached_x3f(v_t_1818_, v_n_1819_);
lean_dec(v_n_1819_);
lean_dec_ref(v_t_1818_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object* v_t_1821_, lean_object* v_n_1822_){
_start:
{
lean_object* v_tree_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v_path_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; 
v_tree_1823_ = lean_ctor_get(v_t_1821_, 1);
lean_inc_ref(v_tree_1823_);
lean_dec_ref(v_t_1821_);
v___x_1824_ = lean_unsigned_to_nat(8u);
v___x_1825_ = lean_mk_empty_array_with_capacity(v___x_1824_);
v_path_1826_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1822_, v___x_1825_);
v___x_1827_ = lean_array_get_size(v_path_1826_);
v___x_1828_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_tree_1823_, v_path_1826_, v___x_1827_);
lean_dec_ref(v_path_1826_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object* v_00_u03b1_1829_, lean_object* v_t_1830_, lean_object* v_n_1831_){
_start:
{
lean_object* v___x_1832_; 
v___x_1832_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_1830_, v_n_1831_);
return v___x_1832_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; 
v___x_1833_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_1834_ = lean_unsigned_to_nat(0u);
v___x_1835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1835_, 0, v___x_1834_);
lean_ctor_set(v___x_1835_, 1, v___x_1833_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_1836_, lean_object* v_multi_1837_, lean_object* v_groups_1838_, lean_object* v_k_1839_, lean_object* v_s_1840_){
_start:
{
lean_object* v___x_1841_; uint8_t v___x_1842_; 
v___x_1841_ = lean_array_get_size(v_groups_1838_);
v___x_1842_ = lean_nat_dec_lt(v_k_1839_, v___x_1841_);
if (v___x_1842_ == 0)
{
lean_dec(v_k_1839_);
lean_dec(v_multi_1837_);
lean_dec(v_single_1836_);
return v_s_1840_;
}
else
{
lean_object* v_g_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; uint8_t v___x_1847_; 
v_g_1843_ = lean_array_fget_borrowed(v_groups_1838_, v_k_1839_);
v___x_1844_ = lean_unsigned_to_nat(1u);
v___x_1845_ = lean_nat_add(v_k_1839_, v___x_1844_);
lean_dec(v_k_1839_);
v___x_1846_ = lean_array_get_size(v_g_1843_);
v___x_1847_ = lean_nat_dec_eq(v___x_1846_, v___x_1844_);
if (v___x_1847_ == 0)
{
lean_object* v___x_1848_; 
lean_inc(v_multi_1837_);
lean_inc(v_g_1843_);
v___x_1848_ = lean_apply_4(v_multi_1837_, v_s_1840_, v_g_1843_, lean_box(0), lean_box(0));
v_k_1839_ = v___x_1845_;
v_s_1840_ = v___x_1848_;
goto _start;
}
else
{
lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v_fst_1853_; lean_object* v_snd_1854_; lean_object* v___x_1855_; 
v___x_1850_ = lean_unsigned_to_nat(0u);
v___x_1851_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1852_ = lean_array_get_borrowed(v___x_1851_, v_g_1843_, v___x_1850_);
v_fst_1853_ = lean_ctor_get(v___x_1852_, 0);
v_snd_1854_ = lean_ctor_get(v___x_1852_, 1);
lean_inc(v_single_1836_);
lean_inc(v_snd_1854_);
lean_inc(v_fst_1853_);
v___x_1855_ = lean_apply_3(v_single_1836_, v_s_1840_, v_fst_1853_, v_snd_1854_);
v_k_1839_ = v___x_1845_;
v_s_1840_ = v___x_1855_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_1857_, lean_object* v_multi_1858_, lean_object* v_groups_1859_, lean_object* v_k_1860_, lean_object* v_s_1861_){
_start:
{
lean_object* v_res_1862_; 
v_res_1862_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1857_, v_multi_1858_, v_groups_1859_, v_k_1860_, v_s_1861_);
lean_dec_ref(v_groups_1859_);
return v_res_1862_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_1863_, lean_object* v_00_u03c3_1864_, lean_object* v_cands_1865_, lean_object* v_single_1866_, lean_object* v_multi_1867_, lean_object* v_groups_1868_, lean_object* v_hgroups_1869_, lean_object* v_k_1870_, lean_object* v_s_1871_){
_start:
{
lean_object* v___x_1872_; 
v___x_1872_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1866_, v_multi_1867_, v_groups_1868_, v_k_1870_, v_s_1871_);
return v___x_1872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_1873_, lean_object* v_00_u03c3_1874_, lean_object* v_cands_1875_, lean_object* v_single_1876_, lean_object* v_multi_1877_, lean_object* v_groups_1878_, lean_object* v_hgroups_1879_, lean_object* v_k_1880_, lean_object* v_s_1881_){
_start:
{
lean_object* v_res_1882_; 
v_res_1882_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_1873_, v_00_u03c3_1874_, v_cands_1875_, v_single_1876_, v_multi_1877_, v_groups_1878_, v_hgroups_1879_, v_k_1880_, v_s_1881_);
lean_dec_ref(v_groups_1878_);
lean_dec_ref(v_cands_1875_);
return v_res_1882_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_1883_, uint64_t v_hash_u2080_1884_, lean_object* v_c_1885_, lean_object* v_as_1886_, lean_object* v_j_1887_){
_start:
{
uint8_t v___y_1893_; lean_object* v___x_1895_; uint8_t v___x_1896_; 
v___x_1895_ = lean_array_get_size(v_as_1886_);
v___x_1896_ = lean_nat_dec_lt(v_j_1887_, v___x_1895_);
if (v___x_1896_ == 0)
{
lean_object* v___x_1897_; 
lean_dec(v_j_1887_);
v___x_1897_ = lean_box(0);
return v___x_1897_;
}
else
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v_snd_1902_; uint8_t v___x_1903_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1914_; lean_object* v_key_1916_; 
v___x_1898_ = lean_unsigned_to_nat(0u);
v___x_1899_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1900_ = lean_array_fget_borrowed(v_as_1886_, v_j_1887_);
v___x_1901_ = lean_array_get_borrowed(v___x_1899_, v___x_1900_, v___x_1898_);
v_snd_1902_ = lean_ctor_get(v___x_1901_, 1);
v___x_1903_ = lean_uint64_dec_eq(v___x_1883_, v_hash_u2080_1884_);
v_key_1916_ = lean_ctor_get(v_snd_1902_, 0);
v___y_1914_ = v_key_1916_;
goto v___jp_1913_;
v___jp_1904_:
{
switch(lean_obj_tag(v___y_1905_))
{
case 0:
{
if (lean_obj_tag(v___y_1906_) == 0)
{
v___y_1893_ = v___x_1903_;
goto v___jp_1892_;
}
else
{
goto v___jp_1888_;
}
}
case 1:
{
if (lean_obj_tag(v___y_1906_) == 1)
{
lean_object* v_str_1907_; lean_object* v_str_1908_; uint8_t v___x_1909_; 
v_str_1907_ = lean_ctor_get(v___y_1905_, 1);
v_str_1908_ = lean_ctor_get(v___y_1906_, 1);
v___x_1909_ = lean_string_dec_eq(v_str_1907_, v_str_1908_);
v___y_1893_ = v___x_1909_;
goto v___jp_1892_;
}
else
{
goto v___jp_1888_;
}
}
default: 
{
if (lean_obj_tag(v___y_1906_) == 2)
{
lean_object* v_i_1910_; lean_object* v_i_1911_; uint8_t v___x_1912_; 
v_i_1910_ = lean_ctor_get(v___y_1905_, 1);
v_i_1911_ = lean_ctor_get(v___y_1906_, 1);
v___x_1912_ = lean_nat_dec_eq(v_i_1910_, v_i_1911_);
v___y_1893_ = v___x_1912_;
goto v___jp_1892_;
}
else
{
goto v___jp_1888_;
}
}
}
}
v___jp_1913_:
{
lean_object* v_key_1915_; 
v_key_1915_ = lean_ctor_get(v_c_1885_, 0);
v___y_1905_ = v___y_1914_;
v___y_1906_ = v_key_1915_;
goto v___jp_1904_;
}
}
v___jp_1888_:
{
lean_object* v___x_1889_; lean_object* v___x_1890_; 
v___x_1889_ = lean_unsigned_to_nat(1u);
v___x_1890_ = lean_nat_add(v_j_1887_, v___x_1889_);
lean_dec(v_j_1887_);
v_j_1887_ = v___x_1890_;
goto _start;
}
v___jp_1892_:
{
if (v___y_1893_ == 0)
{
goto v___jp_1888_;
}
else
{
lean_object* v___x_1894_; 
v___x_1894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1894_, 0, v_j_1887_);
return v___x_1894_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_1917_, lean_object* v_hash_u2080_1918_, lean_object* v_c_1919_, lean_object* v_as_1920_, lean_object* v_j_1921_){
_start:
{
uint64_t v___x_486__boxed_1922_; uint64_t v_hash_u2080_boxed_1923_; lean_object* v_res_1924_; 
v___x_486__boxed_1922_ = lean_unbox_uint64(v___x_1917_);
lean_dec_ref(v___x_1917_);
v_hash_u2080_boxed_1923_ = lean_unbox_uint64(v_hash_u2080_1918_);
lean_dec_ref(v_hash_u2080_1918_);
v_res_1924_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_486__boxed_1922_, v_hash_u2080_boxed_1923_, v_c_1919_, v_as_1920_, v_j_1921_);
lean_dec_ref(v_as_1920_);
lean_dec_ref(v_c_1919_);
return v_res_1924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_1925_, uint64_t v_hash_u2080_1926_, lean_object* v_idx_1927_, lean_object* v_groups_1928_){
_start:
{
lean_object* v_val_1930_; lean_object* v___x_1934_; uint8_t v___x_1935_; 
v___x_1934_ = lean_array_get_size(v_sorted_1925_);
v___x_1935_ = lean_nat_dec_lt(v_idx_1927_, v___x_1934_);
if (v___x_1935_ == 0)
{
lean_object* v___x_1936_; 
v___x_1936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1936_, 0, v_groups_1928_);
lean_ctor_set(v___x_1936_, 1, v_idx_1927_);
return v___x_1936_;
}
else
{
lean_object* v___x_1937_; uint64_t v_hash_1938_; lean_object* v_idx_1939_; lean_object* v_c_1940_; uint8_t v___x_1941_; 
v___x_1937_ = lean_array_fget_borrowed(v_sorted_1925_, v_idx_1927_);
v_hash_1938_ = lean_ctor_get_uint64(v___x_1937_, sizeof(void*)*2);
v_idx_1939_ = lean_ctor_get(v___x_1937_, 0);
v_c_1940_ = lean_ctor_get(v___x_1937_, 1);
v___x_1941_ = lean_uint64_dec_eq(v_hash_1938_, v_hash_u2080_1926_);
if (v___x_1941_ == 0)
{
lean_object* v___x_1942_; 
v___x_1942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1942_, 0, v_groups_1928_);
lean_ctor_set(v___x_1942_, 1, v_idx_1927_);
return v___x_1942_;
}
else
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
v___x_1943_ = lean_unsigned_to_nat(0u);
v___x_1944_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_1938_, v_hash_u2080_1926_, v_c_1940_, v_groups_1928_, v___x_1943_);
if (lean_obj_tag(v___x_1944_) == 0)
{
lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; 
lean_inc_ref(v_c_1940_);
lean_inc(v_idx_1939_);
v___x_1945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1945_, 0, v_idx_1939_);
lean_ctor_set(v___x_1945_, 1, v_c_1940_);
v___x_1946_ = lean_unsigned_to_nat(1u);
v___x_1947_ = lean_mk_empty_array_with_capacity(v___x_1946_);
v___x_1948_ = lean_array_push(v___x_1947_, v___x_1945_);
v___x_1949_ = lean_array_push(v_groups_1928_, v___x_1948_);
v_val_1930_ = v___x_1949_;
goto v___jp_1929_;
}
else
{
lean_object* v_val_1950_; lean_object* v___x_1951_; uint8_t v___x_1952_; 
v_val_1950_ = lean_ctor_get(v___x_1944_, 0);
lean_inc(v_val_1950_);
lean_dec_ref_known(v___x_1944_, 1);
v___x_1951_ = lean_array_get_size(v_groups_1928_);
v___x_1952_ = lean_nat_dec_lt(v_val_1950_, v___x_1951_);
if (v___x_1952_ == 0)
{
lean_dec(v_val_1950_);
v_val_1930_ = v_groups_1928_;
goto v___jp_1929_;
}
else
{
lean_object* v_v_1953_; lean_object* v___x_1954_; lean_object* v_xs_x27_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; 
v_v_1953_ = lean_array_fget(v_groups_1928_, v_val_1950_);
v___x_1954_ = lean_box(0);
v_xs_x27_1955_ = lean_array_fset(v_groups_1928_, v_val_1950_, v___x_1954_);
lean_inc_ref(v_c_1940_);
lean_inc(v_idx_1939_);
v___x_1956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1956_, 0, v_idx_1939_);
lean_ctor_set(v___x_1956_, 1, v_c_1940_);
v___x_1957_ = lean_array_push(v_v_1953_, v___x_1956_);
v___x_1958_ = lean_array_fset(v_xs_x27_1955_, v_val_1950_, v___x_1957_);
lean_dec(v_val_1950_);
v_val_1930_ = v___x_1958_;
goto v___jp_1929_;
}
}
}
}
v___jp_1929_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1931_ = lean_unsigned_to_nat(1u);
v___x_1932_ = lean_nat_add(v_idx_1927_, v___x_1931_);
lean_dec(v_idx_1927_);
v_idx_1927_ = v___x_1932_;
v_groups_1928_ = v_val_1930_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_1959_, lean_object* v_hash_u2080_1960_, lean_object* v_idx_1961_, lean_object* v_groups_1962_){
_start:
{
uint64_t v_hash_u2080_boxed_1963_; lean_object* v_res_1964_; 
v_hash_u2080_boxed_1963_ = lean_unbox_uint64(v_hash_u2080_1960_);
lean_dec_ref(v_hash_u2080_1960_);
v_res_1964_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_1959_, v_hash_u2080_boxed_1963_, v_idx_1961_, v_groups_1962_);
lean_dec_ref(v_sorted_1959_);
return v_res_1964_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_1965_, lean_object* v_cands_1966_, lean_object* v_sorted_1967_, uint64_t v_hash_u2080_1968_, lean_object* v_idx_1969_, lean_object* v_groups_1970_, lean_object* v_hgroups_1971_){
_start:
{
lean_object* v___x_1972_; 
v___x_1972_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_1967_, v_hash_u2080_1968_, v_idx_1969_, v_groups_1970_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_1973_, lean_object* v_cands_1974_, lean_object* v_sorted_1975_, lean_object* v_hash_u2080_1976_, lean_object* v_idx_1977_, lean_object* v_groups_1978_, lean_object* v_hgroups_1979_){
_start:
{
uint64_t v_hash_u2080_boxed_1980_; lean_object* v_res_1981_; 
v_hash_u2080_boxed_1980_ = lean_unbox_uint64(v_hash_u2080_1976_);
lean_dec_ref(v_hash_u2080_1976_);
v_res_1981_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_1973_, v_cands_1974_, v_sorted_1975_, v_hash_u2080_boxed_1980_, v_idx_1977_, v_groups_1978_, v_hgroups_1979_);
lean_dec_ref(v_sorted_1975_);
lean_dec_ref(v_cands_1974_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_1982_, uint64_t v___x_1983_, uint64_t v_hash_u2080_1984_, lean_object* v_c_1985_, lean_object* v_as_1986_, lean_object* v_j_1987_){
_start:
{
lean_object* v___x_1988_; 
v___x_1988_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_1983_, v_hash_u2080_1984_, v_c_1985_, v_as_1986_, v_j_1987_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_1989_, lean_object* v___x_1990_, lean_object* v_hash_u2080_1991_, lean_object* v_c_1992_, lean_object* v_as_1993_, lean_object* v_j_1994_){
_start:
{
uint64_t v___x_615__boxed_1995_; uint64_t v_hash_u2080_boxed_1996_; lean_object* v_res_1997_; 
v___x_615__boxed_1995_ = lean_unbox_uint64(v___x_1990_);
lean_dec_ref(v___x_1990_);
v_hash_u2080_boxed_1996_ = lean_unbox_uint64(v_hash_u2080_1991_);
lean_dec_ref(v_hash_u2080_1991_);
v_res_1997_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_1989_, v___x_615__boxed_1995_, v_hash_u2080_boxed_1996_, v_c_1992_, v_as_1993_, v_j_1994_);
lean_dec_ref(v_as_1993_);
lean_dec_ref(v_c_1992_);
return v_res_1997_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_1998_, lean_object* v_multi_1999_, lean_object* v_sorted_2000_, lean_object* v_idx_2001_, lean_object* v_s_2002_){
_start:
{
lean_object* v___x_2003_; uint8_t v___x_2004_; 
v___x_2003_ = lean_array_get_size(v_sorted_2000_);
v___x_2004_ = lean_nat_dec_lt(v_idx_2001_, v___x_2003_);
if (v___x_2004_ == 0)
{
lean_dec(v_idx_2001_);
lean_dec(v_multi_1999_);
lean_dec(v_single_1998_);
return v_s_2002_;
}
else
{
lean_object* v___x_2005_; uint64_t v_hash_2006_; lean_object* v_idx_2007_; lean_object* v_c_2008_; lean_object* v___x_2009_; lean_object* v_idx_2010_; uint8_t v___x_2011_; 
v___x_2005_ = lean_array_fget_borrowed(v_sorted_2000_, v_idx_2001_);
v_hash_2006_ = lean_ctor_get_uint64(v___x_2005_, sizeof(void*)*2);
v_idx_2007_ = lean_ctor_get(v___x_2005_, 0);
v_c_2008_ = lean_ctor_get(v___x_2005_, 1);
v___x_2009_ = lean_unsigned_to_nat(1u);
v_idx_2010_ = lean_nat_add(v_idx_2001_, v___x_2009_);
lean_dec(v_idx_2001_);
v___x_2011_ = lean_nat_dec_lt(v_idx_2010_, v___x_2003_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; 
lean_inc(v_single_1998_);
lean_inc_ref(v_c_2008_);
lean_inc(v_idx_2007_);
v___x_2012_ = lean_apply_3(v_single_1998_, v_s_2002_, v_idx_2007_, v_c_2008_);
v_idx_2001_ = v_idx_2010_;
v_s_2002_ = v___x_2012_;
goto _start;
}
else
{
lean_object* v___x_2014_; uint64_t v_hash_2015_; uint8_t v___x_2016_; 
v___x_2014_ = lean_array_fget_borrowed(v_sorted_2000_, v_idx_2010_);
v_hash_2015_ = lean_ctor_get_uint64(v___x_2014_, sizeof(void*)*2);
v___x_2016_ = lean_uint64_dec_eq(v_hash_2015_, v_hash_2006_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2017_; 
lean_inc(v_single_1998_);
lean_inc_ref(v_c_2008_);
lean_inc(v_idx_2007_);
v___x_2017_ = lean_apply_3(v_single_1998_, v_s_2002_, v_idx_2007_, v_c_2008_);
v_idx_2001_ = v_idx_2010_;
v_s_2002_ = v___x_2017_;
goto _start;
}
else
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v_val_2023_; lean_object* v_fst_2024_; lean_object* v_snd_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; 
lean_inc_ref(v_c_2008_);
lean_inc(v_idx_2007_);
v___x_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2019_, 0, v_idx_2007_);
lean_ctor_set(v___x_2019_, 1, v_c_2008_);
v___x_2020_ = lean_mk_empty_array_with_capacity(v___x_2009_);
lean_inc_ref(v___x_2020_);
v___x_2021_ = lean_array_push(v___x_2020_, v___x_2019_);
v___x_2022_ = lean_array_push(v___x_2020_, v___x_2021_);
v_val_2023_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2000_, v_hash_2006_, v_idx_2010_, v___x_2022_);
v_fst_2024_ = lean_ctor_get(v_val_2023_, 0);
lean_inc(v_fst_2024_);
v_snd_2025_ = lean_ctor_get(v_val_2023_, 1);
lean_inc(v_snd_2025_);
lean_dec_ref(v_val_2023_);
v___x_2026_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_1999_);
lean_inc(v_single_1998_);
v___x_2027_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1998_, v_multi_1999_, v_fst_2024_, v___x_2026_, v_s_2002_);
lean_dec(v_fst_2024_);
v_idx_2001_ = v_snd_2025_;
v_s_2002_ = v___x_2027_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2029_, lean_object* v_multi_2030_, lean_object* v_sorted_2031_, lean_object* v_idx_2032_, lean_object* v_s_2033_){
_start:
{
lean_object* v_res_2034_; 
v_res_2034_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2029_, v_multi_2030_, v_sorted_2031_, v_idx_2032_, v_s_2033_);
lean_dec_ref(v_sorted_2031_);
return v_res_2034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2035_, lean_object* v_00_u03c3_2036_, lean_object* v_cands_2037_, lean_object* v_single_2038_, lean_object* v_multi_2039_, lean_object* v_sorted_2040_, lean_object* v_idx_2041_, lean_object* v_s_2042_){
_start:
{
lean_object* v___x_2043_; 
v___x_2043_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2038_, v_multi_2039_, v_sorted_2040_, v_idx_2041_, v_s_2042_);
return v___x_2043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2044_, lean_object* v_00_u03c3_2045_, lean_object* v_cands_2046_, lean_object* v_single_2047_, lean_object* v_multi_2048_, lean_object* v_sorted_2049_, lean_object* v_idx_2050_, lean_object* v_s_2051_){
_start:
{
lean_object* v_res_2052_; 
v_res_2052_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2044_, v_00_u03c3_2045_, v_cands_2046_, v_single_2047_, v_multi_2048_, v_sorted_2049_, v_idx_2050_, v_s_2051_);
lean_dec_ref(v_sorted_2049_);
lean_dec_ref(v_cands_2046_);
return v_res_2052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2053_, lean_object* v_x_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v___y_2057_; lean_object* v_snd_2061_; 
v_snd_2061_ = lean_ctor_get(v_a_2053_, 1);
switch(lean_obj_tag(v_snd_2061_))
{
case 0:
{
lean_object* v___x_2062_; 
v___x_2062_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2057_ = v___x_2062_;
goto v___jp_2056_;
}
case 1:
{
lean_object* v_children_2063_; 
v_children_2063_ = lean_ctor_get(v_snd_2061_, 1);
v___y_2057_ = v_children_2063_;
goto v___jp_2056_;
}
default: 
{
lean_object* v_children_2064_; 
v_children_2064_ = lean_ctor_get(v_snd_2061_, 2);
v___y_2057_ = v_children_2064_;
goto v___jp_2056_;
}
}
v___jp_2056_:
{
lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; 
v___x_2058_ = lean_array_get_size(v___y_2057_);
v___x_2059_ = lean_nat_add(v___y_2055_, v___x_2058_);
v___x_2060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
return v___x_2060_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2065_, lean_object* v_x_2066_, lean_object* v___y_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2065_, v_x_2066_, v___y_2067_);
lean_dec(v___y_2067_);
lean_dec_ref(v_a_2065_);
return v_res_2068_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_fst_2069_, lean_object* v_c_2070_, lean_object* v_h_x27_2071_, lean_object* v_____s_2072_){
_start:
{
uint64_t v___y_2074_; lean_object* v___y_2079_; lean_object* v_key_2082_; 
v_key_2082_ = lean_ctor_get(v_c_2070_, 0);
lean_inc(v_key_2082_);
v___y_2079_ = v_key_2082_;
goto v___jp_2078_;
v___jp_2073_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2075_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2075_, 0, v_fst_2069_);
lean_ctor_set(v___x_2075_, 1, v_c_2070_);
lean_ctor_set_uint64(v___x_2075_, sizeof(void*)*2, v___y_2074_);
v___x_2076_ = lean_array_push(v_____s_2072_, v___x_2075_);
v___x_2077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2077_, 0, v___x_2076_);
return v___x_2077_;
}
v___jp_2078_:
{
if (lean_obj_tag(v___y_2079_) == 0)
{
uint64_t v___x_2080_; 
v___x_2080_ = 1723ULL;
v___y_2074_ = v___x_2080_;
goto v___jp_2073_;
}
else
{
uint64_t v_hash_2081_; 
v_hash_2081_ = lean_ctor_get_uint64(v___y_2079_, sizeof(void*)*2);
lean_dec(v___y_2079_);
v___y_2074_ = v_hash_2081_;
goto v___jp_2073_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v___x_2083_, lean_object* v_p_2084_, lean_object* v_h_2085_, lean_object* v_____s_2086_){
_start:
{
lean_object* v_fst_2087_; lean_object* v_snd_2088_; lean_object* v___f_2089_; lean_object* v___y_2091_; 
v_fst_2087_ = lean_ctor_get(v_p_2084_, 0);
lean_inc(v_fst_2087_);
v_snd_2088_ = lean_ctor_get(v_p_2084_, 1);
lean_inc(v_snd_2088_);
lean_dec_ref(v_p_2084_);
v___f_2089_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1), 4, 1);
lean_closure_set(v___f_2089_, 0, v_fst_2087_);
switch(lean_obj_tag(v_snd_2088_))
{
case 0:
{
lean_object* v___x_2096_; 
lean_dec_ref_known(v_snd_2088_, 2);
v___x_2096_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2091_ = v___x_2096_;
goto v___jp_2090_;
}
case 1:
{
lean_object* v_children_2097_; 
v_children_2097_ = lean_ctor_get(v_snd_2088_, 1);
lean_inc_ref(v_children_2097_);
lean_dec_ref_known(v_snd_2088_, 2);
v___y_2091_ = v_children_2097_;
goto v___jp_2090_;
}
default: 
{
lean_object* v_children_2098_; 
v_children_2098_ = lean_ctor_get(v_snd_2088_, 2);
lean_inc_ref(v_children_2098_);
lean_dec_ref_known(v_snd_2088_, 3);
v___y_2091_ = v_children_2098_;
goto v___jp_2090_;
}
}
v___jp_2090_:
{
size_t v_sz_2092_; size_t v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; 
v_sz_2092_ = lean_array_size(v___y_2091_);
v___x_2093_ = ((size_t)0ULL);
v___x_2094_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2083_, v___y_2091_, v___f_2089_, v_sz_2092_, v___x_2093_, v_____s_2086_);
v___x_2095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2094_);
return v___x_2095_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v_a_2099_, lean_object* v_b_2100_){
_start:
{
uint64_t v_hash_2101_; lean_object* v_idx_2102_; uint64_t v_hash_2103_; lean_object* v_idx_2104_; uint8_t v___x_2105_; 
v_hash_2101_ = lean_ctor_get_uint64(v_a_2099_, sizeof(void*)*2);
v_idx_2102_ = lean_ctor_get(v_a_2099_, 0);
v_hash_2103_ = lean_ctor_get_uint64(v_b_2100_, sizeof(void*)*2);
v_idx_2104_ = lean_ctor_get(v_b_2100_, 0);
v___x_2105_ = lean_uint64_dec_lt(v_hash_2101_, v_hash_2103_);
if (v___x_2105_ == 0)
{
uint8_t v___x_2106_; 
v___x_2106_ = lean_uint64_dec_eq(v_hash_2101_, v_hash_2103_);
if (v___x_2106_ == 0)
{
return v___x_2106_;
}
else
{
uint8_t v___x_2107_; 
v___x_2107_ = lean_nat_dec_lt(v_idx_2102_, v_idx_2104_);
return v___x_2107_;
}
}
else
{
return v___x_2105_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v_a_2108_, lean_object* v_b_2109_){
_start:
{
uint8_t v_res_2110_; lean_object* v_r_2111_; 
v_res_2110_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v_a_2108_, v_b_2109_);
lean_dec_ref(v_b_2109_);
lean_dec_ref(v_a_2108_);
v_r_2111_ = lean_box(v_res_2110_);
return v_r_2111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2135_, lean_object* v_init_2136_, lean_object* v_single_2137_, lean_object* v_multi_2138_){
_start:
{
lean_object* v___f_2139_; lean_object* v___x_2140_; lean_object* v___f_2141_; lean_object* v_total_2142_; size_t v_sz_2143_; size_t v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; uint8_t v___x_2149_; 
v___f_2139_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2140_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2141_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2142_ = lean_unsigned_to_nat(0u);
v_sz_2143_ = lean_array_size(v_cands_2135_);
v___x_2144_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2135_);
v___x_2145_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2140_, v_cands_2135_, v___f_2139_, v_sz_2143_, v___x_2144_, v_total_2142_);
v___x_2146_ = lean_mk_empty_array_with_capacity(v___x_2145_);
lean_dec(v___x_2145_);
v___x_2147_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2140_, v_cands_2135_, v___f_2141_, v_sz_2143_, v___x_2144_, v___x_2146_);
v___x_2148_ = lean_array_get_size(v___x_2147_);
v___x_2149_ = lean_nat_dec_eq(v___x_2148_, v_total_2142_);
if (v___x_2149_ == 0)
{
lean_object* v___f_2150_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___y_2159_; uint8_t v___x_2161_; 
v___f_2150_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2156_ = lean_unsigned_to_nat(1u);
v___x_2157_ = lean_nat_sub(v___x_2148_, v___x_2156_);
v___x_2161_ = lean_nat_dec_le(v_total_2142_, v___x_2157_);
if (v___x_2161_ == 0)
{
lean_inc(v___x_2157_);
v___y_2159_ = v___x_2157_;
goto v___jp_2158_;
}
else
{
v___y_2159_ = v_total_2142_;
goto v___jp_2158_;
}
v___jp_2151_:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2154_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2150_, v___x_2148_, v___x_2147_, v___y_2152_, v___y_2153_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2153_);
v___x_2155_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2137_, v_multi_2138_, v___x_2154_, v_total_2142_, v_init_2136_);
lean_dec_ref(v___x_2154_);
return v___x_2155_;
}
v___jp_2158_:
{
uint8_t v___x_2160_; 
v___x_2160_ = lean_nat_dec_le(v___y_2159_, v___x_2157_);
if (v___x_2160_ == 0)
{
lean_dec(v___x_2157_);
lean_inc(v___y_2159_);
v___y_2152_ = v___y_2159_;
v___y_2153_ = v___y_2159_;
goto v___jp_2151_;
}
else
{
v___y_2152_ = v___y_2159_;
v___y_2153_ = v___x_2157_;
goto v___jp_2151_;
}
}
}
else
{
lean_object* v___x_2162_; 
v___x_2162_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2137_, v_multi_2138_, v___x_2147_, v_total_2142_, v_init_2136_);
lean_dec(v___x_2147_);
return v___x_2162_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2163_, lean_object* v_00_u03c3_2164_, lean_object* v_cands_2165_, lean_object* v_init_2166_, lean_object* v_single_2167_, lean_object* v_multi_2168_){
_start:
{
lean_object* v___f_2169_; lean_object* v___x_2170_; lean_object* v___f_2171_; lean_object* v_total_2172_; size_t v_sz_2173_; size_t v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; uint8_t v___x_2179_; 
v___f_2169_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2170_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2171_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2172_ = lean_unsigned_to_nat(0u);
v_sz_2173_ = lean_array_size(v_cands_2165_);
v___x_2174_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2165_);
v___x_2175_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2170_, v_cands_2165_, v___f_2169_, v_sz_2173_, v___x_2174_, v_total_2172_);
v___x_2176_ = lean_mk_empty_array_with_capacity(v___x_2175_);
lean_dec(v___x_2175_);
v___x_2177_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2170_, v_cands_2165_, v___f_2171_, v_sz_2173_, v___x_2174_, v___x_2176_);
v___x_2178_ = lean_array_get_size(v___x_2177_);
v___x_2179_ = lean_nat_dec_eq(v___x_2178_, v_total_2172_);
if (v___x_2179_ == 0)
{
lean_object* v___f_2180_; lean_object* v___y_2182_; lean_object* v___y_2183_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___y_2189_; uint8_t v___x_2191_; 
v___f_2180_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2186_ = lean_unsigned_to_nat(1u);
v___x_2187_ = lean_nat_sub(v___x_2178_, v___x_2186_);
v___x_2191_ = lean_nat_dec_le(v_total_2172_, v___x_2187_);
if (v___x_2191_ == 0)
{
lean_inc(v___x_2187_);
v___y_2189_ = v___x_2187_;
goto v___jp_2188_;
}
else
{
v___y_2189_ = v_total_2172_;
goto v___jp_2188_;
}
v___jp_2181_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2184_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2180_, v___x_2178_, v___x_2177_, v___y_2182_, v___y_2183_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2183_);
v___x_2185_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2167_, v_multi_2168_, v___x_2184_, v_total_2172_, v_init_2166_);
lean_dec_ref(v___x_2184_);
return v___x_2185_;
}
v___jp_2188_:
{
uint8_t v___x_2190_; 
v___x_2190_ = lean_nat_dec_le(v___y_2189_, v___x_2187_);
if (v___x_2190_ == 0)
{
lean_dec(v___x_2187_);
lean_inc(v___y_2189_);
v___y_2182_ = v___y_2189_;
v___y_2183_ = v___y_2189_;
goto v___jp_2181_;
}
else
{
v___y_2182_ = v___y_2189_;
v___y_2183_ = v___x_2187_;
goto v___jp_2181_;
}
}
}
else
{
lean_object* v___x_2192_; 
v___x_2192_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2167_, v_multi_2168_, v___x_2177_, v_total_2172_, v_init_2166_);
lean_dec(v___x_2177_);
return v___x_2192_;
}
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2195_, lean_object* v_as_2196_, size_t v_sz_2197_, size_t v_i_2198_, uint64_t v_b_2199_){
_start:
{
uint8_t v___x_2200_; 
v___x_2200_ = lean_usize_dec_lt(v_i_2198_, v_sz_2197_);
if (v___x_2200_ == 0)
{
return v_b_2199_;
}
else
{
lean_object* v_a_2201_; lean_object* v_fst_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; uint64_t v___x_2205_; uint64_t v___x_2206_; size_t v___x_2207_; size_t v___x_2208_; 
v_a_2201_ = lean_array_uget_borrowed(v_as_2196_, v_i_2198_);
v_fst_2202_ = lean_ctor_get(v_a_2201_, 0);
v___x_2203_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1));
v___x_2204_ = lean_array_get_borrowed(v___x_2203_, v_covered_2195_, v_fst_2202_);
v___x_2205_ = lean_unbox_uint64(v___x_2204_);
v___x_2206_ = lean_uint64_land(v_b_2199_, v___x_2205_);
v___x_2207_ = ((size_t)1ULL);
v___x_2208_ = lean_usize_add(v_i_2198_, v___x_2207_);
v_i_2198_ = v___x_2208_;
v_b_2199_ = v___x_2206_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2210_, lean_object* v_as_2211_, lean_object* v_sz_2212_, lean_object* v_i_2213_, lean_object* v_b_2214_){
_start:
{
size_t v_sz_boxed_2215_; size_t v_i_boxed_2216_; uint64_t v_b_boxed_2217_; uint64_t v_res_2218_; lean_object* v_r_2219_; 
v_sz_boxed_2215_ = lean_unbox_usize(v_sz_2212_);
lean_dec(v_sz_2212_);
v_i_boxed_2216_ = lean_unbox_usize(v_i_2213_);
lean_dec(v_i_2213_);
v_b_boxed_2217_ = lean_unbox_uint64(v_b_2214_);
lean_dec_ref(v_b_2214_);
v_res_2218_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2210_, v_as_2211_, v_sz_boxed_2215_, v_i_boxed_2216_, v_b_boxed_2217_);
lean_dec_ref(v_as_2211_);
lean_dec_ref(v_covered_2210_);
v_r_2219_ = lean_box_uint64(v_res_2218_);
return v_r_2219_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_p_2220_, lean_object* v_as_2221_, size_t v_sz_2222_, size_t v_i_2223_, lean_object* v_b_2224_){
_start:
{
uint8_t v___x_2225_; 
v___x_2225_ = lean_usize_dec_lt(v_i_2223_, v_sz_2222_);
if (v___x_2225_ == 0)
{
return v_b_2224_;
}
else
{
lean_object* v_a_2226_; uint64_t v___y_2228_; lean_object* v___y_2236_; lean_object* v_key_2239_; 
v_a_2226_ = lean_array_uget_borrowed(v_as_2221_, v_i_2223_);
v_key_2239_ = lean_ctor_get(v_a_2226_, 0);
v___y_2236_ = v_key_2239_;
goto v___jp_2235_;
v___jp_2227_:
{
lean_object* v_fst_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; size_t v___x_2232_; size_t v___x_2233_; 
v_fst_2229_ = lean_ctor_get(v_p_2220_, 0);
lean_inc(v_a_2226_);
lean_inc(v_fst_2229_);
v___x_2230_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2230_, 0, v_fst_2229_);
lean_ctor_set(v___x_2230_, 1, v_a_2226_);
lean_ctor_set_uint64(v___x_2230_, sizeof(void*)*2, v___y_2228_);
v___x_2231_ = lean_array_push(v_b_2224_, v___x_2230_);
v___x_2232_ = ((size_t)1ULL);
v___x_2233_ = lean_usize_add(v_i_2223_, v___x_2232_);
v_i_2223_ = v___x_2233_;
v_b_2224_ = v___x_2231_;
goto _start;
}
v___jp_2235_:
{
if (lean_obj_tag(v___y_2236_) == 0)
{
uint64_t v___x_2237_; 
v___x_2237_ = 1723ULL;
v___y_2228_ = v___x_2237_;
goto v___jp_2227_;
}
else
{
uint64_t v_hash_2238_; 
v_hash_2238_ = lean_ctor_get_uint64(v___y_2236_, sizeof(void*)*2);
v___y_2228_ = v_hash_2238_;
goto v___jp_2227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_p_2240_, lean_object* v_as_2241_, lean_object* v_sz_2242_, lean_object* v_i_2243_, lean_object* v_b_2244_){
_start:
{
size_t v_sz_boxed_2245_; size_t v_i_boxed_2246_; lean_object* v_res_2247_; 
v_sz_boxed_2245_ = lean_unbox_usize(v_sz_2242_);
lean_dec(v_sz_2242_);
v_i_boxed_2246_ = lean_unbox_usize(v_i_2243_);
lean_dec(v_i_2243_);
v_res_2247_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2240_, v_as_2241_, v_sz_boxed_2245_, v_i_boxed_2246_, v_b_2244_);
lean_dec_ref(v_as_2241_);
lean_dec_ref(v_p_2240_);
return v_res_2247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2248_, lean_object* v_as_2249_, size_t v_sz_2250_, size_t v_i_2251_, lean_object* v_b_2252_){
_start:
{
uint8_t v___x_2253_; 
v___x_2253_ = lean_usize_dec_lt(v_i_2251_, v_sz_2250_);
if (v___x_2253_ == 0)
{
return v_b_2252_;
}
else
{
lean_object* v_a_2254_; lean_object* v___y_2256_; lean_object* v_snd_2263_; 
v_a_2254_ = lean_array_uget_borrowed(v_as_2249_, v_i_2251_);
v_snd_2263_ = lean_ctor_get(v_a_2254_, 1);
switch(lean_obj_tag(v_snd_2263_))
{
case 0:
{
lean_object* v___x_2264_; 
v___x_2264_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2256_ = v___x_2264_;
goto v___jp_2255_;
}
case 1:
{
lean_object* v_children_2265_; 
v_children_2265_ = lean_ctor_get(v_snd_2263_, 1);
v___y_2256_ = v_children_2265_;
goto v___jp_2255_;
}
default: 
{
lean_object* v_children_2266_; 
v_children_2266_ = lean_ctor_get(v_snd_2263_, 2);
v___y_2256_ = v_children_2266_;
goto v___jp_2255_;
}
}
v___jp_2255_:
{
size_t v_sz_2257_; size_t v___x_2258_; lean_object* v___x_2259_; size_t v___x_2260_; size_t v___x_2261_; 
v_sz_2257_ = lean_array_size(v___y_2256_);
v___x_2258_ = ((size_t)0ULL);
v___x_2259_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_a_2254_, v___y_2256_, v_sz_2257_, v___x_2258_, v_b_2252_);
v___x_2260_ = ((size_t)1ULL);
v___x_2261_ = lean_usize_add(v_i_2251_, v___x_2260_);
v_i_2251_ = v___x_2261_;
v_b_2252_ = v___x_2259_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2267_, lean_object* v_as_2268_, lean_object* v_sz_2269_, lean_object* v_i_2270_, lean_object* v_b_2271_){
_start:
{
size_t v_sz_boxed_2272_; size_t v_i_boxed_2273_; lean_object* v_res_2274_; 
v_sz_boxed_2272_ = lean_unbox_usize(v_sz_2269_);
lean_dec(v_sz_2269_);
v_i_boxed_2273_ = lean_unbox_usize(v_i_2270_);
lean_dec(v_i_2270_);
v_res_2274_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2267_, v_as_2268_, v_sz_boxed_2272_, v_i_boxed_2273_, v_b_2271_);
lean_dec_ref(v_as_2268_);
lean_dec_ref(v_cands_2267_);
return v_res_2274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object* v_as_2275_, size_t v_i_2276_, size_t v_stop_2277_, lean_object* v_b_2278_){
_start:
{
lean_object* v___y_2280_; uint8_t v___x_2284_; 
v___x_2284_ = lean_usize_dec_eq(v_i_2276_, v_stop_2277_);
if (v___x_2284_ == 0)
{
lean_object* v___x_2285_; lean_object* v_fst_2286_; lean_object* v_snd_2287_; lean_object* v___x_2289_; uint8_t v_isShared_2290_; uint8_t v_isSharedCheck_2298_; 
v___x_2285_ = lean_array_uget(v_as_2275_, v_i_2276_);
v_fst_2286_ = lean_ctor_get(v___x_2285_, 0);
v_snd_2287_ = lean_ctor_get(v___x_2285_, 1);
v_isSharedCheck_2298_ = !lean_is_exclusive(v___x_2285_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2289_ = v___x_2285_;
v_isShared_2290_ = v_isSharedCheck_2298_;
goto v_resetjp_2288_;
}
else
{
lean_inc(v_snd_2287_);
lean_inc(v_fst_2286_);
lean_dec(v___x_2285_);
v___x_2289_ = lean_box(0);
v_isShared_2290_ = v_isSharedCheck_2298_;
goto v_resetjp_2288_;
}
v_resetjp_2288_:
{
lean_object* v_val_2292_; 
if (lean_obj_tag(v_snd_2287_) == 1)
{
lean_dec_ref_known(v_snd_2287_, 2);
lean_del_object(v___x_2289_);
lean_dec(v_fst_2286_);
v___y_2280_ = v_b_2278_;
goto v___jp_2279_;
}
else
{
lean_object* v_val_2297_; 
v_val_2297_ = lean_ctor_get(v_snd_2287_, 1);
lean_inc(v_val_2297_);
lean_dec(v_snd_2287_);
v_val_2292_ = v_val_2297_;
goto v___jp_2291_;
}
v___jp_2291_:
{
lean_object* v___x_2294_; 
if (v_isShared_2290_ == 0)
{
lean_ctor_set(v___x_2289_, 1, v_fst_2286_);
lean_ctor_set(v___x_2289_, 0, v_val_2292_);
v___x_2294_ = v___x_2289_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v_val_2292_);
lean_ctor_set(v_reuseFailAlloc_2296_, 1, v_fst_2286_);
v___x_2294_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
lean_object* v___x_2295_; 
v___x_2295_ = lean_array_push(v_b_2278_, v___x_2294_);
v___y_2280_ = v___x_2295_;
goto v___jp_2279_;
}
}
}
}
else
{
return v_b_2278_;
}
v___jp_2279_:
{
size_t v___x_2281_; size_t v___x_2282_; 
v___x_2281_ = ((size_t)1ULL);
v___x_2282_ = lean_usize_add(v_i_2276_, v___x_2281_);
v_i_2276_ = v___x_2282_;
v_b_2278_ = v___y_2280_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object* v_as_2299_, lean_object* v_i_2300_, lean_object* v_stop_2301_, lean_object* v_b_2302_){
_start:
{
size_t v_i_boxed_2303_; size_t v_stop_boxed_2304_; lean_object* v_res_2305_; 
v_i_boxed_2303_ = lean_unbox_usize(v_i_2300_);
lean_dec(v_i_2300_);
v_stop_boxed_2304_ = lean_unbox_usize(v_stop_2301_);
lean_dec(v_stop_2301_);
v_res_2305_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2299_, v_i_boxed_2303_, v_stop_boxed_2304_, v_b_2302_);
lean_dec_ref(v_as_2299_);
return v_res_2305_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2308_, lean_object* v_start_2309_, lean_object* v_stop_2310_){
_start:
{
lean_object* v___x_2311_; uint8_t v___x_2312_; 
v___x_2311_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2312_ = lean_nat_dec_lt(v_start_2309_, v_stop_2310_);
if (v___x_2312_ == 0)
{
return v___x_2311_;
}
else
{
lean_object* v___x_2313_; uint8_t v___x_2314_; 
v___x_2313_ = lean_array_get_size(v_as_2308_);
v___x_2314_ = lean_nat_dec_le(v_stop_2310_, v___x_2313_);
if (v___x_2314_ == 0)
{
uint8_t v___x_2315_; 
v___x_2315_ = lean_nat_dec_lt(v_start_2309_, v___x_2313_);
if (v___x_2315_ == 0)
{
return v___x_2311_;
}
else
{
size_t v___x_2316_; size_t v___x_2317_; lean_object* v___x_2318_; 
v___x_2316_ = lean_usize_of_nat(v_start_2309_);
v___x_2317_ = lean_usize_of_nat(v___x_2313_);
v___x_2318_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2308_, v___x_2316_, v___x_2317_, v___x_2311_);
return v___x_2318_;
}
}
else
{
size_t v___x_2319_; size_t v___x_2320_; lean_object* v___x_2321_; 
v___x_2319_ = lean_usize_of_nat(v_start_2309_);
v___x_2320_ = lean_usize_of_nat(v_stop_2310_);
v___x_2321_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2308_, v___x_2319_, v___x_2320_, v___x_2311_);
return v___x_2321_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2322_, lean_object* v_start_2323_, lean_object* v_stop_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2322_, v_start_2323_, v_stop_2324_);
lean_dec(v_stop_2324_);
lean_dec(v_start_2323_);
lean_dec_ref(v_as_2322_);
return v_res_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_hi_2326_, lean_object* v_pivot_2327_, lean_object* v_as_2328_, lean_object* v_i_2329_, lean_object* v_k_2330_){
_start:
{
uint8_t v___x_2341_; 
v___x_2341_ = lean_nat_dec_lt(v_k_2330_, v_hi_2326_);
if (v___x_2341_ == 0)
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
lean_dec(v_k_2330_);
v___x_2342_ = lean_array_fswap(v_as_2328_, v_i_2329_, v_hi_2326_);
v___x_2343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2343_, 0, v_i_2329_);
lean_ctor_set(v___x_2343_, 1, v___x_2342_);
return v___x_2343_;
}
else
{
lean_object* v___x_2344_; uint64_t v_hash_2345_; lean_object* v_idx_2346_; uint64_t v_hash_2347_; lean_object* v_idx_2348_; uint8_t v___x_2349_; 
v___x_2344_ = lean_array_fget_borrowed(v_as_2328_, v_k_2330_);
v_hash_2345_ = lean_ctor_get_uint64(v___x_2344_, sizeof(void*)*2);
v_idx_2346_ = lean_ctor_get(v___x_2344_, 0);
v_hash_2347_ = lean_ctor_get_uint64(v_pivot_2327_, sizeof(void*)*2);
v_idx_2348_ = lean_ctor_get(v_pivot_2327_, 0);
v___x_2349_ = lean_uint64_dec_lt(v_hash_2345_, v_hash_2347_);
if (v___x_2349_ == 0)
{
uint8_t v___x_2350_; 
v___x_2350_ = lean_uint64_dec_eq(v_hash_2345_, v_hash_2347_);
if (v___x_2350_ == 0)
{
goto v___jp_2337_;
}
else
{
uint8_t v___x_2351_; 
v___x_2351_ = lean_nat_dec_lt(v_idx_2346_, v_idx_2348_);
if (v___x_2351_ == 0)
{
goto v___jp_2337_;
}
else
{
goto v___jp_2331_;
}
}
}
else
{
goto v___jp_2331_;
}
}
v___jp_2331_:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; 
v___x_2332_ = lean_array_fswap(v_as_2328_, v_i_2329_, v_k_2330_);
v___x_2333_ = lean_unsigned_to_nat(1u);
v___x_2334_ = lean_nat_add(v_i_2329_, v___x_2333_);
lean_dec(v_i_2329_);
v___x_2335_ = lean_nat_add(v_k_2330_, v___x_2333_);
lean_dec(v_k_2330_);
v_as_2328_ = v___x_2332_;
v_i_2329_ = v___x_2334_;
v_k_2330_ = v___x_2335_;
goto _start;
}
v___jp_2337_:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2338_ = lean_unsigned_to_nat(1u);
v___x_2339_ = lean_nat_add(v_k_2330_, v___x_2338_);
lean_dec(v_k_2330_);
v_k_2330_ = v___x_2339_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2352_, lean_object* v_pivot_2353_, lean_object* v_as_2354_, lean_object* v_i_2355_, lean_object* v_k_2356_){
_start:
{
lean_object* v_res_2357_; 
v_res_2357_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2352_, v_pivot_2353_, v_as_2354_, v_i_2355_, v_k_2356_);
lean_dec_ref(v_pivot_2353_);
lean_dec(v_hi_2352_);
return v_res_2357_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_n_2358_, lean_object* v_as_2359_, lean_object* v_lo_2360_, lean_object* v_hi_2361_){
_start:
{
lean_object* v___y_2363_; uint8_t v___x_2373_; 
v___x_2373_ = lean_nat_dec_lt(v_lo_2360_, v_hi_2361_);
if (v___x_2373_ == 0)
{
lean_dec(v_lo_2360_);
return v_as_2359_;
}
else
{
lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v_mid_2376_; lean_object* v___y_2378_; lean_object* v___y_2384_; lean_object* v___x_2389_; lean_object* v___x_2390_; uint8_t v___x_2391_; 
v___x_2374_ = lean_nat_add(v_lo_2360_, v_hi_2361_);
v___x_2375_ = lean_unsigned_to_nat(1u);
v_mid_2376_ = lean_nat_shiftr(v___x_2374_, v___x_2375_);
lean_dec(v___x_2374_);
v___x_2389_ = lean_array_fget_borrowed(v_as_2359_, v_mid_2376_);
v___x_2390_ = lean_array_fget_borrowed(v_as_2359_, v_lo_2360_);
v___x_2391_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2389_, v___x_2390_);
if (v___x_2391_ == 0)
{
v___y_2384_ = v_as_2359_;
goto v___jp_2383_;
}
else
{
lean_object* v___x_2392_; 
v___x_2392_ = lean_array_fswap(v_as_2359_, v_lo_2360_, v_mid_2376_);
v___y_2384_ = v___x_2392_;
goto v___jp_2383_;
}
v___jp_2377_:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; uint8_t v___x_2381_; 
v___x_2379_ = lean_array_fget_borrowed(v___y_2378_, v_mid_2376_);
v___x_2380_ = lean_array_fget_borrowed(v___y_2378_, v_hi_2361_);
v___x_2381_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2379_, v___x_2380_);
if (v___x_2381_ == 0)
{
lean_dec(v_mid_2376_);
v___y_2363_ = v___y_2378_;
goto v___jp_2362_;
}
else
{
lean_object* v___x_2382_; 
v___x_2382_ = lean_array_fswap(v___y_2378_, v_mid_2376_, v_hi_2361_);
lean_dec(v_mid_2376_);
v___y_2363_ = v___x_2382_;
goto v___jp_2362_;
}
}
v___jp_2383_:
{
lean_object* v___x_2385_; lean_object* v___x_2386_; uint8_t v___x_2387_; 
v___x_2385_ = lean_array_fget_borrowed(v___y_2384_, v_hi_2361_);
v___x_2386_ = lean_array_fget_borrowed(v___y_2384_, v_lo_2360_);
v___x_2387_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2385_, v___x_2386_);
if (v___x_2387_ == 0)
{
v___y_2378_ = v___y_2384_;
goto v___jp_2377_;
}
else
{
lean_object* v___x_2388_; 
v___x_2388_ = lean_array_fswap(v___y_2384_, v_lo_2360_, v_hi_2361_);
v___y_2378_ = v___x_2388_;
goto v___jp_2377_;
}
}
}
v___jp_2362_:
{
lean_object* v_pivot_2364_; lean_object* v___x_2365_; lean_object* v_fst_2366_; lean_object* v_snd_2367_; uint8_t v___x_2368_; 
v_pivot_2364_ = lean_array_fget(v___y_2363_, v_hi_2361_);
lean_inc_n(v_lo_2360_, 2);
v___x_2365_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2361_, v_pivot_2364_, v___y_2363_, v_lo_2360_, v_lo_2360_);
lean_dec(v_pivot_2364_);
v_fst_2366_ = lean_ctor_get(v___x_2365_, 0);
lean_inc(v_fst_2366_);
v_snd_2367_ = lean_ctor_get(v___x_2365_, 1);
lean_inc(v_snd_2367_);
lean_dec_ref(v___x_2365_);
v___x_2368_ = lean_nat_dec_le(v_hi_2361_, v_fst_2366_);
if (v___x_2368_ == 0)
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; 
v___x_2369_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2358_, v_snd_2367_, v_lo_2360_, v_fst_2366_);
v___x_2370_ = lean_unsigned_to_nat(1u);
v___x_2371_ = lean_nat_add(v_fst_2366_, v___x_2370_);
lean_dec(v_fst_2366_);
v_as_2359_ = v___x_2369_;
v_lo_2360_ = v___x_2371_;
goto _start;
}
else
{
lean_dec(v_fst_2366_);
lean_dec(v_lo_2360_);
return v_snd_2367_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_n_2393_, lean_object* v_as_2394_, lean_object* v_lo_2395_, lean_object* v_hi_2396_){
_start:
{
lean_object* v_res_2397_; 
v_res_2397_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2393_, v_as_2394_, v_lo_2395_, v_hi_2396_);
lean_dec(v_hi_2396_);
lean_dec(v_n_2393_);
return v_res_2397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_as_2398_, size_t v_sz_2399_, size_t v_i_2400_, lean_object* v_b_2401_){
_start:
{
lean_object* v___y_2403_; uint8_t v___x_2409_; 
v___x_2409_ = lean_usize_dec_lt(v_i_2400_, v_sz_2399_);
if (v___x_2409_ == 0)
{
return v_b_2401_;
}
else
{
lean_object* v_a_2410_; lean_object* v_snd_2411_; 
v_a_2410_ = lean_array_uget_borrowed(v_as_2398_, v_i_2400_);
v_snd_2411_ = lean_ctor_get(v_a_2410_, 1);
switch(lean_obj_tag(v_snd_2411_))
{
case 0:
{
lean_object* v___x_2412_; 
v___x_2412_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2403_ = v___x_2412_;
goto v___jp_2402_;
}
case 1:
{
lean_object* v_children_2413_; 
v_children_2413_ = lean_ctor_get(v_snd_2411_, 1);
v___y_2403_ = v_children_2413_;
goto v___jp_2402_;
}
default: 
{
lean_object* v_children_2414_; 
v_children_2414_ = lean_ctor_get(v_snd_2411_, 2);
v___y_2403_ = v_children_2414_;
goto v___jp_2402_;
}
}
}
v___jp_2402_:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; size_t v___x_2406_; size_t v___x_2407_; 
v___x_2404_ = lean_array_get_size(v___y_2403_);
v___x_2405_ = lean_nat_add(v_b_2401_, v___x_2404_);
lean_dec(v_b_2401_);
v___x_2406_ = ((size_t)1ULL);
v___x_2407_ = lean_usize_add(v_i_2400_, v___x_2406_);
v_i_2400_ = v___x_2407_;
v_b_2401_ = v___x_2405_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_as_2415_, lean_object* v_sz_2416_, lean_object* v_i_2417_, lean_object* v_b_2418_){
_start:
{
size_t v_sz_boxed_2419_; size_t v_i_boxed_2420_; lean_object* v_res_2421_; 
v_sz_boxed_2419_ = lean_unbox_usize(v_sz_2416_);
lean_dec(v_sz_2416_);
v_i_boxed_2420_ = lean_unbox_usize(v_i_2417_);
lean_dec(v_i_2417_);
v_res_2421_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2415_, v_sz_boxed_2419_, v_i_boxed_2420_, v_b_2418_);
lean_dec_ref(v_as_2415_);
return v_res_2421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_covered_2422_, lean_object* v_cands_2423_, lean_object* v_sorted_2424_, lean_object* v_idx_2425_, lean_object* v_s_2426_){
_start:
{
lean_object* v___x_2427_; uint8_t v___x_2428_; 
v___x_2427_ = lean_array_get_size(v_sorted_2424_);
v___x_2428_ = lean_nat_dec_lt(v_idx_2425_, v___x_2427_);
if (v___x_2428_ == 0)
{
lean_dec(v_idx_2425_);
return v_s_2426_;
}
else
{
lean_object* v___x_2429_; uint64_t v_hash_2430_; lean_object* v_idx_2431_; lean_object* v_c_2432_; lean_object* v___x_2433_; lean_object* v_idx_2434_; uint8_t v___x_2435_; 
v___x_2429_ = lean_array_fget_borrowed(v_sorted_2424_, v_idx_2425_);
v_hash_2430_ = lean_ctor_get_uint64(v___x_2429_, sizeof(void*)*2);
v_idx_2431_ = lean_ctor_get(v___x_2429_, 0);
v_c_2432_ = lean_ctor_get(v___x_2429_, 1);
v___x_2433_ = lean_unsigned_to_nat(1u);
v_idx_2434_ = lean_nat_add(v_idx_2425_, v___x_2433_);
lean_dec(v_idx_2425_);
v___x_2435_ = lean_nat_dec_lt(v_idx_2434_, v___x_2427_);
if (v___x_2435_ == 0)
{
v_idx_2425_ = v_idx_2434_;
goto _start;
}
else
{
lean_object* v___x_2437_; uint64_t v_hash_2438_; uint8_t v___x_2439_; 
v___x_2437_ = lean_array_fget_borrowed(v_sorted_2424_, v_idx_2434_);
v_hash_2438_ = lean_ctor_get_uint64(v___x_2437_, sizeof(void*)*2);
v___x_2439_ = lean_uint64_dec_eq(v_hash_2438_, v_hash_2430_);
if (v___x_2439_ == 0)
{
v_idx_2425_ = v_idx_2434_;
goto _start;
}
else
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v_val_2445_; lean_object* v_fst_2446_; lean_object* v_snd_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
lean_inc_ref(v_c_2432_);
lean_inc(v_idx_2431_);
v___x_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2441_, 0, v_idx_2431_);
lean_ctor_set(v___x_2441_, 1, v_c_2432_);
v___x_2442_ = lean_mk_empty_array_with_capacity(v___x_2433_);
lean_inc_ref(v___x_2442_);
v___x_2443_ = lean_array_push(v___x_2442_, v___x_2441_);
v___x_2444_ = lean_array_push(v___x_2442_, v___x_2443_);
v_val_2445_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2424_, v_hash_2430_, v_idx_2434_, v___x_2444_);
v_fst_2446_ = lean_ctor_get(v_val_2445_, 0);
lean_inc(v_fst_2446_);
v_snd_2447_ = lean_ctor_get(v_val_2445_, 1);
lean_inc(v_snd_2447_);
lean_dec_ref(v_val_2445_);
v___x_2448_ = lean_unsigned_to_nat(0u);
v___x_2449_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2422_, v_fst_2446_, v___x_2448_, v_s_2426_);
lean_dec(v_fst_2446_);
v_idx_2425_ = v_snd_2447_;
v_s_2426_ = v___x_2449_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2451_, lean_object* v_key_2452_, lean_object* v_cands_2453_, lean_object* v_acc_2454_){
_start:
{
lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2465_; lean_object* v___y_2466_; lean_object* v___y_2467_; lean_object* v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2473_; lean_object* v_acc_2474_; lean_object* v___x_2495_; lean_object* v___x_2496_; uint8_t v___x_2497_; 
v___x_2495_ = lean_array_get_size(v_covered_2451_);
v___x_2496_ = lean_unsigned_to_nat(0u);
v___x_2497_ = lean_nat_dec_eq(v___x_2495_, v___x_2496_);
if (v___x_2497_ == 0)
{
uint64_t v_common_2498_; size_t v_sz_2499_; size_t v___x_2500_; uint64_t v___x_2501_; uint64_t v___x_2502_; uint8_t v___x_2503_; 
v_common_2498_ = 18446744073709551615ULL;
v_sz_2499_ = lean_array_size(v_cands_2453_);
v___x_2500_ = ((size_t)0ULL);
v___x_2501_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2451_, v_cands_2453_, v_sz_2499_, v___x_2500_, v_common_2498_);
v___x_2502_ = 0ULL;
v___x_2503_ = lean_uint64_dec_eq(v___x_2501_, v___x_2502_);
if (v___x_2503_ == 0)
{
lean_dec(v_key_2452_);
return v_acc_2454_;
}
else
{
goto v___jp_2486_;
}
}
else
{
goto v___jp_2486_;
}
v___jp_2455_:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2462_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_2459_, v___y_2460_, v___y_2456_, v___y_2461_);
lean_dec(v___y_2461_);
lean_dec(v___y_2459_);
v___x_2463_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2451_, v_cands_2453_, v___x_2462_, v___y_2458_, v___y_2457_);
lean_dec_ref(v___x_2462_);
return v___x_2463_;
}
v___jp_2464_:
{
uint8_t v___x_2471_; 
v___x_2471_ = lean_nat_dec_le(v___y_2470_, v___y_2469_);
if (v___x_2471_ == 0)
{
lean_dec(v___y_2469_);
lean_inc(v___y_2470_);
v___y_2456_ = v___y_2470_;
v___y_2457_ = v___y_2465_;
v___y_2458_ = v___y_2467_;
v___y_2459_ = v___y_2466_;
v___y_2460_ = v___y_2468_;
v___y_2461_ = v___y_2470_;
goto v___jp_2455_;
}
else
{
v___y_2456_ = v___y_2470_;
v___y_2457_ = v___y_2465_;
v___y_2458_ = v___y_2467_;
v___y_2459_ = v___y_2466_;
v___y_2460_ = v___y_2468_;
v___y_2461_ = v___y_2469_;
goto v___jp_2455_;
}
}
v___jp_2472_:
{
size_t v_sz_2475_; size_t v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; uint8_t v___x_2481_; 
v_sz_2475_ = lean_array_size(v_cands_2453_);
v___x_2476_ = ((size_t)0ULL);
lean_inc(v___y_2473_);
v___x_2477_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2453_, v_sz_2475_, v___x_2476_, v___y_2473_);
v___x_2478_ = lean_mk_empty_array_with_capacity(v___x_2477_);
lean_dec(v___x_2477_);
v___x_2479_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2453_, v_cands_2453_, v_sz_2475_, v___x_2476_, v___x_2478_);
v___x_2480_ = lean_array_get_size(v___x_2479_);
v___x_2481_ = lean_nat_dec_eq(v___x_2480_, v___y_2473_);
if (v___x_2481_ == 0)
{
lean_object* v___x_2482_; lean_object* v___x_2483_; uint8_t v___x_2484_; 
v___x_2482_ = lean_unsigned_to_nat(1u);
v___x_2483_ = lean_nat_sub(v___x_2480_, v___x_2482_);
v___x_2484_ = lean_nat_dec_le(v___y_2473_, v___x_2483_);
if (v___x_2484_ == 0)
{
lean_inc(v___x_2483_);
v___y_2465_ = v_acc_2474_;
v___y_2466_ = v___x_2480_;
v___y_2467_ = v___y_2473_;
v___y_2468_ = v___x_2479_;
v___y_2469_ = v___x_2483_;
v___y_2470_ = v___x_2483_;
goto v___jp_2464_;
}
else
{
lean_inc(v___y_2473_);
v___y_2465_ = v_acc_2474_;
v___y_2466_ = v___x_2480_;
v___y_2467_ = v___y_2473_;
v___y_2468_ = v___x_2479_;
v___y_2469_ = v___x_2483_;
v___y_2470_ = v___y_2473_;
goto v___jp_2464_;
}
}
else
{
lean_object* v___x_2485_; 
v___x_2485_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2451_, v_cands_2453_, v___x_2479_, v___y_2473_, v_acc_2474_);
lean_dec_ref(v___x_2479_);
return v___x_2485_;
}
}
v___jp_2486_:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v_entries_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; uint8_t v___x_2492_; 
v___x_2487_ = lean_unsigned_to_nat(0u);
v___x_2488_ = lean_array_get_size(v_cands_2453_);
v_entries_2489_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2453_, v___x_2487_, v___x_2488_);
v___x_2490_ = lean_unsigned_to_nat(1u);
v___x_2491_ = lean_array_get_size(v_entries_2489_);
v___x_2492_ = lean_nat_dec_lt(v___x_2490_, v___x_2491_);
if (v___x_2492_ == 0)
{
lean_dec_ref(v_entries_2489_);
lean_dec(v_key_2452_);
v___y_2473_ = v___x_2487_;
v_acc_2474_ = v_acc_2454_;
goto v___jp_2472_;
}
else
{
lean_object* v___x_2493_; lean_object* v_acc_2494_; 
v___x_2493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2493_, 0, v_key_2452_);
lean_ctor_set(v___x_2493_, 1, v_entries_2489_);
v_acc_2494_ = lean_array_push(v_acc_2454_, v___x_2493_);
v___y_2473_ = v___x_2487_;
v_acc_2474_ = v_acc_2494_;
goto v___jp_2472_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object* v_covered_2504_, lean_object* v_groups_2505_, lean_object* v_k_2506_, lean_object* v_s_2507_){
_start:
{
lean_object* v___x_2508_; uint8_t v___x_2509_; 
v___x_2508_ = lean_array_get_size(v_groups_2505_);
v___x_2509_ = lean_nat_dec_lt(v_k_2506_, v___x_2508_);
if (v___x_2509_ == 0)
{
lean_dec(v_k_2506_);
return v_s_2507_;
}
else
{
lean_object* v_g_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; uint8_t v___x_2514_; 
v_g_2510_ = lean_array_fget_borrowed(v_groups_2505_, v_k_2506_);
v___x_2511_ = lean_unsigned_to_nat(1u);
v___x_2512_ = lean_nat_add(v_k_2506_, v___x_2511_);
lean_dec(v_k_2506_);
v___x_2513_ = lean_array_get_size(v_g_2510_);
v___x_2514_ = lean_nat_dec_eq(v___x_2513_, v___x_2511_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v_snd_2518_; lean_object* v_key_2519_; lean_object* v___x_2520_; 
v___x_2515_ = lean_unsigned_to_nat(0u);
v___x_2516_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2517_ = lean_array_get_borrowed(v___x_2516_, v_g_2510_, v___x_2515_);
v_snd_2518_ = lean_ctor_get(v___x_2517_, 1);
v_key_2519_ = lean_ctor_get(v_snd_2518_, 0);
lean_inc(v_key_2519_);
v___x_2520_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2504_, v_key_2519_, v_g_2510_, v_s_2507_);
v_k_2506_ = v___x_2512_;
v_s_2507_ = v___x_2520_;
goto _start;
}
else
{
v_k_2506_ = v___x_2512_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object* v_covered_2523_, lean_object* v_groups_2524_, lean_object* v_k_2525_, lean_object* v_s_2526_){
_start:
{
lean_object* v_res_2527_; 
v_res_2527_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2523_, v_groups_2524_, v_k_2525_, v_s_2526_);
lean_dec_ref(v_groups_2524_);
lean_dec_ref(v_covered_2523_);
return v_res_2527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_covered_2528_, lean_object* v_cands_2529_, lean_object* v_sorted_2530_, lean_object* v_idx_2531_, lean_object* v_s_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2528_, v_cands_2529_, v_sorted_2530_, v_idx_2531_, v_s_2532_);
lean_dec_ref(v_sorted_2530_);
lean_dec_ref(v_cands_2529_);
lean_dec_ref(v_covered_2528_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2534_, lean_object* v_key_2535_, lean_object* v_cands_2536_, lean_object* v_acc_2537_){
_start:
{
lean_object* v_res_2538_; 
v_res_2538_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2534_, v_key_2535_, v_cands_2536_, v_acc_2537_);
lean_dec_ref(v_cands_2536_);
lean_dec_ref(v_covered_2534_);
return v_res_2538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2539_, lean_object* v_covered_2540_, lean_object* v_key_2541_, lean_object* v_cands_2542_, lean_object* v_acc_2543_){
_start:
{
lean_object* v___x_2544_; 
v___x_2544_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2540_, v_key_2541_, v_cands_2542_, v_acc_2543_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2545_, lean_object* v_covered_2546_, lean_object* v_key_2547_, lean_object* v_cands_2548_, lean_object* v_acc_2549_){
_start:
{
lean_object* v_res_2550_; 
v_res_2550_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2545_, v_covered_2546_, v_key_2547_, v_cands_2548_, v_acc_2549_);
lean_dec_ref(v_cands_2548_);
lean_dec_ref(v_covered_2546_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2551_, lean_object* v_p_2552_, lean_object* v_cands_2553_, lean_object* v_as_2554_, size_t v_sz_2555_, size_t v_i_2556_, lean_object* v_b_2557_){
_start:
{
lean_object* v___x_2558_; 
v___x_2558_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2552_, v_as_2554_, v_sz_2555_, v_i_2556_, v_b_2557_);
return v___x_2558_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2559_, lean_object* v_p_2560_, lean_object* v_cands_2561_, lean_object* v_as_2562_, lean_object* v_sz_2563_, lean_object* v_i_2564_, lean_object* v_b_2565_){
_start:
{
size_t v_sz_boxed_2566_; size_t v_i_boxed_2567_; lean_object* v_res_2568_; 
v_sz_boxed_2566_ = lean_unbox_usize(v_sz_2563_);
lean_dec(v_sz_2563_);
v_i_boxed_2567_ = lean_unbox_usize(v_i_2564_);
lean_dec(v_i_2564_);
v_res_2568_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2559_, v_p_2560_, v_cands_2561_, v_as_2562_, v_sz_boxed_2566_, v_i_boxed_2567_, v_b_2565_);
lean_dec_ref(v_as_2562_);
lean_dec_ref(v_cands_2561_);
lean_dec_ref(v_p_2560_);
return v_res_2568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2569_, lean_object* v_as_2570_, size_t v_sz_2571_, size_t v_i_2572_, lean_object* v_b_2573_){
_start:
{
lean_object* v___x_2574_; 
v___x_2574_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2570_, v_sz_2571_, v_i_2572_, v_b_2573_);
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_2575_, lean_object* v_as_2576_, lean_object* v_sz_2577_, lean_object* v_i_2578_, lean_object* v_b_2579_){
_start:
{
size_t v_sz_boxed_2580_; size_t v_i_boxed_2581_; lean_object* v_res_2582_; 
v_sz_boxed_2580_ = lean_unbox_usize(v_sz_2577_);
lean_dec(v_sz_2577_);
v_i_boxed_2581_ = lean_unbox_usize(v_i_2578_);
lean_dec(v_i_2578_);
v_res_2582_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_2575_, v_as_2576_, v_sz_boxed_2580_, v_i_boxed_2581_, v_b_2579_);
lean_dec_ref(v_as_2576_);
return v_res_2582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_2583_, lean_object* v_cands_2584_, lean_object* v_as_2585_, size_t v_sz_2586_, size_t v_i_2587_, lean_object* v_b_2588_){
_start:
{
lean_object* v___x_2589_; 
v___x_2589_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2584_, v_as_2585_, v_sz_2586_, v_i_2587_, v_b_2588_);
return v___x_2589_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_2590_, lean_object* v_cands_2591_, lean_object* v_as_2592_, lean_object* v_sz_2593_, lean_object* v_i_2594_, lean_object* v_b_2595_){
_start:
{
size_t v_sz_boxed_2596_; size_t v_i_boxed_2597_; lean_object* v_res_2598_; 
v_sz_boxed_2596_ = lean_unbox_usize(v_sz_2593_);
lean_dec(v_sz_2593_);
v_i_boxed_2597_ = lean_unbox_usize(v_i_2594_);
lean_dec(v_i_2594_);
v_res_2598_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_2590_, v_cands_2591_, v_as_2592_, v_sz_boxed_2596_, v_i_boxed_2597_, v_b_2595_);
lean_dec_ref(v_as_2592_);
lean_dec_ref(v_cands_2591_);
return v_res_2598_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_2599_, lean_object* v_n_2600_, lean_object* v_as_2601_, lean_object* v_lo_2602_, lean_object* v_hi_2603_, lean_object* v_w_2604_, lean_object* v_hlo_2605_, lean_object* v_hhi_2606_){
_start:
{
lean_object* v___x_2607_; 
v___x_2607_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2600_, v_as_2601_, v_lo_2602_, v_hi_2603_);
return v___x_2607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_2608_, lean_object* v_n_2609_, lean_object* v_as_2610_, lean_object* v_lo_2611_, lean_object* v_hi_2612_, lean_object* v_w_2613_, lean_object* v_hlo_2614_, lean_object* v_hhi_2615_){
_start:
{
lean_object* v_res_2616_; 
v_res_2616_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_2608_, v_n_2609_, v_as_2610_, v_lo_2611_, v_hi_2612_, v_w_2613_, v_hlo_2614_, v_hhi_2615_);
lean_dec(v_hi_2612_);
lean_dec(v_n_2609_);
return v_res_2616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_2617_, lean_object* v_covered_2618_, lean_object* v_cands_2619_, lean_object* v_sorted_2620_, lean_object* v_idx_2621_, lean_object* v_s_2622_){
_start:
{
lean_object* v___x_2623_; 
v___x_2623_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2618_, v_cands_2619_, v_sorted_2620_, v_idx_2621_, v_s_2622_);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_2624_, lean_object* v_covered_2625_, lean_object* v_cands_2626_, lean_object* v_sorted_2627_, lean_object* v_idx_2628_, lean_object* v_s_2629_){
_start:
{
lean_object* v_res_2630_; 
v_res_2630_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_2624_, v_covered_2625_, v_cands_2626_, v_sorted_2627_, v_idx_2628_, v_s_2629_);
lean_dec_ref(v_sorted_2627_);
lean_dec_ref(v_cands_2626_);
lean_dec_ref(v_covered_2625_);
return v_res_2630_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_2631_, lean_object* v_as_2632_, lean_object* v_start_2633_, lean_object* v_stop_2634_){
_start:
{
lean_object* v___x_2635_; 
v___x_2635_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2632_, v_start_2633_, v_stop_2634_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_2636_, lean_object* v_as_2637_, lean_object* v_start_2638_, lean_object* v_stop_2639_){
_start:
{
lean_object* v_res_2640_; 
v_res_2640_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_2636_, v_as_2637_, v_start_2638_, v_stop_2639_);
lean_dec(v_stop_2639_);
lean_dec(v_start_2638_);
lean_dec_ref(v_as_2637_);
return v_res_2640_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_2641_, lean_object* v_covered_2642_, lean_object* v_as_2643_, size_t v_sz_2644_, size_t v_i_2645_, uint64_t v_b_2646_){
_start:
{
uint64_t v___x_2647_; 
v___x_2647_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2642_, v_as_2643_, v_sz_2644_, v_i_2645_, v_b_2646_);
return v___x_2647_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_2648_, lean_object* v_covered_2649_, lean_object* v_as_2650_, lean_object* v_sz_2651_, lean_object* v_i_2652_, lean_object* v_b_2653_){
_start:
{
size_t v_sz_boxed_2654_; size_t v_i_boxed_2655_; uint64_t v_b_boxed_2656_; uint64_t v_res_2657_; lean_object* v_r_2658_; 
v_sz_boxed_2654_ = lean_unbox_usize(v_sz_2651_);
lean_dec(v_sz_2651_);
v_i_boxed_2655_ = lean_unbox_usize(v_i_2652_);
lean_dec(v_i_2652_);
v_b_boxed_2656_ = lean_unbox_uint64(v_b_2653_);
lean_dec_ref(v_b_2653_);
v_res_2657_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_2648_, v_covered_2649_, v_as_2650_, v_sz_boxed_2654_, v_i_boxed_2655_, v_b_boxed_2656_);
lean_dec_ref(v_as_2650_);
lean_dec_ref(v_covered_2649_);
v_r_2658_ = lean_box_uint64(v_res_2657_);
return v_r_2658_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_2659_, lean_object* v_n_2660_, lean_object* v_lo_2661_, lean_object* v_hi_2662_, lean_object* v_hhi_2663_, lean_object* v_pivot_2664_, lean_object* v_as_2665_, lean_object* v_i_2666_, lean_object* v_k_2667_, lean_object* v_ilo_2668_, lean_object* v_ik_2669_, lean_object* v_w_2670_){
_start:
{
lean_object* v___x_2671_; 
v___x_2671_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2662_, v_pivot_2664_, v_as_2665_, v_i_2666_, v_k_2667_);
return v___x_2671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_2672_, lean_object* v_n_2673_, lean_object* v_lo_2674_, lean_object* v_hi_2675_, lean_object* v_hhi_2676_, lean_object* v_pivot_2677_, lean_object* v_as_2678_, lean_object* v_i_2679_, lean_object* v_k_2680_, lean_object* v_ilo_2681_, lean_object* v_ik_2682_, lean_object* v_w_2683_){
_start:
{
lean_object* v_res_2684_; 
v_res_2684_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_2672_, v_n_2673_, v_lo_2674_, v_hi_2675_, v_hhi_2676_, v_pivot_2677_, v_as_2678_, v_i_2679_, v_k_2680_, v_ilo_2681_, v_ik_2682_, v_w_2683_);
lean_dec_ref(v_pivot_2677_);
lean_dec(v_hi_2675_);
lean_dec(v_lo_2674_);
lean_dec(v_n_2673_);
return v_res_2684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object* v_00_u03b1_2685_, lean_object* v_covered_2686_, lean_object* v_cands_2687_, lean_object* v_groups_2688_, lean_object* v_hgroups_2689_, lean_object* v_k_2690_, lean_object* v_s_2691_){
_start:
{
lean_object* v___x_2692_; 
v___x_2692_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2686_, v_groups_2688_, v_k_2690_, v_s_2691_);
return v___x_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2693_, lean_object* v_covered_2694_, lean_object* v_cands_2695_, lean_object* v_groups_2696_, lean_object* v_hgroups_2697_, lean_object* v_k_2698_, lean_object* v_s_2699_){
_start:
{
lean_object* v_res_2700_; 
v_res_2700_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(v_00_u03b1_2693_, v_covered_2694_, v_cands_2695_, v_groups_2696_, v_hgroups_2697_, v_k_2698_, v_s_2699_);
lean_dec_ref(v_groups_2696_);
lean_dec_ref(v_cands_2695_);
lean_dec_ref(v_covered_2694_);
return v_res_2700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object* v_00_u03b1_2701_, lean_object* v_as_2702_, size_t v_i_2703_, size_t v_stop_2704_, lean_object* v_b_2705_){
_start:
{
lean_object* v___x_2706_; 
v___x_2706_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2702_, v_i_2703_, v_stop_2704_, v_b_2705_);
return v___x_2706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2707_, lean_object* v_as_2708_, lean_object* v_i_2709_, lean_object* v_stop_2710_, lean_object* v_b_2711_){
_start:
{
size_t v_i_boxed_2712_; size_t v_stop_boxed_2713_; lean_object* v_res_2714_; 
v_i_boxed_2712_ = lean_unbox_usize(v_i_2709_);
lean_dec(v_i_2709_);
v_stop_boxed_2713_ = lean_unbox_usize(v_stop_2710_);
lean_dec(v_stop_2710_);
v_res_2714_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(v_00_u03b1_2707_, v_as_2708_, v_i_boxed_2712_, v_stop_boxed_2713_, v_b_2711_);
lean_dec_ref(v_as_2708_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_2717_, lean_object* v_covered_2718_){
_start:
{
lean_object* v___x_2719_; lean_object* v___x_2720_; uint8_t v___x_2721_; 
v___x_2719_ = lean_array_get_size(v_trees_2717_);
v___x_2720_ = lean_unsigned_to_nat(2u);
v___x_2721_ = lean_nat_dec_lt(v___x_2719_, v___x_2720_);
if (v___x_2721_ == 0)
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; 
v___x_2722_ = lean_box(0);
v___x_2723_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_2724_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2718_, v___x_2722_, v_trees_2717_, v___x_2723_);
return v___x_2724_;
}
else
{
lean_object* v___x_2725_; 
v___x_2725_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_2725_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_2726_, lean_object* v_covered_2727_){
_start:
{
lean_object* v_res_2728_; 
v_res_2728_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2726_, v_covered_2727_);
lean_dec_ref(v_covered_2727_);
lean_dec_ref(v_trees_2726_);
return v_res_2728_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_2729_, lean_object* v_trees_2730_, lean_object* v_covered_2731_){
_start:
{
lean_object* v___x_2732_; 
v___x_2732_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2730_, v_covered_2731_);
return v___x_2732_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_2733_, lean_object* v_trees_2734_, lean_object* v_covered_2735_){
_start:
{
lean_object* v_res_2736_; 
v_res_2736_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_2733_, v_trees_2734_, v_covered_2735_);
lean_dec_ref(v_covered_2735_);
lean_dec_ref(v_trees_2734_);
return v_res_2736_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_2737_, lean_object* v_i_2738_, lean_object* v_c_2739_){
_start:
{
lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2740_, 0, v_i_2738_);
lean_ctor_set(v___x_2740_, 1, v_c_2739_);
v___x_2741_ = lean_array_push(v_cs_2737_, v___x_2740_);
return v___x_2741_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_2742_, lean_object* v_cands_2743_, lean_object* v_x_2744_){
_start:
{
lean_object* v_res_2745_; 
v_res_2745_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_2742_, v_cands_2743_, v_x_2744_);
lean_dec_ref(v_cands_2743_);
return v_res_2745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_2746_, lean_object* v_key_2747_, lean_object* v_cands_2748_){
_start:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; uint8_t v___x_2751_; 
v___x_2749_ = lean_array_get_size(v_cands_2748_);
v___x_2750_ = lean_unsigned_to_nat(1u);
v___x_2751_ = lean_nat_dec_eq(v___x_2749_, v___x_2750_);
if (v___x_2751_ == 0)
{
lean_object* v___f_2752_; lean_object* v___y_2754_; lean_object* v___x_2757_; lean_object* v_entries_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; uint8_t v___x_2761_; 
lean_inc_ref(v_cands_2748_);
lean_inc_ref(v_resolve_2746_);
v___f_2752_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2752_, 0, v_resolve_2746_);
lean_closure_set(v___f_2752_, 1, v_cands_2748_);
v___x_2757_ = lean_unsigned_to_nat(0u);
v_entries_2758_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2748_, v___x_2757_, v___x_2749_);
lean_dec_ref(v_cands_2748_);
v___x_2759_ = lean_array_get_size(v_entries_2758_);
v___x_2760_ = lean_unsigned_to_nat(2u);
v___x_2761_ = lean_nat_dec_lt(v___x_2759_, v___x_2760_);
if (v___x_2761_ == 0)
{
lean_object* v___x_2762_; 
v___x_2762_ = lean_apply_1(v_resolve_2746_, v_entries_2758_);
v___y_2754_ = v___x_2762_;
goto v___jp_2753_;
}
else
{
uint8_t v___x_2763_; 
lean_dec_ref(v_resolve_2746_);
v___x_2763_ = lean_nat_dec_lt(v___x_2757_, v___x_2759_);
if (v___x_2763_ == 0)
{
lean_object* v___x_2764_; 
lean_dec_ref(v_entries_2758_);
v___x_2764_ = lean_box(0);
v___y_2754_ = v___x_2764_;
goto v___jp_2753_;
}
else
{
lean_object* v___x_2765_; lean_object* v___x_2766_; 
v___x_2765_ = lean_array_fget(v_entries_2758_, v___x_2757_);
lean_dec_ref(v_entries_2758_);
v___x_2766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2766_, 0, v___x_2765_);
v___y_2754_ = v___x_2766_;
goto v___jp_2753_;
}
}
v___jp_2753_:
{
lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2755_ = lean_mk_thunk(v___f_2752_);
v___x_2756_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_2756_, 0, v_key_2747_);
lean_ctor_set(v___x_2756_, 1, v___y_2754_);
lean_ctor_set(v___x_2756_, 2, v___x_2755_);
return v___x_2756_;
}
}
else
{
lean_object* v___x_2767_; lean_object* v___x_2768_; lean_object* v___x_2769_; lean_object* v_fst_2770_; lean_object* v_snd_2771_; lean_object* v___x_2773_; uint8_t v_isShared_2774_; uint8_t v_isSharedCheck_2778_; 
lean_dec(v_key_2747_);
lean_dec_ref(v_resolve_2746_);
v___x_2767_ = lean_unsigned_to_nat(0u);
v___x_2768_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2769_ = lean_array_get(v___x_2768_, v_cands_2748_, v___x_2767_);
lean_dec_ref(v_cands_2748_);
v_fst_2770_ = lean_ctor_get(v___x_2769_, 0);
v_snd_2771_ = lean_ctor_get(v___x_2769_, 1);
v_isSharedCheck_2778_ = !lean_is_exclusive(v___x_2769_);
if (v_isSharedCheck_2778_ == 0)
{
v___x_2773_ = v___x_2769_;
v_isShared_2774_ = v_isSharedCheck_2778_;
goto v_resetjp_2772_;
}
else
{
lean_inc(v_snd_2771_);
lean_inc(v_fst_2770_);
lean_dec(v___x_2769_);
v___x_2773_ = lean_box(0);
v_isShared_2774_ = v_isSharedCheck_2778_;
goto v_resetjp_2772_;
}
v_resetjp_2772_:
{
lean_object* v___x_2776_; 
if (v_isShared_2774_ == 0)
{
v___x_2776_ = v___x_2773_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v_fst_2770_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v_snd_2771_);
v___x_2776_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
return v___x_2776_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_2779_, lean_object* v_groups_2780_, lean_object* v_k_2781_, lean_object* v_s_2782_){
_start:
{
lean_object* v___x_2783_; uint8_t v___x_2784_; 
v___x_2783_ = lean_array_get_size(v_groups_2780_);
v___x_2784_ = lean_nat_dec_lt(v_k_2781_, v___x_2783_);
if (v___x_2784_ == 0)
{
lean_dec(v_k_2781_);
lean_dec_ref(v_resolve_2779_);
return v_s_2782_;
}
else
{
lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v_g_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___y_2791_; lean_object* v___x_2795_; uint8_t v___x_2796_; 
v___x_2785_ = lean_unsigned_to_nat(0u);
v___x_2786_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_2787_ = lean_array_fget_borrowed(v_groups_2780_, v_k_2781_);
v___x_2788_ = lean_unsigned_to_nat(1u);
v___x_2789_ = lean_nat_add(v_k_2781_, v___x_2788_);
lean_dec(v_k_2781_);
v___x_2795_ = lean_array_get_size(v_g_2787_);
v___x_2796_ = lean_nat_dec_eq(v___x_2795_, v___x_2788_);
if (v___x_2796_ == 0)
{
lean_object* v___x_2797_; lean_object* v_snd_2798_; lean_object* v_key_2799_; 
v___x_2797_ = lean_array_get_borrowed(v___x_2786_, v_g_2787_, v___x_2785_);
v_snd_2798_ = lean_ctor_get(v___x_2797_, 1);
v_key_2799_ = lean_ctor_get(v_snd_2798_, 0);
lean_inc(v_key_2799_);
v___y_2791_ = v_key_2799_;
goto v___jp_2790_;
}
else
{
lean_object* v___x_2800_; lean_object* v_fst_2801_; lean_object* v_snd_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2811_; 
v___x_2800_ = lean_array_get(v___x_2786_, v_g_2787_, v___x_2785_);
v_fst_2801_ = lean_ctor_get(v___x_2800_, 0);
v_snd_2802_ = lean_ctor_get(v___x_2800_, 1);
v_isSharedCheck_2811_ = !lean_is_exclusive(v___x_2800_);
if (v_isSharedCheck_2811_ == 0)
{
v___x_2804_ = v___x_2800_;
v_isShared_2805_ = v_isSharedCheck_2811_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_snd_2802_);
lean_inc(v_fst_2801_);
lean_dec(v___x_2800_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2811_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2807_; 
if (v_isShared_2805_ == 0)
{
v___x_2807_ = v___x_2804_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2810_; 
v_reuseFailAlloc_2810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2810_, 0, v_fst_2801_);
lean_ctor_set(v_reuseFailAlloc_2810_, 1, v_snd_2802_);
v___x_2807_ = v_reuseFailAlloc_2810_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
lean_object* v___x_2808_; 
v___x_2808_ = lean_array_push(v_s_2782_, v___x_2807_);
v_k_2781_ = v___x_2789_;
v_s_2782_ = v___x_2808_;
goto _start;
}
}
}
v___jp_2790_:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
lean_inc(v_g_2787_);
lean_inc_ref(v_resolve_2779_);
v___x_2792_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2779_, v___y_2791_, v_g_2787_);
v___x_2793_ = lean_array_push(v_s_2782_, v___x_2792_);
v_k_2781_ = v___x_2789_;
v_s_2782_ = v___x_2793_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_2812_, lean_object* v_cands_2813_, lean_object* v_sorted_2814_, lean_object* v_idx_2815_, lean_object* v_s_2816_){
_start:
{
lean_object* v___x_2817_; uint8_t v___x_2818_; 
v___x_2817_ = lean_array_get_size(v_sorted_2814_);
v___x_2818_ = lean_nat_dec_lt(v_idx_2815_, v___x_2817_);
if (v___x_2818_ == 0)
{
lean_dec(v_idx_2815_);
lean_dec_ref(v_resolve_2812_);
return v_s_2816_;
}
else
{
lean_object* v___x_2819_; uint64_t v_hash_2820_; lean_object* v_idx_2821_; lean_object* v_c_2822_; lean_object* v___x_2823_; lean_object* v_idx_2824_; uint8_t v___x_2825_; 
v___x_2819_ = lean_array_fget_borrowed(v_sorted_2814_, v_idx_2815_);
v_hash_2820_ = lean_ctor_get_uint64(v___x_2819_, sizeof(void*)*2);
v_idx_2821_ = lean_ctor_get(v___x_2819_, 0);
v_c_2822_ = lean_ctor_get(v___x_2819_, 1);
v___x_2823_ = lean_unsigned_to_nat(1u);
v_idx_2824_ = lean_nat_add(v_idx_2815_, v___x_2823_);
lean_dec(v_idx_2815_);
v___x_2825_ = lean_nat_dec_lt(v_idx_2824_, v___x_2817_);
if (v___x_2825_ == 0)
{
lean_object* v___x_2826_; 
lean_inc_ref(v_c_2822_);
lean_inc(v_idx_2821_);
v___x_2826_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2816_, v_idx_2821_, v_c_2822_);
v_idx_2815_ = v_idx_2824_;
v_s_2816_ = v___x_2826_;
goto _start;
}
else
{
lean_object* v___x_2828_; uint64_t v_hash_2829_; uint8_t v___x_2830_; 
v___x_2828_ = lean_array_fget_borrowed(v_sorted_2814_, v_idx_2824_);
v_hash_2829_ = lean_ctor_get_uint64(v___x_2828_, sizeof(void*)*2);
v___x_2830_ = lean_uint64_dec_eq(v_hash_2829_, v_hash_2820_);
if (v___x_2830_ == 0)
{
lean_object* v___x_2831_; 
lean_inc_ref(v_c_2822_);
lean_inc(v_idx_2821_);
v___x_2831_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2816_, v_idx_2821_, v_c_2822_);
v_idx_2815_ = v_idx_2824_;
v_s_2816_ = v___x_2831_;
goto _start;
}
else
{
lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v_val_2837_; lean_object* v_fst_2838_; lean_object* v_snd_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; 
lean_inc_ref(v_c_2822_);
lean_inc(v_idx_2821_);
v___x_2833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2833_, 0, v_idx_2821_);
lean_ctor_set(v___x_2833_, 1, v_c_2822_);
v___x_2834_ = lean_mk_empty_array_with_capacity(v___x_2823_);
lean_inc_ref(v___x_2834_);
v___x_2835_ = lean_array_push(v___x_2834_, v___x_2833_);
v___x_2836_ = lean_array_push(v___x_2834_, v___x_2835_);
v_val_2837_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2814_, v_hash_2820_, v_idx_2824_, v___x_2836_);
v_fst_2838_ = lean_ctor_get(v_val_2837_, 0);
lean_inc(v_fst_2838_);
v_snd_2839_ = lean_ctor_get(v_val_2837_, 1);
lean_inc(v_snd_2839_);
lean_dec_ref(v_val_2837_);
v___x_2840_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_2812_);
v___x_2841_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2812_, v_fst_2838_, v___x_2840_, v_s_2816_);
lean_dec(v_fst_2838_);
v_idx_2815_ = v_snd_2839_;
v_s_2816_ = v___x_2841_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_2843_, lean_object* v_cands_2844_){
_start:
{
lean_object* v___x_2845_; lean_object* v___x_2846_; size_t v_sz_2847_; size_t v___x_2848_; lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___y_2854_; lean_object* v___y_2855_; uint8_t v___x_2858_; 
v___x_2845_ = lean_unsigned_to_nat(0u);
v___x_2846_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_2847_ = lean_array_size(v_cands_2844_);
v___x_2848_ = ((size_t)0ULL);
v___x_2849_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2844_, v_sz_2847_, v___x_2848_, v___x_2845_);
v___x_2850_ = lean_mk_empty_array_with_capacity(v___x_2849_);
lean_dec(v___x_2849_);
v___x_2851_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2844_, v_cands_2844_, v_sz_2847_, v___x_2848_, v___x_2850_);
v___x_2852_ = lean_array_get_size(v___x_2851_);
v___x_2858_ = lean_nat_dec_eq(v___x_2852_, v___x_2845_);
if (v___x_2858_ == 0)
{
lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___y_2862_; uint8_t v___x_2864_; 
v___x_2859_ = lean_unsigned_to_nat(1u);
v___x_2860_ = lean_nat_sub(v___x_2852_, v___x_2859_);
v___x_2864_ = lean_nat_dec_le(v___x_2845_, v___x_2860_);
if (v___x_2864_ == 0)
{
lean_inc(v___x_2860_);
v___y_2862_ = v___x_2860_;
goto v___jp_2861_;
}
else
{
v___y_2862_ = v___x_2845_;
goto v___jp_2861_;
}
v___jp_2861_:
{
uint8_t v___x_2863_; 
v___x_2863_ = lean_nat_dec_le(v___y_2862_, v___x_2860_);
if (v___x_2863_ == 0)
{
lean_dec(v___x_2860_);
lean_inc(v___y_2862_);
v___y_2854_ = v___y_2862_;
v___y_2855_ = v___y_2862_;
goto v___jp_2853_;
}
else
{
v___y_2854_ = v___y_2862_;
v___y_2855_ = v___x_2860_;
goto v___jp_2853_;
}
}
}
else
{
lean_object* v___x_2865_; 
v___x_2865_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2843_, v_cands_2844_, v___x_2851_, v___x_2845_, v___x_2846_);
lean_dec_ref(v___x_2851_);
return v___x_2865_;
}
v___jp_2853_:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2856_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___x_2852_, v___x_2851_, v___y_2854_, v___y_2855_);
lean_dec(v___y_2855_);
v___x_2857_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2843_, v_cands_2844_, v___x_2856_, v___x_2845_, v___x_2846_);
lean_dec_ref(v___x_2856_);
return v___x_2857_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_2866_, lean_object* v_cands_2867_, lean_object* v_x_2868_){
_start:
{
lean_object* v___x_2869_; 
v___x_2869_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2866_, v_cands_2867_);
return v___x_2869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_2870_, lean_object* v_cands_2871_){
_start:
{
lean_object* v_res_2872_; 
v_res_2872_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2870_, v_cands_2871_);
lean_dec_ref(v_cands_2871_);
return v_res_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_2873_, lean_object* v_cands_2874_, lean_object* v_sorted_2875_, lean_object* v_idx_2876_, lean_object* v_s_2877_){
_start:
{
lean_object* v_res_2878_; 
v_res_2878_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2873_, v_cands_2874_, v_sorted_2875_, v_idx_2876_, v_s_2877_);
lean_dec_ref(v_sorted_2875_);
lean_dec_ref(v_cands_2874_);
return v_res_2878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_2879_, lean_object* v_groups_2880_, lean_object* v_k_2881_, lean_object* v_s_2882_){
_start:
{
lean_object* v_res_2883_; 
v_res_2883_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2879_, v_groups_2880_, v_k_2881_, v_s_2882_);
lean_dec_ref(v_groups_2880_);
return v_res_2883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_2884_, lean_object* v_resolve_2885_, lean_object* v_cands_2886_){
_start:
{
lean_object* v___x_2887_; 
v___x_2887_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2885_, v_cands_2886_);
return v___x_2887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_2888_, lean_object* v_resolve_2889_, lean_object* v_cands_2890_){
_start:
{
lean_object* v_res_2891_; 
v_res_2891_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_2888_, v_resolve_2889_, v_cands_2890_);
lean_dec_ref(v_cands_2890_);
return v_res_2891_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_2892_, lean_object* v_resolve_2893_, lean_object* v_key_2894_, lean_object* v_cands_2895_){
_start:
{
lean_object* v___x_2896_; 
v___x_2896_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2893_, v_key_2894_, v_cands_2895_);
return v___x_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_2897_, lean_object* v_resolve_2898_, lean_object* v_cands_2899_, lean_object* v_sorted_2900_, lean_object* v_idx_2901_, lean_object* v_s_2902_){
_start:
{
lean_object* v___x_2903_; 
v___x_2903_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2898_, v_cands_2899_, v_sorted_2900_, v_idx_2901_, v_s_2902_);
return v___x_2903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_2904_, lean_object* v_resolve_2905_, lean_object* v_cands_2906_, lean_object* v_sorted_2907_, lean_object* v_idx_2908_, lean_object* v_s_2909_){
_start:
{
lean_object* v_res_2910_; 
v_res_2910_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_2904_, v_resolve_2905_, v_cands_2906_, v_sorted_2907_, v_idx_2908_, v_s_2909_);
lean_dec_ref(v_sorted_2907_);
lean_dec_ref(v_cands_2906_);
return v_res_2910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_2911_, lean_object* v_resolve_2912_, lean_object* v_cands_2913_, lean_object* v_groups_2914_, lean_object* v_hgroups_2915_, lean_object* v_k_2916_, lean_object* v_s_2917_){
_start:
{
lean_object* v___x_2918_; 
v___x_2918_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2912_, v_groups_2914_, v_k_2916_, v_s_2917_);
return v___x_2918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2919_, lean_object* v_resolve_2920_, lean_object* v_cands_2921_, lean_object* v_groups_2922_, lean_object* v_hgroups_2923_, lean_object* v_k_2924_, lean_object* v_s_2925_){
_start:
{
lean_object* v_res_2926_; 
v_res_2926_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_2919_, v_resolve_2920_, v_cands_2921_, v_groups_2922_, v_hgroups_2923_, v_k_2924_, v_s_2925_);
lean_dec_ref(v_groups_2922_);
lean_dec_ref(v_cands_2921_);
return v_res_2926_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_2927_, lean_object* v_resolve_2928_){
_start:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; 
v___x_2929_ = lean_box(0);
v___x_2930_ = lean_box(0);
v___x_2931_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2928_, v___x_2930_, v_trees_2927_);
v___x_2932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2932_, 0, v___x_2929_);
lean_ctor_set(v___x_2932_, 1, v___x_2931_);
return v___x_2932_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_2933_, lean_object* v_trees_2934_, lean_object* v_resolve_2935_){
_start:
{
lean_object* v___x_2936_; 
v___x_2936_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_2934_, v_resolve_2935_);
return v___x_2936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_2938_, lean_object* v_f_2939_, lean_object* v_a_2940_){
_start:
{
switch(lean_obj_tag(v_a_2940_))
{
case 0:
{
lean_dec_ref(v_f_2939_);
return v_a_2940_;
}
case 1:
{
lean_object* v_key_2941_; lean_object* v_entry_x3f_2942_; lean_object* v_children_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; 
v_key_2941_ = lean_ctor_get(v_a_2940_, 0);
v_entry_x3f_2942_ = lean_ctor_get(v_a_2940_, 1);
v_children_2943_ = lean_ctor_get(v_a_2940_, 2);
v___x_2944_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_2945_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_2946_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_2944_, v_children_2943_, v___x_2945_, v_n_2938_);
if (lean_obj_tag(v___x_2946_) == 0)
{
lean_dec_ref(v_f_2939_);
return v_a_2940_;
}
else
{
lean_object* v_val_2947_; lean_object* v___x_2948_; uint8_t v___x_2949_; 
v_val_2947_ = lean_ctor_get(v___x_2946_, 0);
lean_inc(v_val_2947_);
lean_dec_ref_known(v___x_2946_, 1);
v___x_2948_ = lean_array_get_size(v_children_2943_);
v___x_2949_ = lean_nat_dec_lt(v_val_2947_, v___x_2948_);
if (v___x_2949_ == 0)
{
lean_dec(v_val_2947_);
lean_dec_ref(v_f_2939_);
return v_a_2940_;
}
else
{
lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2961_; 
lean_inc_ref(v_children_2943_);
lean_inc(v_entry_x3f_2942_);
lean_inc(v_key_2941_);
v_isSharedCheck_2961_ = !lean_is_exclusive(v_a_2940_);
if (v_isSharedCheck_2961_ == 0)
{
lean_object* v_unused_2962_; lean_object* v_unused_2963_; lean_object* v_unused_2964_; 
v_unused_2962_ = lean_ctor_get(v_a_2940_, 2);
lean_dec(v_unused_2962_);
v_unused_2963_ = lean_ctor_get(v_a_2940_, 1);
lean_dec(v_unused_2963_);
v_unused_2964_ = lean_ctor_get(v_a_2940_, 0);
lean_dec(v_unused_2964_);
v___x_2951_ = v_a_2940_;
v_isShared_2952_ = v_isSharedCheck_2961_;
goto v_resetjp_2950_;
}
else
{
lean_dec(v_a_2940_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2961_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v_v_2953_; lean_object* v___x_2954_; lean_object* v_xs_x27_2955_; lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v___x_2959_; 
v_v_2953_ = lean_array_fget(v_children_2943_, v_val_2947_);
v___x_2954_ = lean_box(0);
v_xs_x27_2955_ = lean_array_fset(v_children_2943_, v_val_2947_, v___x_2954_);
v___x_2956_ = lean_apply_1(v_f_2939_, v_v_2953_);
v___x_2957_ = lean_array_fset(v_xs_x27_2955_, v_val_2947_, v___x_2956_);
lean_dec(v_val_2947_);
if (v_isShared_2952_ == 0)
{
lean_ctor_set(v___x_2951_, 2, v___x_2957_);
v___x_2959_ = v___x_2951_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v_key_2941_);
lean_ctor_set(v_reuseFailAlloc_2960_, 1, v_entry_x3f_2942_);
lean_ctor_set(v_reuseFailAlloc_2960_, 2, v___x_2957_);
v___x_2959_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
return v___x_2959_;
}
}
}
}
}
default: 
{
lean_object* v_key_2965_; lean_object* v_entry_x3f_2966_; lean_object* v_children_2967_; lean_object* v___x_2969_; uint8_t v_isShared_2970_; uint8_t v_isSharedCheck_2976_; 
v_key_2965_ = lean_ctor_get(v_a_2940_, 0);
v_entry_x3f_2966_ = lean_ctor_get(v_a_2940_, 1);
v_children_2967_ = lean_ctor_get(v_a_2940_, 2);
v_isSharedCheck_2976_ = !lean_is_exclusive(v_a_2940_);
if (v_isSharedCheck_2976_ == 0)
{
v___x_2969_ = v_a_2940_;
v_isShared_2970_ = v_isSharedCheck_2976_;
goto v_resetjp_2968_;
}
else
{
lean_inc(v_children_2967_);
lean_inc(v_entry_x3f_2966_);
lean_inc(v_key_2965_);
lean_dec(v_a_2940_);
v___x_2969_ = lean_box(0);
v_isShared_2970_ = v_isSharedCheck_2976_;
goto v_resetjp_2968_;
}
v_resetjp_2968_:
{
lean_object* v___x_2971_; lean_object* v___x_2973_; 
v___x_2971_ = lean_thunk_get_own(v_children_2967_);
lean_dec_ref(v_children_2967_);
if (v_isShared_2970_ == 0)
{
lean_ctor_set_tag(v___x_2969_, 1);
lean_ctor_set(v___x_2969_, 2, v___x_2971_);
v___x_2973_ = v___x_2969_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2975_; 
v_reuseFailAlloc_2975_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2975_, 0, v_key_2965_);
lean_ctor_set(v_reuseFailAlloc_2975_, 1, v_entry_x3f_2966_);
lean_ctor_set(v_reuseFailAlloc_2975_, 2, v___x_2971_);
v___x_2973_ = v_reuseFailAlloc_2975_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
v_a_2940_ = v___x_2973_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_2977_, lean_object* v_f_2978_, lean_object* v_a_2979_){
_start:
{
lean_object* v_res_2980_; 
v_res_2980_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_2977_, v_f_2978_, v_a_2979_);
lean_dec(v_n_2977_);
return v_res_2980_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_2981_, lean_object* v_n_2982_, lean_object* v_f_2983_, lean_object* v_a_2984_){
_start:
{
lean_object* v___x_2985_; 
v___x_2985_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_2982_, v_f_2983_, v_a_2984_);
return v___x_2985_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_2986_, lean_object* v_n_2987_, lean_object* v_f_2988_, lean_object* v_a_2989_){
_start:
{
lean_object* v_res_2990_; 
v_res_2990_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_2986_, v_n_2987_, v_f_2988_, v_a_2989_);
lean_dec(v_n_2987_);
return v_res_2990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_2991_, lean_object* v_n_2992_, lean_object* v_f_2993_){
_start:
{
if (lean_obj_tag(v_n_2992_) == 0)
{
lean_object* v___x_2994_; 
v___x_2994_ = lean_apply_1(v_f_2993_, v_t_2991_);
return v___x_2994_;
}
else
{
lean_object* v_pre_2995_; lean_object* v___x_2996_; 
v_pre_2995_ = lean_ctor_get(v_n_2992_, 0);
lean_inc(v_pre_2995_);
v___x_2996_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_2996_, 0, lean_box(0));
lean_closure_set(v___x_2996_, 1, v_n_2992_);
lean_closure_set(v___x_2996_, 2, v_f_2993_);
v_n_2992_ = v_pre_2995_;
v_f_2993_ = v___x_2996_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_2998_, lean_object* v_t_2999_, lean_object* v_n_3000_, lean_object* v_f_3001_){
_start:
{
lean_object* v___x_3002_; 
v___x_3002_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_2999_, v_n_3000_, v_f_3001_);
return v___x_3002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_3003_, lean_object* v_____x_3004_){
_start:
{
lean_object* v___x_3005_; lean_object* v___x_3006_; 
v___x_3005_ = lean_box(0);
v___x_3006_ = lean_apply_2(v___f_3003_, v___x_3005_, v_____x_3004_);
return v___x_3006_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3007_, lean_object* v_children_3008_, lean_object* v_inst_3009_, lean_object* v___f_3010_, lean_object* v_____r_3011_, lean_object* v_s_3012_){
_start:
{
lean_object* v_toPure_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; uint8_t v___x_3017_; 
v_toPure_3013_ = lean_ctor_get(v_toApplicative_3007_, 1);
lean_inc(v_toPure_3013_);
lean_dec_ref(v_toApplicative_3007_);
v___x_3014_ = lean_thunk_get_own(v_children_3008_);
v___x_3015_ = lean_unsigned_to_nat(0u);
v___x_3016_ = lean_array_get_size(v___x_3014_);
v___x_3017_ = lean_nat_dec_lt(v___x_3015_, v___x_3016_);
if (v___x_3017_ == 0)
{
lean_object* v___x_3018_; 
lean_dec(v___x_3014_);
lean_dec(v___f_3010_);
lean_dec_ref(v_inst_3009_);
v___x_3018_ = lean_apply_2(v_toPure_3013_, lean_box(0), v_s_3012_);
return v___x_3018_;
}
else
{
size_t v___x_3019_; size_t v___x_3020_; lean_object* v___x_3021_; 
lean_dec(v_toPure_3013_);
v___x_3019_ = ((size_t)0ULL);
v___x_3020_ = lean_usize_of_nat(v___x_3016_);
v___x_3021_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3009_, v___f_3010_, v___x_3014_, v___x_3019_, v___x_3020_, v_s_3012_);
return v___x_3021_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3022_, lean_object* v_children_3023_, lean_object* v_inst_3024_, lean_object* v___f_3025_, lean_object* v_____r_3026_, lean_object* v_s_3027_){
_start:
{
lean_object* v_res_3028_; 
v_res_3028_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3022_, v_children_3023_, v_inst_3024_, v___f_3025_, v_____r_3026_, v_s_3027_);
lean_dec_ref(v_children_3023_);
return v_res_3028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3029_, lean_object* v_children_3030_, lean_object* v_inst_3031_, lean_object* v___f_3032_, lean_object* v_____r_3033_, lean_object* v_s_3034_){
_start:
{
lean_object* v_toPure_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; uint8_t v___x_3038_; 
v_toPure_3035_ = lean_ctor_get(v_toApplicative_3029_, 1);
lean_inc(v_toPure_3035_);
lean_dec_ref(v_toApplicative_3029_);
v___x_3036_ = lean_unsigned_to_nat(0u);
v___x_3037_ = lean_array_get_size(v_children_3030_);
v___x_3038_ = lean_nat_dec_lt(v___x_3036_, v___x_3037_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; 
lean_dec(v___f_3032_);
lean_dec_ref(v_inst_3031_);
lean_dec_ref(v_children_3030_);
v___x_3039_ = lean_apply_2(v_toPure_3035_, lean_box(0), v_s_3034_);
return v___x_3039_;
}
else
{
size_t v___x_3040_; size_t v___x_3041_; lean_object* v___x_3042_; 
lean_dec(v_toPure_3035_);
v___x_3040_ = ((size_t)0ULL);
v___x_3041_ = lean_usize_of_nat(v___x_3037_);
v___x_3042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3031_, v___f_3032_, v_children_3030_, v___x_3040_, v___x_3041_, v_s_3034_);
return v___x_3042_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3043_, lean_object* v_t_3044_, lean_object* v_f_3045_, lean_object* v_init_3046_){
_start:
{
switch(lean_obj_tag(v_t_3044_))
{
case 0:
{
lean_object* v_tree_3047_; lean_object* v___x_3048_; 
v_tree_3047_ = lean_ctor_get(v_t_3044_, 1);
lean_inc_ref(v_tree_3047_);
lean_dec_ref_known(v_t_3044_, 2);
v___x_3048_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3043_, v_tree_3047_, v_f_3045_, v_init_3046_);
return v___x_3048_;
}
case 1:
{
lean_object* v_toApplicative_3049_; lean_object* v_toBind_3050_; lean_object* v_key_3051_; lean_object* v_entry_x3f_3052_; lean_object* v_children_3053_; lean_object* v___f_3054_; lean_object* v___f_3055_; 
v_toApplicative_3049_ = lean_ctor_get(v_inst_3043_, 0);
lean_inc_ref_n(v_toApplicative_3049_, 2);
v_toBind_3050_ = lean_ctor_get(v_inst_3043_, 1);
v_key_3051_ = lean_ctor_get(v_t_3044_, 0);
lean_inc(v_key_3051_);
v_entry_x3f_3052_ = lean_ctor_get(v_t_3044_, 1);
lean_inc(v_entry_x3f_3052_);
v_children_3053_ = lean_ctor_get(v_t_3044_, 2);
lean_inc_ref_n(v_children_3053_, 2);
lean_dec_ref_known(v_t_3044_, 3);
lean_inc(v_f_3045_);
lean_inc_ref_n(v_inst_3043_, 2);
v___f_3054_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3054_, 0, v_inst_3043_);
lean_closure_set(v___f_3054_, 1, v_f_3045_);
lean_inc_ref(v___f_3054_);
v___f_3055_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3055_, 0, v_toApplicative_3049_);
lean_closure_set(v___f_3055_, 1, v_children_3053_);
lean_closure_set(v___f_3055_, 2, v_inst_3043_);
lean_closure_set(v___f_3055_, 3, v___f_3054_);
if (lean_obj_tag(v_entry_x3f_3052_) == 1)
{
lean_object* v_val_3056_; lean_object* v_fst_3057_; lean_object* v___f_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
lean_inc(v_toBind_3050_);
lean_dec_ref(v___f_3054_);
lean_dec_ref(v_children_3053_);
lean_dec_ref(v_toApplicative_3049_);
lean_dec_ref(v_inst_3043_);
v_val_3056_ = lean_ctor_get(v_entry_x3f_3052_, 0);
lean_inc(v_val_3056_);
lean_dec_ref_known(v_entry_x3f_3052_, 1);
v_fst_3057_ = lean_ctor_get(v_val_3056_, 0);
lean_inc(v_fst_3057_);
lean_dec(v_val_3056_);
v___f_3058_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3058_, 0, v___f_3055_);
v___x_3059_ = lean_apply_3(v_f_3045_, v_init_3046_, v_key_3051_, v_fst_3057_);
v___x_3060_ = lean_apply_4(v_toBind_3050_, lean_box(0), lean_box(0), v___x_3059_, v___f_3058_);
return v___x_3060_;
}
else
{
lean_object* v___x_3061_; lean_object* v___x_3062_; 
lean_dec_ref(v___f_3055_);
lean_dec(v_entry_x3f_3052_);
lean_dec(v_key_3051_);
lean_dec(v_f_3045_);
v___x_3061_ = lean_box(0);
v___x_3062_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3049_, v_children_3053_, v_inst_3043_, v___f_3054_, v___x_3061_, v_init_3046_);
return v___x_3062_;
}
}
default: 
{
lean_object* v_toApplicative_3063_; lean_object* v_toBind_3064_; lean_object* v_key_3065_; lean_object* v_entry_x3f_3066_; lean_object* v_children_3067_; lean_object* v___f_3068_; lean_object* v___f_3069_; 
v_toApplicative_3063_ = lean_ctor_get(v_inst_3043_, 0);
lean_inc_ref_n(v_toApplicative_3063_, 2);
v_toBind_3064_ = lean_ctor_get(v_inst_3043_, 1);
v_key_3065_ = lean_ctor_get(v_t_3044_, 0);
lean_inc(v_key_3065_);
v_entry_x3f_3066_ = lean_ctor_get(v_t_3044_, 1);
lean_inc(v_entry_x3f_3066_);
v_children_3067_ = lean_ctor_get(v_t_3044_, 2);
lean_inc_ref_n(v_children_3067_, 2);
lean_dec_ref_known(v_t_3044_, 3);
lean_inc(v_f_3045_);
lean_inc_ref_n(v_inst_3043_, 2);
v___f_3068_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3068_, 0, v_inst_3043_);
lean_closure_set(v___f_3068_, 1, v_f_3045_);
lean_inc_ref(v___f_3068_);
v___f_3069_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3069_, 0, v_toApplicative_3063_);
lean_closure_set(v___f_3069_, 1, v_children_3067_);
lean_closure_set(v___f_3069_, 2, v_inst_3043_);
lean_closure_set(v___f_3069_, 3, v___f_3068_);
if (lean_obj_tag(v_entry_x3f_3066_) == 1)
{
lean_object* v_val_3070_; lean_object* v_fst_3071_; lean_object* v___f_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; 
lean_inc(v_toBind_3064_);
lean_dec_ref(v___f_3068_);
lean_dec_ref(v_children_3067_);
lean_dec_ref(v_toApplicative_3063_);
lean_dec_ref(v_inst_3043_);
v_val_3070_ = lean_ctor_get(v_entry_x3f_3066_, 0);
lean_inc(v_val_3070_);
lean_dec_ref_known(v_entry_x3f_3066_, 1);
v_fst_3071_ = lean_ctor_get(v_val_3070_, 0);
lean_inc(v_fst_3071_);
lean_dec(v_val_3070_);
v___f_3072_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3072_, 0, v___f_3069_);
v___x_3073_ = lean_apply_3(v_f_3045_, v_init_3046_, v_key_3065_, v_fst_3071_);
v___x_3074_ = lean_apply_4(v_toBind_3064_, lean_box(0), lean_box(0), v___x_3073_, v___f_3072_);
return v___x_3074_;
}
else
{
lean_object* v___x_3075_; lean_object* v___x_3076_; 
lean_dec_ref(v___f_3069_);
lean_dec(v_entry_x3f_3066_);
lean_dec(v_key_3065_);
lean_dec(v_f_3045_);
v___x_3075_ = lean_box(0);
v___x_3076_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3063_, v_children_3067_, v_inst_3043_, v___f_3068_, v___x_3075_, v_init_3046_);
lean_dec_ref(v_children_3067_);
return v___x_3076_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3077_, lean_object* v_f_3078_, lean_object* v_s_3079_, lean_object* v_c_3080_){
_start:
{
lean_object* v___x_3081_; 
v___x_3081_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3077_, v_c_3080_, v_f_3078_, v_s_3079_);
return v___x_3081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3082_, lean_object* v_00_u03b1_3083_, lean_object* v_00_u03c3_3084_, lean_object* v_inst_3085_, lean_object* v_t_3086_, lean_object* v_f_3087_, lean_object* v_init_3088_){
_start:
{
lean_object* v___x_3089_; 
v___x_3089_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3085_, v_t_3086_, v_f_3087_, v_init_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3090_, lean_object* v_f_3091_, lean_object* v_s_3092_, lean_object* v_n_3093_, lean_object* v_v_3094_){
_start:
{
lean_object* v___x_3095_; lean_object* v___x_3096_; 
v___x_3095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3095_, 0, v_v_3094_);
lean_ctor_set(v___x_3095_, 1, v_modIdx_3090_);
v___x_3096_ = lean_apply_3(v_f_3091_, v_s_3092_, v_n_3093_, v___x_3095_);
return v___x_3096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3097_, lean_object* v_t_3098_, lean_object* v_f_3099_, lean_object* v_init_3100_){
_start:
{
switch(lean_obj_tag(v_t_3098_))
{
case 0:
{
lean_object* v_modIdx_3101_; lean_object* v_tree_3102_; lean_object* v___f_3103_; lean_object* v___x_3104_; 
v_modIdx_3101_ = lean_ctor_get(v_t_3098_, 0);
lean_inc(v_modIdx_3101_);
v_tree_3102_ = lean_ctor_get(v_t_3098_, 1);
lean_inc_ref(v_tree_3102_);
lean_dec_ref_known(v_t_3098_, 2);
v___f_3103_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3103_, 0, v_modIdx_3101_);
lean_closure_set(v___f_3103_, 1, v_f_3099_);
v___x_3104_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3097_, v_tree_3102_, v___f_3103_, v_init_3100_);
return v___x_3104_;
}
case 1:
{
lean_object* v_toApplicative_3105_; lean_object* v_toBind_3106_; lean_object* v_key_3107_; lean_object* v_entry_x3f_3108_; lean_object* v_children_3109_; lean_object* v___f_3110_; lean_object* v___f_3111_; 
v_toApplicative_3105_ = lean_ctor_get(v_inst_3097_, 0);
lean_inc_ref_n(v_toApplicative_3105_, 2);
v_toBind_3106_ = lean_ctor_get(v_inst_3097_, 1);
v_key_3107_ = lean_ctor_get(v_t_3098_, 0);
lean_inc(v_key_3107_);
v_entry_x3f_3108_ = lean_ctor_get(v_t_3098_, 1);
lean_inc(v_entry_x3f_3108_);
v_children_3109_ = lean_ctor_get(v_t_3098_, 2);
lean_inc_ref_n(v_children_3109_, 2);
lean_dec_ref_known(v_t_3098_, 3);
lean_inc(v_f_3099_);
lean_inc_ref_n(v_inst_3097_, 2);
v___f_3110_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3110_, 0, v_inst_3097_);
lean_closure_set(v___f_3110_, 1, v_f_3099_);
lean_inc_ref(v___f_3110_);
v___f_3111_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3111_, 0, v_toApplicative_3105_);
lean_closure_set(v___f_3111_, 1, v_children_3109_);
lean_closure_set(v___f_3111_, 2, v_inst_3097_);
lean_closure_set(v___f_3111_, 3, v___f_3110_);
if (lean_obj_tag(v_entry_x3f_3108_) == 1)
{
lean_object* v_val_3112_; lean_object* v___f_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; 
lean_inc(v_toBind_3106_);
lean_dec_ref(v___f_3110_);
lean_dec_ref(v_children_3109_);
lean_dec_ref(v_toApplicative_3105_);
lean_dec_ref(v_inst_3097_);
v_val_3112_ = lean_ctor_get(v_entry_x3f_3108_, 0);
lean_inc(v_val_3112_);
lean_dec_ref_known(v_entry_x3f_3108_, 1);
v___f_3113_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3113_, 0, v___f_3111_);
v___x_3114_ = lean_apply_3(v_f_3099_, v_init_3100_, v_key_3107_, v_val_3112_);
v___x_3115_ = lean_apply_4(v_toBind_3106_, lean_box(0), lean_box(0), v___x_3114_, v___f_3113_);
return v___x_3115_;
}
else
{
lean_object* v___x_3116_; lean_object* v___x_3117_; 
lean_dec_ref(v___f_3111_);
lean_dec(v_entry_x3f_3108_);
lean_dec(v_key_3107_);
lean_dec(v_f_3099_);
v___x_3116_ = lean_box(0);
v___x_3117_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3105_, v_children_3109_, v_inst_3097_, v___f_3110_, v___x_3116_, v_init_3100_);
return v___x_3117_;
}
}
default: 
{
lean_object* v_toApplicative_3118_; lean_object* v_toBind_3119_; lean_object* v_key_3120_; lean_object* v_entry_x3f_3121_; lean_object* v_children_3122_; lean_object* v___f_3123_; lean_object* v___f_3124_; 
v_toApplicative_3118_ = lean_ctor_get(v_inst_3097_, 0);
lean_inc_ref_n(v_toApplicative_3118_, 2);
v_toBind_3119_ = lean_ctor_get(v_inst_3097_, 1);
v_key_3120_ = lean_ctor_get(v_t_3098_, 0);
lean_inc(v_key_3120_);
v_entry_x3f_3121_ = lean_ctor_get(v_t_3098_, 1);
lean_inc(v_entry_x3f_3121_);
v_children_3122_ = lean_ctor_get(v_t_3098_, 2);
lean_inc_ref_n(v_children_3122_, 2);
lean_dec_ref_known(v_t_3098_, 3);
lean_inc(v_f_3099_);
lean_inc_ref_n(v_inst_3097_, 2);
v___f_3123_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3123_, 0, v_inst_3097_);
lean_closure_set(v___f_3123_, 1, v_f_3099_);
lean_inc_ref(v___f_3123_);
v___f_3124_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3124_, 0, v_toApplicative_3118_);
lean_closure_set(v___f_3124_, 1, v_children_3122_);
lean_closure_set(v___f_3124_, 2, v_inst_3097_);
lean_closure_set(v___f_3124_, 3, v___f_3123_);
if (lean_obj_tag(v_entry_x3f_3121_) == 1)
{
lean_object* v_val_3125_; lean_object* v___f_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; 
lean_inc(v_toBind_3119_);
lean_dec_ref(v___f_3123_);
lean_dec_ref(v_children_3122_);
lean_dec_ref(v_toApplicative_3118_);
lean_dec_ref(v_inst_3097_);
v_val_3125_ = lean_ctor_get(v_entry_x3f_3121_, 0);
lean_inc(v_val_3125_);
lean_dec_ref_known(v_entry_x3f_3121_, 1);
v___f_3126_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3126_, 0, v___f_3124_);
v___x_3127_ = lean_apply_3(v_f_3099_, v_init_3100_, v_key_3120_, v_val_3125_);
v___x_3128_ = lean_apply_4(v_toBind_3119_, lean_box(0), lean_box(0), v___x_3127_, v___f_3126_);
return v___x_3128_;
}
else
{
lean_object* v___x_3129_; lean_object* v___x_3130_; 
lean_dec_ref(v___f_3124_);
lean_dec(v_entry_x3f_3121_);
lean_dec(v_key_3120_);
lean_dec(v_f_3099_);
v___x_3129_ = lean_box(0);
v___x_3130_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3118_, v_children_3122_, v_inst_3097_, v___f_3123_, v___x_3129_, v_init_3100_);
lean_dec_ref(v_children_3122_);
return v___x_3130_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3131_, lean_object* v_f_3132_, lean_object* v_s_3133_, lean_object* v_c_3134_){
_start:
{
lean_object* v___x_3135_; 
v___x_3135_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3131_, v_c_3134_, v_f_3132_, v_s_3133_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3136_, lean_object* v_00_u03b1_3137_, lean_object* v_00_u03c3_3138_, lean_object* v_inst_3139_, lean_object* v_t_3140_, lean_object* v_f_3141_, lean_object* v_init_3142_){
_start:
{
lean_object* v___x_3143_; 
v___x_3143_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3139_, v_t_3140_, v_f_3141_, v_init_3142_);
return v___x_3143_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3144_, lean_object* v_n_3145_, lean_object* v_f_3146_){
_start:
{
lean_object* v_tree_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3156_; 
v_tree_3147_ = lean_ctor_get(v_t_3144_, 1);
v_isSharedCheck_3156_ = !lean_is_exclusive(v_t_3144_);
if (v_isSharedCheck_3156_ == 0)
{
lean_object* v_unused_3157_; 
v_unused_3157_ = lean_ctor_get(v_t_3144_, 0);
lean_dec(v_unused_3157_);
v___x_3149_ = v_t_3144_;
v_isShared_3150_ = v_isSharedCheck_3156_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_tree_3147_);
lean_dec(v_t_3144_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3156_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3154_; 
v___x_3151_ = lean_box(0);
v___x_3152_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3147_, v_n_3145_, v_f_3146_);
if (v_isShared_3150_ == 0)
{
lean_ctor_set(v___x_3149_, 1, v___x_3152_);
lean_ctor_set(v___x_3149_, 0, v___x_3151_);
v___x_3154_ = v___x_3149_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_3151_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v___x_3152_);
v___x_3154_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
return v___x_3154_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3158_, lean_object* v_t_3159_, lean_object* v_n_3160_, lean_object* v_f_3161_){
_start:
{
lean_object* v___x_3162_; 
v___x_3162_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3159_, v_n_3160_, v_f_3161_);
return v___x_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3163_, lean_object* v_t_3164_, lean_object* v_f_3165_, lean_object* v_init_3166_){
_start:
{
lean_object* v_tree_3167_; lean_object* v___x_3168_; 
v_tree_3167_ = lean_ctor_get(v_t_3164_, 1);
lean_inc_ref(v_tree_3167_);
lean_dec_ref(v_t_3164_);
v___x_3168_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3163_, v_tree_3167_, v_f_3165_, v_init_3166_);
return v___x_3168_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3169_, lean_object* v_00_u03b1_3170_, lean_object* v_00_u03c3_3171_, lean_object* v_inst_3172_, lean_object* v_t_3173_, lean_object* v_f_3174_, lean_object* v_init_3175_){
_start:
{
lean_object* v___x_3176_; 
v___x_3176_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3172_, v_t_3173_, v_f_3174_, v_init_3175_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3177_, lean_object* v_f_3178_, lean_object* v_init_3179_){
_start:
{
switch(lean_obj_tag(v_t_3177_))
{
case 0:
{
lean_object* v_key_3180_; lean_object* v_val_3181_; lean_object* v___x_3182_; 
v_key_3180_ = lean_ctor_get(v_t_3177_, 0);
lean_inc(v_key_3180_);
v_val_3181_ = lean_ctor_get(v_t_3177_, 1);
lean_inc(v_val_3181_);
lean_dec_ref_known(v_t_3177_, 2);
v___x_3182_ = lean_apply_3(v_f_3178_, v_init_3179_, v_key_3180_, v_val_3181_);
return v___x_3182_;
}
case 1:
{
lean_object* v_children_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; uint8_t v___x_3186_; 
v_children_3183_ = lean_ctor_get(v_t_3177_, 1);
lean_inc_ref(v_children_3183_);
lean_dec_ref_known(v_t_3177_, 2);
v___x_3184_ = lean_unsigned_to_nat(0u);
v___x_3185_ = lean_array_get_size(v_children_3183_);
v___x_3186_ = lean_nat_dec_lt(v___x_3184_, v___x_3185_);
if (v___x_3186_ == 0)
{
lean_dec_ref(v_children_3183_);
lean_dec(v_f_3178_);
return v_init_3179_;
}
else
{
size_t v___x_3187_; size_t v___x_3188_; lean_object* v___x_3189_; 
v___x_3187_ = ((size_t)0ULL);
v___x_3188_ = lean_usize_of_nat(v___x_3185_);
v___x_3189_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3178_, v_children_3183_, v___x_3187_, v___x_3188_, v_init_3179_);
lean_dec_ref(v_children_3183_);
return v___x_3189_;
}
}
default: 
{
lean_object* v_key_3190_; lean_object* v_val_3191_; lean_object* v_children_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; uint8_t v___x_3196_; 
v_key_3190_ = lean_ctor_get(v_t_3177_, 0);
lean_inc(v_key_3190_);
v_val_3191_ = lean_ctor_get(v_t_3177_, 1);
lean_inc(v_val_3191_);
v_children_3192_ = lean_ctor_get(v_t_3177_, 2);
lean_inc_ref(v_children_3192_);
lean_dec_ref_known(v_t_3177_, 3);
lean_inc(v_f_3178_);
v___x_3193_ = lean_apply_3(v_f_3178_, v_init_3179_, v_key_3190_, v_val_3191_);
v___x_3194_ = lean_unsigned_to_nat(0u);
v___x_3195_ = lean_array_get_size(v_children_3192_);
v___x_3196_ = lean_nat_dec_lt(v___x_3194_, v___x_3195_);
if (v___x_3196_ == 0)
{
lean_dec_ref(v_children_3192_);
lean_dec(v_f_3178_);
return v___x_3193_;
}
else
{
size_t v___x_3197_; size_t v___x_3198_; lean_object* v___x_3199_; 
v___x_3197_ = ((size_t)0ULL);
v___x_3198_ = lean_usize_of_nat(v___x_3195_);
v___x_3199_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3178_, v_children_3192_, v___x_3197_, v___x_3198_, v___x_3193_);
lean_dec_ref(v_children_3192_);
return v___x_3199_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3200_, lean_object* v_as_3201_, size_t v_i_3202_, size_t v_stop_3203_, lean_object* v_b_3204_){
_start:
{
uint8_t v___x_3205_; 
v___x_3205_ = lean_usize_dec_eq(v_i_3202_, v_stop_3203_);
if (v___x_3205_ == 0)
{
lean_object* v___x_3206_; lean_object* v___x_3207_; size_t v___x_3208_; size_t v___x_3209_; 
v___x_3206_ = lean_array_uget_borrowed(v_as_3201_, v_i_3202_);
lean_inc(v_f_3200_);
lean_inc(v___x_3206_);
v___x_3207_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3206_, v_f_3200_, v_b_3204_);
v___x_3208_ = ((size_t)1ULL);
v___x_3209_ = lean_usize_add(v_i_3202_, v___x_3208_);
v_i_3202_ = v___x_3209_;
v_b_3204_ = v___x_3207_;
goto _start;
}
else
{
lean_dec(v_f_3200_);
return v_b_3204_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3211_, lean_object* v_as_3212_, lean_object* v_i_3213_, lean_object* v_stop_3214_, lean_object* v_b_3215_){
_start:
{
size_t v_i_boxed_3216_; size_t v_stop_boxed_3217_; lean_object* v_res_3218_; 
v_i_boxed_3216_ = lean_unbox_usize(v_i_3213_);
lean_dec(v_i_3213_);
v_stop_boxed_3217_ = lean_unbox_usize(v_stop_3214_);
lean_dec(v_stop_3214_);
v_res_3218_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3211_, v_as_3212_, v_i_boxed_3216_, v_stop_boxed_3217_, v_b_3215_);
lean_dec_ref(v_as_3212_);
return v_res_3218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3219_, lean_object* v_f_3220_, lean_object* v_init_3221_){
_start:
{
switch(lean_obj_tag(v_t_3219_))
{
case 0:
{
lean_object* v_tree_3222_; lean_object* v___x_3223_; 
v_tree_3222_ = lean_ctor_get(v_t_3219_, 1);
lean_inc_ref(v_tree_3222_);
lean_dec_ref_known(v_t_3219_, 2);
v___x_3223_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3222_, v_f_3220_, v_init_3221_);
return v___x_3223_;
}
case 1:
{
lean_object* v_key_3224_; lean_object* v_entry_x3f_3225_; lean_object* v_children_3226_; lean_object* v_s_3228_; 
v_key_3224_ = lean_ctor_get(v_t_3219_, 0);
lean_inc(v_key_3224_);
v_entry_x3f_3225_ = lean_ctor_get(v_t_3219_, 1);
lean_inc(v_entry_x3f_3225_);
v_children_3226_ = lean_ctor_get(v_t_3219_, 2);
lean_inc_ref(v_children_3226_);
lean_dec_ref_known(v_t_3219_, 3);
if (lean_obj_tag(v_entry_x3f_3225_) == 1)
{
lean_object* v_val_3235_; lean_object* v_fst_3236_; lean_object* v___x_3237_; 
v_val_3235_ = lean_ctor_get(v_entry_x3f_3225_, 0);
lean_inc(v_val_3235_);
lean_dec_ref_known(v_entry_x3f_3225_, 1);
v_fst_3236_ = lean_ctor_get(v_val_3235_, 0);
lean_inc(v_fst_3236_);
lean_dec(v_val_3235_);
lean_inc(v_f_3220_);
v___x_3237_ = lean_apply_3(v_f_3220_, v_init_3221_, v_key_3224_, v_fst_3236_);
v_s_3228_ = v___x_3237_;
goto v___jp_3227_;
}
else
{
lean_dec(v_entry_x3f_3225_);
lean_dec(v_key_3224_);
v_s_3228_ = v_init_3221_;
goto v___jp_3227_;
}
v___jp_3227_:
{
lean_object* v___x_3229_; lean_object* v___x_3230_; uint8_t v___x_3231_; 
v___x_3229_ = lean_unsigned_to_nat(0u);
v___x_3230_ = lean_array_get_size(v_children_3226_);
v___x_3231_ = lean_nat_dec_lt(v___x_3229_, v___x_3230_);
if (v___x_3231_ == 0)
{
lean_dec_ref(v_children_3226_);
lean_dec(v_f_3220_);
return v_s_3228_;
}
else
{
size_t v___x_3232_; size_t v___x_3233_; lean_object* v___x_3234_; 
v___x_3232_ = ((size_t)0ULL);
v___x_3233_ = lean_usize_of_nat(v___x_3230_);
v___x_3234_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3220_, v_children_3226_, v___x_3232_, v___x_3233_, v_s_3228_);
lean_dec_ref(v_children_3226_);
return v___x_3234_;
}
}
}
default: 
{
lean_object* v_key_3238_; lean_object* v_entry_x3f_3239_; lean_object* v_children_3240_; lean_object* v_s_3242_; 
v_key_3238_ = lean_ctor_get(v_t_3219_, 0);
lean_inc(v_key_3238_);
v_entry_x3f_3239_ = lean_ctor_get(v_t_3219_, 1);
lean_inc(v_entry_x3f_3239_);
v_children_3240_ = lean_ctor_get(v_t_3219_, 2);
lean_inc_ref(v_children_3240_);
lean_dec_ref_known(v_t_3219_, 3);
if (lean_obj_tag(v_entry_x3f_3239_) == 1)
{
lean_object* v_val_3250_; lean_object* v_fst_3251_; lean_object* v___x_3252_; 
v_val_3250_ = lean_ctor_get(v_entry_x3f_3239_, 0);
lean_inc(v_val_3250_);
lean_dec_ref_known(v_entry_x3f_3239_, 1);
v_fst_3251_ = lean_ctor_get(v_val_3250_, 0);
lean_inc(v_fst_3251_);
lean_dec(v_val_3250_);
lean_inc(v_f_3220_);
v___x_3252_ = lean_apply_3(v_f_3220_, v_init_3221_, v_key_3238_, v_fst_3251_);
v_s_3242_ = v___x_3252_;
goto v___jp_3241_;
}
else
{
lean_dec(v_entry_x3f_3239_);
lean_dec(v_key_3238_);
v_s_3242_ = v_init_3221_;
goto v___jp_3241_;
}
v___jp_3241_:
{
lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; uint8_t v___x_3246_; 
v___x_3243_ = lean_thunk_get_own(v_children_3240_);
lean_dec_ref(v_children_3240_);
v___x_3244_ = lean_unsigned_to_nat(0u);
v___x_3245_ = lean_array_get_size(v___x_3243_);
v___x_3246_ = lean_nat_dec_lt(v___x_3244_, v___x_3245_);
if (v___x_3246_ == 0)
{
lean_dec(v___x_3243_);
lean_dec(v_f_3220_);
return v_s_3242_;
}
else
{
size_t v___x_3247_; size_t v___x_3248_; lean_object* v___x_3249_; 
v___x_3247_ = ((size_t)0ULL);
v___x_3248_ = lean_usize_of_nat(v___x_3245_);
v___x_3249_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3220_, v___x_3243_, v___x_3247_, v___x_3248_, v_s_3242_);
lean_dec(v___x_3243_);
return v___x_3249_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3253_, lean_object* v_as_3254_, size_t v_i_3255_, size_t v_stop_3256_, lean_object* v_b_3257_){
_start:
{
uint8_t v___x_3258_; 
v___x_3258_ = lean_usize_dec_eq(v_i_3255_, v_stop_3256_);
if (v___x_3258_ == 0)
{
lean_object* v___x_3259_; lean_object* v___x_3260_; size_t v___x_3261_; size_t v___x_3262_; 
v___x_3259_ = lean_array_uget_borrowed(v_as_3254_, v_i_3255_);
lean_inc(v_f_3253_);
lean_inc(v___x_3259_);
v___x_3260_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3259_, v_f_3253_, v_b_3257_);
v___x_3261_ = ((size_t)1ULL);
v___x_3262_ = lean_usize_add(v_i_3255_, v___x_3261_);
v_i_3255_ = v___x_3262_;
v_b_3257_ = v___x_3260_;
goto _start;
}
else
{
lean_dec(v_f_3253_);
return v_b_3257_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3264_, lean_object* v_as_3265_, lean_object* v_i_3266_, lean_object* v_stop_3267_, lean_object* v_b_3268_){
_start:
{
size_t v_i_boxed_3269_; size_t v_stop_boxed_3270_; lean_object* v_res_3271_; 
v_i_boxed_3269_ = lean_unbox_usize(v_i_3266_);
lean_dec(v_i_3266_);
v_stop_boxed_3270_ = lean_unbox_usize(v_stop_3267_);
lean_dec(v_stop_3267_);
v_res_3271_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3264_, v_as_3265_, v_i_boxed_3269_, v_stop_boxed_3270_, v_b_3268_);
lean_dec_ref(v_as_3265_);
return v_res_3271_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3272_, lean_object* v_f_3273_, lean_object* v_init_3274_){
_start:
{
lean_object* v_tree_3275_; lean_object* v___x_3276_; 
v_tree_3275_ = lean_ctor_get(v_t_3272_, 1);
lean_inc_ref(v_tree_3275_);
lean_dec_ref(v_t_3272_);
v___x_3276_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3275_, v_f_3273_, v_init_3274_);
return v___x_3276_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3277_, lean_object* v_f_3278_, lean_object* v_init_3279_){
_start:
{
lean_object* v___x_3280_; 
v___x_3280_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3277_, v_f_3278_, v_init_3279_);
return v___x_3280_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3281_, lean_object* v_00_u03c3_3282_, lean_object* v_t_3283_, lean_object* v_f_3284_, lean_object* v_init_3285_){
_start:
{
lean_object* v___x_3286_; 
v___x_3286_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3283_, v_f_3284_, v_init_3285_);
return v___x_3286_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3287_, lean_object* v_00_u03c3_3288_, lean_object* v_t_3289_, lean_object* v_f_3290_, lean_object* v_init_3291_){
_start:
{
lean_object* v___x_3292_; 
v___x_3292_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3289_, v_f_3290_, v_init_3291_);
return v___x_3292_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3293_, lean_object* v_00_u03c3_3294_, lean_object* v_t_3295_, lean_object* v_f_3296_, lean_object* v_init_3297_){
_start:
{
lean_object* v___x_3298_; 
v___x_3298_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3295_, v_f_3296_, v_init_3297_);
return v___x_3298_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3299_, lean_object* v_00_u03c3_3300_, lean_object* v_t_3301_, lean_object* v_f_3302_, lean_object* v_init_3303_){
_start:
{
lean_object* v___x_3304_; 
v___x_3304_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3301_, v_f_3302_, v_init_3303_);
return v___x_3304_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3305_, lean_object* v_00_u03c3_3306_, lean_object* v_f_3307_, lean_object* v_as_3308_, size_t v_i_3309_, size_t v_stop_3310_, lean_object* v_b_3311_){
_start:
{
lean_object* v___x_3312_; 
v___x_3312_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3307_, v_as_3308_, v_i_3309_, v_stop_3310_, v_b_3311_);
return v___x_3312_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3313_, lean_object* v_00_u03c3_3314_, lean_object* v_f_3315_, lean_object* v_as_3316_, lean_object* v_i_3317_, lean_object* v_stop_3318_, lean_object* v_b_3319_){
_start:
{
size_t v_i_boxed_3320_; size_t v_stop_boxed_3321_; lean_object* v_res_3322_; 
v_i_boxed_3320_ = lean_unbox_usize(v_i_3317_);
lean_dec(v_i_3317_);
v_stop_boxed_3321_ = lean_unbox_usize(v_stop_3318_);
lean_dec(v_stop_3318_);
v_res_3322_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3313_, v_00_u03c3_3314_, v_f_3315_, v_as_3316_, v_i_boxed_3320_, v_stop_boxed_3321_, v_b_3319_);
lean_dec_ref(v_as_3316_);
return v_res_3322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3323_, lean_object* v_00_u03c3_3324_, lean_object* v_f_3325_, lean_object* v_as_3326_, size_t v_i_3327_, size_t v_stop_3328_, lean_object* v_b_3329_){
_start:
{
lean_object* v___x_3330_; 
v___x_3330_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3325_, v_as_3326_, v_i_3327_, v_stop_3328_, v_b_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3331_, lean_object* v_00_u03c3_3332_, lean_object* v_f_3333_, lean_object* v_as_3334_, lean_object* v_i_3335_, lean_object* v_stop_3336_, lean_object* v_b_3337_){
_start:
{
size_t v_i_boxed_3338_; size_t v_stop_boxed_3339_; lean_object* v_res_3340_; 
v_i_boxed_3338_ = lean_unbox_usize(v_i_3335_);
lean_dec(v_i_3335_);
v_stop_boxed_3339_ = lean_unbox_usize(v_stop_3336_);
lean_dec(v_stop_3336_);
v_res_3340_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3331_, v_00_u03c3_3332_, v_f_3333_, v_as_3334_, v_i_boxed_3338_, v_stop_boxed_3339_, v_b_3337_);
lean_dec_ref(v_as_3334_);
return v_res_3340_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3341_, lean_object* v_t_3342_, lean_object* v_f_3343_, lean_object* v_init_3344_){
_start:
{
lean_object* v_tree_3345_; lean_object* v___x_3346_; 
v_tree_3345_ = lean_ctor_get(v_t_3342_, 1);
lean_inc_ref(v_tree_3345_);
lean_dec_ref(v_t_3342_);
v___x_3346_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3341_, v_tree_3345_, v_f_3343_, v_init_3344_);
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3347_, lean_object* v_00_u03b1_3348_, lean_object* v_00_u03c3_3349_, lean_object* v_inst_3350_, lean_object* v_t_3351_, lean_object* v_f_3352_, lean_object* v_init_3353_){
_start:
{
lean_object* v___x_3354_; 
v___x_3354_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3350_, v_t_3351_, v_f_3352_, v_init_3353_);
return v___x_3354_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3355_, lean_object* v_x_3356_, lean_object* v_n_3357_, lean_object* v_v_3358_){
_start:
{
lean_object* v___x_3359_; 
v___x_3359_ = lean_apply_2(v_f_3355_, v_n_3357_, v_v_3358_);
return v___x_3359_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3360_, lean_object* v_t_3361_, lean_object* v_f_3362_){
_start:
{
lean_object* v___f_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___f_3363_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3363_, 0, v_f_3362_);
v___x_3364_ = lean_box(0);
v___x_3365_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3360_, v_t_3361_, v___f_3363_, v___x_3364_);
return v___x_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3366_, lean_object* v_00_u03b1_3367_, lean_object* v_inst_3368_, lean_object* v_t_3369_, lean_object* v_f_3370_){
_start:
{
lean_object* v___x_3371_; 
v___x_3371_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3368_, v_t_3369_, v_f_3370_);
return v___x_3371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3372_, lean_object* v_x_3373_, lean_object* v_x_3374_){
_start:
{
lean_object* v___x_3375_; lean_object* v___x_3376_; 
v___x_3375_ = lean_unsigned_to_nat(1u);
v___x_3376_ = lean_nat_add(v_n_3372_, v___x_3375_);
return v___x_3376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3377_, lean_object* v_x_3378_, lean_object* v_x_3379_){
_start:
{
lean_object* v_res_3380_; 
v_res_3380_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3377_, v_x_3378_, v_x_3379_);
lean_dec(v_x_3379_);
lean_dec(v_x_3378_);
lean_dec(v_n_3377_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3381_, lean_object* v_x_3382_, lean_object* v_x_3383_){
_start:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3384_ = lean_unsigned_to_nat(1u);
v___x_3385_ = lean_nat_add(v_n_3381_, v___x_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3386_, lean_object* v_x_3387_, lean_object* v_x_3388_){
_start:
{
lean_object* v_res_3389_; 
v_res_3389_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3386_, v_x_3387_, v_x_3388_);
lean_dec(v_x_3388_);
lean_dec(v_x_3387_);
lean_dec(v_n_3386_);
return v_res_3389_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3390_, lean_object* v_init_3391_){
_start:
{
switch(lean_obj_tag(v_t_3390_))
{
case 0:
{
lean_object* v_key_3392_; lean_object* v_val_3393_; lean_object* v___x_3394_; 
v_key_3392_ = lean_ctor_get(v_t_3390_, 0);
v_val_3393_ = lean_ctor_get(v_t_3390_, 1);
v___x_3394_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3391_, v_key_3392_, v_val_3393_);
lean_dec(v_init_3391_);
return v___x_3394_;
}
case 1:
{
lean_object* v_children_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; uint8_t v___x_3398_; 
v_children_3395_ = lean_ctor_get(v_t_3390_, 1);
v___x_3396_ = lean_unsigned_to_nat(0u);
v___x_3397_ = lean_array_get_size(v_children_3395_);
v___x_3398_ = lean_nat_dec_lt(v___x_3396_, v___x_3397_);
if (v___x_3398_ == 0)
{
return v_init_3391_;
}
else
{
size_t v___x_3399_; size_t v___x_3400_; lean_object* v___x_3401_; 
v___x_3399_ = ((size_t)0ULL);
v___x_3400_ = lean_usize_of_nat(v___x_3397_);
v___x_3401_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3395_, v___x_3399_, v___x_3400_, v_init_3391_);
return v___x_3401_;
}
}
default: 
{
lean_object* v_key_3402_; lean_object* v_val_3403_; lean_object* v_children_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; uint8_t v___x_3408_; 
v_key_3402_ = lean_ctor_get(v_t_3390_, 0);
v_val_3403_ = lean_ctor_get(v_t_3390_, 1);
v_children_3404_ = lean_ctor_get(v_t_3390_, 2);
v___x_3405_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3391_, v_key_3402_, v_val_3403_);
lean_dec(v_init_3391_);
v___x_3406_ = lean_unsigned_to_nat(0u);
v___x_3407_ = lean_array_get_size(v_children_3404_);
v___x_3408_ = lean_nat_dec_lt(v___x_3406_, v___x_3407_);
if (v___x_3408_ == 0)
{
return v___x_3405_;
}
else
{
size_t v___x_3409_; size_t v___x_3410_; lean_object* v___x_3411_; 
v___x_3409_ = ((size_t)0ULL);
v___x_3410_ = lean_usize_of_nat(v___x_3407_);
v___x_3411_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3404_, v___x_3409_, v___x_3410_, v___x_3405_);
return v___x_3411_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3412_, size_t v_i_3413_, size_t v_stop_3414_, lean_object* v_b_3415_){
_start:
{
uint8_t v___x_3416_; 
v___x_3416_ = lean_usize_dec_eq(v_i_3413_, v_stop_3414_);
if (v___x_3416_ == 0)
{
lean_object* v___x_3417_; lean_object* v___x_3418_; size_t v___x_3419_; size_t v___x_3420_; 
v___x_3417_ = lean_array_uget_borrowed(v_as_3412_, v_i_3413_);
v___x_3418_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3417_, v_b_3415_);
v___x_3419_ = ((size_t)1ULL);
v___x_3420_ = lean_usize_add(v_i_3413_, v___x_3419_);
v_i_3413_ = v___x_3420_;
v_b_3415_ = v___x_3418_;
goto _start;
}
else
{
return v_b_3415_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3422_, lean_object* v_i_3423_, lean_object* v_stop_3424_, lean_object* v_b_3425_){
_start:
{
size_t v_i_boxed_3426_; size_t v_stop_boxed_3427_; lean_object* v_res_3428_; 
v_i_boxed_3426_ = lean_unbox_usize(v_i_3423_);
lean_dec(v_i_3423_);
v_stop_boxed_3427_ = lean_unbox_usize(v_stop_3424_);
lean_dec(v_stop_3424_);
v_res_3428_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3422_, v_i_boxed_3426_, v_stop_boxed_3427_, v_b_3425_);
lean_dec_ref(v_as_3422_);
return v_res_3428_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3429_, lean_object* v_init_3430_){
_start:
{
lean_object* v_res_3431_; 
v_res_3431_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3429_, v_init_3430_);
lean_dec_ref(v_t_3429_);
return v_res_3431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3432_, lean_object* v_init_3433_){
_start:
{
switch(lean_obj_tag(v_t_3432_))
{
case 0:
{
lean_object* v_tree_3434_; lean_object* v___x_3435_; 
v_tree_3434_ = lean_ctor_get(v_t_3432_, 1);
v___x_3435_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3434_, v_init_3433_);
return v___x_3435_;
}
case 1:
{
lean_object* v_key_3436_; lean_object* v_entry_x3f_3437_; lean_object* v_children_3438_; lean_object* v_s_3440_; 
v_key_3436_ = lean_ctor_get(v_t_3432_, 0);
v_entry_x3f_3437_ = lean_ctor_get(v_t_3432_, 1);
v_children_3438_ = lean_ctor_get(v_t_3432_, 2);
if (lean_obj_tag(v_entry_x3f_3437_) == 1)
{
lean_object* v_val_3447_; lean_object* v_fst_3448_; lean_object* v___x_3449_; 
v_val_3447_ = lean_ctor_get(v_entry_x3f_3437_, 0);
v_fst_3448_ = lean_ctor_get(v_val_3447_, 0);
v___x_3449_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3433_, v_key_3436_, v_fst_3448_);
lean_dec(v_init_3433_);
v_s_3440_ = v___x_3449_;
goto v___jp_3439_;
}
else
{
v_s_3440_ = v_init_3433_;
goto v___jp_3439_;
}
v___jp_3439_:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; uint8_t v___x_3443_; 
v___x_3441_ = lean_unsigned_to_nat(0u);
v___x_3442_ = lean_array_get_size(v_children_3438_);
v___x_3443_ = lean_nat_dec_lt(v___x_3441_, v___x_3442_);
if (v___x_3443_ == 0)
{
return v_s_3440_;
}
else
{
size_t v___x_3444_; size_t v___x_3445_; lean_object* v___x_3446_; 
v___x_3444_ = ((size_t)0ULL);
v___x_3445_ = lean_usize_of_nat(v___x_3442_);
v___x_3446_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3438_, v___x_3444_, v___x_3445_, v_s_3440_);
return v___x_3446_;
}
}
}
default: 
{
lean_object* v_key_3450_; lean_object* v_entry_x3f_3451_; lean_object* v_children_3452_; lean_object* v_s_3454_; 
v_key_3450_ = lean_ctor_get(v_t_3432_, 0);
v_entry_x3f_3451_ = lean_ctor_get(v_t_3432_, 1);
v_children_3452_ = lean_ctor_get(v_t_3432_, 2);
if (lean_obj_tag(v_entry_x3f_3451_) == 1)
{
lean_object* v_val_3462_; lean_object* v_fst_3463_; lean_object* v___x_3464_; 
v_val_3462_ = lean_ctor_get(v_entry_x3f_3451_, 0);
v_fst_3463_ = lean_ctor_get(v_val_3462_, 0);
v___x_3464_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3433_, v_key_3450_, v_fst_3463_);
lean_dec(v_init_3433_);
v_s_3454_ = v___x_3464_;
goto v___jp_3453_;
}
else
{
v_s_3454_ = v_init_3433_;
goto v___jp_3453_;
}
v___jp_3453_:
{
lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; uint8_t v___x_3458_; 
v___x_3455_ = lean_thunk_get_own(v_children_3452_);
v___x_3456_ = lean_unsigned_to_nat(0u);
v___x_3457_ = lean_array_get_size(v___x_3455_);
v___x_3458_ = lean_nat_dec_lt(v___x_3456_, v___x_3457_);
if (v___x_3458_ == 0)
{
lean_dec(v___x_3455_);
return v_s_3454_;
}
else
{
size_t v___x_3459_; size_t v___x_3460_; lean_object* v___x_3461_; 
v___x_3459_ = ((size_t)0ULL);
v___x_3460_ = lean_usize_of_nat(v___x_3457_);
v___x_3461_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3455_, v___x_3459_, v___x_3460_, v_s_3454_);
lean_dec(v___x_3455_);
return v___x_3461_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3465_, size_t v_i_3466_, size_t v_stop_3467_, lean_object* v_b_3468_){
_start:
{
uint8_t v___x_3469_; 
v___x_3469_ = lean_usize_dec_eq(v_i_3466_, v_stop_3467_);
if (v___x_3469_ == 0)
{
lean_object* v___x_3470_; lean_object* v___x_3471_; size_t v___x_3472_; size_t v___x_3473_; 
v___x_3470_ = lean_array_uget_borrowed(v_as_3465_, v_i_3466_);
v___x_3471_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3470_, v_b_3468_);
v___x_3472_ = ((size_t)1ULL);
v___x_3473_ = lean_usize_add(v_i_3466_, v___x_3472_);
v_i_3466_ = v___x_3473_;
v_b_3468_ = v___x_3471_;
goto _start;
}
else
{
return v_b_3468_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3475_, lean_object* v_i_3476_, lean_object* v_stop_3477_, lean_object* v_b_3478_){
_start:
{
size_t v_i_boxed_3479_; size_t v_stop_boxed_3480_; lean_object* v_res_3481_; 
v_i_boxed_3479_ = lean_unbox_usize(v_i_3476_);
lean_dec(v_i_3476_);
v_stop_boxed_3480_ = lean_unbox_usize(v_stop_3477_);
lean_dec(v_stop_3477_);
v_res_3481_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3475_, v_i_boxed_3479_, v_stop_boxed_3480_, v_b_3478_);
lean_dec_ref(v_as_3475_);
return v_res_3481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3482_, lean_object* v_init_3483_){
_start:
{
lean_object* v_res_3484_; 
v_res_3484_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3482_, v_init_3483_);
lean_dec_ref(v_t_3482_);
return v_res_3484_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3485_, lean_object* v_init_3486_){
_start:
{
lean_object* v_tree_3487_; lean_object* v___x_3488_; 
v_tree_3487_ = lean_ctor_get(v_t_3485_, 1);
v___x_3488_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3487_, v_init_3486_);
return v___x_3488_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3489_, lean_object* v_init_3490_){
_start:
{
lean_object* v_res_3491_; 
v_res_3491_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3489_, v_init_3490_);
lean_dec_ref(v_t_3489_);
return v_res_3491_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3492_){
_start:
{
lean_object* v___x_3493_; lean_object* v___x_3494_; 
v___x_3493_ = lean_unsigned_to_nat(0u);
v___x_3494_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3492_, v___x_3493_);
return v___x_3494_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3495_){
_start:
{
lean_object* v_res_3496_; 
v_res_3496_ = l_Lean_ImportedConsts_size___redArg(v_t_3495_);
lean_dec_ref(v_t_3495_);
return v_res_3496_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3497_, lean_object* v_t_3498_){
_start:
{
lean_object* v___x_3499_; 
v___x_3499_ = l_Lean_ImportedConsts_size___redArg(v_t_3498_);
return v___x_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3500_, lean_object* v_t_3501_){
_start:
{
lean_object* v_res_3502_; 
v_res_3502_ = l_Lean_ImportedConsts_size(v_00_u03b1_3500_, v_t_3501_);
lean_dec_ref(v_t_3501_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3503_, lean_object* v_t_3504_, lean_object* v_init_3505_){
_start:
{
lean_object* v___x_3506_; 
v___x_3506_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3504_, v_init_3505_);
return v___x_3506_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3507_, lean_object* v_t_3508_, lean_object* v_init_3509_){
_start:
{
lean_object* v_res_3510_; 
v_res_3510_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3507_, v_t_3508_, v_init_3509_);
lean_dec_ref(v_t_3508_);
return v_res_3510_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3511_, lean_object* v_t_3512_, lean_object* v_init_3513_){
_start:
{
lean_object* v___x_3514_; 
v___x_3514_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3512_, v_init_3513_);
return v___x_3514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3515_, lean_object* v_t_3516_, lean_object* v_init_3517_){
_start:
{
lean_object* v_res_3518_; 
v_res_3518_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3515_, v_t_3516_, v_init_3517_);
lean_dec_ref(v_t_3516_);
return v_res_3518_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3519_, lean_object* v_t_3520_, lean_object* v_init_3521_){
_start:
{
lean_object* v___x_3522_; 
v___x_3522_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3520_, v_init_3521_);
return v___x_3522_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3523_, lean_object* v_t_3524_, lean_object* v_init_3525_){
_start:
{
lean_object* v_res_3526_; 
v_res_3526_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3523_, v_t_3524_, v_init_3525_);
lean_dec_ref(v_t_3524_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3527_, lean_object* v_as_3528_, size_t v_i_3529_, size_t v_stop_3530_, lean_object* v_b_3531_){
_start:
{
lean_object* v___x_3532_; 
v___x_3532_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3528_, v_i_3529_, v_stop_3530_, v_b_3531_);
return v___x_3532_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3533_, lean_object* v_as_3534_, lean_object* v_i_3535_, lean_object* v_stop_3536_, lean_object* v_b_3537_){
_start:
{
size_t v_i_boxed_3538_; size_t v_stop_boxed_3539_; lean_object* v_res_3540_; 
v_i_boxed_3538_ = lean_unbox_usize(v_i_3535_);
lean_dec(v_i_3535_);
v_stop_boxed_3539_ = lean_unbox_usize(v_stop_3536_);
lean_dec(v_stop_3536_);
v_res_3540_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3533_, v_as_3534_, v_i_boxed_3538_, v_stop_boxed_3539_, v_b_3537_);
lean_dec_ref(v_as_3534_);
return v_res_3540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3541_, lean_object* v_as_3542_, size_t v_i_3543_, size_t v_stop_3544_, lean_object* v_b_3545_){
_start:
{
lean_object* v___x_3546_; 
v___x_3546_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3542_, v_i_3543_, v_stop_3544_, v_b_3545_);
return v___x_3546_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3547_, lean_object* v_as_3548_, lean_object* v_i_3549_, lean_object* v_stop_3550_, lean_object* v_b_3551_){
_start:
{
size_t v_i_boxed_3552_; size_t v_stop_boxed_3553_; lean_object* v_res_3554_; 
v_i_boxed_3552_ = lean_unbox_usize(v_i_3549_);
lean_dec(v_i_3549_);
v_stop_boxed_3553_ = lean_unbox_usize(v_stop_3550_);
lean_dec(v_stop_3550_);
v_res_3554_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3547_, v_as_3548_, v_i_boxed_3552_, v_stop_boxed_3553_, v_b_3551_);
lean_dec_ref(v_as_3548_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_3555_, lean_object* v_f_3556_, lean_object* v_init_3557_){
_start:
{
lean_object* v___x_3558_; 
v___x_3558_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3555_, v_f_3556_, v_init_3557_);
return v___x_3558_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_3559_, lean_object* v_00_u03c3_3560_, lean_object* v_t_3561_, lean_object* v_f_3562_, lean_object* v_init_3563_){
_start:
{
lean_object* v___x_3564_; 
v___x_3564_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3561_, v_f_3562_, v_init_3563_);
return v___x_3564_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_3565_, lean_object* v_t_3566_, lean_object* v_f_3567_, lean_object* v_init_3568_){
_start:
{
lean_object* v___x_3569_; 
v___x_3569_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3565_, v_t_3566_, v_f_3567_, v_init_3568_);
return v___x_3569_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_3570_, lean_object* v_00_u03b1_3571_, lean_object* v_00_u03c3_3572_, lean_object* v_inst_3573_, lean_object* v_t_3574_, lean_object* v_f_3575_, lean_object* v_init_3576_){
_start:
{
lean_object* v___x_3577_; 
v___x_3577_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3573_, v_t_3574_, v_f_3575_, v_init_3576_);
return v___x_3577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_3578_, lean_object* v_n_3579_, lean_object* v_v_3580_){
_start:
{
lean_object* v___x_3581_; lean_object* v___x_3582_; 
v___x_3581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3581_, 0, v_n_3579_);
lean_ctor_set(v___x_3581_, 1, v_v_3580_);
v___x_3582_ = lean_array_push(v_l_3578_, v___x_3581_);
return v___x_3582_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_3583_, lean_object* v_n_3584_, lean_object* v_v_3585_){
_start:
{
lean_object* v___x_3586_; lean_object* v___x_3587_; 
v___x_3586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3586_, 0, v_n_3584_);
lean_ctor_set(v___x_3586_, 1, v_v_3585_);
v___x_3587_ = lean_array_push(v_l_3583_, v___x_3586_);
return v___x_3587_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3588_, lean_object* v_init_3589_){
_start:
{
switch(lean_obj_tag(v_t_3588_))
{
case 0:
{
lean_object* v_key_3590_; lean_object* v_val_3591_; lean_object* v___x_3592_; 
v_key_3590_ = lean_ctor_get(v_t_3588_, 0);
lean_inc(v_key_3590_);
v_val_3591_ = lean_ctor_get(v_t_3588_, 1);
lean_inc(v_val_3591_);
lean_dec_ref_known(v_t_3588_, 2);
v___x_3592_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3589_, v_key_3590_, v_val_3591_);
return v___x_3592_;
}
case 1:
{
lean_object* v_children_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; uint8_t v___x_3596_; 
v_children_3593_ = lean_ctor_get(v_t_3588_, 1);
lean_inc_ref(v_children_3593_);
lean_dec_ref_known(v_t_3588_, 2);
v___x_3594_ = lean_unsigned_to_nat(0u);
v___x_3595_ = lean_array_get_size(v_children_3593_);
v___x_3596_ = lean_nat_dec_lt(v___x_3594_, v___x_3595_);
if (v___x_3596_ == 0)
{
lean_dec_ref(v_children_3593_);
return v_init_3589_;
}
else
{
size_t v___x_3597_; size_t v___x_3598_; lean_object* v___x_3599_; 
v___x_3597_ = ((size_t)0ULL);
v___x_3598_ = lean_usize_of_nat(v___x_3595_);
v___x_3599_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3593_, v___x_3597_, v___x_3598_, v_init_3589_);
lean_dec_ref(v_children_3593_);
return v___x_3599_;
}
}
default: 
{
lean_object* v_key_3600_; lean_object* v_val_3601_; lean_object* v_children_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; uint8_t v___x_3606_; 
v_key_3600_ = lean_ctor_get(v_t_3588_, 0);
lean_inc(v_key_3600_);
v_val_3601_ = lean_ctor_get(v_t_3588_, 1);
lean_inc(v_val_3601_);
v_children_3602_ = lean_ctor_get(v_t_3588_, 2);
lean_inc_ref(v_children_3602_);
lean_dec_ref_known(v_t_3588_, 3);
v___x_3603_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3589_, v_key_3600_, v_val_3601_);
v___x_3604_ = lean_unsigned_to_nat(0u);
v___x_3605_ = lean_array_get_size(v_children_3602_);
v___x_3606_ = lean_nat_dec_lt(v___x_3604_, v___x_3605_);
if (v___x_3606_ == 0)
{
lean_dec_ref(v_children_3602_);
return v___x_3603_;
}
else
{
size_t v___x_3607_; size_t v___x_3608_; lean_object* v___x_3609_; 
v___x_3607_ = ((size_t)0ULL);
v___x_3608_ = lean_usize_of_nat(v___x_3605_);
v___x_3609_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3602_, v___x_3607_, v___x_3608_, v___x_3603_);
lean_dec_ref(v_children_3602_);
return v___x_3609_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3610_, size_t v_i_3611_, size_t v_stop_3612_, lean_object* v_b_3613_){
_start:
{
uint8_t v___x_3614_; 
v___x_3614_ = lean_usize_dec_eq(v_i_3611_, v_stop_3612_);
if (v___x_3614_ == 0)
{
lean_object* v___x_3615_; lean_object* v___x_3616_; size_t v___x_3617_; size_t v___x_3618_; 
v___x_3615_ = lean_array_uget_borrowed(v_as_3610_, v_i_3611_);
lean_inc(v___x_3615_);
v___x_3616_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_3615_, v_b_3613_);
v___x_3617_ = ((size_t)1ULL);
v___x_3618_ = lean_usize_add(v_i_3611_, v___x_3617_);
v_i_3611_ = v___x_3618_;
v_b_3613_ = v___x_3616_;
goto _start;
}
else
{
return v_b_3613_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3620_, lean_object* v_i_3621_, lean_object* v_stop_3622_, lean_object* v_b_3623_){
_start:
{
size_t v_i_boxed_3624_; size_t v_stop_boxed_3625_; lean_object* v_res_3626_; 
v_i_boxed_3624_ = lean_unbox_usize(v_i_3621_);
lean_dec(v_i_3621_);
v_stop_boxed_3625_ = lean_unbox_usize(v_stop_3622_);
lean_dec(v_stop_3622_);
v_res_3626_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3620_, v_i_boxed_3624_, v_stop_boxed_3625_, v_b_3623_);
lean_dec_ref(v_as_3620_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_3627_, lean_object* v_init_3628_){
_start:
{
switch(lean_obj_tag(v_t_3627_))
{
case 0:
{
lean_object* v_tree_3629_; lean_object* v___x_3630_; 
v_tree_3629_ = lean_ctor_get(v_t_3627_, 1);
lean_inc_ref(v_tree_3629_);
lean_dec_ref_known(v_t_3627_, 2);
v___x_3630_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_3629_, v_init_3628_);
return v___x_3630_;
}
case 1:
{
lean_object* v_key_3631_; lean_object* v_entry_x3f_3632_; lean_object* v_children_3633_; lean_object* v_s_3635_; 
v_key_3631_ = lean_ctor_get(v_t_3627_, 0);
lean_inc(v_key_3631_);
v_entry_x3f_3632_ = lean_ctor_get(v_t_3627_, 1);
lean_inc(v_entry_x3f_3632_);
v_children_3633_ = lean_ctor_get(v_t_3627_, 2);
lean_inc_ref(v_children_3633_);
lean_dec_ref_known(v_t_3627_, 3);
if (lean_obj_tag(v_entry_x3f_3632_) == 1)
{
lean_object* v_val_3642_; lean_object* v_fst_3643_; lean_object* v___x_3644_; 
v_val_3642_ = lean_ctor_get(v_entry_x3f_3632_, 0);
lean_inc(v_val_3642_);
lean_dec_ref_known(v_entry_x3f_3632_, 1);
v_fst_3643_ = lean_ctor_get(v_val_3642_, 0);
lean_inc(v_fst_3643_);
lean_dec(v_val_3642_);
v___x_3644_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3628_, v_key_3631_, v_fst_3643_);
v_s_3635_ = v___x_3644_;
goto v___jp_3634_;
}
else
{
lean_dec(v_entry_x3f_3632_);
lean_dec(v_key_3631_);
v_s_3635_ = v_init_3628_;
goto v___jp_3634_;
}
v___jp_3634_:
{
lean_object* v___x_3636_; lean_object* v___x_3637_; uint8_t v___x_3638_; 
v___x_3636_ = lean_unsigned_to_nat(0u);
v___x_3637_ = lean_array_get_size(v_children_3633_);
v___x_3638_ = lean_nat_dec_lt(v___x_3636_, v___x_3637_);
if (v___x_3638_ == 0)
{
lean_dec_ref(v_children_3633_);
return v_s_3635_;
}
else
{
size_t v___x_3639_; size_t v___x_3640_; lean_object* v___x_3641_; 
v___x_3639_ = ((size_t)0ULL);
v___x_3640_ = lean_usize_of_nat(v___x_3637_);
v___x_3641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_3633_, v___x_3639_, v___x_3640_, v_s_3635_);
lean_dec_ref(v_children_3633_);
return v___x_3641_;
}
}
}
default: 
{
lean_object* v_key_3645_; lean_object* v_entry_x3f_3646_; lean_object* v_children_3647_; lean_object* v_s_3649_; 
v_key_3645_ = lean_ctor_get(v_t_3627_, 0);
lean_inc(v_key_3645_);
v_entry_x3f_3646_ = lean_ctor_get(v_t_3627_, 1);
lean_inc(v_entry_x3f_3646_);
v_children_3647_ = lean_ctor_get(v_t_3627_, 2);
lean_inc_ref(v_children_3647_);
lean_dec_ref_known(v_t_3627_, 3);
if (lean_obj_tag(v_entry_x3f_3646_) == 1)
{
lean_object* v_val_3657_; lean_object* v_fst_3658_; lean_object* v___x_3659_; 
v_val_3657_ = lean_ctor_get(v_entry_x3f_3646_, 0);
lean_inc(v_val_3657_);
lean_dec_ref_known(v_entry_x3f_3646_, 1);
v_fst_3658_ = lean_ctor_get(v_val_3657_, 0);
lean_inc(v_fst_3658_);
lean_dec(v_val_3657_);
v___x_3659_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3628_, v_key_3645_, v_fst_3658_);
v_s_3649_ = v___x_3659_;
goto v___jp_3648_;
}
else
{
lean_dec(v_entry_x3f_3646_);
lean_dec(v_key_3645_);
v_s_3649_ = v_init_3628_;
goto v___jp_3648_;
}
v___jp_3648_:
{
lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; uint8_t v___x_3653_; 
v___x_3650_ = lean_thunk_get_own(v_children_3647_);
lean_dec_ref(v_children_3647_);
v___x_3651_ = lean_unsigned_to_nat(0u);
v___x_3652_ = lean_array_get_size(v___x_3650_);
v___x_3653_ = lean_nat_dec_lt(v___x_3651_, v___x_3652_);
if (v___x_3653_ == 0)
{
lean_dec(v___x_3650_);
return v_s_3649_;
}
else
{
size_t v___x_3654_; size_t v___x_3655_; lean_object* v___x_3656_; 
v___x_3654_ = ((size_t)0ULL);
v___x_3655_ = lean_usize_of_nat(v___x_3652_);
v___x_3656_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_3650_, v___x_3654_, v___x_3655_, v_s_3649_);
lean_dec(v___x_3650_);
return v___x_3656_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3660_, size_t v_i_3661_, size_t v_stop_3662_, lean_object* v_b_3663_){
_start:
{
uint8_t v___x_3664_; 
v___x_3664_ = lean_usize_dec_eq(v_i_3661_, v_stop_3662_);
if (v___x_3664_ == 0)
{
lean_object* v___x_3665_; lean_object* v___x_3666_; size_t v___x_3667_; size_t v___x_3668_; 
v___x_3665_ = lean_array_uget_borrowed(v_as_3660_, v_i_3661_);
lean_inc(v___x_3665_);
v___x_3666_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_3665_, v_b_3663_);
v___x_3667_ = ((size_t)1ULL);
v___x_3668_ = lean_usize_add(v_i_3661_, v___x_3667_);
v_i_3661_ = v___x_3668_;
v_b_3663_ = v___x_3666_;
goto _start;
}
else
{
return v_b_3663_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3670_, lean_object* v_i_3671_, lean_object* v_stop_3672_, lean_object* v_b_3673_){
_start:
{
size_t v_i_boxed_3674_; size_t v_stop_boxed_3675_; lean_object* v_res_3676_; 
v_i_boxed_3674_ = lean_unbox_usize(v_i_3671_);
lean_dec(v_i_3671_);
v_stop_boxed_3675_ = lean_unbox_usize(v_stop_3672_);
lean_dec(v_stop_3672_);
v_res_3676_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3670_, v_i_boxed_3674_, v_stop_boxed_3675_, v_b_3673_);
lean_dec_ref(v_as_3670_);
return v_res_3676_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_3677_, lean_object* v_init_3678_){
_start:
{
lean_object* v_tree_3679_; lean_object* v___x_3680_; 
v_tree_3679_ = lean_ctor_get(v_t_3677_, 1);
lean_inc_ref(v_tree_3679_);
lean_dec_ref(v_t_3677_);
v___x_3680_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_3679_, v_init_3678_);
return v___x_3680_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_3683_){
_start:
{
lean_object* v___x_3684_; lean_object* v___x_3685_; 
v___x_3684_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_3685_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3683_, v___x_3684_);
return v___x_3685_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_3686_, lean_object* v_t_3687_){
_start:
{
lean_object* v___x_3688_; 
v___x_3688_ = l_Lean_ImportedConsts_toArray___redArg(v_t_3687_);
return v___x_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_3689_, lean_object* v_t_3690_, lean_object* v_init_3691_){
_start:
{
lean_object* v___x_3692_; 
v___x_3692_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3690_, v_init_3691_);
return v___x_3692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_3693_, lean_object* v_t_3694_, lean_object* v_init_3695_){
_start:
{
lean_object* v___x_3696_; 
v___x_3696_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_3694_, v_init_3695_);
return v___x_3696_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3697_, lean_object* v_t_3698_, lean_object* v_init_3699_){
_start:
{
lean_object* v___x_3700_; 
v___x_3700_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_3698_, v_init_3699_);
return v___x_3700_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3701_, lean_object* v_as_3702_, size_t v_i_3703_, size_t v_stop_3704_, lean_object* v_b_3705_){
_start:
{
lean_object* v___x_3706_; 
v___x_3706_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3702_, v_i_3703_, v_stop_3704_, v_b_3705_);
return v___x_3706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3707_, lean_object* v_as_3708_, lean_object* v_i_3709_, lean_object* v_stop_3710_, lean_object* v_b_3711_){
_start:
{
size_t v_i_boxed_3712_; size_t v_stop_boxed_3713_; lean_object* v_res_3714_; 
v_i_boxed_3712_ = lean_unbox_usize(v_i_3709_);
lean_dec(v_i_3709_);
v_stop_boxed_3713_ = lean_unbox_usize(v_stop_3710_);
lean_dec(v_stop_3710_);
v_res_3714_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_3707_, v_as_3708_, v_i_boxed_3712_, v_stop_boxed_3713_, v_b_3711_);
lean_dec_ref(v_as_3708_);
return v_res_3714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3715_, lean_object* v_as_3716_, size_t v_i_3717_, size_t v_stop_3718_, lean_object* v_b_3719_){
_start:
{
lean_object* v___x_3720_; 
v___x_3720_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3716_, v_i_3717_, v_stop_3718_, v_b_3719_);
return v___x_3720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3721_, lean_object* v_as_3722_, lean_object* v_i_3723_, lean_object* v_stop_3724_, lean_object* v_b_3725_){
_start:
{
size_t v_i_boxed_3726_; size_t v_stop_boxed_3727_; lean_object* v_res_3728_; 
v_i_boxed_3726_ = lean_unbox_usize(v_i_3723_);
lean_dec(v_i_3723_);
v_stop_boxed_3727_ = lean_unbox_usize(v_stop_3724_);
lean_dec(v_stop_3724_);
v_res_3728_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3721_, v_as_3722_, v_i_boxed_3726_, v_stop_boxed_3727_, v_b_3725_);
lean_dec_ref(v_as_3722_);
return v_res_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3729_, lean_object* v_init_3730_){
_start:
{
switch(lean_obj_tag(v_t_3729_))
{
case 0:
{
lean_object* v_val_3731_; lean_object* v___x_3733_; uint8_t v_isShared_3734_; uint8_t v_isSharedCheck_3738_; 
v_val_3731_ = lean_ctor_get(v_t_3729_, 1);
v_isSharedCheck_3738_ = !lean_is_exclusive(v_t_3729_);
if (v_isSharedCheck_3738_ == 0)
{
lean_object* v_unused_3739_; 
v_unused_3739_ = lean_ctor_get(v_t_3729_, 0);
lean_dec(v_unused_3739_);
v___x_3733_ = v_t_3729_;
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
else
{
lean_inc(v_val_3731_);
lean_dec(v_t_3729_);
v___x_3733_ = lean_box(0);
v_isShared_3734_ = v_isSharedCheck_3738_;
goto v_resetjp_3732_;
}
v_resetjp_3732_:
{
lean_object* v___x_3736_; 
if (v_isShared_3734_ == 0)
{
lean_ctor_set_tag(v___x_3733_, 1);
lean_ctor_set(v___x_3733_, 1, v_init_3730_);
lean_ctor_set(v___x_3733_, 0, v_val_3731_);
v___x_3736_ = v___x_3733_;
goto v_reusejp_3735_;
}
else
{
lean_object* v_reuseFailAlloc_3737_; 
v_reuseFailAlloc_3737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3737_, 0, v_val_3731_);
lean_ctor_set(v_reuseFailAlloc_3737_, 1, v_init_3730_);
v___x_3736_ = v_reuseFailAlloc_3737_;
goto v_reusejp_3735_;
}
v_reusejp_3735_:
{
return v___x_3736_;
}
}
}
case 1:
{
lean_object* v_children_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; uint8_t v___x_3743_; 
v_children_3740_ = lean_ctor_get(v_t_3729_, 1);
lean_inc_ref(v_children_3740_);
lean_dec_ref_known(v_t_3729_, 2);
v___x_3741_ = lean_unsigned_to_nat(0u);
v___x_3742_ = lean_array_get_size(v_children_3740_);
v___x_3743_ = lean_nat_dec_lt(v___x_3741_, v___x_3742_);
if (v___x_3743_ == 0)
{
lean_dec_ref(v_children_3740_);
return v_init_3730_;
}
else
{
size_t v___x_3744_; size_t v___x_3745_; lean_object* v___x_3746_; 
v___x_3744_ = ((size_t)0ULL);
v___x_3745_ = lean_usize_of_nat(v___x_3742_);
v___x_3746_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3740_, v___x_3744_, v___x_3745_, v_init_3730_);
lean_dec_ref(v_children_3740_);
return v___x_3746_;
}
}
default: 
{
lean_object* v_val_3747_; lean_object* v_children_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; lean_object* v___x_3751_; uint8_t v___x_3752_; 
v_val_3747_ = lean_ctor_get(v_t_3729_, 1);
lean_inc(v_val_3747_);
v_children_3748_ = lean_ctor_get(v_t_3729_, 2);
lean_inc_ref(v_children_3748_);
lean_dec_ref_known(v_t_3729_, 3);
v___x_3749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3749_, 0, v_val_3747_);
lean_ctor_set(v___x_3749_, 1, v_init_3730_);
v___x_3750_ = lean_unsigned_to_nat(0u);
v___x_3751_ = lean_array_get_size(v_children_3748_);
v___x_3752_ = lean_nat_dec_lt(v___x_3750_, v___x_3751_);
if (v___x_3752_ == 0)
{
lean_dec_ref(v_children_3748_);
return v___x_3749_;
}
else
{
size_t v___x_3753_; size_t v___x_3754_; lean_object* v___x_3755_; 
v___x_3753_ = ((size_t)0ULL);
v___x_3754_ = lean_usize_of_nat(v___x_3751_);
v___x_3755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3748_, v___x_3753_, v___x_3754_, v___x_3749_);
lean_dec_ref(v_children_3748_);
return v___x_3755_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3756_, size_t v_i_3757_, size_t v_stop_3758_, lean_object* v_b_3759_){
_start:
{
uint8_t v___x_3760_; 
v___x_3760_ = lean_usize_dec_eq(v_i_3757_, v_stop_3758_);
if (v___x_3760_ == 0)
{
lean_object* v___x_3761_; lean_object* v___x_3762_; size_t v___x_3763_; size_t v___x_3764_; 
v___x_3761_ = lean_array_uget_borrowed(v_as_3756_, v_i_3757_);
lean_inc(v___x_3761_);
v___x_3762_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_3761_, v_b_3759_);
v___x_3763_ = ((size_t)1ULL);
v___x_3764_ = lean_usize_add(v_i_3757_, v___x_3763_);
v_i_3757_ = v___x_3764_;
v_b_3759_ = v___x_3762_;
goto _start;
}
else
{
return v_b_3759_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3766_, lean_object* v_i_3767_, lean_object* v_stop_3768_, lean_object* v_b_3769_){
_start:
{
size_t v_i_boxed_3770_; size_t v_stop_boxed_3771_; lean_object* v_res_3772_; 
v_i_boxed_3770_ = lean_unbox_usize(v_i_3767_);
lean_dec(v_i_3767_);
v_stop_boxed_3771_ = lean_unbox_usize(v_stop_3768_);
lean_dec(v_stop_3768_);
v_res_3772_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3766_, v_i_boxed_3770_, v_stop_boxed_3771_, v_b_3769_);
lean_dec_ref(v_as_3766_);
return v_res_3772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_3773_, lean_object* v_init_3774_){
_start:
{
switch(lean_obj_tag(v_t_3773_))
{
case 0:
{
lean_object* v_tree_3775_; lean_object* v___x_3776_; 
v_tree_3775_ = lean_ctor_get(v_t_3773_, 1);
lean_inc_ref(v_tree_3775_);
lean_dec_ref_known(v_t_3773_, 2);
v___x_3776_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_3775_, v_init_3774_);
return v___x_3776_;
}
case 1:
{
lean_object* v_entry_x3f_3777_; lean_object* v_children_3778_; lean_object* v_s_3780_; 
v_entry_x3f_3777_ = lean_ctor_get(v_t_3773_, 1);
lean_inc(v_entry_x3f_3777_);
v_children_3778_ = lean_ctor_get(v_t_3773_, 2);
lean_inc_ref(v_children_3778_);
lean_dec_ref_known(v_t_3773_, 3);
if (lean_obj_tag(v_entry_x3f_3777_) == 1)
{
lean_object* v_val_3787_; lean_object* v_fst_3788_; lean_object* v___x_3790_; uint8_t v_isShared_3791_; uint8_t v_isSharedCheck_3795_; 
v_val_3787_ = lean_ctor_get(v_entry_x3f_3777_, 0);
lean_inc(v_val_3787_);
lean_dec_ref_known(v_entry_x3f_3777_, 1);
v_fst_3788_ = lean_ctor_get(v_val_3787_, 0);
v_isSharedCheck_3795_ = !lean_is_exclusive(v_val_3787_);
if (v_isSharedCheck_3795_ == 0)
{
lean_object* v_unused_3796_; 
v_unused_3796_ = lean_ctor_get(v_val_3787_, 1);
lean_dec(v_unused_3796_);
v___x_3790_ = v_val_3787_;
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
else
{
lean_inc(v_fst_3788_);
lean_dec(v_val_3787_);
v___x_3790_ = lean_box(0);
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
v_resetjp_3789_:
{
lean_object* v___x_3793_; 
if (v_isShared_3791_ == 0)
{
lean_ctor_set_tag(v___x_3790_, 1);
lean_ctor_set(v___x_3790_, 1, v_init_3774_);
v___x_3793_ = v___x_3790_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v_fst_3788_);
lean_ctor_set(v_reuseFailAlloc_3794_, 1, v_init_3774_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
v_s_3780_ = v___x_3793_;
goto v___jp_3779_;
}
}
}
else
{
lean_dec(v_entry_x3f_3777_);
v_s_3780_ = v_init_3774_;
goto v___jp_3779_;
}
v___jp_3779_:
{
lean_object* v___x_3781_; lean_object* v___x_3782_; uint8_t v___x_3783_; 
v___x_3781_ = lean_unsigned_to_nat(0u);
v___x_3782_ = lean_array_get_size(v_children_3778_);
v___x_3783_ = lean_nat_dec_lt(v___x_3781_, v___x_3782_);
if (v___x_3783_ == 0)
{
lean_dec_ref(v_children_3778_);
return v_s_3780_;
}
else
{
size_t v___x_3784_; size_t v___x_3785_; lean_object* v___x_3786_; 
v___x_3784_ = ((size_t)0ULL);
v___x_3785_ = lean_usize_of_nat(v___x_3782_);
v___x_3786_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_3778_, v___x_3784_, v___x_3785_, v_s_3780_);
lean_dec_ref(v_children_3778_);
return v___x_3786_;
}
}
}
default: 
{
lean_object* v_entry_x3f_3797_; lean_object* v_children_3798_; lean_object* v_s_3800_; 
v_entry_x3f_3797_ = lean_ctor_get(v_t_3773_, 1);
lean_inc(v_entry_x3f_3797_);
v_children_3798_ = lean_ctor_get(v_t_3773_, 2);
lean_inc_ref(v_children_3798_);
lean_dec_ref_known(v_t_3773_, 3);
if (lean_obj_tag(v_entry_x3f_3797_) == 1)
{
lean_object* v_val_3808_; lean_object* v_fst_3809_; lean_object* v___x_3811_; uint8_t v_isShared_3812_; uint8_t v_isSharedCheck_3816_; 
v_val_3808_ = lean_ctor_get(v_entry_x3f_3797_, 0);
lean_inc(v_val_3808_);
lean_dec_ref_known(v_entry_x3f_3797_, 1);
v_fst_3809_ = lean_ctor_get(v_val_3808_, 0);
v_isSharedCheck_3816_ = !lean_is_exclusive(v_val_3808_);
if (v_isSharedCheck_3816_ == 0)
{
lean_object* v_unused_3817_; 
v_unused_3817_ = lean_ctor_get(v_val_3808_, 1);
lean_dec(v_unused_3817_);
v___x_3811_ = v_val_3808_;
v_isShared_3812_ = v_isSharedCheck_3816_;
goto v_resetjp_3810_;
}
else
{
lean_inc(v_fst_3809_);
lean_dec(v_val_3808_);
v___x_3811_ = lean_box(0);
v_isShared_3812_ = v_isSharedCheck_3816_;
goto v_resetjp_3810_;
}
v_resetjp_3810_:
{
lean_object* v___x_3814_; 
if (v_isShared_3812_ == 0)
{
lean_ctor_set_tag(v___x_3811_, 1);
lean_ctor_set(v___x_3811_, 1, v_init_3774_);
v___x_3814_ = v___x_3811_;
goto v_reusejp_3813_;
}
else
{
lean_object* v_reuseFailAlloc_3815_; 
v_reuseFailAlloc_3815_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3815_, 0, v_fst_3809_);
lean_ctor_set(v_reuseFailAlloc_3815_, 1, v_init_3774_);
v___x_3814_ = v_reuseFailAlloc_3815_;
goto v_reusejp_3813_;
}
v_reusejp_3813_:
{
v_s_3800_ = v___x_3814_;
goto v___jp_3799_;
}
}
}
else
{
lean_dec(v_entry_x3f_3797_);
v_s_3800_ = v_init_3774_;
goto v___jp_3799_;
}
v___jp_3799_:
{
lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; uint8_t v___x_3804_; 
v___x_3801_ = lean_thunk_get_own(v_children_3798_);
lean_dec_ref(v_children_3798_);
v___x_3802_ = lean_unsigned_to_nat(0u);
v___x_3803_ = lean_array_get_size(v___x_3801_);
v___x_3804_ = lean_nat_dec_lt(v___x_3802_, v___x_3803_);
if (v___x_3804_ == 0)
{
lean_dec(v___x_3801_);
return v_s_3800_;
}
else
{
size_t v___x_3805_; size_t v___x_3806_; lean_object* v___x_3807_; 
v___x_3805_ = ((size_t)0ULL);
v___x_3806_ = lean_usize_of_nat(v___x_3803_);
v___x_3807_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_3801_, v___x_3805_, v___x_3806_, v_s_3800_);
lean_dec(v___x_3801_);
return v___x_3807_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3818_, size_t v_i_3819_, size_t v_stop_3820_, lean_object* v_b_3821_){
_start:
{
uint8_t v___x_3822_; 
v___x_3822_ = lean_usize_dec_eq(v_i_3819_, v_stop_3820_);
if (v___x_3822_ == 0)
{
lean_object* v___x_3823_; lean_object* v___x_3824_; size_t v___x_3825_; size_t v___x_3826_; 
v___x_3823_ = lean_array_uget_borrowed(v_as_3818_, v_i_3819_);
lean_inc(v___x_3823_);
v___x_3824_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_3823_, v_b_3821_);
v___x_3825_ = ((size_t)1ULL);
v___x_3826_ = lean_usize_add(v_i_3819_, v___x_3825_);
v_i_3819_ = v___x_3826_;
v_b_3821_ = v___x_3824_;
goto _start;
}
else
{
return v_b_3821_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3828_, lean_object* v_i_3829_, lean_object* v_stop_3830_, lean_object* v_b_3831_){
_start:
{
size_t v_i_boxed_3832_; size_t v_stop_boxed_3833_; lean_object* v_res_3834_; 
v_i_boxed_3832_ = lean_unbox_usize(v_i_3829_);
lean_dec(v_i_3829_);
v_stop_boxed_3833_ = lean_unbox_usize(v_stop_3830_);
lean_dec(v_stop_3830_);
v_res_3834_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_3828_, v_i_boxed_3832_, v_stop_boxed_3833_, v_b_3831_);
lean_dec_ref(v_as_3828_);
return v_res_3834_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_3835_, lean_object* v_init_3836_){
_start:
{
lean_object* v_tree_3837_; lean_object* v___x_3838_; 
v_tree_3837_ = lean_ctor_get(v_t_3835_, 1);
lean_inc_ref(v_tree_3837_);
lean_dec_ref(v_t_3835_);
v___x_3838_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_3837_, v_init_3836_);
return v___x_3838_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_3839_){
_start:
{
lean_object* v___x_3840_; lean_object* v___x_3841_; 
v___x_3840_ = lean_box(0);
v___x_3841_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_3839_, v___x_3840_);
return v___x_3841_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_3842_, lean_object* v_t_3843_){
_start:
{
lean_object* v___x_3844_; 
v___x_3844_ = l_Lean_ImportedConsts_values___redArg(v_t_3843_);
return v___x_3844_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_3845_, lean_object* v_t_3846_, lean_object* v_init_3847_){
_start:
{
lean_object* v___x_3848_; 
v___x_3848_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_3846_, v_init_3847_);
return v___x_3848_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_3849_, lean_object* v_t_3850_, lean_object* v_init_3851_){
_start:
{
lean_object* v___x_3852_; 
v___x_3852_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_3850_, v_init_3851_);
return v___x_3852_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3853_, lean_object* v_t_3854_, lean_object* v_init_3855_){
_start:
{
lean_object* v___x_3856_; 
v___x_3856_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_3854_, v_init_3855_);
return v___x_3856_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3857_, lean_object* v_as_3858_, size_t v_i_3859_, size_t v_stop_3860_, lean_object* v_b_3861_){
_start:
{
lean_object* v___x_3862_; 
v___x_3862_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_3858_, v_i_3859_, v_stop_3860_, v_b_3861_);
return v___x_3862_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3863_, lean_object* v_as_3864_, lean_object* v_i_3865_, lean_object* v_stop_3866_, lean_object* v_b_3867_){
_start:
{
size_t v_i_boxed_3868_; size_t v_stop_boxed_3869_; lean_object* v_res_3870_; 
v_i_boxed_3868_ = lean_unbox_usize(v_i_3865_);
lean_dec(v_i_3865_);
v_stop_boxed_3869_ = lean_unbox_usize(v_stop_3866_);
lean_dec(v_stop_3866_);
v_res_3870_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_3863_, v_as_3864_, v_i_boxed_3868_, v_stop_boxed_3869_, v_b_3867_);
lean_dec_ref(v_as_3864_);
return v_res_3870_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3871_, lean_object* v_as_3872_, size_t v_i_3873_, size_t v_stop_3874_, lean_object* v_b_3875_){
_start:
{
lean_object* v___x_3876_; 
v___x_3876_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3872_, v_i_3873_, v_stop_3874_, v_b_3875_);
return v___x_3876_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3877_, lean_object* v_as_3878_, lean_object* v_i_3879_, lean_object* v_stop_3880_, lean_object* v_b_3881_){
_start:
{
size_t v_i_boxed_3882_; size_t v_stop_boxed_3883_; lean_object* v_res_3884_; 
v_i_boxed_3882_ = lean_unbox_usize(v_i_3879_);
lean_dec(v_i_3879_);
v_stop_boxed_3883_ = lean_unbox_usize(v_stop_3880_);
lean_dec(v_stop_3880_);
v_res_3884_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3877_, v_as_3878_, v_i_boxed_3882_, v_stop_boxed_3883_, v_b_3881_);
lean_dec_ref(v_as_3878_);
return v_res_3884_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; 
v___x_3888_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_3889_ = lean_unsigned_to_nat(14u);
v___x_3890_ = lean_unsigned_to_nat(22u);
v___x_3891_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_3892_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_3893_ = l_mkPanicMessageWithDecl(v___x_3892_, v___x_3891_, v___x_3890_, v___x_3889_, v___x_3888_);
return v___x_3893_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_3894_, lean_object* v_t_3895_, lean_object* v_n_3896_, lean_object* v_x_3897_){
_start:
{
lean_object* v___x_3898_; 
v___x_3898_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_3895_, v_n_3896_);
if (lean_obj_tag(v___x_3898_) == 0)
{
lean_object* v___x_3899_; lean_object* v___x_3900_; 
v___x_3899_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_3900_ = l_panic___redArg(v_inst_3894_, v___x_3899_);
return v___x_3900_;
}
else
{
lean_object* v_val_3901_; 
v_val_3901_ = lean_ctor_get(v___x_3898_, 0);
lean_inc(v_val_3901_);
lean_dec_ref_known(v___x_3898_, 1);
return v_val_3901_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_3902_, lean_object* v_t_3903_, lean_object* v_n_3904_, lean_object* v_x_3905_){
_start:
{
lean_object* v_res_3906_; 
v_res_3906_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_3902_, v_t_3903_, v_n_3904_, v_x_3905_);
lean_dec(v_inst_3902_);
return v_res_3906_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_3907_, lean_object* v_xs_3908_, lean_object* v_i_3909_){
_start:
{
lean_object* v___x_3910_; 
v___x_3910_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_3908_, v_i_3909_);
if (lean_obj_tag(v___x_3910_) == 0)
{
lean_object* v___x_3911_; 
v___x_3911_ = l_outOfBounds___redArg(v_inst_3907_);
return v___x_3911_;
}
else
{
lean_object* v_val_3912_; 
v_val_3912_ = lean_ctor_get(v___x_3910_, 0);
lean_inc(v_val_3912_);
lean_dec_ref_known(v___x_3910_, 1);
return v_val_3912_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_3913_, lean_object* v_xs_3914_, lean_object* v_i_3915_){
_start:
{
lean_object* v_res_3916_; 
v_res_3916_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_3913_, v_xs_3914_, v_i_3915_);
lean_dec(v_inst_3913_);
return v_res_3916_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_3919_){
_start:
{
lean_object* v___f_3920_; lean_object* v___f_3921_; lean_object* v___f_3922_; lean_object* v___x_3923_; 
v___f_3920_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_3920_, 0, v_inst_3919_);
v___f_3921_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_3922_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_3923_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3923_, 0, v___f_3920_);
lean_ctor_set(v___x_3923_, 1, v___f_3921_);
lean_ctor_set(v___x_3923_, 2, v___f_3922_);
return v___x_3923_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_3924_, lean_object* v_inst_3925_){
_start:
{
lean_object* v___x_3926_; 
v___x_3926_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_3925_);
return v___x_3926_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_3927_, lean_object* v_n_3928_, lean_object* v_v_3929_){
_start:
{
lean_object* v___x_3930_; lean_object* v___x_3931_; 
v___x_3930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3930_, 0, v_n_3928_);
lean_ctor_set(v___x_3930_, 1, v_v_3929_);
v___x_3931_ = lean_apply_1(v_f_3927_, v___x_3930_);
return v___x_3931_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_3932_, lean_object* v_t_3933_, lean_object* v_f_3934_){
_start:
{
lean_object* v___f_3935_; lean_object* v___x_3936_; 
v___f_3935_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3935_, 0, v_f_3934_);
v___x_3936_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3932_, v_t_3933_, v___f_3935_);
return v___x_3936_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_3937_){
_start:
{
lean_object* v___f_3938_; 
v___f_3938_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_3938_, 0, v_inst_3937_);
return v___f_3938_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_3939_, lean_object* v_00_u03b1_3940_, lean_object* v_inst_3941_){
_start:
{
lean_object* v___f_3942_; 
v___f_3942_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_3942_, 0, v_inst_3941_);
return v___f_3942_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_3943_, lean_object* v_____do__lift_3944_){
_start:
{
if (lean_obj_tag(v_____do__lift_3944_) == 0)
{
lean_object* v_a_3945_; lean_object* v___x_3946_; 
v_a_3945_ = lean_ctor_get(v_____do__lift_3944_, 0);
lean_inc(v_a_3945_);
lean_dec_ref_known(v_____do__lift_3944_, 1);
v___x_3946_ = lean_apply_2(v_toPure_3943_, lean_box(0), v_a_3945_);
return v___x_3946_;
}
else
{
lean_object* v_a_3947_; lean_object* v_snd_3948_; lean_object* v___x_3949_; 
v_a_3947_ = lean_ctor_get(v_____do__lift_3944_, 0);
lean_inc(v_a_3947_);
lean_dec_ref_known(v_____do__lift_3944_, 1);
v_snd_3948_ = lean_ctor_get(v_a_3947_, 1);
lean_inc(v_snd_3948_);
lean_dec(v_a_3947_);
v___x_3949_ = lean_apply_2(v_toPure_3943_, lean_box(0), v_snd_3948_);
return v___x_3949_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_3950_, lean_object* v_____do__lift_3951_){
_start:
{
if (lean_obj_tag(v_____do__lift_3951_) == 0)
{
lean_object* v_a_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3960_; 
v_a_3952_ = lean_ctor_get(v_____do__lift_3951_, 0);
v_isSharedCheck_3960_ = !lean_is_exclusive(v_____do__lift_3951_);
if (v_isSharedCheck_3960_ == 0)
{
v___x_3954_ = v_____do__lift_3951_;
v_isShared_3955_ = v_isSharedCheck_3960_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_a_3952_);
lean_dec(v_____do__lift_3951_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_3960_;
goto v_resetjp_3953_;
}
v_resetjp_3953_:
{
lean_object* v___x_3957_; 
if (v_isShared_3955_ == 0)
{
v___x_3957_ = v___x_3954_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3959_; 
v_reuseFailAlloc_3959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3959_, 0, v_a_3952_);
v___x_3957_ = v_reuseFailAlloc_3959_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
lean_object* v___x_3958_; 
v___x_3958_ = lean_apply_2(v_toPure_3950_, lean_box(0), v___x_3957_);
return v___x_3958_;
}
}
}
else
{
lean_object* v_a_3961_; lean_object* v___x_3963_; uint8_t v_isShared_3964_; uint8_t v_isSharedCheck_3971_; 
v_a_3961_ = lean_ctor_get(v_____do__lift_3951_, 0);
v_isSharedCheck_3971_ = !lean_is_exclusive(v_____do__lift_3951_);
if (v_isSharedCheck_3971_ == 0)
{
v___x_3963_ = v_____do__lift_3951_;
v_isShared_3964_ = v_isSharedCheck_3971_;
goto v_resetjp_3962_;
}
else
{
lean_inc(v_a_3961_);
lean_dec(v_____do__lift_3951_);
v___x_3963_ = lean_box(0);
v_isShared_3964_ = v_isSharedCheck_3971_;
goto v_resetjp_3962_;
}
v_resetjp_3962_:
{
lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3968_; 
v___x_3965_ = lean_box(0);
v___x_3966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
lean_ctor_set(v___x_3966_, 1, v_a_3961_);
if (v_isShared_3964_ == 0)
{
lean_ctor_set(v___x_3963_, 0, v___x_3966_);
v___x_3968_ = v___x_3963_;
goto v_reusejp_3967_;
}
else
{
lean_object* v_reuseFailAlloc_3970_; 
v_reuseFailAlloc_3970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3970_, 0, v___x_3966_);
v___x_3968_ = v_reuseFailAlloc_3970_;
goto v_reusejp_3967_;
}
v_reusejp_3967_:
{
lean_object* v___x_3969_; 
v___x_3969_ = lean_apply_2(v_toPure_3950_, lean_box(0), v___x_3968_);
return v___x_3969_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_3972_, lean_object* v_toBind_3973_, lean_object* v___f_3974_, lean_object* v_n_3975_, lean_object* v_v_3976_, lean_object* v___y_3977_){
_start:
{
lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; 
v___x_3978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3978_, 0, v_n_3975_);
lean_ctor_set(v___x_3978_, 1, v_v_3976_);
v___x_3979_ = lean_apply_2(v___y_3972_, v___x_3978_, v___y_3977_);
v___x_3980_ = lean_apply_4(v_toBind_3973_, lean_box(0), lean_box(0), v___x_3979_, v___f_3974_);
return v___x_3980_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_3981_, lean_object* v_00_u03b2_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_){
_start:
{
lean_object* v___f_3986_; lean_object* v___f_3987_; lean_object* v___f_3988_; lean_object* v___f_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___f_3996_; lean_object* v___f_3997_; lean_object* v___f_3998_; lean_object* v___f_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v_toApplicative_4006_; lean_object* v_toBind_4007_; lean_object* v_toPure_4008_; lean_object* v___f_4009_; lean_object* v___f_4010_; lean_object* v___f_4011_; lean_object* v___x_138__overap_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; 
lean_inc_ref_n(v_inst_3981_, 7);
v___f_3986_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3986_, 0, v_inst_3981_);
v___f_3987_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_3987_, 0, v_inst_3981_);
v___f_3988_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_3988_, 0, v_inst_3981_);
v___f_3989_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3989_, 0, v_inst_3981_);
v___x_3990_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_3990_, 0, lean_box(0));
lean_closure_set(v___x_3990_, 1, lean_box(0));
lean_closure_set(v___x_3990_, 2, v_inst_3981_);
v___x_3991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3991_, 0, v___x_3990_);
lean_ctor_set(v___x_3991_, 1, v___f_3986_);
v___x_3992_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_3992_, 0, lean_box(0));
lean_closure_set(v___x_3992_, 1, lean_box(0));
lean_closure_set(v___x_3992_, 2, v_inst_3981_);
v___x_3993_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3993_, 0, v___x_3991_);
lean_ctor_set(v___x_3993_, 1, v___x_3992_);
lean_ctor_set(v___x_3993_, 2, v___f_3987_);
lean_ctor_set(v___x_3993_, 3, v___f_3988_);
lean_ctor_set(v___x_3993_, 4, v___f_3989_);
v___x_3994_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_3994_, 0, lean_box(0));
lean_closure_set(v___x_3994_, 1, lean_box(0));
lean_closure_set(v___x_3994_, 2, v_inst_3981_);
v___x_3995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3995_, 0, v___x_3993_);
lean_ctor_set(v___x_3995_, 1, v___x_3994_);
lean_inc_ref_n(v___x_3995_, 6);
v___f_3996_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3996_, 0, v___x_3995_);
v___f_3997_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3997_, 0, v___x_3995_);
v___f_3998_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_3998_, 0, v___x_3995_);
v___f_3999_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_3999_, 0, v___x_3995_);
v___x_4000_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4000_, 0, lean_box(0));
lean_closure_set(v___x_4000_, 1, lean_box(0));
lean_closure_set(v___x_4000_, 2, v___x_3995_);
v___x_4001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4001_, 0, v___x_4000_);
lean_ctor_set(v___x_4001_, 1, v___f_3996_);
v___x_4002_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4002_, 0, lean_box(0));
lean_closure_set(v___x_4002_, 1, lean_box(0));
lean_closure_set(v___x_4002_, 2, v___x_3995_);
v___x_4003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4003_, 0, v___x_4001_);
lean_ctor_set(v___x_4003_, 1, v___x_4002_);
lean_ctor_set(v___x_4003_, 2, v___f_3997_);
lean_ctor_set(v___x_4003_, 3, v___f_3998_);
lean_ctor_set(v___x_4003_, 4, v___f_3999_);
v___x_4004_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4004_, 0, lean_box(0));
lean_closure_set(v___x_4004_, 1, lean_box(0));
lean_closure_set(v___x_4004_, 2, v___x_3995_);
v___x_4005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4005_, 0, v___x_4003_);
lean_ctor_set(v___x_4005_, 1, v___x_4004_);
v_toApplicative_4006_ = lean_ctor_get(v_inst_3981_, 0);
lean_inc_ref(v_toApplicative_4006_);
v_toBind_4007_ = lean_ctor_get(v_inst_3981_, 1);
lean_inc_n(v_toBind_4007_, 2);
lean_dec_ref(v_inst_3981_);
v_toPure_4008_ = lean_ctor_get(v_toApplicative_4006_, 1);
lean_inc_n(v_toPure_4008_, 2);
lean_dec_ref(v_toApplicative_4006_);
v___f_4009_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4009_, 0, v_toPure_4008_);
v___f_4010_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4010_, 0, v_toPure_4008_);
v___f_4011_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4011_, 0, v___y_3985_);
lean_closure_set(v___f_4011_, 1, v_toBind_4007_);
lean_closure_set(v___f_4011_, 2, v___f_4010_);
v___x_138__overap_4012_ = l_Lean_ImportedConsts_forM___redArg(v___x_4005_, v___y_3983_, v___f_4011_);
v___x_4013_ = lean_apply_1(v___x_138__overap_4012_, v___y_3984_);
v___x_4014_ = lean_apply_4(v_toBind_4007_, lean_box(0), lean_box(0), v___x_4013_, v___f_4009_);
return v___x_4014_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4015_){
_start:
{
lean_object* v___f_4016_; 
v___f_4016_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4016_, 0, v_inst_4015_);
return v___f_4016_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4017_, lean_object* v_00_u03b1_4018_, lean_object* v_inst_4019_){
_start:
{
lean_object* v___f_4020_; 
v___f_4020_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4020_, 0, v_inst_4019_);
return v___f_4020_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Name(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Mem(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_ConstTrie(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Mem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl = _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_ConstTrie(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* initialize_Lean_Data_Name(uint8_t builtin);
lean_object* initialize_Std_Data_HashMap_Basic(uint8_t builtin);
lean_object* initialize_Std_Data_HashSet_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Array_QSort(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Mem(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_ConstTrie(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashMap_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_HashSet_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_QSort(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Mem(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ConstTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_ConstTrie(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_ConstTrie(builtin);
}
#ifdef __cplusplus
}
#endif
