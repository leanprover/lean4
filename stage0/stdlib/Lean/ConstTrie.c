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
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg(lean_object* v_t_445_, lean_object* v_n_446_){
_start:
{
lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v_path_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_447_ = lean_unsigned_to_nat(8u);
v___x_448_ = lean_mk_empty_array_with_capacity(v___x_447_);
v_path_449_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_446_, v___x_448_);
v___x_450_ = lean_array_get_size(v_path_449_);
v___x_451_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_t_445_, v_path_449_, v___x_450_);
lean_dec_ref(v_path_449_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___redArg___boxed(lean_object* v_t_452_, lean_object* v_n_453_){
_start:
{
lean_object* v_res_454_; 
v_res_454_ = l_Lean_ConstTrie_find_x3f___redArg(v_t_452_, v_n_453_);
lean_dec_ref(v_t_452_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f(lean_object* v_00_u03b1_455_, lean_object* v_t_456_, lean_object* v_n_457_){
_start:
{
lean_object* v___x_458_; 
v___x_458_ = l_Lean_ConstTrie_find_x3f___redArg(v_t_456_, v_n_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_find_x3f___boxed(lean_object* v_00_u03b1_459_, lean_object* v_t_460_, lean_object* v_n_461_){
_start:
{
lean_object* v_res_462_; 
v_res_462_ = l_Lean_ConstTrie_find_x3f(v_00_u03b1_459_, v_t_460_, v_n_461_);
lean_dec_ref(v_t_460_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(lean_object* v_path_466_, lean_object* v_as_467_, size_t v_sz_468_, size_t v_i_469_, lean_object* v_b_470_){
_start:
{
uint8_t v___x_471_; 
v___x_471_ = lean_usize_dec_lt(v_i_469_, v_sz_468_);
if (v___x_471_ == 0)
{
lean_inc_ref(v_b_470_);
return v_b_470_;
}
else
{
lean_object* v_a_472_; lean_object* v_snd_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_488_; 
v_a_472_ = lean_array_uget(v_as_467_, v_i_469_);
v_snd_473_ = lean_ctor_get(v_a_472_, 1);
v_isSharedCheck_488_ = !lean_is_exclusive(v_a_472_);
if (v_isSharedCheck_488_ == 0)
{
lean_object* v_unused_489_; 
v_unused_489_ = lean_ctor_get(v_a_472_, 0);
lean_dec(v_unused_489_);
v___x_475_ = v_a_472_;
v_isShared_476_ = v_isSharedCheck_488_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_snd_473_);
lean_dec(v_a_472_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_488_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_477_ = lean_box(0);
v___x_478_ = lean_array_get_size(v_path_466_);
v___x_479_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_snd_473_, v_path_466_, v___x_478_);
lean_dec(v_snd_473_);
if (lean_obj_tag(v___x_479_) == 0)
{
lean_object* v___x_480_; size_t v___x_481_; size_t v___x_482_; 
lean_del_object(v___x_475_);
v___x_480_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___closed__0));
v___x_481_ = ((size_t)1ULL);
v___x_482_ = lean_usize_add(v_i_469_, v___x_481_);
v_i_469_ = v___x_482_;
v_b_470_ = v___x_480_;
goto _start;
}
else
{
lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_484_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_484_, 0, v___x_479_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v___x_477_);
lean_ctor_set(v___x_475_, 0, v___x_484_);
v___x_486_ = v___x_475_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v___x_477_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
return v___x_486_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___boxed(lean_object* v_path_490_, lean_object* v_as_491_, lean_object* v_sz_492_, lean_object* v_i_493_, lean_object* v_b_494_){
_start:
{
size_t v_sz_boxed_495_; size_t v_i_boxed_496_; lean_object* v_res_497_; 
v_sz_boxed_495_ = lean_unbox_usize(v_sz_492_);
lean_dec(v_sz_492_);
v_i_boxed_496_ = lean_unbox_usize(v_i_493_);
lean_dec(v_i_493_);
v_res_497_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(v_path_490_, v_as_491_, v_sz_boxed_495_, v_i_boxed_496_, v_b_494_);
lean_dec_ref(v_b_494_);
lean_dec_ref(v_as_491_);
lean_dec_ref(v_path_490_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___redArg(lean_object* v_trees_498_, lean_object* v_n_499_){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v_path_502_; lean_object* v___x_503_; lean_object* v___x_504_; size_t v_sz_505_; size_t v___x_506_; lean_object* v___x_507_; lean_object* v_fst_508_; 
v___x_500_ = lean_unsigned_to_nat(8u);
v___x_501_ = lean_mk_empty_array_with_capacity(v___x_500_);
v_path_502_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_499_, v___x_501_);
v___x_503_ = lean_box(0);
v___x_504_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___closed__0));
v_sz_505_ = lean_array_size(v_trees_498_);
v___x_506_ = ((size_t)0ULL);
v___x_507_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(v_path_502_, v_trees_498_, v_sz_505_, v___x_506_, v___x_504_);
lean_dec_ref(v_path_502_);
v_fst_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_fst_508_);
lean_dec_ref(v___x_507_);
if (lean_obj_tag(v_fst_508_) == 0)
{
return v___x_503_;
}
else
{
lean_object* v_val_509_; 
v_val_509_ = lean_ctor_get(v_fst_508_, 0);
lean_inc(v_val_509_);
lean_dec_ref_known(v_fst_508_, 1);
return v_val_509_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___redArg___boxed(lean_object* v_trees_510_, lean_object* v_n_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Lean_ConstTrie_findFirst_x3f___redArg(v_trees_510_, v_n_511_);
lean_dec_ref(v_trees_510_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f(lean_object* v_00_u03b1_513_, lean_object* v_trees_514_, lean_object* v_n_515_){
_start:
{
lean_object* v___x_516_; 
v___x_516_ = l_Lean_ConstTrie_findFirst_x3f___redArg(v_trees_514_, v_n_515_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___boxed(lean_object* v_00_u03b1_517_, lean_object* v_trees_518_, lean_object* v_n_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_Lean_ConstTrie_findFirst_x3f(v_00_u03b1_517_, v_trees_518_, v_n_519_);
lean_dec_ref(v_trees_518_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0(lean_object* v_00_u03b1_521_, lean_object* v_path_522_, lean_object* v_as_523_, size_t v_sz_524_, size_t v_i_525_, lean_object* v_b_526_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(v_path_522_, v_as_523_, v_sz_524_, v_i_525_, v_b_526_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___boxed(lean_object* v_00_u03b1_528_, lean_object* v_path_529_, lean_object* v_as_530_, lean_object* v_sz_531_, lean_object* v_i_532_, lean_object* v_b_533_){
_start:
{
size_t v_sz_boxed_534_; size_t v_i_boxed_535_; lean_object* v_res_536_; 
v_sz_boxed_534_ = lean_unbox_usize(v_sz_531_);
lean_dec(v_sz_531_);
v_i_boxed_535_ = lean_unbox_usize(v_i_532_);
lean_dec(v_i_532_);
v_res_536_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0(v_00_u03b1_528_, v_path_529_, v_as_530_, v_sz_boxed_534_, v_i_boxed_535_, v_b_533_);
lean_dec_ref(v_b_533_);
lean_dec_ref(v_as_530_);
lean_dec_ref(v_path_529_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__2(lean_object* v_toApplicative_537_, lean_object* v_children_538_, lean_object* v_inst_539_, lean_object* v___f_540_, lean_object* v_____do__lift_541_){
_start:
{
lean_object* v_toPure_542_; lean_object* v___x_543_; lean_object* v___x_544_; uint8_t v___x_545_; 
v_toPure_542_ = lean_ctor_get(v_toApplicative_537_, 1);
lean_inc(v_toPure_542_);
lean_dec_ref(v_toApplicative_537_);
v___x_543_ = lean_unsigned_to_nat(0u);
v___x_544_ = lean_array_get_size(v_children_538_);
v___x_545_ = lean_nat_dec_lt(v___x_543_, v___x_544_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; 
lean_dec(v___f_540_);
lean_dec_ref(v_inst_539_);
lean_dec_ref(v_children_538_);
v___x_546_ = lean_apply_2(v_toPure_542_, lean_box(0), v_____do__lift_541_);
return v___x_546_;
}
else
{
size_t v___x_547_; size_t v___x_548_; lean_object* v___x_549_; 
lean_dec(v_toPure_542_);
v___x_547_ = ((size_t)0ULL);
v___x_548_ = lean_usize_of_nat(v___x_544_);
v___x_549_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_539_, v___f_540_, v_children_538_, v___x_547_, v___x_548_, v_____do__lift_541_);
return v___x_549_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg(lean_object* v_inst_550_, lean_object* v_t_551_, lean_object* v_f_552_, lean_object* v_init_553_){
_start:
{
switch(lean_obj_tag(v_t_551_))
{
case 0:
{
lean_object* v_key_554_; lean_object* v_val_555_; lean_object* v___x_556_; 
lean_dec_ref(v_inst_550_);
v_key_554_ = lean_ctor_get(v_t_551_, 0);
lean_inc(v_key_554_);
v_val_555_ = lean_ctor_get(v_t_551_, 1);
lean_inc(v_val_555_);
lean_dec_ref_known(v_t_551_, 2);
v___x_556_ = lean_apply_3(v_f_552_, v_init_553_, v_key_554_, v_val_555_);
return v___x_556_;
}
case 1:
{
lean_object* v_toApplicative_557_; lean_object* v_children_558_; lean_object* v_toPure_559_; lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; 
v_toApplicative_557_ = lean_ctor_get(v_inst_550_, 0);
v_children_558_ = lean_ctor_get(v_t_551_, 1);
lean_inc_ref(v_children_558_);
lean_dec_ref_known(v_t_551_, 2);
v_toPure_559_ = lean_ctor_get(v_toApplicative_557_, 1);
v___x_560_ = lean_unsigned_to_nat(0u);
v___x_561_ = lean_array_get_size(v_children_558_);
v___x_562_ = lean_nat_dec_lt(v___x_560_, v___x_561_);
if (v___x_562_ == 0)
{
lean_object* v___x_563_; 
lean_inc(v_toPure_559_);
lean_dec_ref(v_children_558_);
lean_dec(v_f_552_);
lean_dec_ref(v_inst_550_);
v___x_563_ = lean_apply_2(v_toPure_559_, lean_box(0), v_init_553_);
return v___x_563_;
}
else
{
lean_object* v___f_564_; size_t v___x_565_; size_t v___x_566_; lean_object* v___x_567_; 
lean_inc_ref(v_inst_550_);
v___f_564_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_564_, 0, v_inst_550_);
lean_closure_set(v___f_564_, 1, v_f_552_);
v___x_565_ = ((size_t)0ULL);
v___x_566_ = lean_usize_of_nat(v___x_561_);
v___x_567_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_550_, v___f_564_, v_children_558_, v___x_565_, v___x_566_, v_init_553_);
return v___x_567_;
}
}
default: 
{
lean_object* v_toApplicative_568_; lean_object* v_toBind_569_; lean_object* v_key_570_; lean_object* v_val_571_; lean_object* v_children_572_; lean_object* v___f_573_; lean_object* v___f_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_toApplicative_568_ = lean_ctor_get(v_inst_550_, 0);
lean_inc_ref(v_toApplicative_568_);
v_toBind_569_ = lean_ctor_get(v_inst_550_, 1);
lean_inc(v_toBind_569_);
v_key_570_ = lean_ctor_get(v_t_551_, 0);
lean_inc(v_key_570_);
v_val_571_ = lean_ctor_get(v_t_551_, 1);
lean_inc(v_val_571_);
v_children_572_ = lean_ctor_get(v_t_551_, 2);
lean_inc_ref(v_children_572_);
lean_dec_ref_known(v_t_551_, 3);
lean_inc(v_f_552_);
lean_inc_ref(v_inst_550_);
v___f_573_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_573_, 0, v_inst_550_);
lean_closure_set(v___f_573_, 1, v_f_552_);
v___f_574_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_574_, 0, v_toApplicative_568_);
lean_closure_set(v___f_574_, 1, v_children_572_);
lean_closure_set(v___f_574_, 2, v_inst_550_);
lean_closure_set(v___f_574_, 3, v___f_573_);
v___x_575_ = lean_apply_3(v_f_552_, v_init_553_, v_key_570_, v_val_571_);
v___x_576_ = lean_apply_4(v_toBind_569_, lean_box(0), lean_box(0), v___x_575_, v___f_574_);
return v___x_576_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__0(lean_object* v_inst_577_, lean_object* v_f_578_, lean_object* v_s_579_, lean_object* v_c_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_577_, v_c_580_, v_f_578_, v_s_579_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM(lean_object* v_m_582_, lean_object* v_00_u03b1_583_, lean_object* v_00_u03c3_584_, lean_object* v_inst_585_, lean_object* v_t_586_, lean_object* v_f_587_, lean_object* v_init_588_){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_585_, v_t_586_, v_f_587_, v_init_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(lean_object* v_x_590_){
_start:
{
if (lean_obj_tag(v_x_590_) == 0)
{
return v_x_590_;
}
else
{
lean_object* v_pre_591_; 
v_pre_591_ = lean_ctor_get(v_x_590_, 0);
lean_inc(v_pre_591_);
return v_pre_591_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf___boxed(lean_object* v_x_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(v_x_592_);
lean_dec(v_x_592_);
return v_res_593_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(lean_object* v_a_594_, lean_object* v_x_595_){
_start:
{
if (lean_obj_tag(v_x_595_) == 0)
{
uint8_t v___x_596_; 
v___x_596_ = 0;
return v___x_596_;
}
else
{
lean_object* v_key_597_; lean_object* v_tail_598_; uint8_t v___x_599_; 
v_key_597_ = lean_ctor_get(v_x_595_, 0);
v_tail_598_ = lean_ctor_get(v_x_595_, 2);
v___x_599_ = lean_name_eq(v_key_597_, v_a_594_);
if (v___x_599_ == 0)
{
v_x_595_ = v_tail_598_;
goto _start;
}
else
{
return v___x_599_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg___boxed(lean_object* v_a_601_, lean_object* v_x_602_){
_start:
{
uint8_t v_res_603_; lean_object* v_r_604_; 
v_res_603_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_601_, v_x_602_);
lean_dec(v_x_602_);
lean_dec(v_a_601_);
v_r_604_ = lean_box(v_res_603_);
return v_r_604_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(lean_object* v_m_605_, lean_object* v_a_606_){
_start:
{
lean_object* v_buckets_607_; lean_object* v___x_608_; uint64_t v___y_610_; 
v_buckets_607_ = lean_ctor_get(v_m_605_, 1);
v___x_608_ = lean_array_get_size(v_buckets_607_);
if (lean_obj_tag(v_a_606_) == 0)
{
uint64_t v___x_624_; 
v___x_624_ = 1723ULL;
v___y_610_ = v___x_624_;
goto v___jp_609_;
}
else
{
uint64_t v_hash_625_; 
v_hash_625_ = lean_ctor_get_uint64(v_a_606_, sizeof(void*)*2);
v___y_610_ = v_hash_625_;
goto v___jp_609_;
}
v___jp_609_:
{
uint64_t v___x_611_; uint64_t v___x_612_; uint64_t v_fold_613_; uint64_t v___x_614_; uint64_t v___x_615_; uint64_t v___x_616_; size_t v___x_617_; size_t v___x_618_; size_t v___x_619_; size_t v___x_620_; size_t v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_611_ = 32ULL;
v___x_612_ = lean_uint64_shift_right(v___y_610_, v___x_611_);
v_fold_613_ = lean_uint64_xor(v___y_610_, v___x_612_);
v___x_614_ = 16ULL;
v___x_615_ = lean_uint64_shift_right(v_fold_613_, v___x_614_);
v___x_616_ = lean_uint64_xor(v_fold_613_, v___x_615_);
v___x_617_ = lean_uint64_to_usize(v___x_616_);
v___x_618_ = lean_usize_of_nat(v___x_608_);
v___x_619_ = ((size_t)1ULL);
v___x_620_ = lean_usize_sub(v___x_618_, v___x_619_);
v___x_621_ = lean_usize_land(v___x_617_, v___x_620_);
v___x_622_ = lean_array_uget_borrowed(v_buckets_607_, v___x_621_);
v___x_623_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_606_, v___x_622_);
return v___x_623_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg___boxed(lean_object* v_m_626_, lean_object* v_a_627_){
_start:
{
uint8_t v_res_628_; lean_object* v_r_629_; 
v_res_628_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_626_, v_a_627_);
lean_dec(v_a_627_);
lean_dec_ref(v_m_626_);
v_r_629_ = lean_box(v_res_628_);
return v_r_629_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_630_, lean_object* v_x_631_){
_start:
{
if (lean_obj_tag(v_x_631_) == 0)
{
return v_x_630_;
}
else
{
lean_object* v_key_632_; lean_object* v_value_633_; lean_object* v_tail_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_660_; 
v_key_632_ = lean_ctor_get(v_x_631_, 0);
v_value_633_ = lean_ctor_get(v_x_631_, 1);
v_tail_634_ = lean_ctor_get(v_x_631_, 2);
v_isSharedCheck_660_ = !lean_is_exclusive(v_x_631_);
if (v_isSharedCheck_660_ == 0)
{
v___x_636_ = v_x_631_;
v_isShared_637_ = v_isSharedCheck_660_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_tail_634_);
lean_inc(v_value_633_);
lean_inc(v_key_632_);
lean_dec(v_x_631_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_660_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_638_; uint64_t v___y_640_; 
v___x_638_ = lean_array_get_size(v_x_630_);
if (lean_obj_tag(v_key_632_) == 0)
{
uint64_t v___x_658_; 
v___x_658_ = 1723ULL;
v___y_640_ = v___x_658_;
goto v___jp_639_;
}
else
{
uint64_t v_hash_659_; 
v_hash_659_ = lean_ctor_get_uint64(v_key_632_, sizeof(void*)*2);
v___y_640_ = v_hash_659_;
goto v___jp_639_;
}
v___jp_639_:
{
uint64_t v___x_641_; uint64_t v___x_642_; uint64_t v_fold_643_; uint64_t v___x_644_; uint64_t v___x_645_; uint64_t v___x_646_; size_t v___x_647_; size_t v___x_648_; size_t v___x_649_; size_t v___x_650_; size_t v___x_651_; lean_object* v___x_652_; lean_object* v___x_654_; 
v___x_641_ = 32ULL;
v___x_642_ = lean_uint64_shift_right(v___y_640_, v___x_641_);
v_fold_643_ = lean_uint64_xor(v___y_640_, v___x_642_);
v___x_644_ = 16ULL;
v___x_645_ = lean_uint64_shift_right(v_fold_643_, v___x_644_);
v___x_646_ = lean_uint64_xor(v_fold_643_, v___x_645_);
v___x_647_ = lean_uint64_to_usize(v___x_646_);
v___x_648_ = lean_usize_of_nat(v___x_638_);
v___x_649_ = ((size_t)1ULL);
v___x_650_ = lean_usize_sub(v___x_648_, v___x_649_);
v___x_651_ = lean_usize_land(v___x_647_, v___x_650_);
v___x_652_ = lean_array_uget_borrowed(v_x_630_, v___x_651_);
lean_inc(v___x_652_);
if (v_isShared_637_ == 0)
{
lean_ctor_set(v___x_636_, 2, v___x_652_);
v___x_654_ = v___x_636_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_657_; 
v_reuseFailAlloc_657_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_657_, 0, v_key_632_);
lean_ctor_set(v_reuseFailAlloc_657_, 1, v_value_633_);
lean_ctor_set(v_reuseFailAlloc_657_, 2, v___x_652_);
v___x_654_ = v_reuseFailAlloc_657_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
lean_object* v___x_655_; 
v___x_655_ = lean_array_uset(v_x_630_, v___x_651_, v___x_654_);
v_x_630_ = v___x_655_;
v_x_631_ = v_tail_634_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(lean_object* v_i_661_, lean_object* v_source_662_, lean_object* v_target_663_){
_start:
{
lean_object* v___x_664_; uint8_t v___x_665_; 
v___x_664_ = lean_array_get_size(v_source_662_);
v___x_665_ = lean_nat_dec_lt(v_i_661_, v___x_664_);
if (v___x_665_ == 0)
{
lean_dec_ref(v_source_662_);
lean_dec(v_i_661_);
return v_target_663_;
}
else
{
lean_object* v_es_666_; lean_object* v___x_667_; lean_object* v_source_668_; lean_object* v_target_669_; lean_object* v___x_670_; lean_object* v___x_671_; 
v_es_666_ = lean_array_fget(v_source_662_, v_i_661_);
v___x_667_ = lean_box(0);
v_source_668_ = lean_array_fset(v_source_662_, v_i_661_, v___x_667_);
v_target_669_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_target_663_, v_es_666_);
v___x_670_ = lean_unsigned_to_nat(1u);
v___x_671_ = lean_nat_add(v_i_661_, v___x_670_);
lean_dec(v_i_661_);
v_i_661_ = v___x_671_;
v_source_662_ = v_source_668_;
v_target_663_ = v_target_669_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(lean_object* v_data_673_){
_start:
{
lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v_nbuckets_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_674_ = lean_array_get_size(v_data_673_);
v___x_675_ = lean_unsigned_to_nat(2u);
v_nbuckets_676_ = lean_nat_mul(v___x_674_, v___x_675_);
v___x_677_ = lean_unsigned_to_nat(0u);
v___x_678_ = lean_box(0);
v___x_679_ = lean_mk_array(v_nbuckets_676_, v___x_678_);
v___x_680_ = lean_array_propagate_mark(v_data_673_, v___x_679_);
v___x_681_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v___x_677_, v_data_673_, v___x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(lean_object* v_m_682_, lean_object* v_a_683_, lean_object* v_b_684_){
_start:
{
lean_object* v_size_685_; lean_object* v_buckets_686_; lean_object* v___x_687_; uint64_t v___y_689_; 
v_size_685_ = lean_ctor_get(v_m_682_, 0);
v_buckets_686_ = lean_ctor_get(v_m_682_, 1);
v___x_687_ = lean_array_get_size(v_buckets_686_);
if (lean_obj_tag(v_a_683_) == 0)
{
uint64_t v___x_726_; 
v___x_726_ = 1723ULL;
v___y_689_ = v___x_726_;
goto v___jp_688_;
}
else
{
uint64_t v_hash_727_; 
v_hash_727_ = lean_ctor_get_uint64(v_a_683_, sizeof(void*)*2);
v___y_689_ = v_hash_727_;
goto v___jp_688_;
}
v___jp_688_:
{
uint64_t v___x_690_; uint64_t v___x_691_; uint64_t v_fold_692_; uint64_t v___x_693_; uint64_t v___x_694_; uint64_t v___x_695_; size_t v___x_696_; size_t v___x_697_; size_t v___x_698_; size_t v___x_699_; size_t v___x_700_; lean_object* v_bkt_701_; uint8_t v___x_702_; 
v___x_690_ = 32ULL;
v___x_691_ = lean_uint64_shift_right(v___y_689_, v___x_690_);
v_fold_692_ = lean_uint64_xor(v___y_689_, v___x_691_);
v___x_693_ = 16ULL;
v___x_694_ = lean_uint64_shift_right(v_fold_692_, v___x_693_);
v___x_695_ = lean_uint64_xor(v_fold_692_, v___x_694_);
v___x_696_ = lean_uint64_to_usize(v___x_695_);
v___x_697_ = lean_usize_of_nat(v___x_687_);
v___x_698_ = ((size_t)1ULL);
v___x_699_ = lean_usize_sub(v___x_697_, v___x_698_);
v___x_700_ = lean_usize_land(v___x_696_, v___x_699_);
v_bkt_701_ = lean_array_uget_borrowed(v_buckets_686_, v___x_700_);
v___x_702_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_683_, v_bkt_701_);
if (v___x_702_ == 0)
{
lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_723_; 
lean_inc_ref(v_buckets_686_);
lean_inc(v_size_685_);
v_isSharedCheck_723_ = !lean_is_exclusive(v_m_682_);
if (v_isSharedCheck_723_ == 0)
{
lean_object* v_unused_724_; lean_object* v_unused_725_; 
v_unused_724_ = lean_ctor_get(v_m_682_, 1);
lean_dec(v_unused_724_);
v_unused_725_ = lean_ctor_get(v_m_682_, 0);
lean_dec(v_unused_725_);
v___x_704_ = v_m_682_;
v_isShared_705_ = v_isSharedCheck_723_;
goto v_resetjp_703_;
}
else
{
lean_dec(v_m_682_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_723_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_706_; lean_object* v_size_x27_707_; lean_object* v___x_708_; lean_object* v_buckets_x27_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; uint8_t v___x_715_; 
v___x_706_ = lean_unsigned_to_nat(1u);
v_size_x27_707_ = lean_nat_add(v_size_685_, v___x_706_);
lean_dec(v_size_685_);
lean_inc(v_bkt_701_);
v___x_708_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_708_, 0, v_a_683_);
lean_ctor_set(v___x_708_, 1, v_b_684_);
lean_ctor_set(v___x_708_, 2, v_bkt_701_);
v_buckets_x27_709_ = lean_array_uset(v_buckets_686_, v___x_700_, v___x_708_);
v___x_710_ = lean_unsigned_to_nat(4u);
v___x_711_ = lean_nat_mul(v_size_x27_707_, v___x_710_);
v___x_712_ = lean_unsigned_to_nat(3u);
v___x_713_ = lean_nat_div(v___x_711_, v___x_712_);
lean_dec(v___x_711_);
v___x_714_ = lean_array_get_size(v_buckets_x27_709_);
v___x_715_ = lean_nat_dec_le(v___x_713_, v___x_714_);
lean_dec(v___x_713_);
if (v___x_715_ == 0)
{
lean_object* v_val_716_; lean_object* v___x_718_; 
v_val_716_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_709_);
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 1, v_val_716_);
lean_ctor_set(v___x_704_, 0, v_size_x27_707_);
v___x_718_ = v___x_704_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v_size_x27_707_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_val_716_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
else
{
lean_object* v___x_721_; 
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 1, v_buckets_x27_709_);
lean_ctor_set(v___x_704_, 0, v_size_x27_707_);
v___x_721_ = v___x_704_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_size_x27_707_);
lean_ctor_set(v_reuseFailAlloc_722_, 1, v_buckets_x27_709_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
else
{
lean_dec(v_b_684_);
lean_dec(v_a_683_);
return v_m_682_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(lean_object* v_cur_730_, lean_object* v_cs_x3f_731_){
_start:
{
lean_object* v___y_733_; 
if (lean_obj_tag(v_cs_x3f_731_) == 0)
{
lean_object* v___x_736_; 
v___x_736_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_733_ = v___x_736_;
goto v___jp_732_;
}
else
{
lean_object* v_val_737_; 
v_val_737_ = lean_ctor_get(v_cs_x3f_731_, 0);
lean_inc(v_val_737_);
lean_dec_ref_known(v_cs_x3f_731_, 1);
v___y_733_ = v_val_737_;
goto v___jp_732_;
}
v___jp_732_:
{
lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_734_ = lean_array_push(v___y_733_, v_cur_730_);
v___x_735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
return v___x_735_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(lean_object* v_cur_738_, lean_object* v_a_739_, lean_object* v_x_740_){
_start:
{
if (lean_obj_tag(v_x_740_) == 0)
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v_val_743_; lean_object* v___x_744_; 
v___x_741_ = lean_box(0);
v___x_742_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_738_, v___x_741_);
v_val_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_val_743_);
lean_dec(v___x_742_);
v___x_744_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_744_, 0, v_a_739_);
lean_ctor_set(v___x_744_, 1, v_val_743_);
lean_ctor_set(v___x_744_, 2, v_x_740_);
return v___x_744_;
}
else
{
lean_object* v_key_745_; lean_object* v_value_746_; lean_object* v_tail_747_; lean_object* v___x_749_; uint8_t v_isShared_750_; uint8_t v_isSharedCheck_762_; 
v_key_745_ = lean_ctor_get(v_x_740_, 0);
v_value_746_ = lean_ctor_get(v_x_740_, 1);
v_tail_747_ = lean_ctor_get(v_x_740_, 2);
v_isSharedCheck_762_ = !lean_is_exclusive(v_x_740_);
if (v_isSharedCheck_762_ == 0)
{
v___x_749_ = v_x_740_;
v_isShared_750_ = v_isSharedCheck_762_;
goto v_resetjp_748_;
}
else
{
lean_inc(v_tail_747_);
lean_inc(v_value_746_);
lean_inc(v_key_745_);
lean_dec(v_x_740_);
v___x_749_ = lean_box(0);
v_isShared_750_ = v_isSharedCheck_762_;
goto v_resetjp_748_;
}
v_resetjp_748_:
{
uint8_t v___x_751_; 
v___x_751_ = lean_name_eq(v_key_745_, v_a_739_);
if (v___x_751_ == 0)
{
lean_object* v_tail_752_; lean_object* v___x_754_; 
v_tail_752_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_738_, v_a_739_, v_tail_747_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 2, v_tail_752_);
v___x_754_ = v___x_749_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v_key_745_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v_value_746_);
lean_ctor_set(v_reuseFailAlloc_755_, 2, v_tail_752_);
v___x_754_ = v_reuseFailAlloc_755_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
return v___x_754_;
}
}
else
{
lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v_val_758_; lean_object* v___x_760_; 
lean_dec(v_key_745_);
v___x_756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_756_, 0, v_value_746_);
v___x_757_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_738_, v___x_756_);
v_val_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc(v_val_758_);
lean_dec(v___x_757_);
if (v_isShared_750_ == 0)
{
lean_ctor_set(v___x_749_, 1, v_val_758_);
lean_ctor_set(v___x_749_, 0, v_a_739_);
v___x_760_ = v___x_749_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_a_739_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_val_758_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_tail_747_);
v___x_760_ = v_reuseFailAlloc_761_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
return v___x_760_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(lean_object* v_cur_763_, lean_object* v_m_764_, lean_object* v_a_765_){
_start:
{
lean_object* v___y_767_; size_t v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v_size_773_; lean_object* v_buckets_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_821_; 
v_size_773_ = lean_ctor_get(v_m_764_, 0);
v_buckets_774_ = lean_ctor_get(v_m_764_, 1);
v_isSharedCheck_821_ = !lean_is_exclusive(v_m_764_);
if (v_isSharedCheck_821_ == 0)
{
v___x_776_ = v_m_764_;
v_isShared_777_ = v_isSharedCheck_821_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_buckets_774_);
lean_inc(v_size_773_);
lean_dec(v_m_764_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_821_;
goto v_resetjp_775_;
}
v___jp_766_:
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = lean_array_uset(v___y_769_, v___y_768_, v___y_767_);
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v___y_770_);
lean_ctor_set(v___x_772_, 1, v___x_771_);
return v___x_772_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; uint64_t v___y_780_; 
v___x_778_ = lean_array_get_size(v_buckets_774_);
if (lean_obj_tag(v_a_765_) == 0)
{
uint64_t v___x_819_; 
v___x_819_ = 1723ULL;
v___y_780_ = v___x_819_;
goto v___jp_779_;
}
else
{
uint64_t v_hash_820_; 
v_hash_820_ = lean_ctor_get_uint64(v_a_765_, sizeof(void*)*2);
v___y_780_ = v_hash_820_;
goto v___jp_779_;
}
v___jp_779_:
{
uint64_t v___x_781_; uint64_t v___x_782_; uint64_t v_fold_783_; uint64_t v___x_784_; uint64_t v___x_785_; uint64_t v___x_786_; size_t v___x_787_; size_t v___x_788_; size_t v___x_789_; size_t v___x_790_; size_t v___x_791_; lean_object* v_bkt_792_; uint8_t v___x_793_; 
v___x_781_ = 32ULL;
v___x_782_ = lean_uint64_shift_right(v___y_780_, v___x_781_);
v_fold_783_ = lean_uint64_xor(v___y_780_, v___x_782_);
v___x_784_ = 16ULL;
v___x_785_ = lean_uint64_shift_right(v_fold_783_, v___x_784_);
v___x_786_ = lean_uint64_xor(v_fold_783_, v___x_785_);
v___x_787_ = lean_uint64_to_usize(v___x_786_);
v___x_788_ = lean_usize_of_nat(v___x_778_);
v___x_789_ = ((size_t)1ULL);
v___x_790_ = lean_usize_sub(v___x_788_, v___x_789_);
v___x_791_ = lean_usize_land(v___x_787_, v___x_790_);
v_bkt_792_ = lean_array_uget_borrowed(v_buckets_774_, v___x_791_);
v___x_793_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_765_, v_bkt_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v_size_x27_797_; lean_object* v___x_798_; lean_object* v_buckets_x27_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; uint8_t v___x_805_; 
v___x_794_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___x_795_ = lean_array_push(v___x_794_, v_cur_763_);
v___x_796_ = lean_unsigned_to_nat(1u);
v_size_x27_797_ = lean_nat_add(v_size_773_, v___x_796_);
lean_dec(v_size_773_);
lean_inc(v_bkt_792_);
v___x_798_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_798_, 0, v_a_765_);
lean_ctor_set(v___x_798_, 1, v___x_795_);
lean_ctor_set(v___x_798_, 2, v_bkt_792_);
v_buckets_x27_799_ = lean_array_uset(v_buckets_774_, v___x_791_, v___x_798_);
v___x_800_ = lean_unsigned_to_nat(4u);
v___x_801_ = lean_nat_mul(v_size_x27_797_, v___x_800_);
v___x_802_ = lean_unsigned_to_nat(3u);
v___x_803_ = lean_nat_div(v___x_801_, v___x_802_);
lean_dec(v___x_801_);
v___x_804_ = lean_array_get_size(v_buckets_x27_799_);
v___x_805_ = lean_nat_dec_le(v___x_803_, v___x_804_);
lean_dec(v___x_803_);
if (v___x_805_ == 0)
{
lean_object* v_val_806_; lean_object* v___x_808_; 
v_val_806_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_799_);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 1, v_val_806_);
lean_ctor_set(v___x_776_, 0, v_size_x27_797_);
v___x_808_ = v___x_776_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_size_x27_797_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_val_806_);
v___x_808_ = v_reuseFailAlloc_809_;
goto v_reusejp_807_;
}
v_reusejp_807_:
{
return v___x_808_;
}
}
else
{
lean_object* v___x_811_; 
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 1, v_buckets_x27_799_);
lean_ctor_set(v___x_776_, 0, v_size_x27_797_);
v___x_811_ = v___x_776_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_size_x27_797_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_buckets_x27_799_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
else
{
lean_object* v___x_813_; lean_object* v_buckets_x27_814_; lean_object* v_bkt_x27_815_; uint8_t v___x_816_; 
lean_inc(v_bkt_792_);
lean_del_object(v___x_776_);
v___x_813_ = lean_box(0);
v_buckets_x27_814_ = lean_array_uset(v_buckets_774_, v___x_791_, v___x_813_);
lean_inc(v_a_765_);
v_bkt_x27_815_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_763_, v_a_765_, v_bkt_792_);
v___x_816_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_765_, v_bkt_x27_815_);
lean_dec(v_a_765_);
if (v___x_816_ == 0)
{
lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_817_ = lean_unsigned_to_nat(1u);
v___x_818_ = lean_nat_sub(v_size_773_, v___x_817_);
lean_dec(v_size_773_);
v___y_767_ = v_bkt_x27_815_;
v___y_768_ = v___x_791_;
v___y_769_ = v_buckets_x27_814_;
v___y_770_ = v___x_818_;
goto v___jp_766_;
}
else
{
v___y_767_ = v_bkt_x27_815_;
v___y_768_ = v___x_791_;
v___y_769_ = v_buckets_x27_814_;
v___y_770_ = v_size_773_;
goto v___jp_766_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(lean_object* v_b_822_, lean_object* v_cur_823_){
_start:
{
lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_824_ = lean_box(0);
v___x_825_ = lean_name_eq(v_cur_823_, v___x_824_);
if (v___x_825_ == 0)
{
lean_object* v_values_826_; lean_object* v_seen_827_; lean_object* v_children_828_; uint8_t v___x_829_; 
v_values_826_ = lean_ctor_get(v_b_822_, 0);
v_seen_827_ = lean_ctor_get(v_b_822_, 1);
v_children_828_ = lean_ctor_get(v_b_822_, 2);
v___x_829_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_seen_827_, v_cur_823_);
if (v___x_829_ == 0)
{
lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_843_; 
lean_inc_ref(v_children_828_);
lean_inc_ref(v_seen_827_);
lean_inc_ref(v_values_826_);
v_isSharedCheck_843_ = !lean_is_exclusive(v_b_822_);
if (v_isSharedCheck_843_ == 0)
{
lean_object* v_unused_844_; lean_object* v_unused_845_; lean_object* v_unused_846_; 
v_unused_844_ = lean_ctor_get(v_b_822_, 2);
lean_dec(v_unused_844_);
v_unused_845_ = lean_ctor_get(v_b_822_, 1);
lean_dec(v_unused_845_);
v_unused_846_ = lean_ctor_get(v_b_822_, 0);
lean_dec(v_unused_846_);
v___x_831_ = v_b_822_;
v_isShared_832_ = v_isSharedCheck_843_;
goto v_resetjp_830_;
}
else
{
lean_dec(v_b_822_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_843_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___y_836_; 
v___x_833_ = lean_box(0);
lean_inc(v_cur_823_);
v___x_834_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_seen_827_, v_cur_823_, v___x_833_);
if (lean_obj_tag(v_cur_823_) == 0)
{
v___y_836_ = v_cur_823_;
goto v___jp_835_;
}
else
{
lean_object* v_pre_842_; 
v_pre_842_ = lean_ctor_get(v_cur_823_, 0);
lean_inc(v_pre_842_);
v___y_836_ = v_pre_842_;
goto v___jp_835_;
}
v___jp_835_:
{
lean_object* v___x_837_; lean_object* v___x_839_; 
lean_inc(v___y_836_);
v___x_837_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(v_cur_823_, v_children_828_, v___y_836_);
if (v_isShared_832_ == 0)
{
lean_ctor_set(v___x_831_, 2, v___x_837_);
lean_ctor_set(v___x_831_, 1, v___x_834_);
v___x_839_ = v___x_831_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_841_; 
v_reuseFailAlloc_841_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_841_, 0, v_values_826_);
lean_ctor_set(v_reuseFailAlloc_841_, 1, v___x_834_);
lean_ctor_set(v_reuseFailAlloc_841_, 2, v___x_837_);
v___x_839_ = v_reuseFailAlloc_841_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
v_b_822_ = v___x_839_;
v_cur_823_ = v___y_836_;
goto _start;
}
}
}
}
else
{
lean_dec(v_cur_823_);
return v_b_822_;
}
}
else
{
lean_dec(v_cur_823_);
return v_b_822_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName(lean_object* v_00_u03b1_847_, lean_object* v_b_848_, lean_object* v_cur_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_848_, v_cur_849_);
return v___x_850_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(lean_object* v_00_u03b2_851_, lean_object* v_m_852_, lean_object* v_a_853_){
_start:
{
uint8_t v___x_854_; 
v___x_854_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_852_, v_a_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___boxed(lean_object* v_00_u03b2_855_, lean_object* v_m_856_, lean_object* v_a_857_){
_start:
{
uint8_t v_res_858_; lean_object* v_r_859_; 
v_res_858_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(v_00_u03b2_855_, v_m_856_, v_a_857_);
lean_dec(v_a_857_);
lean_dec_ref(v_m_856_);
v_r_859_ = lean_box(v_res_858_);
return v_r_859_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1(lean_object* v_00_u03b2_860_, lean_object* v_m_861_, lean_object* v_a_862_, lean_object* v_b_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_m_861_, v_a_862_, v_b_863_);
return v___x_864_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(lean_object* v_00_u03b2_865_, lean_object* v_a_866_, lean_object* v_x_867_){
_start:
{
uint8_t v___x_868_; 
v___x_868_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_866_, v_x_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_869_, lean_object* v_a_870_, lean_object* v_x_871_){
_start:
{
uint8_t v_res_872_; lean_object* v_r_873_; 
v_res_872_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(v_00_u03b2_869_, v_a_870_, v_x_871_);
lean_dec(v_x_871_);
lean_dec(v_a_870_);
v_r_873_ = lean_box(v_res_872_);
return v_r_873_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2(lean_object* v_00_u03b2_874_, lean_object* v_data_875_){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_data_875_);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_877_, lean_object* v_i_878_, lean_object* v_source_879_, lean_object* v_target_880_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v_i_878_, v_source_879_, v_target_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_882_, lean_object* v_x_883_, lean_object* v_x_884_){
_start:
{
lean_object* v___x_885_; 
v___x_885_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_x_883_, v_x_884_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object* v_a_886_, lean_object* v_x_887_){
_start:
{
if (lean_obj_tag(v_x_887_) == 0)
{
lean_object* v___x_888_; 
v___x_888_ = lean_box(0);
return v___x_888_;
}
else
{
lean_object* v_key_889_; lean_object* v_value_890_; lean_object* v_tail_891_; uint8_t v___x_892_; 
v_key_889_ = lean_ctor_get(v_x_887_, 0);
v_value_890_ = lean_ctor_get(v_x_887_, 1);
v_tail_891_ = lean_ctor_get(v_x_887_, 2);
v___x_892_ = lean_name_eq(v_key_889_, v_a_886_);
if (v___x_892_ == 0)
{
v_x_887_ = v_tail_891_;
goto _start;
}
else
{
lean_object* v___x_894_; 
lean_inc(v_value_890_);
v___x_894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_894_, 0, v_value_890_);
return v___x_894_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object* v_a_895_, lean_object* v_x_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_895_, v_x_896_);
lean_dec(v_x_896_);
lean_dec(v_a_895_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object* v_m_898_, lean_object* v_a_899_){
_start:
{
lean_object* v_buckets_900_; lean_object* v___x_901_; uint64_t v___y_903_; 
v_buckets_900_ = lean_ctor_get(v_m_898_, 1);
v___x_901_ = lean_array_get_size(v_buckets_900_);
if (lean_obj_tag(v_a_899_) == 0)
{
uint64_t v___x_917_; 
v___x_917_ = 1723ULL;
v___y_903_ = v___x_917_;
goto v___jp_902_;
}
else
{
uint64_t v_hash_918_; 
v_hash_918_ = lean_ctor_get_uint64(v_a_899_, sizeof(void*)*2);
v___y_903_ = v_hash_918_;
goto v___jp_902_;
}
v___jp_902_:
{
uint64_t v___x_904_; uint64_t v___x_905_; uint64_t v_fold_906_; uint64_t v___x_907_; uint64_t v___x_908_; uint64_t v___x_909_; size_t v___x_910_; size_t v___x_911_; size_t v___x_912_; size_t v___x_913_; size_t v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_904_ = 32ULL;
v___x_905_ = lean_uint64_shift_right(v___y_903_, v___x_904_);
v_fold_906_ = lean_uint64_xor(v___y_903_, v___x_905_);
v___x_907_ = 16ULL;
v___x_908_ = lean_uint64_shift_right(v_fold_906_, v___x_907_);
v___x_909_ = lean_uint64_xor(v_fold_906_, v___x_908_);
v___x_910_ = lean_uint64_to_usize(v___x_909_);
v___x_911_ = lean_usize_of_nat(v___x_901_);
v___x_912_ = ((size_t)1ULL);
v___x_913_ = lean_usize_sub(v___x_911_, v___x_912_);
v___x_914_ = lean_usize_land(v___x_910_, v___x_913_);
v___x_915_ = lean_array_uget_borrowed(v_buckets_900_, v___x_914_);
v___x_916_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_899_, v___x_915_);
return v___x_916_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object* v_m_919_, lean_object* v_a_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_919_, v_a_920_);
lean_dec(v_a_920_);
lean_dec_ref(v_m_919_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(lean_object* v_hi_922_, lean_object* v_pivot_923_, lean_object* v_as_924_, lean_object* v_i_925_, lean_object* v_k_926_){
_start:
{
uint64_t v___y_928_; uint64_t v___y_929_; uint64_t v___y_940_; lean_object* v___y_941_; uint64_t v___y_945_; lean_object* v___y_948_; uint8_t v___x_951_; 
v___x_951_ = lean_nat_dec_lt(v_k_926_, v_hi_922_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; lean_object* v___x_953_; 
lean_dec(v_k_926_);
v___x_952_ = lean_array_fswap(v_as_924_, v_i_925_, v_hi_922_);
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v_i_925_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
return v___x_953_;
}
else
{
lean_object* v___x_954_; lean_object* v_key_955_; 
v___x_954_ = lean_array_fget_borrowed(v_as_924_, v_k_926_);
v_key_955_ = lean_ctor_get(v___x_954_, 0);
lean_inc(v_key_955_);
v___y_948_ = v_key_955_;
goto v___jp_947_;
}
v___jp_927_:
{
uint8_t v___x_930_; 
v___x_930_ = lean_uint64_dec_lt(v___y_928_, v___y_929_);
if (v___x_930_ == 0)
{
lean_object* v___x_931_; lean_object* v___x_932_; 
v___x_931_ = lean_unsigned_to_nat(1u);
v___x_932_ = lean_nat_add(v_k_926_, v___x_931_);
lean_dec(v_k_926_);
v_k_926_ = v___x_932_;
goto _start;
}
else
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_934_ = lean_array_fswap(v_as_924_, v_i_925_, v_k_926_);
v___x_935_ = lean_unsigned_to_nat(1u);
v___x_936_ = lean_nat_add(v_i_925_, v___x_935_);
lean_dec(v_i_925_);
v___x_937_ = lean_nat_add(v_k_926_, v___x_935_);
lean_dec(v_k_926_);
v_as_924_ = v___x_934_;
v_i_925_ = v___x_936_;
v_k_926_ = v___x_937_;
goto _start;
}
}
v___jp_939_:
{
if (lean_obj_tag(v___y_941_) == 0)
{
uint64_t v___x_942_; 
v___x_942_ = 1723ULL;
v___y_928_ = v___y_940_;
v___y_929_ = v___x_942_;
goto v___jp_927_;
}
else
{
uint64_t v_hash_943_; 
v_hash_943_ = lean_ctor_get_uint64(v___y_941_, sizeof(void*)*2);
v___y_928_ = v___y_940_;
v___y_929_ = v_hash_943_;
goto v___jp_927_;
}
}
v___jp_944_:
{
lean_object* v_key_946_; 
v_key_946_ = lean_ctor_get(v_pivot_923_, 0);
v___y_940_ = v___y_945_;
v___y_941_ = v_key_946_;
goto v___jp_939_;
}
v___jp_947_:
{
if (lean_obj_tag(v___y_948_) == 0)
{
uint64_t v___x_949_; 
v___x_949_ = 1723ULL;
v___y_945_ = v___x_949_;
goto v___jp_944_;
}
else
{
uint64_t v_hash_950_; 
v_hash_950_ = lean_ctor_get_uint64(v___y_948_, sizeof(void*)*2);
lean_dec(v___y_948_);
v___y_945_ = v_hash_950_;
goto v___jp_944_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg___boxed(lean_object* v_hi_956_, lean_object* v_pivot_957_, lean_object* v_as_958_, lean_object* v_i_959_, lean_object* v_k_960_){
_start:
{
lean_object* v_res_961_; 
v_res_961_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_956_, v_pivot_957_, v_as_958_, v_i_959_, v_k_960_);
lean_dec_ref(v_pivot_957_);
lean_dec(v_hi_956_);
return v_res_961_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(lean_object* v_c_u2081_962_, lean_object* v_c_u2082_963_){
_start:
{
uint64_t v___y_965_; lean_object* v___y_966_; uint64_t v___y_972_; lean_object* v___y_975_; lean_object* v_key_978_; 
v_key_978_ = lean_ctor_get(v_c_u2081_962_, 0);
v___y_975_ = v_key_978_;
goto v___jp_974_;
v___jp_964_:
{
if (lean_obj_tag(v___y_966_) == 0)
{
uint64_t v___x_967_; uint8_t v___x_968_; 
v___x_967_ = 1723ULL;
v___x_968_ = lean_uint64_dec_lt(v___y_965_, v___x_967_);
return v___x_968_;
}
else
{
uint64_t v_hash_969_; uint8_t v___x_970_; 
v_hash_969_ = lean_ctor_get_uint64(v___y_966_, sizeof(void*)*2);
v___x_970_ = lean_uint64_dec_lt(v___y_965_, v_hash_969_);
return v___x_970_;
}
}
v___jp_971_:
{
lean_object* v_key_973_; 
v_key_973_ = lean_ctor_get(v_c_u2082_963_, 0);
v___y_965_ = v___y_972_;
v___y_966_ = v_key_973_;
goto v___jp_964_;
}
v___jp_974_:
{
if (lean_obj_tag(v___y_975_) == 0)
{
uint64_t v___x_976_; 
v___x_976_ = 1723ULL;
v___y_972_ = v___x_976_;
goto v___jp_971_;
}
else
{
uint64_t v_hash_977_; 
v_hash_977_ = lean_ctor_get_uint64(v___y_975_, sizeof(void*)*2);
v___y_972_ = v_hash_977_;
goto v___jp_971_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0___boxed(lean_object* v_c_u2081_979_, lean_object* v_c_u2082_980_){
_start:
{
uint8_t v_res_981_; lean_object* v_r_982_; 
v_res_981_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v_c_u2081_979_, v_c_u2082_980_);
lean_dec_ref(v_c_u2082_980_);
lean_dec_ref(v_c_u2081_979_);
v_r_982_ = lean_box(v_res_981_);
return v_r_982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object* v_n_983_, lean_object* v_as_984_, lean_object* v_lo_985_, lean_object* v_hi_986_){
_start:
{
lean_object* v___y_988_; uint8_t v___x_998_; 
v___x_998_ = lean_nat_dec_lt(v_lo_985_, v_hi_986_);
if (v___x_998_ == 0)
{
lean_dec(v_lo_985_);
return v_as_984_;
}
else
{
lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v_mid_1001_; lean_object* v___y_1003_; lean_object* v___y_1009_; lean_object* v___x_1014_; lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_999_ = lean_nat_add(v_lo_985_, v_hi_986_);
v___x_1000_ = lean_unsigned_to_nat(1u);
v_mid_1001_ = lean_nat_shiftr(v___x_999_, v___x_1000_);
lean_dec(v___x_999_);
v___x_1014_ = lean_array_fget_borrowed(v_as_984_, v_mid_1001_);
v___x_1015_ = lean_array_fget_borrowed(v_as_984_, v_lo_985_);
v___x_1016_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1014_, v___x_1015_);
if (v___x_1016_ == 0)
{
v___y_1009_ = v_as_984_;
goto v___jp_1008_;
}
else
{
lean_object* v___x_1017_; 
v___x_1017_ = lean_array_fswap(v_as_984_, v_lo_985_, v_mid_1001_);
v___y_1009_ = v___x_1017_;
goto v___jp_1008_;
}
v___jp_1002_:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; uint8_t v___x_1006_; 
v___x_1004_ = lean_array_fget_borrowed(v___y_1003_, v_mid_1001_);
v___x_1005_ = lean_array_fget_borrowed(v___y_1003_, v_hi_986_);
v___x_1006_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1004_, v___x_1005_);
if (v___x_1006_ == 0)
{
lean_dec(v_mid_1001_);
v___y_988_ = v___y_1003_;
goto v___jp_987_;
}
else
{
lean_object* v___x_1007_; 
v___x_1007_ = lean_array_fswap(v___y_1003_, v_mid_1001_, v_hi_986_);
lean_dec(v_mid_1001_);
v___y_988_ = v___x_1007_;
goto v___jp_987_;
}
}
v___jp_1008_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; uint8_t v___x_1012_; 
v___x_1010_ = lean_array_fget_borrowed(v___y_1009_, v_hi_986_);
v___x_1011_ = lean_array_fget_borrowed(v___y_1009_, v_lo_985_);
v___x_1012_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1010_, v___x_1011_);
if (v___x_1012_ == 0)
{
v___y_1003_ = v___y_1009_;
goto v___jp_1002_;
}
else
{
lean_object* v___x_1013_; 
v___x_1013_ = lean_array_fswap(v___y_1009_, v_lo_985_, v_hi_986_);
v___y_1003_ = v___x_1013_;
goto v___jp_1002_;
}
}
}
v___jp_987_:
{
lean_object* v_pivot_989_; lean_object* v___x_990_; lean_object* v_fst_991_; lean_object* v_snd_992_; uint8_t v___x_993_; 
v_pivot_989_ = lean_array_fget(v___y_988_, v_hi_986_);
lean_inc_n(v_lo_985_, 2);
v___x_990_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_986_, v_pivot_989_, v___y_988_, v_lo_985_, v_lo_985_);
lean_dec(v_pivot_989_);
v_fst_991_ = lean_ctor_get(v___x_990_, 0);
lean_inc(v_fst_991_);
v_snd_992_ = lean_ctor_get(v___x_990_, 1);
lean_inc(v_snd_992_);
lean_dec_ref(v___x_990_);
v___x_993_ = lean_nat_dec_le(v_hi_986_, v_fst_991_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_994_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_983_, v_snd_992_, v_lo_985_, v_fst_991_);
v___x_995_ = lean_unsigned_to_nat(1u);
v___x_996_ = lean_nat_add(v_fst_991_, v___x_995_);
lean_dec(v_fst_991_);
v_as_984_ = v___x_994_;
v_lo_985_ = v___x_996_;
goto _start;
}
else
{
lean_dec(v_fst_991_);
lean_dec(v_lo_985_);
return v_snd_992_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object* v_n_1018_, lean_object* v_as_1019_, lean_object* v_lo_1020_, lean_object* v_hi_1021_){
_start:
{
lean_object* v_res_1022_; 
v_res_1022_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1018_, v_as_1019_, v_lo_1020_, v_hi_1021_);
lean_dec(v_hi_1021_);
lean_dec(v_n_1018_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object* v_b_1023_, lean_object* v_key_1024_, lean_object* v_x_1025_){
_start:
{
lean_object* v_zero_1026_; uint8_t v_isZero_1027_; 
v_zero_1026_ = lean_unsigned_to_nat(0u);
v_isZero_1027_ = lean_nat_dec_eq(v_x_1025_, v_zero_1026_);
if (v_isZero_1027_ == 1)
{
lean_object* v_values_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
v_values_1028_ = lean_ctor_get(v_b_1023_, 0);
v___x_1029_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1028_, v_key_1024_);
v___x_1030_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___x_1031_ = l_Lean_ConstTrie_mk___redArg(v_key_1024_, v___x_1029_, v___x_1030_);
lean_dec(v___x_1029_);
return v___x_1031_;
}
else
{
lean_object* v_values_1032_; lean_object* v_children_1033_; lean_object* v___y_1035_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v_one_1050_; lean_object* v_n_1051_; lean_object* v___y_1053_; lean_object* v___x_1061_; 
v_values_1032_ = lean_ctor_get(v_b_1023_, 0);
v_children_1033_ = lean_ctor_get(v_b_1023_, 2);
v_one_1050_ = lean_unsigned_to_nat(1u);
v_n_1051_ = lean_nat_sub(v_x_1025_, v_one_1050_);
v___x_1061_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_children_1033_, v_key_1024_);
if (lean_obj_tag(v___x_1061_) == 0)
{
lean_object* v___x_1062_; 
v___x_1062_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_1053_ = v___x_1062_;
goto v___jp_1052_;
}
else
{
lean_object* v_val_1063_; 
v_val_1063_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_val_1063_);
lean_dec_ref_known(v___x_1061_, 1);
v___y_1053_ = v_val_1063_;
goto v___jp_1052_;
}
v___jp_1034_:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1036_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1032_, v_key_1024_);
v___x_1037_ = l_Lean_ConstTrie_mk___redArg(v_key_1024_, v___x_1036_, v___y_1035_);
lean_dec(v___x_1036_);
return v___x_1037_;
}
v___jp_1038_:
{
lean_object* v___x_1043_; 
v___x_1043_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v___y_1041_, v___y_1039_, v___y_1040_, v___y_1042_);
lean_dec(v___y_1042_);
lean_dec(v___y_1041_);
v___y_1035_ = v___x_1043_;
goto v___jp_1034_;
}
v___jp_1044_:
{
uint8_t v___x_1049_; 
v___x_1049_ = lean_nat_dec_le(v___y_1048_, v___y_1046_);
if (v___x_1049_ == 0)
{
lean_dec(v___y_1046_);
lean_inc(v___y_1048_);
v___y_1039_ = v___y_1045_;
v___y_1040_ = v___y_1048_;
v___y_1041_ = v___y_1047_;
v___y_1042_ = v___y_1048_;
goto v___jp_1038_;
}
else
{
v___y_1039_ = v___y_1045_;
v___y_1040_ = v___y_1048_;
v___y_1041_ = v___y_1047_;
v___y_1042_ = v___y_1046_;
goto v___jp_1038_;
}
}
v___jp_1052_:
{
size_t v_sz_1054_; size_t v___x_1055_; lean_object* v_children_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v_sz_1054_ = lean_array_size(v___y_1053_);
v___x_1055_ = ((size_t)0ULL);
v_children_1056_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1023_, v_n_1051_, v_sz_1054_, v___x_1055_, v___y_1053_);
lean_dec(v_n_1051_);
v___x_1057_ = lean_array_get_size(v_children_1056_);
v___x_1058_ = lean_nat_dec_eq(v___x_1057_, v_zero_1026_);
if (v___x_1058_ == 0)
{
lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1059_ = lean_nat_sub(v___x_1057_, v_one_1050_);
v___x_1060_ = lean_nat_dec_le(v_zero_1026_, v___x_1059_);
if (v___x_1060_ == 0)
{
lean_inc(v___x_1059_);
v___y_1045_ = v_children_1056_;
v___y_1046_ = v___x_1059_;
v___y_1047_ = v___x_1057_;
v___y_1048_ = v___x_1059_;
goto v___jp_1044_;
}
else
{
v___y_1045_ = v_children_1056_;
v___y_1046_ = v___x_1059_;
v___y_1047_ = v___x_1057_;
v___y_1048_ = v_zero_1026_;
goto v___jp_1044_;
}
}
else
{
v___y_1035_ = v_children_1056_;
goto v___jp_1034_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object* v_b_1064_, lean_object* v_n_1065_, size_t v_sz_1066_, size_t v_i_1067_, lean_object* v_bs_1068_){
_start:
{
uint8_t v___x_1069_; 
v___x_1069_ = lean_usize_dec_lt(v_i_1067_, v_sz_1066_);
if (v___x_1069_ == 0)
{
return v_bs_1068_;
}
else
{
lean_object* v_v_1070_; lean_object* v___x_1071_; lean_object* v_bs_x27_1072_; lean_object* v___x_1073_; size_t v___x_1074_; size_t v___x_1075_; lean_object* v___x_1076_; 
v_v_1070_ = lean_array_uget(v_bs_1068_, v_i_1067_);
v___x_1071_ = lean_unsigned_to_nat(0u);
v_bs_x27_1072_ = lean_array_uset(v_bs_1068_, v_i_1067_, v___x_1071_);
v___x_1073_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1064_, v_v_1070_, v_n_1065_);
v___x_1074_ = ((size_t)1ULL);
v___x_1075_ = lean_usize_add(v_i_1067_, v___x_1074_);
v___x_1076_ = lean_array_uset(v_bs_x27_1072_, v_i_1067_, v___x_1073_);
v_i_1067_ = v___x_1075_;
v_bs_1068_ = v___x_1076_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object* v_b_1078_, lean_object* v_n_1079_, lean_object* v_sz_1080_, lean_object* v_i_1081_, lean_object* v_bs_1082_){
_start:
{
size_t v_sz_boxed_1083_; size_t v_i_boxed_1084_; lean_object* v_res_1085_; 
v_sz_boxed_1083_ = lean_unbox_usize(v_sz_1080_);
lean_dec(v_sz_1080_);
v_i_boxed_1084_ = lean_unbox_usize(v_i_1081_);
lean_dec(v_i_1081_);
v_res_1085_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1078_, v_n_1079_, v_sz_boxed_1083_, v_i_boxed_1084_, v_bs_1082_);
lean_dec(v_n_1079_);
lean_dec_ref(v_b_1078_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object* v_b_1086_, lean_object* v_key_1087_, lean_object* v_x_1088_){
_start:
{
lean_object* v_res_1089_; 
v_res_1089_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1086_, v_key_1087_, v_x_1088_);
lean_dec(v_x_1088_);
lean_dec_ref(v_b_1086_);
return v_res_1089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object* v_00_u03b1_1090_, lean_object* v_b_1091_, lean_object* v_key_1092_, lean_object* v_x_1093_){
_start:
{
lean_object* v___x_1094_; 
v___x_1094_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1091_, v_key_1092_, v_x_1093_);
return v___x_1094_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object* v_00_u03b1_1095_, lean_object* v_b_1096_, lean_object* v_key_1097_, lean_object* v_x_1098_){
_start:
{
lean_object* v_res_1099_; 
v_res_1099_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(v_00_u03b1_1095_, v_b_1096_, v_key_1097_, v_x_1098_);
lean_dec(v_x_1098_);
lean_dec_ref(v_b_1096_);
return v_res_1099_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object* v_00_u03b2_1100_, lean_object* v_m_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v___x_1103_; 
v___x_1103_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_1101_, v_a_1102_);
return v___x_1103_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object* v_00_u03b2_1104_, lean_object* v_m_1105_, lean_object* v_a_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(v_00_u03b2_1104_, v_m_1105_, v_a_1106_);
lean_dec(v_a_1106_);
lean_dec_ref(v_m_1105_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object* v_00_u03b1_1108_, lean_object* v_b_1109_, lean_object* v_n_1110_, size_t v_sz_1111_, size_t v_i_1112_, lean_object* v_bs_1113_){
_start:
{
lean_object* v___x_1114_; 
v___x_1114_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1109_, v_n_1110_, v_sz_1111_, v_i_1112_, v_bs_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object* v_00_u03b1_1115_, lean_object* v_b_1116_, lean_object* v_n_1117_, lean_object* v_sz_1118_, lean_object* v_i_1119_, lean_object* v_bs_1120_){
_start:
{
size_t v_sz_boxed_1121_; size_t v_i_boxed_1122_; lean_object* v_res_1123_; 
v_sz_boxed_1121_ = lean_unbox_usize(v_sz_1118_);
lean_dec(v_sz_1118_);
v_i_boxed_1122_ = lean_unbox_usize(v_i_1119_);
lean_dec(v_i_1119_);
v_res_1123_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(v_00_u03b1_1115_, v_b_1116_, v_n_1117_, v_sz_boxed_1121_, v_i_boxed_1122_, v_bs_1120_);
lean_dec(v_n_1117_);
lean_dec_ref(v_b_1116_);
return v_res_1123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object* v_00_u03b1_1124_, lean_object* v_n_1125_, lean_object* v_as_1126_, lean_object* v_lo_1127_, lean_object* v_hi_1128_, lean_object* v_w_1129_, lean_object* v_hlo_1130_, lean_object* v_hhi_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1125_, v_as_1126_, v_lo_1127_, v_hi_1128_);
return v___x_1132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object* v_00_u03b1_1133_, lean_object* v_n_1134_, lean_object* v_as_1135_, lean_object* v_lo_1136_, lean_object* v_hi_1137_, lean_object* v_w_1138_, lean_object* v_hlo_1139_, lean_object* v_hhi_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(v_00_u03b1_1133_, v_n_1134_, v_as_1135_, v_lo_1136_, v_hi_1137_, v_w_1138_, v_hlo_1139_, v_hhi_1140_);
lean_dec(v_hi_1137_);
lean_dec(v_n_1134_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object* v_00_u03b2_1142_, lean_object* v_a_1143_, lean_object* v_x_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_1143_, v_x_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1146_, lean_object* v_a_1147_, lean_object* v_x_1148_){
_start:
{
lean_object* v_res_1149_; 
v_res_1149_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(v_00_u03b2_1146_, v_a_1147_, v_x_1148_);
lean_dec(v_x_1148_);
lean_dec(v_a_1147_);
return v_res_1149_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(lean_object* v_00_u03b1_1150_, lean_object* v_n_1151_, lean_object* v_lo_1152_, lean_object* v_hi_1153_, lean_object* v_hhi_1154_, lean_object* v_pivot_1155_, lean_object* v_as_1156_, lean_object* v_i_1157_, lean_object* v_k_1158_, lean_object* v_ilo_1159_, lean_object* v_ik_1160_, lean_object* v_w_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1153_, v_pivot_1155_, v_as_1156_, v_i_1157_, v_k_1158_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1163_, lean_object* v_n_1164_, lean_object* v_lo_1165_, lean_object* v_hi_1166_, lean_object* v_hhi_1167_, lean_object* v_pivot_1168_, lean_object* v_as_1169_, lean_object* v_i_1170_, lean_object* v_k_1171_, lean_object* v_ilo_1172_, lean_object* v_ik_1173_, lean_object* v_w_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(v_00_u03b1_1163_, v_n_1164_, v_lo_1165_, v_hi_1166_, v_hhi_1167_, v_pivot_1168_, v_as_1169_, v_i_1170_, v_k_1171_, v_ilo_1172_, v_ik_1173_, v_w_1174_);
lean_dec_ref(v_pivot_1168_);
lean_dec(v_hi_1166_);
lean_dec(v_lo_1165_);
lean_dec(v_n_1164_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object* v_as_1176_, size_t v_i_1177_, size_t v_stop_1178_, lean_object* v_b_1179_){
_start:
{
lean_object* v___y_1181_; uint8_t v___x_1185_; 
v___x_1185_ = lean_usize_dec_eq(v_i_1177_, v_stop_1178_);
if (v___x_1185_ == 0)
{
lean_object* v___x_1186_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1186_ = lean_array_uget_borrowed(v_as_1176_, v_i_1177_);
v___x_1187_ = l_Lean_Name_getNumParts(v___x_1186_);
v___x_1188_ = lean_nat_dec_le(v_b_1179_, v___x_1187_);
if (v___x_1188_ == 0)
{
lean_dec(v___x_1187_);
v___y_1181_ = v_b_1179_;
goto v___jp_1180_;
}
else
{
lean_dec(v_b_1179_);
v___y_1181_ = v___x_1187_;
goto v___jp_1180_;
}
}
else
{
return v_b_1179_;
}
v___jp_1180_:
{
size_t v___x_1182_; size_t v___x_1183_; 
v___x_1182_ = ((size_t)1ULL);
v___x_1183_ = lean_usize_add(v_i_1177_, v___x_1182_);
v_i_1177_ = v___x_1183_;
v_b_1179_ = v___y_1181_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object* v_as_1189_, lean_object* v_i_1190_, lean_object* v_stop_1191_, lean_object* v_b_1192_){
_start:
{
size_t v_i_boxed_1193_; size_t v_stop_boxed_1194_; lean_object* v_res_1195_; 
v_i_boxed_1193_ = lean_unbox_usize(v_i_1190_);
lean_dec(v_i_1190_);
v_stop_boxed_1194_ = lean_unbox_usize(v_stop_1191_);
lean_dec(v_stop_1191_);
v_res_1195_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_as_1189_, v_i_boxed_1193_, v_stop_boxed_1194_, v_b_1192_);
lean_dec_ref(v_as_1189_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object* v_names_1196_){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
v___x_1197_ = lean_unsigned_to_nat(0u);
v___x_1198_ = lean_array_get_size(v_names_1196_);
v___x_1199_ = lean_nat_dec_lt(v___x_1197_, v___x_1198_);
if (v___x_1199_ == 0)
{
return v___x_1197_;
}
else
{
size_t v___x_1200_; size_t v___x_1201_; lean_object* v___x_1202_; 
v___x_1200_ = ((size_t)0ULL);
v___x_1201_ = lean_usize_of_nat(v___x_1198_);
v___x_1202_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_names_1196_, v___x_1200_, v___x_1201_, v___x_1197_);
return v___x_1202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object* v_names_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1203_);
lean_dec_ref(v_names_1203_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object* v_a_1205_, lean_object* v_b_1206_, lean_object* v_x_1207_){
_start:
{
if (lean_obj_tag(v_x_1207_) == 0)
{
lean_dec(v_b_1206_);
lean_dec(v_a_1205_);
return v_x_1207_;
}
else
{
lean_object* v_key_1208_; lean_object* v_value_1209_; lean_object* v_tail_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1222_; 
v_key_1208_ = lean_ctor_get(v_x_1207_, 0);
v_value_1209_ = lean_ctor_get(v_x_1207_, 1);
v_tail_1210_ = lean_ctor_get(v_x_1207_, 2);
v_isSharedCheck_1222_ = !lean_is_exclusive(v_x_1207_);
if (v_isSharedCheck_1222_ == 0)
{
v___x_1212_ = v_x_1207_;
v_isShared_1213_ = v_isSharedCheck_1222_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_tail_1210_);
lean_inc(v_value_1209_);
lean_inc(v_key_1208_);
lean_dec(v_x_1207_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1222_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
uint8_t v___x_1214_; 
v___x_1214_ = lean_name_eq(v_key_1208_, v_a_1205_);
if (v___x_1214_ == 0)
{
lean_object* v___x_1215_; lean_object* v___x_1217_; 
v___x_1215_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1205_, v_b_1206_, v_tail_1210_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 2, v___x_1215_);
v___x_1217_ = v___x_1212_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_key_1208_);
lean_ctor_set(v_reuseFailAlloc_1218_, 1, v_value_1209_);
lean_ctor_set(v_reuseFailAlloc_1218_, 2, v___x_1215_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
else
{
lean_object* v___x_1220_; 
lean_dec(v_value_1209_);
lean_dec(v_key_1208_);
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 1, v_b_1206_);
lean_ctor_set(v___x_1212_, 0, v_a_1205_);
v___x_1220_ = v___x_1212_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1221_; 
v_reuseFailAlloc_1221_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1221_, 0, v_a_1205_);
lean_ctor_set(v_reuseFailAlloc_1221_, 1, v_b_1206_);
lean_ctor_set(v_reuseFailAlloc_1221_, 2, v_tail_1210_);
v___x_1220_ = v_reuseFailAlloc_1221_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
return v___x_1220_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object* v_m_1223_, lean_object* v_a_1224_, lean_object* v_b_1225_){
_start:
{
lean_object* v_size_1226_; lean_object* v_buckets_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1273_; 
v_size_1226_ = lean_ctor_get(v_m_1223_, 0);
v_buckets_1227_ = lean_ctor_get(v_m_1223_, 1);
v_isSharedCheck_1273_ = !lean_is_exclusive(v_m_1223_);
if (v_isSharedCheck_1273_ == 0)
{
v___x_1229_ = v_m_1223_;
v_isShared_1230_ = v_isSharedCheck_1273_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_buckets_1227_);
lean_inc(v_size_1226_);
lean_dec(v_m_1223_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1273_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1231_; uint64_t v___y_1233_; 
v___x_1231_ = lean_array_get_size(v_buckets_1227_);
if (lean_obj_tag(v_a_1224_) == 0)
{
uint64_t v___x_1271_; 
v___x_1271_ = 1723ULL;
v___y_1233_ = v___x_1271_;
goto v___jp_1232_;
}
else
{
uint64_t v_hash_1272_; 
v_hash_1272_ = lean_ctor_get_uint64(v_a_1224_, sizeof(void*)*2);
v___y_1233_ = v_hash_1272_;
goto v___jp_1232_;
}
v___jp_1232_:
{
uint64_t v___x_1234_; uint64_t v___x_1235_; uint64_t v_fold_1236_; uint64_t v___x_1237_; uint64_t v___x_1238_; uint64_t v___x_1239_; size_t v___x_1240_; size_t v___x_1241_; size_t v___x_1242_; size_t v___x_1243_; size_t v___x_1244_; lean_object* v_bkt_1245_; uint8_t v___x_1246_; 
v___x_1234_ = 32ULL;
v___x_1235_ = lean_uint64_shift_right(v___y_1233_, v___x_1234_);
v_fold_1236_ = lean_uint64_xor(v___y_1233_, v___x_1235_);
v___x_1237_ = 16ULL;
v___x_1238_ = lean_uint64_shift_right(v_fold_1236_, v___x_1237_);
v___x_1239_ = lean_uint64_xor(v_fold_1236_, v___x_1238_);
v___x_1240_ = lean_uint64_to_usize(v___x_1239_);
v___x_1241_ = lean_usize_of_nat(v___x_1231_);
v___x_1242_ = ((size_t)1ULL);
v___x_1243_ = lean_usize_sub(v___x_1241_, v___x_1242_);
v___x_1244_ = lean_usize_land(v___x_1240_, v___x_1243_);
v_bkt_1245_ = lean_array_uget_borrowed(v_buckets_1227_, v___x_1244_);
v___x_1246_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_1224_, v_bkt_1245_);
if (v___x_1246_ == 0)
{
lean_object* v___x_1247_; lean_object* v_size_x27_1248_; lean_object* v___x_1249_; lean_object* v_buckets_x27_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; uint8_t v___x_1256_; 
v___x_1247_ = lean_unsigned_to_nat(1u);
v_size_x27_1248_ = lean_nat_add(v_size_1226_, v___x_1247_);
lean_dec(v_size_1226_);
lean_inc(v_bkt_1245_);
v___x_1249_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1249_, 0, v_a_1224_);
lean_ctor_set(v___x_1249_, 1, v_b_1225_);
lean_ctor_set(v___x_1249_, 2, v_bkt_1245_);
v_buckets_x27_1250_ = lean_array_uset(v_buckets_1227_, v___x_1244_, v___x_1249_);
v___x_1251_ = lean_unsigned_to_nat(4u);
v___x_1252_ = lean_nat_mul(v_size_x27_1248_, v___x_1251_);
v___x_1253_ = lean_unsigned_to_nat(3u);
v___x_1254_ = lean_nat_div(v___x_1252_, v___x_1253_);
lean_dec(v___x_1252_);
v___x_1255_ = lean_array_get_size(v_buckets_x27_1250_);
v___x_1256_ = lean_nat_dec_le(v___x_1254_, v___x_1255_);
lean_dec(v___x_1254_);
if (v___x_1256_ == 0)
{
lean_object* v_val_1257_; lean_object* v___x_1259_; 
v_val_1257_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_1250_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 1, v_val_1257_);
lean_ctor_set(v___x_1229_, 0, v_size_x27_1248_);
v___x_1259_ = v___x_1229_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_size_x27_1248_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v_val_1257_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
else
{
lean_object* v___x_1262_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 1, v_buckets_x27_1250_);
lean_ctor_set(v___x_1229_, 0, v_size_x27_1248_);
v___x_1262_ = v___x_1229_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_size_x27_1248_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v_buckets_x27_1250_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
}
else
{
lean_object* v___x_1264_; lean_object* v_buckets_x27_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1269_; 
lean_inc(v_bkt_1245_);
v___x_1264_ = lean_box(0);
v_buckets_x27_1265_ = lean_array_uset(v_buckets_1227_, v___x_1244_, v___x_1264_);
v___x_1266_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1224_, v_b_1225_, v_bkt_1245_);
v___x_1267_ = lean_array_uset(v_buckets_x27_1265_, v___x_1244_, v___x_1266_);
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 1, v___x_1267_);
v___x_1269_ = v___x_1229_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v_size_1226_);
lean_ctor_set(v_reuseFailAlloc_1270_, 1, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
return v___x_1269_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object* v_names_1274_, lean_object* v_vals_1275_, lean_object* v_i_1276_, lean_object* v_b_1277_){
_start:
{
lean_object* v___x_1278_; uint8_t v___x_1279_; 
v___x_1278_ = lean_array_get_size(v_names_1274_);
v___x_1279_ = lean_nat_dec_lt(v_i_1276_, v___x_1278_);
if (v___x_1279_ == 0)
{
lean_dec(v_i_1276_);
return v_b_1277_;
}
else
{
lean_object* v___x_1280_; uint8_t v___x_1281_; 
v___x_1280_ = lean_array_get_size(v_vals_1275_);
v___x_1281_ = lean_nat_dec_lt(v_i_1276_, v___x_1280_);
if (v___x_1281_ == 0)
{
lean_dec(v_i_1276_);
return v_b_1277_;
}
else
{
lean_object* v_values_1282_; lean_object* v_seen_1283_; lean_object* v_children_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1298_; 
v_values_1282_ = lean_ctor_get(v_b_1277_, 0);
v_seen_1283_ = lean_ctor_get(v_b_1277_, 1);
v_children_1284_ = lean_ctor_get(v_b_1277_, 2);
v_isSharedCheck_1298_ = !lean_is_exclusive(v_b_1277_);
if (v_isSharedCheck_1298_ == 0)
{
v___x_1286_ = v_b_1277_;
v_isShared_1287_ = v_isSharedCheck_1298_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_children_1284_);
lean_inc(v_seen_1283_);
lean_inc(v_values_1282_);
lean_dec(v_b_1277_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1298_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v_b_1292_; 
v___x_1288_ = lean_array_fget_borrowed(v_names_1274_, v_i_1276_);
v___x_1289_ = lean_array_fget_borrowed(v_vals_1275_, v_i_1276_);
lean_inc(v___x_1289_);
lean_inc(v___x_1288_);
v___x_1290_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1282_, v___x_1288_, v___x_1289_);
if (v_isShared_1287_ == 0)
{
lean_ctor_set(v___x_1286_, 0, v___x_1290_);
v_b_1292_ = v___x_1286_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v___x_1290_);
lean_ctor_set(v_reuseFailAlloc_1297_, 1, v_seen_1283_);
lean_ctor_set(v_reuseFailAlloc_1297_, 2, v_children_1284_);
v_b_1292_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1293_ = lean_unsigned_to_nat(1u);
v___x_1294_ = lean_nat_add(v_i_1276_, v___x_1293_);
lean_dec(v_i_1276_);
lean_inc(v___x_1288_);
v___x_1295_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_1292_, v___x_1288_);
v_i_1276_ = v___x_1294_;
v_b_1277_ = v___x_1295_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object* v_names_1299_, lean_object* v_vals_1300_, lean_object* v_i_1301_, lean_object* v_b_1302_){
_start:
{
lean_object* v_res_1303_; 
v_res_1303_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1299_, v_vals_1300_, v_i_1301_, v_b_1302_);
lean_dec_ref(v_vals_1300_);
lean_dec_ref(v_names_1299_);
return v_res_1303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object* v_00_u03b1_1304_, lean_object* v_names_1305_, lean_object* v_vals_1306_, lean_object* v_i_1307_, lean_object* v_b_1308_){
_start:
{
lean_object* v___x_1309_; 
v___x_1309_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1305_, v_vals_1306_, v_i_1307_, v_b_1308_);
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object* v_00_u03b1_1310_, lean_object* v_names_1311_, lean_object* v_vals_1312_, lean_object* v_i_1313_, lean_object* v_b_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(v_00_u03b1_1310_, v_names_1311_, v_vals_1312_, v_i_1313_, v_b_1314_);
lean_dec_ref(v_vals_1312_);
lean_dec_ref(v_names_1311_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object* v_00_u03b2_1316_, lean_object* v_m_1317_, lean_object* v_a_1318_, lean_object* v_b_1319_){
_start:
{
lean_object* v___x_1320_; 
v___x_1320_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_m_1317_, v_a_1318_, v_b_1319_);
return v___x_1320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object* v_00_u03b2_1321_, lean_object* v_a_1322_, lean_object* v_b_1323_, lean_object* v_x_1324_){
_start:
{
lean_object* v___x_1325_; 
v___x_1325_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1322_, v_b_1323_, v_x_1324_);
return v___x_1325_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1326_ = lean_box(0);
v___x_1327_ = lean_unsigned_to_nat(16u);
v___x_1328_ = lean_mk_array(v___x_1327_, v___x_1326_);
return v___x_1328_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1(void){
_start:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1329_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__0, &l_Lean_ConstTrie_ofArrays___redArg___closed__0_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0);
v___x_1330_ = lean_unsigned_to_nat(0u);
v___x_1331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1330_);
lean_ctor_set(v___x_1331_, 1, v___x_1329_);
return v___x_1331_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2(void){
_start:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v___x_1333_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
lean_ctor_set(v___x_1333_, 1, v___x_1332_);
lean_ctor_set(v___x_1333_, 2, v___x_1332_);
return v___x_1333_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object* v_names_1334_, lean_object* v_vals_1335_){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1336_ = lean_unsigned_to_nat(0u);
v___x_1337_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__2, &l_Lean_ConstTrie_ofArrays___redArg___closed__2_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2);
v___x_1338_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1334_, v_vals_1335_, v___x_1336_, v___x_1337_);
v___x_1339_ = lean_box(0);
v___x_1340_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1334_);
v___x_1341_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1338_, v___x_1339_, v___x_1340_);
lean_dec(v___x_1340_);
lean_dec_ref(v___x_1338_);
return v___x_1341_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object* v_names_1342_, lean_object* v_vals_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1342_, v_vals_1343_);
lean_dec_ref(v_vals_1343_);
lean_dec_ref(v_names_1342_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object* v_00_u03b1_1345_, lean_object* v_names_1346_, lean_object* v_vals_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1346_, v_vals_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object* v_00_u03b1_1349_, lean_object* v_names_1350_, lean_object* v_vals_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l_Lean_ConstTrie_ofArrays(v_00_u03b1_1349_, v_names_1350_, v_vals_1351_);
lean_dec_ref(v_vals_1351_);
lean_dec_ref(v_names_1350_);
return v_res_1352_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object* v_as_1353_, size_t v_sz_1354_, size_t v_i_1355_, lean_object* v_b_1356_){
_start:
{
uint8_t v___x_1357_; 
v___x_1357_ = lean_usize_dec_lt(v_i_1355_, v_sz_1354_);
if (v___x_1357_ == 0)
{
return v_b_1356_;
}
else
{
lean_object* v_values_1358_; lean_object* v_seen_1359_; lean_object* v_children_1360_; lean_object* v___x_1362_; uint8_t v_isShared_1363_; uint8_t v_isSharedCheck_1374_; 
v_values_1358_ = lean_ctor_get(v_b_1356_, 0);
v_seen_1359_ = lean_ctor_get(v_b_1356_, 1);
v_children_1360_ = lean_ctor_get(v_b_1356_, 2);
v_isSharedCheck_1374_ = !lean_is_exclusive(v_b_1356_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1362_ = v_b_1356_;
v_isShared_1363_ = v_isSharedCheck_1374_;
goto v_resetjp_1361_;
}
else
{
lean_inc(v_children_1360_);
lean_inc(v_seen_1359_);
lean_inc(v_values_1358_);
lean_dec(v_b_1356_);
v___x_1362_ = lean_box(0);
v_isShared_1363_ = v_isSharedCheck_1374_;
goto v_resetjp_1361_;
}
v_resetjp_1361_:
{
lean_object* v_a_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1368_; 
v_a_1364_ = lean_array_uget_borrowed(v_as_1353_, v_i_1355_);
v___x_1365_ = lean_box(0);
lean_inc(v_a_1364_);
v___x_1366_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1358_, v_a_1364_, v___x_1365_);
if (v_isShared_1363_ == 0)
{
lean_ctor_set(v___x_1362_, 0, v___x_1366_);
v___x_1368_ = v___x_1362_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v___x_1366_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v_seen_1359_);
lean_ctor_set(v_reuseFailAlloc_1373_, 2, v_children_1360_);
v___x_1368_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1369_; size_t v___x_1370_; size_t v___x_1371_; 
lean_inc(v_a_1364_);
v___x_1369_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v___x_1368_, v_a_1364_);
v___x_1370_ = ((size_t)1ULL);
v___x_1371_ = lean_usize_add(v_i_1355_, v___x_1370_);
v_i_1355_ = v___x_1371_;
v_b_1356_ = v___x_1369_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object* v_as_1375_, lean_object* v_sz_1376_, lean_object* v_i_1377_, lean_object* v_b_1378_){
_start:
{
size_t v_sz_boxed_1379_; size_t v_i_boxed_1380_; lean_object* v_res_1381_; 
v_sz_boxed_1379_ = lean_unbox_usize(v_sz_1376_);
lean_dec(v_sz_1376_);
v_i_boxed_1380_ = lean_unbox_usize(v_i_1377_);
lean_dec(v_i_1377_);
v_res_1381_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_as_1375_, v_sz_boxed_1379_, v_i_boxed_1380_, v_b_1378_);
lean_dec_ref(v_as_1375_);
return v_res_1381_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofNames___closed__0(void){
_start:
{
lean_object* v___x_1382_; lean_object* v_b_1383_; 
v___x_1382_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v_b_1383_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_b_1383_, 0, v___x_1382_);
lean_ctor_set(v_b_1383_, 1, v___x_1382_);
lean_ctor_set(v_b_1383_, 2, v___x_1382_);
return v_b_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object* v_names_1384_){
_start:
{
lean_object* v_b_1385_; size_t v_sz_1386_; size_t v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v_b_1385_ = lean_obj_once(&l_Lean_ConstTrie_ofNames___closed__0, &l_Lean_ConstTrie_ofNames___closed__0_once, _init_l_Lean_ConstTrie_ofNames___closed__0);
v_sz_1386_ = lean_array_size(v_names_1384_);
v___x_1387_ = ((size_t)0ULL);
v___x_1388_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_names_1384_, v_sz_1386_, v___x_1387_, v_b_1385_);
v___x_1389_ = lean_box(0);
v___x_1390_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1384_);
v___x_1391_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1388_, v___x_1389_, v___x_1390_);
lean_dec(v___x_1390_);
lean_dec_ref(v___x_1388_);
return v___x_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object* v_names_1392_){
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l_Lean_ConstTrie_ofNames(v_names_1392_);
lean_dec_ref(v_names_1392_);
return v_res_1393_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl(void){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = lean_box(0);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object* v_a_00___x40___internal___hyg_1396_){
_start:
{
lean_object* v_res_1397_; 
v_res_1397_ = lean_imported_consts_cache_new();
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object* v_x_1398_){
_start:
{
lean_object* v___x_1399_; 
v___x_1399_ = lean_obj_tag_nat(v_x_1398_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object* v_x_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_Lean_ImportedTree_ctorIdx___impl___redArg(v_x_1400_);
lean_dec_ref(v_x_1400_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object* v_00_u03b1_1402_, lean_object* v_x_1403_){
_start:
{
lean_object* v___x_1404_; 
v___x_1404_ = lean_obj_tag_nat(v_x_1403_);
return v___x_1404_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object* v_00_u03b1_1405_, lean_object* v_x_1406_){
_start:
{
lean_object* v_res_1407_; 
v_res_1407_ = l_Lean_ImportedTree_ctorIdx___impl(v_00_u03b1_1405_, v_x_1406_);
lean_dec_ref(v_x_1406_);
return v_res_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object* v_t_1408_, lean_object* v_k_1409_){
_start:
{
if (lean_obj_tag(v_t_1408_) == 0)
{
lean_object* v_modIdx_1410_; lean_object* v_tree_1411_; lean_object* v___x_1412_; 
v_modIdx_1410_ = lean_ctor_get(v_t_1408_, 0);
lean_inc(v_modIdx_1410_);
v_tree_1411_ = lean_ctor_get(v_t_1408_, 1);
lean_inc_ref(v_tree_1411_);
lean_dec_ref_known(v_t_1408_, 2);
v___x_1412_ = lean_apply_2(v_k_1409_, v_modIdx_1410_, v_tree_1411_);
return v___x_1412_;
}
else
{
lean_object* v_key_1413_; lean_object* v_entry_x3f_1414_; lean_object* v_children_1415_; lean_object* v___x_1416_; 
v_key_1413_ = lean_ctor_get(v_t_1408_, 0);
lean_inc(v_key_1413_);
v_entry_x3f_1414_ = lean_ctor_get(v_t_1408_, 1);
lean_inc(v_entry_x3f_1414_);
v_children_1415_ = lean_ctor_get(v_t_1408_, 2);
lean_inc_ref(v_children_1415_);
lean_dec_ref(v_t_1408_);
v___x_1416_ = lean_apply_3(v_k_1409_, v_key_1413_, v_entry_x3f_1414_, v_children_1415_);
return v___x_1416_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object* v_00_u03b1_1417_, lean_object* v_motive__1_1418_, lean_object* v_ctorIdx_1419_, lean_object* v_t_1420_, lean_object* v_h_1421_, lean_object* v_k_1422_){
_start:
{
lean_object* v___x_1423_; 
v___x_1423_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1420_, v_k_1422_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object* v_00_u03b1_1424_, lean_object* v_motive__1_1425_, lean_object* v_ctorIdx_1426_, lean_object* v_t_1427_, lean_object* v_h_1428_, lean_object* v_k_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Lean_ImportedTree_ctorElim(v_00_u03b1_1424_, v_motive__1_1425_, v_ctorIdx_1426_, v_t_1427_, v_h_1428_, v_k_1429_);
lean_dec(v_ctorIdx_1426_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object* v_t_1431_, lean_object* v_mod_1432_){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1431_, v_mod_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object* v_00_u03b1_1434_, lean_object* v_motive__1_1435_, lean_object* v_t_1436_, lean_object* v_h_1437_, lean_object* v_mod_1438_){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1436_, v_mod_1438_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object* v_t_1440_, lean_object* v_merged_1441_){
_start:
{
lean_object* v___x_1442_; 
v___x_1442_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1440_, v_merged_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object* v_00_u03b1_1443_, lean_object* v_motive__1_1444_, lean_object* v_t_1445_, lean_object* v_h_1446_, lean_object* v_merged_1447_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1445_, v_merged_1447_);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object* v_t_1449_, lean_object* v_lazy_1450_){
_start:
{
lean_object* v___x_1451_; 
v___x_1451_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1449_, v_lazy_1450_);
return v___x_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object* v_00_u03b1_1452_, lean_object* v_motive__1_1453_, lean_object* v_t_1454_, lean_object* v_h_1455_, lean_object* v_lazy_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1454_, v_lazy_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg(){
_start:
{
lean_object* v___x_1465_; 
v___x_1465_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__1));
return v___x_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object* v___dummy_1466_){
_start:
{
lean_object* v_res_1467_; 
v_res_1467_ = l_Lean_instInhabitedImportedTree___redArg();
return v_res_1467_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedTree___closed__0(void){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Lean_instInhabitedImportedTree___redArg();
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object* v_00_u03b1_1469_){
_start:
{
lean_object* v___x_1470_; 
v___x_1470_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
return v___x_1470_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg(){
_start:
{
lean_object* v___x_1479_; 
v___x_1479_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object* v___dummy_1480_){
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_Lean_instInhabitedImportedConsts___redArg();
return v_res_1481_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedConsts___closed__0(void){
_start:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Lean_instInhabitedImportedConsts___redArg();
return v___x_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object* v_00_u03b1_1483_){
_start:
{
lean_object* v___x_1484_; 
v___x_1484_ = lean_obj_once(&l_Lean_instInhabitedImportedConsts___closed__0, &l_Lean_instInhabitedImportedConsts___closed__0_once, _init_l_Lean_instInhabitedImportedConsts___closed__0);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object* v_x_1485_){
_start:
{
if (lean_obj_tag(v_x_1485_) == 0)
{
lean_object* v_tree_1486_; lean_object* v_key_1487_; 
v_tree_1486_ = lean_ctor_get(v_x_1485_, 1);
v_key_1487_ = lean_ctor_get(v_tree_1486_, 0);
lean_inc(v_key_1487_);
return v_key_1487_;
}
else
{
lean_object* v_key_1488_; 
v_key_1488_ = lean_ctor_get(v_x_1485_, 0);
lean_inc(v_key_1488_);
return v_key_1488_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object* v_x_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1489_);
lean_dec_ref(v_x_1489_);
return v_res_1490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object* v_00_u03b1_1491_, lean_object* v_x_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object* v_00_u03b1_1494_, lean_object* v_x_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(v_00_u03b1_1494_, v_x_1495_);
lean_dec_ref(v_x_1495_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object* v_cs_1497_, uint64_t v_h_1498_, lean_object* v_lo_1499_, lean_object* v_hi_1500_){
_start:
{
uint8_t v___x_1501_; 
v___x_1501_ = lean_nat_dec_lt(v_lo_1499_, v_hi_1500_);
if (v___x_1501_ == 0)
{
lean_dec(v_hi_1500_);
return v_lo_1499_;
}
else
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v_mid_1505_; uint64_t v___y_1507_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1502_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1503_ = lean_nat_add(v_lo_1499_, v_hi_1500_);
v___x_1504_ = lean_unsigned_to_nat(1u);
v_mid_1505_ = lean_nat_shiftr(v___x_1503_, v___x_1504_);
lean_dec(v___x_1503_);
v___x_1512_ = lean_array_get_borrowed(v___x_1502_, v_cs_1497_, v_mid_1505_);
v___x_1513_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1512_);
if (lean_obj_tag(v___x_1513_) == 0)
{
uint64_t v___x_1514_; 
v___x_1514_ = 1723ULL;
v___y_1507_ = v___x_1514_;
goto v___jp_1506_;
}
else
{
uint64_t v_hash_1515_; 
v_hash_1515_ = lean_ctor_get_uint64(v___x_1513_, sizeof(void*)*2);
lean_dec(v___x_1513_);
v___y_1507_ = v_hash_1515_;
goto v___jp_1506_;
}
v___jp_1506_:
{
uint8_t v___x_1508_; 
v___x_1508_ = lean_uint64_dec_lt(v___y_1507_, v_h_1498_);
if (v___x_1508_ == 0)
{
lean_dec(v_hi_1500_);
v_hi_1500_ = v_mid_1505_;
goto _start;
}
else
{
lean_object* v___x_1510_; 
lean_dec(v_lo_1499_);
v___x_1510_ = lean_nat_add(v_mid_1505_, v___x_1504_);
lean_dec(v_mid_1505_);
v_lo_1499_ = v___x_1510_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_1516_, lean_object* v_h_1517_, lean_object* v_lo_1518_, lean_object* v_hi_1519_){
_start:
{
uint64_t v_h_boxed_1520_; lean_object* v_res_1521_; 
v_h_boxed_1520_ = lean_unbox_uint64(v_h_1517_);
lean_dec_ref(v_h_1517_);
v_res_1521_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1516_, v_h_boxed_1520_, v_lo_1518_, v_hi_1519_);
lean_dec_ref(v_cs_1516_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object* v_cs_1522_, lean_object* v_k_1523_, uint64_t v_h_1524_, lean_object* v_j_1525_){
_start:
{
uint8_t v___y_1531_; lean_object* v___x_1533_; uint8_t v___x_1534_; 
v___x_1533_ = lean_array_get_size(v_cs_1522_);
v___x_1534_ = lean_nat_dec_lt(v_j_1525_, v___x_1533_);
if (v___x_1534_ == 0)
{
lean_object* v___x_1535_; 
lean_dec(v_j_1525_);
v___x_1535_ = lean_box(0);
return v___x_1535_;
}
else
{
lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v_c_1538_; uint64_t v___y_1540_; 
v___x_1536_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1537_ = lean_array_get_borrowed(v___x_1536_, v_cs_1522_, v_j_1525_);
v_c_1538_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1537_);
if (lean_obj_tag(v_c_1538_) == 0)
{
uint64_t v___x_1550_; 
v___x_1550_ = 1723ULL;
v___y_1540_ = v___x_1550_;
goto v___jp_1539_;
}
else
{
uint64_t v_hash_1551_; 
v_hash_1551_ = lean_ctor_get_uint64(v_c_1538_, sizeof(void*)*2);
v___y_1540_ = v_hash_1551_;
goto v___jp_1539_;
}
v___jp_1539_:
{
uint8_t v___x_1541_; 
v___x_1541_ = lean_uint64_dec_eq(v___y_1540_, v_h_1524_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1542_; 
lean_dec(v_c_1538_);
lean_dec(v_j_1525_);
v___x_1542_ = lean_box(0);
return v___x_1542_;
}
else
{
switch(lean_obj_tag(v_c_1538_))
{
case 0:
{
if (lean_obj_tag(v_k_1523_) == 0)
{
lean_object* v___x_1543_; 
v___x_1543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1543_, 0, v_j_1525_);
return v___x_1543_;
}
else
{
goto v___jp_1526_;
}
}
case 1:
{
if (lean_obj_tag(v_k_1523_) == 1)
{
lean_object* v_str_1544_; lean_object* v_str_1545_; uint8_t v___x_1546_; 
v_str_1544_ = lean_ctor_get(v_c_1538_, 1);
lean_inc_ref(v_str_1544_);
lean_dec_ref_known(v_c_1538_, 2);
v_str_1545_ = lean_ctor_get(v_k_1523_, 1);
v___x_1546_ = lean_string_dec_eq(v_str_1544_, v_str_1545_);
lean_dec_ref(v_str_1544_);
v___y_1531_ = v___x_1546_;
goto v___jp_1530_;
}
else
{
lean_dec_ref_known(v_c_1538_, 2);
goto v___jp_1526_;
}
}
default: 
{
if (lean_obj_tag(v_k_1523_) == 2)
{
lean_object* v_i_1547_; lean_object* v_i_1548_; uint8_t v___x_1549_; 
v_i_1547_ = lean_ctor_get(v_c_1538_, 1);
lean_inc(v_i_1547_);
lean_dec_ref_known(v_c_1538_, 2);
v_i_1548_ = lean_ctor_get(v_k_1523_, 1);
v___x_1549_ = lean_nat_dec_eq(v_i_1547_, v_i_1548_);
lean_dec(v_i_1547_);
v___y_1531_ = v___x_1549_;
goto v___jp_1530_;
}
else
{
lean_dec_ref_known(v_c_1538_, 2);
goto v___jp_1526_;
}
}
}
}
}
}
v___jp_1526_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = lean_unsigned_to_nat(1u);
v___x_1528_ = lean_nat_add(v_j_1525_, v___x_1527_);
lean_dec(v_j_1525_);
v_j_1525_ = v___x_1528_;
goto _start;
}
v___jp_1530_:
{
if (v___y_1531_ == 0)
{
goto v___jp_1526_;
}
else
{
lean_object* v___x_1532_; 
v___x_1532_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1532_, 0, v_j_1525_);
return v___x_1532_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_1552_, lean_object* v_k_1553_, lean_object* v_h_1554_, lean_object* v_j_1555_){
_start:
{
uint64_t v_h_boxed_1556_; lean_object* v_res_1557_; 
v_h_boxed_1556_ = lean_unbox_uint64(v_h_1554_);
lean_dec_ref(v_h_1554_);
v_res_1557_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1552_, v_k_1553_, v_h_boxed_1556_, v_j_1555_);
lean_dec(v_k_1553_);
lean_dec_ref(v_cs_1552_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object* v_cs_1558_, lean_object* v_k_1559_){
_start:
{
uint64_t v___y_1561_; 
if (lean_obj_tag(v_k_1559_) == 0)
{
uint64_t v___x_1566_; 
v___x_1566_ = 1723ULL;
v___y_1561_ = v___x_1566_;
goto v___jp_1560_;
}
else
{
uint64_t v_hash_1567_; 
v_hash_1567_ = lean_ctor_get_uint64(v_k_1559_, sizeof(void*)*2);
v___y_1561_ = v_hash_1567_;
goto v___jp_1560_;
}
v___jp_1560_:
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1562_ = lean_unsigned_to_nat(0u);
v___x_1563_ = lean_array_get_size(v_cs_1558_);
v___x_1564_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1558_, v___y_1561_, v___x_1562_, v___x_1563_);
v___x_1565_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1558_, v_k_1559_, v___y_1561_, v___x_1564_);
return v___x_1565_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object* v_cs_1568_, lean_object* v_k_1569_){
_start:
{
lean_object* v_res_1570_; 
v_res_1570_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1568_, v_k_1569_);
lean_dec(v_k_1569_);
lean_dec_ref(v_cs_1568_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object* v_x_1571_, lean_object* v_x_1572_, lean_object* v_x_1573_){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = lean_box(0);
v___x_1575_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1571_))
{
case 0:
{
lean_object* v_tree_1576_; lean_object* v___x_1577_; 
v_tree_1576_ = lean_ctor_get(v_x_1571_, 1);
lean_inc_ref(v_tree_1576_);
lean_dec_ref_known(v_x_1571_, 2);
v___x_1577_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1576_, v_x_1572_, v_x_1573_);
lean_dec_ref(v_tree_1576_);
return v___x_1577_;
}
case 1:
{
lean_object* v_entry_x3f_1578_; lean_object* v_children_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
v_entry_x3f_1578_ = lean_ctor_get(v_x_1571_, 1);
lean_inc(v_entry_x3f_1578_);
v_children_1579_ = lean_ctor_get(v_x_1571_, 2);
lean_inc_ref(v_children_1579_);
lean_dec_ref_known(v_x_1571_, 3);
v___x_1580_ = lean_unsigned_to_nat(0u);
v___x_1581_ = lean_nat_dec_eq(v_x_1573_, v___x_1580_);
if (v___x_1581_ == 0)
{
lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
lean_dec(v_entry_x3f_1578_);
v___x_1582_ = lean_unsigned_to_nat(1u);
v___x_1583_ = lean_nat_sub(v_x_1573_, v___x_1582_);
lean_dec(v_x_1573_);
v___x_1584_ = lean_array_get_borrowed(v___x_1574_, v_x_1572_, v___x_1583_);
v___x_1585_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1579_, v___x_1584_);
if (lean_obj_tag(v___x_1585_) == 0)
{
lean_object* v___x_1586_; 
lean_dec(v___x_1583_);
lean_dec_ref(v_children_1579_);
v___x_1586_ = lean_box(0);
return v___x_1586_;
}
else
{
lean_object* v_val_1587_; lean_object* v___x_1588_; 
v_val_1587_ = lean_ctor_get(v___x_1585_, 0);
lean_inc(v_val_1587_);
lean_dec_ref_known(v___x_1585_, 1);
v___x_1588_ = lean_array_get(v___x_1575_, v_children_1579_, v_val_1587_);
lean_dec(v_val_1587_);
lean_dec_ref(v_children_1579_);
v_x_1571_ = v___x_1588_;
v_x_1573_ = v___x_1583_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1579_);
lean_dec(v_x_1573_);
if (lean_obj_tag(v_entry_x3f_1578_) == 0)
{
lean_object* v___x_1590_; 
v___x_1590_ = lean_box(0);
return v___x_1590_;
}
else
{
lean_object* v_val_1591_; lean_object* v___x_1593_; uint8_t v_isShared_1594_; uint8_t v_isSharedCheck_1599_; 
v_val_1591_ = lean_ctor_get(v_entry_x3f_1578_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v_entry_x3f_1578_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1593_ = v_entry_x3f_1578_;
v_isShared_1594_ = v_isSharedCheck_1599_;
goto v_resetjp_1592_;
}
else
{
lean_inc(v_val_1591_);
lean_dec(v_entry_x3f_1578_);
v___x_1593_ = lean_box(0);
v_isShared_1594_ = v_isSharedCheck_1599_;
goto v_resetjp_1592_;
}
v_resetjp_1592_:
{
lean_object* v_fst_1595_; lean_object* v___x_1597_; 
v_fst_1595_ = lean_ctor_get(v_val_1591_, 0);
lean_inc(v_fst_1595_);
lean_dec(v_val_1591_);
if (v_isShared_1594_ == 0)
{
lean_ctor_set(v___x_1593_, 0, v_fst_1595_);
v___x_1597_ = v___x_1593_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v_fst_1595_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
}
default: 
{
lean_object* v_entry_x3f_1600_; lean_object* v_children_1601_; lean_object* v___x_1602_; uint8_t v___x_1603_; 
v_entry_x3f_1600_ = lean_ctor_get(v_x_1571_, 1);
lean_inc(v_entry_x3f_1600_);
v_children_1601_ = lean_ctor_get(v_x_1571_, 2);
lean_inc_ref(v_children_1601_);
lean_dec_ref_known(v_x_1571_, 3);
v___x_1602_ = lean_unsigned_to_nat(0u);
v___x_1603_ = lean_nat_dec_eq(v_x_1573_, v___x_1602_);
if (v___x_1603_ == 0)
{
lean_object* v_cs_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
lean_dec(v_entry_x3f_1600_);
v_cs_1604_ = lean_thunk_get_own(v_children_1601_);
lean_dec_ref(v_children_1601_);
v___x_1605_ = lean_unsigned_to_nat(1u);
v___x_1606_ = lean_nat_sub(v_x_1573_, v___x_1605_);
lean_dec(v_x_1573_);
v___x_1607_ = lean_array_get_borrowed(v___x_1574_, v_x_1572_, v___x_1606_);
v___x_1608_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1604_, v___x_1607_);
if (lean_obj_tag(v___x_1608_) == 0)
{
lean_object* v___x_1609_; 
lean_dec(v___x_1606_);
lean_dec(v_cs_1604_);
v___x_1609_ = lean_box(0);
return v___x_1609_;
}
else
{
lean_object* v_val_1610_; lean_object* v___x_1611_; 
v_val_1610_ = lean_ctor_get(v___x_1608_, 0);
lean_inc(v_val_1610_);
lean_dec_ref_known(v___x_1608_, 1);
v___x_1611_ = lean_array_get(v___x_1575_, v_cs_1604_, v_val_1610_);
lean_dec(v_val_1610_);
lean_dec(v_cs_1604_);
v_x_1571_ = v___x_1611_;
v_x_1573_ = v___x_1606_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1601_);
lean_dec(v_x_1573_);
if (lean_obj_tag(v_entry_x3f_1600_) == 0)
{
lean_object* v___x_1613_; 
v___x_1613_ = lean_box(0);
return v___x_1613_;
}
else
{
lean_object* v_val_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1622_; 
v_val_1614_ = lean_ctor_get(v_entry_x3f_1600_, 0);
v_isSharedCheck_1622_ = !lean_is_exclusive(v_entry_x3f_1600_);
if (v_isSharedCheck_1622_ == 0)
{
v___x_1616_ = v_entry_x3f_1600_;
v_isShared_1617_ = v_isSharedCheck_1622_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_val_1614_);
lean_dec(v_entry_x3f_1600_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1622_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v_fst_1618_; lean_object* v___x_1620_; 
v_fst_1618_ = lean_ctor_get(v_val_1614_, 0);
lean_inc(v_fst_1618_);
lean_dec(v_val_1614_);
if (v_isShared_1617_ == 0)
{
lean_ctor_set(v___x_1616_, 0, v_fst_1618_);
v___x_1620_ = v___x_1616_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v_fst_1618_);
v___x_1620_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
return v___x_1620_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object* v_x_1623_, lean_object* v_x_1624_, lean_object* v_x_1625_){
_start:
{
lean_object* v_res_1626_; 
v_res_1626_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1623_, v_x_1624_, v_x_1625_);
lean_dec_ref(v_x_1624_);
return v_res_1626_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object* v_00_u03b1_1627_, lean_object* v_x_1628_, lean_object* v_x_1629_, lean_object* v_x_1630_){
_start:
{
lean_object* v___x_1631_; 
v___x_1631_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1628_, v_x_1629_, v_x_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object* v_00_u03b1_1632_, lean_object* v_x_1633_, lean_object* v_x_1634_, lean_object* v_x_1635_){
_start:
{
lean_object* v_res_1636_; 
v_res_1636_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(v_00_u03b1_1632_, v_x_1633_, v_x_1634_, v_x_1635_);
lean_dec_ref(v_x_1634_);
return v_res_1636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object* v_00_u03b1_1637_, lean_object* v_cs_1638_, lean_object* v_k_1639_){
_start:
{
lean_object* v___x_1640_; 
v___x_1640_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1638_, v_k_1639_);
return v___x_1640_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object* v_00_u03b1_1641_, lean_object* v_cs_1642_, lean_object* v_k_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(v_00_u03b1_1641_, v_cs_1642_, v_k_1643_);
lean_dec(v_k_1643_);
lean_dec_ref(v_cs_1642_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object* v_00_u03b1_1645_, lean_object* v_cs_1646_, uint64_t v_h_1647_, lean_object* v_lo_1648_, lean_object* v_hi_1649_){
_start:
{
lean_object* v___x_1650_; 
v___x_1650_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1646_, v_h_1647_, v_lo_1648_, v_hi_1649_);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1651_, lean_object* v_cs_1652_, lean_object* v_h_1653_, lean_object* v_lo_1654_, lean_object* v_hi_1655_){
_start:
{
uint64_t v_h_boxed_1656_; lean_object* v_res_1657_; 
v_h_boxed_1656_ = lean_unbox_uint64(v_h_1653_);
lean_dec_ref(v_h_1653_);
v_res_1657_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(v_00_u03b1_1651_, v_cs_1652_, v_h_boxed_1656_, v_lo_1654_, v_hi_1655_);
lean_dec_ref(v_cs_1652_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object* v_00_u03b1_1658_, lean_object* v_cs_1659_, lean_object* v_k_1660_, uint64_t v_h_1661_, lean_object* v_j_1662_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1659_, v_k_1660_, v_h_1661_, v_j_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1664_, lean_object* v_cs_1665_, lean_object* v_k_1666_, lean_object* v_h_1667_, lean_object* v_j_1668_){
_start:
{
uint64_t v_h_boxed_1669_; lean_object* v_res_1670_; 
v_h_boxed_1669_ = lean_unbox_uint64(v_h_1667_);
lean_dec_ref(v_h_1667_);
v_res_1670_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(v_00_u03b1_1664_, v_cs_1665_, v_k_1666_, v_h_boxed_1669_, v_j_1668_);
lean_dec(v_k_1666_);
lean_dec_ref(v_cs_1665_);
return v_res_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object* v_x_1671_, lean_object* v_x_1672_, lean_object* v_x_1673_){
_start:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1674_ = lean_box(0);
v___x_1675_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1671_))
{
case 0:
{
lean_object* v_modIdx_1676_; lean_object* v_tree_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1694_; 
v_modIdx_1676_ = lean_ctor_get(v_x_1671_, 0);
v_tree_1677_ = lean_ctor_get(v_x_1671_, 1);
v_isSharedCheck_1694_ = !lean_is_exclusive(v_x_1671_);
if (v_isSharedCheck_1694_ == 0)
{
v___x_1679_ = v_x_1671_;
v_isShared_1680_ = v_isSharedCheck_1694_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_tree_1677_);
lean_inc(v_modIdx_1676_);
lean_dec(v_x_1671_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1694_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v___x_1681_; 
v___x_1681_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1677_, v_x_1672_, v_x_1673_);
lean_dec_ref(v_tree_1677_);
if (lean_obj_tag(v___x_1681_) == 0)
{
lean_object* v___x_1682_; 
lean_del_object(v___x_1679_);
lean_dec(v_modIdx_1676_);
v___x_1682_ = lean_box(0);
return v___x_1682_;
}
else
{
lean_object* v_val_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1693_; 
v_val_1683_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1693_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1693_ == 0)
{
v___x_1685_ = v___x_1681_;
v_isShared_1686_ = v_isSharedCheck_1693_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_val_1683_);
lean_dec(v___x_1681_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1693_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1688_; 
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 1, v_modIdx_1676_);
lean_ctor_set(v___x_1679_, 0, v_val_1683_);
v___x_1688_ = v___x_1679_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v_val_1683_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v_modIdx_1676_);
v___x_1688_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
lean_object* v___x_1690_; 
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 0, v___x_1688_);
v___x_1690_ = v___x_1685_;
goto v_reusejp_1689_;
}
else
{
lean_object* v_reuseFailAlloc_1691_; 
v_reuseFailAlloc_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1691_, 0, v___x_1688_);
v___x_1690_ = v_reuseFailAlloc_1691_;
goto v_reusejp_1689_;
}
v_reusejp_1689_:
{
return v___x_1690_;
}
}
}
}
}
}
case 1:
{
lean_object* v_entry_x3f_1695_; lean_object* v_children_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; 
v_entry_x3f_1695_ = lean_ctor_get(v_x_1671_, 1);
lean_inc(v_entry_x3f_1695_);
v_children_1696_ = lean_ctor_get(v_x_1671_, 2);
lean_inc_ref(v_children_1696_);
lean_dec_ref_known(v_x_1671_, 3);
v___x_1697_ = lean_unsigned_to_nat(0u);
v___x_1698_ = lean_nat_dec_eq(v_x_1673_, v___x_1697_);
if (v___x_1698_ == 0)
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
lean_dec(v_entry_x3f_1695_);
v___x_1699_ = lean_unsigned_to_nat(1u);
v___x_1700_ = lean_nat_sub(v_x_1673_, v___x_1699_);
lean_dec(v_x_1673_);
v___x_1701_ = lean_array_get_borrowed(v___x_1674_, v_x_1672_, v___x_1700_);
v___x_1702_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1696_, v___x_1701_);
if (lean_obj_tag(v___x_1702_) == 0)
{
lean_object* v___x_1703_; 
lean_dec(v___x_1700_);
lean_dec_ref(v_children_1696_);
v___x_1703_ = lean_box(0);
return v___x_1703_;
}
else
{
lean_object* v_val_1704_; lean_object* v___x_1705_; 
v_val_1704_ = lean_ctor_get(v___x_1702_, 0);
lean_inc(v_val_1704_);
lean_dec_ref_known(v___x_1702_, 1);
v___x_1705_ = lean_array_get(v___x_1675_, v_children_1696_, v_val_1704_);
lean_dec(v_val_1704_);
lean_dec_ref(v_children_1696_);
v_x_1671_ = v___x_1705_;
v_x_1673_ = v___x_1700_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1696_);
lean_dec(v_x_1673_);
return v_entry_x3f_1695_;
}
}
default: 
{
lean_object* v_entry_x3f_1707_; lean_object* v_children_1708_; lean_object* v___x_1709_; uint8_t v___x_1710_; 
v_entry_x3f_1707_ = lean_ctor_get(v_x_1671_, 1);
lean_inc(v_entry_x3f_1707_);
v_children_1708_ = lean_ctor_get(v_x_1671_, 2);
lean_inc_ref(v_children_1708_);
lean_dec_ref_known(v_x_1671_, 3);
v___x_1709_ = lean_unsigned_to_nat(0u);
v___x_1710_ = lean_nat_dec_eq(v_x_1673_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v_cs_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
lean_dec(v_entry_x3f_1707_);
v_cs_1711_ = lean_thunk_get_own(v_children_1708_);
lean_dec_ref(v_children_1708_);
v___x_1712_ = lean_unsigned_to_nat(1u);
v___x_1713_ = lean_nat_sub(v_x_1673_, v___x_1712_);
lean_dec(v_x_1673_);
v___x_1714_ = lean_array_get_borrowed(v___x_1674_, v_x_1672_, v___x_1713_);
v___x_1715_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1711_, v___x_1714_);
if (lean_obj_tag(v___x_1715_) == 0)
{
lean_object* v___x_1716_; 
lean_dec(v___x_1713_);
lean_dec(v_cs_1711_);
v___x_1716_ = lean_box(0);
return v___x_1716_;
}
else
{
lean_object* v_val_1717_; lean_object* v___x_1718_; 
v_val_1717_ = lean_ctor_get(v___x_1715_, 0);
lean_inc(v_val_1717_);
lean_dec_ref_known(v___x_1715_, 1);
v___x_1718_ = lean_array_get(v___x_1675_, v_cs_1711_, v_val_1717_);
lean_dec(v_val_1717_);
lean_dec(v_cs_1711_);
v_x_1671_ = v___x_1718_;
v_x_1673_ = v___x_1713_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1708_);
lean_dec(v_x_1673_);
return v_entry_x3f_1707_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object* v_x_1720_, lean_object* v_x_1721_, lean_object* v_x_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1720_, v_x_1721_, v_x_1722_);
lean_dec_ref(v_x_1721_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object* v_00_u03b1_1724_, lean_object* v_x_1725_, lean_object* v_x_1726_, lean_object* v_x_1727_){
_start:
{
lean_object* v___x_1728_; 
v___x_1728_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1725_, v_x_1726_, v_x_1727_);
return v___x_1728_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object* v_00_u03b1_1729_, lean_object* v_x_1730_, lean_object* v_x_1731_, lean_object* v_x_1732_){
_start:
{
lean_object* v_res_1733_; 
v_res_1733_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(v_00_u03b1_1729_, v_x_1730_, v_x_1731_, v_x_1732_);
lean_dec_ref(v_x_1731_);
return v_res_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg(){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object* v___dummy_1736_){
_start:
{
lean_object* v_res_1737_; 
v_res_1737_ = l_Lean_ImportedConsts_empty___redArg();
return v_res_1737_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_empty___closed__0(void){
_start:
{
lean_object* v___x_1738_; 
v___x_1738_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object* v_00_u03b1_1739_){
_start:
{
lean_object* v___x_1740_; 
v___x_1740_ = lean_obj_once(&l_Lean_ImportedConsts_empty___closed__0, &l_Lean_ImportedConsts_empty___closed__0_once, _init_l_Lean_ImportedConsts_empty___closed__0);
return v___x_1740_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object* v_t_1741_){
_start:
{
lean_object* v___x_1743_; lean_object* v_tree_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1752_; 
v___x_1743_ = lean_imported_consts_cache_new();
v_tree_1744_ = lean_ctor_get(v_t_1741_, 1);
v_isSharedCheck_1752_ = !lean_is_exclusive(v_t_1741_);
if (v_isSharedCheck_1752_ == 0)
{
lean_object* v_unused_1753_; 
v_unused_1753_ = lean_ctor_get(v_t_1741_, 0);
lean_dec(v_unused_1753_);
v___x_1746_ = v_t_1741_;
v_isShared_1747_ = v_isSharedCheck_1752_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_tree_1744_);
lean_dec(v_t_1741_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1752_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1748_; lean_object* v___x_1750_; 
v___x_1748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1743_);
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 0, v___x_1748_);
v___x_1750_ = v___x_1746_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v___x_1748_);
lean_ctor_set(v_reuseFailAlloc_1751_, 1, v_tree_1744_);
v___x_1750_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
return v___x_1750_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object* v_t_1754_, lean_object* v_a_1755_){
_start:
{
lean_object* v_res_1756_; 
v_res_1756_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1754_);
return v_res_1756_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object* v_00_u03b1_1757_, lean_object* v_t_1758_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1758_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object* v_00_u03b1_1761_, lean_object* v_t_1762_, lean_object* v_a_1763_){
_start:
{
lean_object* v_res_1764_; 
v_res_1764_ = l_Lean_ImportedConsts_withCache(v_00_u03b1_1761_, v_t_1762_);
return v_res_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object* v_t_1765_, lean_object* v_n_1766_){
_start:
{
lean_object* v_tree_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v_path_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v_tree_1767_ = lean_ctor_get(v_t_1765_, 1);
lean_inc_ref(v_tree_1767_);
lean_dec_ref(v_t_1765_);
v___x_1768_ = lean_unsigned_to_nat(8u);
v___x_1769_ = lean_mk_empty_array_with_capacity(v___x_1768_);
v_path_1770_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1766_, v___x_1769_);
v___x_1771_ = lean_array_get_size(v_path_1770_);
v___x_1772_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_tree_1767_, v_path_1770_, v___x_1771_);
lean_dec_ref(v_path_1770_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object* v_00_u03b1_1773_, lean_object* v_t_1774_, lean_object* v_n_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1774_, v_n_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object* v_t_1777_, lean_object* v_n_1778_){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1777_, v_n_1778_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object* v_cache_x3f_1783_, lean_object* v_t_1784_, lean_object* v_n_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1783_, v_t_1784_, v_n_1785_);
lean_dec(v_n_1785_);
lean_dec_ref(v_t_1784_);
lean_dec(v_cache_x3f_1783_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object* v_t_1787_, lean_object* v_n_1788_){
_start:
{
lean_object* v_cache_x3f_1789_; lean_object* v___x_1790_; 
v_cache_x3f_1789_ = lean_ctor_get(v_t_1787_, 0);
v___x_1790_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1789_, v_t_1787_, v_n_1788_);
return v___x_1790_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object* v_t_1791_, lean_object* v_n_1792_){
_start:
{
lean_object* v_res_1793_; 
v_res_1793_ = l_Lean_ImportedConsts_findExtraEntryCached_x3f(v_t_1791_, v_n_1792_);
lean_dec(v_n_1792_);
lean_dec_ref(v_t_1791_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object* v_cache_x3f_1797_, lean_object* v_t_1798_, lean_object* v_n_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1797_, v_t_1798_, v_n_1799_);
lean_dec(v_n_1799_);
lean_dec_ref(v_t_1798_);
lean_dec(v_cache_x3f_1797_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object* v_t_1801_, lean_object* v_n_1802_){
_start:
{
lean_object* v_cache_x3f_1803_; lean_object* v___x_1804_; lean_object* v_zero_1805_; uint8_t v_isZero_1806_; 
v_cache_x3f_1803_ = lean_ctor_get(v_t_1801_, 0);
v___x_1804_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1803_, v_t_1801_, v_n_1802_);
v_zero_1805_ = lean_unsigned_to_nat(0u);
v_isZero_1806_ = lean_nat_dec_eq(v___x_1804_, v_zero_1805_);
if (v_isZero_1806_ == 1)
{
lean_object* v___x_1807_; 
lean_dec(v___x_1804_);
v___x_1807_ = lean_box(0);
return v___x_1807_;
}
else
{
lean_object* v_one_1808_; lean_object* v_n_1809_; lean_object* v___x_1810_; 
v_one_1808_ = lean_unsigned_to_nat(1u);
v_n_1809_ = lean_nat_sub(v___x_1804_, v_one_1808_);
lean_dec(v___x_1804_);
v___x_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1810_, 0, v_n_1809_);
return v___x_1810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object* v_t_1811_, lean_object* v_n_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l_Lean_ImportedConsts_findExtraModIdxCached_x3f(v_t_1811_, v_n_1812_);
lean_dec(v_n_1812_);
lean_dec_ref(v_t_1811_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object* v_t_1814_, lean_object* v_n_1815_){
_start:
{
lean_object* v_tree_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v_path_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v_tree_1816_ = lean_ctor_get(v_t_1814_, 1);
lean_inc_ref(v_tree_1816_);
lean_dec_ref(v_t_1814_);
v___x_1817_ = lean_unsigned_to_nat(8u);
v___x_1818_ = lean_mk_empty_array_with_capacity(v___x_1817_);
v_path_1819_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1815_, v___x_1818_);
v___x_1820_ = lean_array_get_size(v_path_1819_);
v___x_1821_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_tree_1816_, v_path_1819_, v___x_1820_);
lean_dec_ref(v_path_1819_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object* v_00_u03b1_1822_, lean_object* v_t_1823_, lean_object* v_n_1824_){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_1823_, v_n_1824_);
return v___x_1825_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; 
v___x_1826_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_1827_ = lean_unsigned_to_nat(0u);
v___x_1828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1827_);
lean_ctor_set(v___x_1828_, 1, v___x_1826_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_1829_, lean_object* v_multi_1830_, lean_object* v_groups_1831_, lean_object* v_k_1832_, lean_object* v_s_1833_){
_start:
{
lean_object* v___x_1834_; uint8_t v___x_1835_; 
v___x_1834_ = lean_array_get_size(v_groups_1831_);
v___x_1835_ = lean_nat_dec_lt(v_k_1832_, v___x_1834_);
if (v___x_1835_ == 0)
{
lean_dec(v_k_1832_);
lean_dec(v_multi_1830_);
lean_dec(v_single_1829_);
return v_s_1833_;
}
else
{
lean_object* v_g_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v_g_1836_ = lean_array_fget_borrowed(v_groups_1831_, v_k_1832_);
v___x_1837_ = lean_unsigned_to_nat(1u);
v___x_1838_ = lean_nat_add(v_k_1832_, v___x_1837_);
lean_dec(v_k_1832_);
v___x_1839_ = lean_array_get_size(v_g_1836_);
v___x_1840_ = lean_nat_dec_eq(v___x_1839_, v___x_1837_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1841_; 
lean_inc(v_multi_1830_);
lean_inc(v_g_1836_);
v___x_1841_ = lean_apply_4(v_multi_1830_, v_s_1833_, v_g_1836_, lean_box(0), lean_box(0));
v_k_1832_ = v___x_1838_;
v_s_1833_ = v___x_1841_;
goto _start;
}
else
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v_fst_1846_; lean_object* v_snd_1847_; lean_object* v___x_1848_; 
v___x_1843_ = lean_unsigned_to_nat(0u);
v___x_1844_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1845_ = lean_array_get_borrowed(v___x_1844_, v_g_1836_, v___x_1843_);
v_fst_1846_ = lean_ctor_get(v___x_1845_, 0);
v_snd_1847_ = lean_ctor_get(v___x_1845_, 1);
lean_inc(v_single_1829_);
lean_inc(v_snd_1847_);
lean_inc(v_fst_1846_);
v___x_1848_ = lean_apply_3(v_single_1829_, v_s_1833_, v_fst_1846_, v_snd_1847_);
v_k_1832_ = v___x_1838_;
v_s_1833_ = v___x_1848_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_1850_, lean_object* v_multi_1851_, lean_object* v_groups_1852_, lean_object* v_k_1853_, lean_object* v_s_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1850_, v_multi_1851_, v_groups_1852_, v_k_1853_, v_s_1854_);
lean_dec_ref(v_groups_1852_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_1856_, lean_object* v_00_u03c3_1857_, lean_object* v_cands_1858_, lean_object* v_single_1859_, lean_object* v_multi_1860_, lean_object* v_groups_1861_, lean_object* v_hgroups_1862_, lean_object* v_k_1863_, lean_object* v_s_1864_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1859_, v_multi_1860_, v_groups_1861_, v_k_1863_, v_s_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_1866_, lean_object* v_00_u03c3_1867_, lean_object* v_cands_1868_, lean_object* v_single_1869_, lean_object* v_multi_1870_, lean_object* v_groups_1871_, lean_object* v_hgroups_1872_, lean_object* v_k_1873_, lean_object* v_s_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_1866_, v_00_u03c3_1867_, v_cands_1868_, v_single_1869_, v_multi_1870_, v_groups_1871_, v_hgroups_1872_, v_k_1873_, v_s_1874_);
lean_dec_ref(v_groups_1871_);
lean_dec_ref(v_cands_1868_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_1876_, uint64_t v_hash_u2080_1877_, lean_object* v_c_1878_, lean_object* v_as_1879_, lean_object* v_j_1880_){
_start:
{
uint8_t v___y_1886_; lean_object* v___x_1888_; uint8_t v___x_1889_; 
v___x_1888_ = lean_array_get_size(v_as_1879_);
v___x_1889_ = lean_nat_dec_lt(v_j_1880_, v___x_1888_);
if (v___x_1889_ == 0)
{
lean_object* v___x_1890_; 
lean_dec(v_j_1880_);
v___x_1890_ = lean_box(0);
return v___x_1890_;
}
else
{
lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v_snd_1895_; uint8_t v___x_1896_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1907_; lean_object* v_key_1909_; 
v___x_1891_ = lean_unsigned_to_nat(0u);
v___x_1892_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1893_ = lean_array_fget_borrowed(v_as_1879_, v_j_1880_);
v___x_1894_ = lean_array_get_borrowed(v___x_1892_, v___x_1893_, v___x_1891_);
v_snd_1895_ = lean_ctor_get(v___x_1894_, 1);
v___x_1896_ = lean_uint64_dec_eq(v___x_1876_, v_hash_u2080_1877_);
v_key_1909_ = lean_ctor_get(v_snd_1895_, 0);
v___y_1907_ = v_key_1909_;
goto v___jp_1906_;
v___jp_1897_:
{
switch(lean_obj_tag(v___y_1898_))
{
case 0:
{
if (lean_obj_tag(v___y_1899_) == 0)
{
v___y_1886_ = v___x_1896_;
goto v___jp_1885_;
}
else
{
goto v___jp_1881_;
}
}
case 1:
{
if (lean_obj_tag(v___y_1899_) == 1)
{
lean_object* v_str_1900_; lean_object* v_str_1901_; uint8_t v___x_1902_; 
v_str_1900_ = lean_ctor_get(v___y_1898_, 1);
v_str_1901_ = lean_ctor_get(v___y_1899_, 1);
v___x_1902_ = lean_string_dec_eq(v_str_1900_, v_str_1901_);
v___y_1886_ = v___x_1902_;
goto v___jp_1885_;
}
else
{
goto v___jp_1881_;
}
}
default: 
{
if (lean_obj_tag(v___y_1899_) == 2)
{
lean_object* v_i_1903_; lean_object* v_i_1904_; uint8_t v___x_1905_; 
v_i_1903_ = lean_ctor_get(v___y_1898_, 1);
v_i_1904_ = lean_ctor_get(v___y_1899_, 1);
v___x_1905_ = lean_nat_dec_eq(v_i_1903_, v_i_1904_);
v___y_1886_ = v___x_1905_;
goto v___jp_1885_;
}
else
{
goto v___jp_1881_;
}
}
}
}
v___jp_1906_:
{
lean_object* v_key_1908_; 
v_key_1908_ = lean_ctor_get(v_c_1878_, 0);
v___y_1898_ = v___y_1907_;
v___y_1899_ = v_key_1908_;
goto v___jp_1897_;
}
}
v___jp_1881_:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; 
v___x_1882_ = lean_unsigned_to_nat(1u);
v___x_1883_ = lean_nat_add(v_j_1880_, v___x_1882_);
lean_dec(v_j_1880_);
v_j_1880_ = v___x_1883_;
goto _start;
}
v___jp_1885_:
{
if (v___y_1886_ == 0)
{
goto v___jp_1881_;
}
else
{
lean_object* v___x_1887_; 
v___x_1887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1887_, 0, v_j_1880_);
return v___x_1887_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_1910_, lean_object* v_hash_u2080_1911_, lean_object* v_c_1912_, lean_object* v_as_1913_, lean_object* v_j_1914_){
_start:
{
uint64_t v___x_486__boxed_1915_; uint64_t v_hash_u2080_boxed_1916_; lean_object* v_res_1917_; 
v___x_486__boxed_1915_ = lean_unbox_uint64(v___x_1910_);
lean_dec_ref(v___x_1910_);
v_hash_u2080_boxed_1916_ = lean_unbox_uint64(v_hash_u2080_1911_);
lean_dec_ref(v_hash_u2080_1911_);
v_res_1917_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_486__boxed_1915_, v_hash_u2080_boxed_1916_, v_c_1912_, v_as_1913_, v_j_1914_);
lean_dec_ref(v_as_1913_);
lean_dec_ref(v_c_1912_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_1918_, uint64_t v_hash_u2080_1919_, lean_object* v_idx_1920_, lean_object* v_groups_1921_){
_start:
{
lean_object* v_val_1923_; lean_object* v___x_1927_; uint8_t v___x_1928_; 
v___x_1927_ = lean_array_get_size(v_sorted_1918_);
v___x_1928_ = lean_nat_dec_lt(v_idx_1920_, v___x_1927_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; 
v___x_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1929_, 0, v_groups_1921_);
lean_ctor_set(v___x_1929_, 1, v_idx_1920_);
return v___x_1929_;
}
else
{
lean_object* v___x_1930_; uint64_t v_hash_1931_; lean_object* v_idx_1932_; lean_object* v_c_1933_; uint8_t v___x_1934_; 
v___x_1930_ = lean_array_fget_borrowed(v_sorted_1918_, v_idx_1920_);
v_hash_1931_ = lean_ctor_get_uint64(v___x_1930_, sizeof(void*)*2);
v_idx_1932_ = lean_ctor_get(v___x_1930_, 0);
v_c_1933_ = lean_ctor_get(v___x_1930_, 1);
v___x_1934_ = lean_uint64_dec_eq(v_hash_1931_, v_hash_u2080_1919_);
if (v___x_1934_ == 0)
{
lean_object* v___x_1935_; 
v___x_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1935_, 0, v_groups_1921_);
lean_ctor_set(v___x_1935_, 1, v_idx_1920_);
return v___x_1935_;
}
else
{
lean_object* v___x_1936_; lean_object* v___x_1937_; 
v___x_1936_ = lean_unsigned_to_nat(0u);
v___x_1937_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_1931_, v_hash_u2080_1919_, v_c_1933_, v_groups_1921_, v___x_1936_);
if (lean_obj_tag(v___x_1937_) == 0)
{
lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; 
lean_inc_ref(v_c_1933_);
lean_inc(v_idx_1932_);
v___x_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1938_, 0, v_idx_1932_);
lean_ctor_set(v___x_1938_, 1, v_c_1933_);
v___x_1939_ = lean_unsigned_to_nat(1u);
v___x_1940_ = lean_mk_empty_array_with_capacity(v___x_1939_);
v___x_1941_ = lean_array_push(v___x_1940_, v___x_1938_);
v___x_1942_ = lean_array_push(v_groups_1921_, v___x_1941_);
v_val_1923_ = v___x_1942_;
goto v___jp_1922_;
}
else
{
lean_object* v_val_1943_; lean_object* v___x_1944_; uint8_t v___x_1945_; 
v_val_1943_ = lean_ctor_get(v___x_1937_, 0);
lean_inc(v_val_1943_);
lean_dec_ref_known(v___x_1937_, 1);
v___x_1944_ = lean_array_get_size(v_groups_1921_);
v___x_1945_ = lean_nat_dec_lt(v_val_1943_, v___x_1944_);
if (v___x_1945_ == 0)
{
lean_dec(v_val_1943_);
v_val_1923_ = v_groups_1921_;
goto v___jp_1922_;
}
else
{
lean_object* v_v_1946_; lean_object* v___x_1947_; lean_object* v_xs_x27_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v_v_1946_ = lean_array_fget(v_groups_1921_, v_val_1943_);
v___x_1947_ = lean_box(0);
v_xs_x27_1948_ = lean_array_fset(v_groups_1921_, v_val_1943_, v___x_1947_);
lean_inc_ref(v_c_1933_);
lean_inc(v_idx_1932_);
v___x_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1949_, 0, v_idx_1932_);
lean_ctor_set(v___x_1949_, 1, v_c_1933_);
v___x_1950_ = lean_array_push(v_v_1946_, v___x_1949_);
v___x_1951_ = lean_array_fset(v_xs_x27_1948_, v_val_1943_, v___x_1950_);
lean_dec(v_val_1943_);
v_val_1923_ = v___x_1951_;
goto v___jp_1922_;
}
}
}
}
v___jp_1922_:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; 
v___x_1924_ = lean_unsigned_to_nat(1u);
v___x_1925_ = lean_nat_add(v_idx_1920_, v___x_1924_);
lean_dec(v_idx_1920_);
v_idx_1920_ = v___x_1925_;
v_groups_1921_ = v_val_1923_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_1952_, lean_object* v_hash_u2080_1953_, lean_object* v_idx_1954_, lean_object* v_groups_1955_){
_start:
{
uint64_t v_hash_u2080_boxed_1956_; lean_object* v_res_1957_; 
v_hash_u2080_boxed_1956_ = lean_unbox_uint64(v_hash_u2080_1953_);
lean_dec_ref(v_hash_u2080_1953_);
v_res_1957_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_1952_, v_hash_u2080_boxed_1956_, v_idx_1954_, v_groups_1955_);
lean_dec_ref(v_sorted_1952_);
return v_res_1957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_1958_, lean_object* v_cands_1959_, lean_object* v_sorted_1960_, uint64_t v_hash_u2080_1961_, lean_object* v_idx_1962_, lean_object* v_groups_1963_, lean_object* v_hgroups_1964_){
_start:
{
lean_object* v___x_1965_; 
v___x_1965_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_1960_, v_hash_u2080_1961_, v_idx_1962_, v_groups_1963_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_1966_, lean_object* v_cands_1967_, lean_object* v_sorted_1968_, lean_object* v_hash_u2080_1969_, lean_object* v_idx_1970_, lean_object* v_groups_1971_, lean_object* v_hgroups_1972_){
_start:
{
uint64_t v_hash_u2080_boxed_1973_; lean_object* v_res_1974_; 
v_hash_u2080_boxed_1973_ = lean_unbox_uint64(v_hash_u2080_1969_);
lean_dec_ref(v_hash_u2080_1969_);
v_res_1974_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_1966_, v_cands_1967_, v_sorted_1968_, v_hash_u2080_boxed_1973_, v_idx_1970_, v_groups_1971_, v_hgroups_1972_);
lean_dec_ref(v_sorted_1968_);
lean_dec_ref(v_cands_1967_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_1975_, uint64_t v___x_1976_, uint64_t v_hash_u2080_1977_, lean_object* v_c_1978_, lean_object* v_as_1979_, lean_object* v_j_1980_){
_start:
{
lean_object* v___x_1981_; 
v___x_1981_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_1976_, v_hash_u2080_1977_, v_c_1978_, v_as_1979_, v_j_1980_);
return v___x_1981_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_1982_, lean_object* v___x_1983_, lean_object* v_hash_u2080_1984_, lean_object* v_c_1985_, lean_object* v_as_1986_, lean_object* v_j_1987_){
_start:
{
uint64_t v___x_615__boxed_1988_; uint64_t v_hash_u2080_boxed_1989_; lean_object* v_res_1990_; 
v___x_615__boxed_1988_ = lean_unbox_uint64(v___x_1983_);
lean_dec_ref(v___x_1983_);
v_hash_u2080_boxed_1989_ = lean_unbox_uint64(v_hash_u2080_1984_);
lean_dec_ref(v_hash_u2080_1984_);
v_res_1990_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_1982_, v___x_615__boxed_1988_, v_hash_u2080_boxed_1989_, v_c_1985_, v_as_1986_, v_j_1987_);
lean_dec_ref(v_as_1986_);
lean_dec_ref(v_c_1985_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_1991_, lean_object* v_multi_1992_, lean_object* v_sorted_1993_, lean_object* v_idx_1994_, lean_object* v_s_1995_){
_start:
{
lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1996_ = lean_array_get_size(v_sorted_1993_);
v___x_1997_ = lean_nat_dec_lt(v_idx_1994_, v___x_1996_);
if (v___x_1997_ == 0)
{
lean_dec(v_idx_1994_);
lean_dec(v_multi_1992_);
lean_dec(v_single_1991_);
return v_s_1995_;
}
else
{
lean_object* v___x_1998_; uint64_t v_hash_1999_; lean_object* v_idx_2000_; lean_object* v_c_2001_; lean_object* v___x_2002_; lean_object* v_idx_2003_; uint8_t v___x_2004_; 
v___x_1998_ = lean_array_fget_borrowed(v_sorted_1993_, v_idx_1994_);
v_hash_1999_ = lean_ctor_get_uint64(v___x_1998_, sizeof(void*)*2);
v_idx_2000_ = lean_ctor_get(v___x_1998_, 0);
v_c_2001_ = lean_ctor_get(v___x_1998_, 1);
v___x_2002_ = lean_unsigned_to_nat(1u);
v_idx_2003_ = lean_nat_add(v_idx_1994_, v___x_2002_);
lean_dec(v_idx_1994_);
v___x_2004_ = lean_nat_dec_lt(v_idx_2003_, v___x_1996_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; 
lean_inc(v_single_1991_);
lean_inc_ref(v_c_2001_);
lean_inc(v_idx_2000_);
v___x_2005_ = lean_apply_3(v_single_1991_, v_s_1995_, v_idx_2000_, v_c_2001_);
v_idx_1994_ = v_idx_2003_;
v_s_1995_ = v___x_2005_;
goto _start;
}
else
{
lean_object* v___x_2007_; uint64_t v_hash_2008_; uint8_t v___x_2009_; 
v___x_2007_ = lean_array_fget_borrowed(v_sorted_1993_, v_idx_2003_);
v_hash_2008_ = lean_ctor_get_uint64(v___x_2007_, sizeof(void*)*2);
v___x_2009_ = lean_uint64_dec_eq(v_hash_2008_, v_hash_1999_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; 
lean_inc(v_single_1991_);
lean_inc_ref(v_c_2001_);
lean_inc(v_idx_2000_);
v___x_2010_ = lean_apply_3(v_single_1991_, v_s_1995_, v_idx_2000_, v_c_2001_);
v_idx_1994_ = v_idx_2003_;
v_s_1995_ = v___x_2010_;
goto _start;
}
else
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v_val_2016_; lean_object* v_fst_2017_; lean_object* v_snd_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
lean_inc_ref(v_c_2001_);
lean_inc(v_idx_2000_);
v___x_2012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2012_, 0, v_idx_2000_);
lean_ctor_set(v___x_2012_, 1, v_c_2001_);
v___x_2013_ = lean_mk_empty_array_with_capacity(v___x_2002_);
lean_inc_ref(v___x_2013_);
v___x_2014_ = lean_array_push(v___x_2013_, v___x_2012_);
v___x_2015_ = lean_array_push(v___x_2013_, v___x_2014_);
v_val_2016_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_1993_, v_hash_1999_, v_idx_2003_, v___x_2015_);
v_fst_2017_ = lean_ctor_get(v_val_2016_, 0);
lean_inc(v_fst_2017_);
v_snd_2018_ = lean_ctor_get(v_val_2016_, 1);
lean_inc(v_snd_2018_);
lean_dec_ref(v_val_2016_);
v___x_2019_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_1992_);
lean_inc(v_single_1991_);
v___x_2020_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1991_, v_multi_1992_, v_fst_2017_, v___x_2019_, v_s_1995_);
lean_dec(v_fst_2017_);
v_idx_1994_ = v_snd_2018_;
v_s_1995_ = v___x_2020_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2022_, lean_object* v_multi_2023_, lean_object* v_sorted_2024_, lean_object* v_idx_2025_, lean_object* v_s_2026_){
_start:
{
lean_object* v_res_2027_; 
v_res_2027_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2022_, v_multi_2023_, v_sorted_2024_, v_idx_2025_, v_s_2026_);
lean_dec_ref(v_sorted_2024_);
return v_res_2027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2028_, lean_object* v_00_u03c3_2029_, lean_object* v_cands_2030_, lean_object* v_single_2031_, lean_object* v_multi_2032_, lean_object* v_sorted_2033_, lean_object* v_idx_2034_, lean_object* v_s_2035_){
_start:
{
lean_object* v___x_2036_; 
v___x_2036_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2031_, v_multi_2032_, v_sorted_2033_, v_idx_2034_, v_s_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2037_, lean_object* v_00_u03c3_2038_, lean_object* v_cands_2039_, lean_object* v_single_2040_, lean_object* v_multi_2041_, lean_object* v_sorted_2042_, lean_object* v_idx_2043_, lean_object* v_s_2044_){
_start:
{
lean_object* v_res_2045_; 
v_res_2045_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2037_, v_00_u03c3_2038_, v_cands_2039_, v_single_2040_, v_multi_2041_, v_sorted_2042_, v_idx_2043_, v_s_2044_);
lean_dec_ref(v_sorted_2042_);
lean_dec_ref(v_cands_2039_);
return v_res_2045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2046_, lean_object* v_x_2047_, lean_object* v___y_2048_){
_start:
{
lean_object* v___y_2050_; lean_object* v_snd_2054_; 
v_snd_2054_ = lean_ctor_get(v_a_2046_, 1);
switch(lean_obj_tag(v_snd_2054_))
{
case 0:
{
lean_object* v___x_2055_; 
v___x_2055_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2050_ = v___x_2055_;
goto v___jp_2049_;
}
case 1:
{
lean_object* v_children_2056_; 
v_children_2056_ = lean_ctor_get(v_snd_2054_, 1);
v___y_2050_ = v_children_2056_;
goto v___jp_2049_;
}
default: 
{
lean_object* v_children_2057_; 
v_children_2057_ = lean_ctor_get(v_snd_2054_, 2);
v___y_2050_ = v_children_2057_;
goto v___jp_2049_;
}
}
v___jp_2049_:
{
lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2051_ = lean_array_get_size(v___y_2050_);
v___x_2052_ = lean_nat_add(v___y_2048_, v___x_2051_);
v___x_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2052_);
return v___x_2053_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2058_, lean_object* v_x_2059_, lean_object* v___y_2060_){
_start:
{
lean_object* v_res_2061_; 
v_res_2061_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2058_, v_x_2059_, v___y_2060_);
lean_dec(v___y_2060_);
lean_dec_ref(v_a_2058_);
return v_res_2061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_fst_2062_, lean_object* v_c_2063_, lean_object* v_h_x27_2064_, lean_object* v_____s_2065_){
_start:
{
uint64_t v___y_2067_; lean_object* v___y_2072_; lean_object* v_key_2075_; 
v_key_2075_ = lean_ctor_get(v_c_2063_, 0);
lean_inc(v_key_2075_);
v___y_2072_ = v_key_2075_;
goto v___jp_2071_;
v___jp_2066_:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; 
v___x_2068_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2068_, 0, v_fst_2062_);
lean_ctor_set(v___x_2068_, 1, v_c_2063_);
lean_ctor_set_uint64(v___x_2068_, sizeof(void*)*2, v___y_2067_);
v___x_2069_ = lean_array_push(v_____s_2065_, v___x_2068_);
v___x_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
return v___x_2070_;
}
v___jp_2071_:
{
if (lean_obj_tag(v___y_2072_) == 0)
{
uint64_t v___x_2073_; 
v___x_2073_ = 1723ULL;
v___y_2067_ = v___x_2073_;
goto v___jp_2066_;
}
else
{
uint64_t v_hash_2074_; 
v_hash_2074_ = lean_ctor_get_uint64(v___y_2072_, sizeof(void*)*2);
lean_dec(v___y_2072_);
v___y_2067_ = v_hash_2074_;
goto v___jp_2066_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v___x_2076_, lean_object* v_p_2077_, lean_object* v_h_2078_, lean_object* v_____s_2079_){
_start:
{
lean_object* v_fst_2080_; lean_object* v_snd_2081_; lean_object* v___f_2082_; lean_object* v___y_2084_; 
v_fst_2080_ = lean_ctor_get(v_p_2077_, 0);
lean_inc(v_fst_2080_);
v_snd_2081_ = lean_ctor_get(v_p_2077_, 1);
lean_inc(v_snd_2081_);
lean_dec_ref(v_p_2077_);
v___f_2082_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1), 4, 1);
lean_closure_set(v___f_2082_, 0, v_fst_2080_);
switch(lean_obj_tag(v_snd_2081_))
{
case 0:
{
lean_object* v___x_2089_; 
lean_dec_ref_known(v_snd_2081_, 2);
v___x_2089_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2084_ = v___x_2089_;
goto v___jp_2083_;
}
case 1:
{
lean_object* v_children_2090_; 
v_children_2090_ = lean_ctor_get(v_snd_2081_, 1);
lean_inc_ref(v_children_2090_);
lean_dec_ref_known(v_snd_2081_, 2);
v___y_2084_ = v_children_2090_;
goto v___jp_2083_;
}
default: 
{
lean_object* v_children_2091_; 
v_children_2091_ = lean_ctor_get(v_snd_2081_, 2);
lean_inc_ref(v_children_2091_);
lean_dec_ref_known(v_snd_2081_, 3);
v___y_2084_ = v_children_2091_;
goto v___jp_2083_;
}
}
v___jp_2083_:
{
size_t v_sz_2085_; size_t v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; 
v_sz_2085_ = lean_array_size(v___y_2084_);
v___x_2086_ = ((size_t)0ULL);
v___x_2087_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2076_, v___y_2084_, v___f_2082_, v_sz_2085_, v___x_2086_, v_____s_2079_);
v___x_2088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2088_, 0, v___x_2087_);
return v___x_2088_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v_a_2092_, lean_object* v_b_2093_){
_start:
{
uint64_t v_hash_2094_; lean_object* v_idx_2095_; uint64_t v_hash_2096_; lean_object* v_idx_2097_; uint8_t v___x_2098_; 
v_hash_2094_ = lean_ctor_get_uint64(v_a_2092_, sizeof(void*)*2);
v_idx_2095_ = lean_ctor_get(v_a_2092_, 0);
v_hash_2096_ = lean_ctor_get_uint64(v_b_2093_, sizeof(void*)*2);
v_idx_2097_ = lean_ctor_get(v_b_2093_, 0);
v___x_2098_ = lean_uint64_dec_lt(v_hash_2094_, v_hash_2096_);
if (v___x_2098_ == 0)
{
uint8_t v___x_2099_; 
v___x_2099_ = lean_uint64_dec_eq(v_hash_2094_, v_hash_2096_);
if (v___x_2099_ == 0)
{
return v___x_2099_;
}
else
{
uint8_t v___x_2100_; 
v___x_2100_ = lean_nat_dec_lt(v_idx_2095_, v_idx_2097_);
return v___x_2100_;
}
}
else
{
return v___x_2098_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v_a_2101_, lean_object* v_b_2102_){
_start:
{
uint8_t v_res_2103_; lean_object* v_r_2104_; 
v_res_2103_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v_a_2101_, v_b_2102_);
lean_dec_ref(v_b_2102_);
lean_dec_ref(v_a_2101_);
v_r_2104_ = lean_box(v_res_2103_);
return v_r_2104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2128_, lean_object* v_init_2129_, lean_object* v_single_2130_, lean_object* v_multi_2131_){
_start:
{
lean_object* v___f_2132_; lean_object* v___x_2133_; lean_object* v___f_2134_; lean_object* v_total_2135_; size_t v_sz_2136_; size_t v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; uint8_t v___x_2142_; 
v___f_2132_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2133_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2134_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2135_ = lean_unsigned_to_nat(0u);
v_sz_2136_ = lean_array_size(v_cands_2128_);
v___x_2137_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2128_);
v___x_2138_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2133_, v_cands_2128_, v___f_2132_, v_sz_2136_, v___x_2137_, v_total_2135_);
v___x_2139_ = lean_mk_empty_array_with_capacity(v___x_2138_);
lean_dec(v___x_2138_);
v___x_2140_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2133_, v_cands_2128_, v___f_2134_, v_sz_2136_, v___x_2137_, v___x_2139_);
v___x_2141_ = lean_array_get_size(v___x_2140_);
v___x_2142_ = lean_nat_dec_eq(v___x_2141_, v_total_2135_);
if (v___x_2142_ == 0)
{
lean_object* v___f_2143_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___y_2152_; uint8_t v___x_2154_; 
v___f_2143_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2149_ = lean_unsigned_to_nat(1u);
v___x_2150_ = lean_nat_sub(v___x_2141_, v___x_2149_);
v___x_2154_ = lean_nat_dec_le(v_total_2135_, v___x_2150_);
if (v___x_2154_ == 0)
{
lean_inc(v___x_2150_);
v___y_2152_ = v___x_2150_;
goto v___jp_2151_;
}
else
{
v___y_2152_ = v_total_2135_;
goto v___jp_2151_;
}
v___jp_2144_:
{
lean_object* v___x_2147_; lean_object* v___x_2148_; 
v___x_2147_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2143_, v___x_2141_, v___x_2140_, v___y_2145_, v___y_2146_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2146_);
v___x_2148_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2130_, v_multi_2131_, v___x_2147_, v_total_2135_, v_init_2129_);
lean_dec_ref(v___x_2147_);
return v___x_2148_;
}
v___jp_2151_:
{
uint8_t v___x_2153_; 
v___x_2153_ = lean_nat_dec_le(v___y_2152_, v___x_2150_);
if (v___x_2153_ == 0)
{
lean_dec(v___x_2150_);
lean_inc(v___y_2152_);
v___y_2145_ = v___y_2152_;
v___y_2146_ = v___y_2152_;
goto v___jp_2144_;
}
else
{
v___y_2145_ = v___y_2152_;
v___y_2146_ = v___x_2150_;
goto v___jp_2144_;
}
}
}
else
{
lean_object* v___x_2155_; 
v___x_2155_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2130_, v_multi_2131_, v___x_2140_, v_total_2135_, v_init_2129_);
lean_dec(v___x_2140_);
return v___x_2155_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2156_, lean_object* v_00_u03c3_2157_, lean_object* v_cands_2158_, lean_object* v_init_2159_, lean_object* v_single_2160_, lean_object* v_multi_2161_){
_start:
{
lean_object* v___f_2162_; lean_object* v___x_2163_; lean_object* v___f_2164_; lean_object* v_total_2165_; size_t v_sz_2166_; size_t v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; uint8_t v___x_2172_; 
v___f_2162_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2163_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2164_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2165_ = lean_unsigned_to_nat(0u);
v_sz_2166_ = lean_array_size(v_cands_2158_);
v___x_2167_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2158_);
v___x_2168_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2163_, v_cands_2158_, v___f_2162_, v_sz_2166_, v___x_2167_, v_total_2165_);
v___x_2169_ = lean_mk_empty_array_with_capacity(v___x_2168_);
lean_dec(v___x_2168_);
v___x_2170_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2163_, v_cands_2158_, v___f_2164_, v_sz_2166_, v___x_2167_, v___x_2169_);
v___x_2171_ = lean_array_get_size(v___x_2170_);
v___x_2172_ = lean_nat_dec_eq(v___x_2171_, v_total_2165_);
if (v___x_2172_ == 0)
{
lean_object* v___f_2173_; lean_object* v___y_2175_; lean_object* v___y_2176_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___y_2182_; uint8_t v___x_2184_; 
v___f_2173_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2179_ = lean_unsigned_to_nat(1u);
v___x_2180_ = lean_nat_sub(v___x_2171_, v___x_2179_);
v___x_2184_ = lean_nat_dec_le(v_total_2165_, v___x_2180_);
if (v___x_2184_ == 0)
{
lean_inc(v___x_2180_);
v___y_2182_ = v___x_2180_;
goto v___jp_2181_;
}
else
{
v___y_2182_ = v_total_2165_;
goto v___jp_2181_;
}
v___jp_2174_:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2173_, v___x_2171_, v___x_2170_, v___y_2175_, v___y_2176_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2176_);
v___x_2178_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2160_, v_multi_2161_, v___x_2177_, v_total_2165_, v_init_2159_);
lean_dec_ref(v___x_2177_);
return v___x_2178_;
}
v___jp_2181_:
{
uint8_t v___x_2183_; 
v___x_2183_ = lean_nat_dec_le(v___y_2182_, v___x_2180_);
if (v___x_2183_ == 0)
{
lean_dec(v___x_2180_);
lean_inc(v___y_2182_);
v___y_2175_ = v___y_2182_;
v___y_2176_ = v___y_2182_;
goto v___jp_2174_;
}
else
{
v___y_2175_ = v___y_2182_;
v___y_2176_ = v___x_2180_;
goto v___jp_2174_;
}
}
}
else
{
lean_object* v___x_2185_; 
v___x_2185_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2160_, v_multi_2161_, v___x_2170_, v_total_2165_, v_init_2159_);
lean_dec(v___x_2170_);
return v___x_2185_;
}
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2188_, lean_object* v_as_2189_, size_t v_sz_2190_, size_t v_i_2191_, uint64_t v_b_2192_){
_start:
{
uint8_t v___x_2193_; 
v___x_2193_ = lean_usize_dec_lt(v_i_2191_, v_sz_2190_);
if (v___x_2193_ == 0)
{
return v_b_2192_;
}
else
{
lean_object* v_a_2194_; lean_object* v_fst_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; uint64_t v___x_2198_; uint64_t v___x_2199_; size_t v___x_2200_; size_t v___x_2201_; 
v_a_2194_ = lean_array_uget_borrowed(v_as_2189_, v_i_2191_);
v_fst_2195_ = lean_ctor_get(v_a_2194_, 0);
v___x_2196_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1));
v___x_2197_ = lean_array_get_borrowed(v___x_2196_, v_covered_2188_, v_fst_2195_);
v___x_2198_ = lean_unbox_uint64(v___x_2197_);
v___x_2199_ = lean_uint64_land(v_b_2192_, v___x_2198_);
v___x_2200_ = ((size_t)1ULL);
v___x_2201_ = lean_usize_add(v_i_2191_, v___x_2200_);
v_i_2191_ = v___x_2201_;
v_b_2192_ = v___x_2199_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2203_, lean_object* v_as_2204_, lean_object* v_sz_2205_, lean_object* v_i_2206_, lean_object* v_b_2207_){
_start:
{
size_t v_sz_boxed_2208_; size_t v_i_boxed_2209_; uint64_t v_b_boxed_2210_; uint64_t v_res_2211_; lean_object* v_r_2212_; 
v_sz_boxed_2208_ = lean_unbox_usize(v_sz_2205_);
lean_dec(v_sz_2205_);
v_i_boxed_2209_ = lean_unbox_usize(v_i_2206_);
lean_dec(v_i_2206_);
v_b_boxed_2210_ = lean_unbox_uint64(v_b_2207_);
lean_dec_ref(v_b_2207_);
v_res_2211_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2203_, v_as_2204_, v_sz_boxed_2208_, v_i_boxed_2209_, v_b_boxed_2210_);
lean_dec_ref(v_as_2204_);
lean_dec_ref(v_covered_2203_);
v_r_2212_ = lean_box_uint64(v_res_2211_);
return v_r_2212_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_p_2213_, lean_object* v_as_2214_, size_t v_sz_2215_, size_t v_i_2216_, lean_object* v_b_2217_){
_start:
{
uint8_t v___x_2218_; 
v___x_2218_ = lean_usize_dec_lt(v_i_2216_, v_sz_2215_);
if (v___x_2218_ == 0)
{
return v_b_2217_;
}
else
{
lean_object* v_a_2219_; uint64_t v___y_2221_; lean_object* v___y_2229_; lean_object* v_key_2232_; 
v_a_2219_ = lean_array_uget_borrowed(v_as_2214_, v_i_2216_);
v_key_2232_ = lean_ctor_get(v_a_2219_, 0);
v___y_2229_ = v_key_2232_;
goto v___jp_2228_;
v___jp_2220_:
{
lean_object* v_fst_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; size_t v___x_2225_; size_t v___x_2226_; 
v_fst_2222_ = lean_ctor_get(v_p_2213_, 0);
lean_inc(v_a_2219_);
lean_inc(v_fst_2222_);
v___x_2223_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2223_, 0, v_fst_2222_);
lean_ctor_set(v___x_2223_, 1, v_a_2219_);
lean_ctor_set_uint64(v___x_2223_, sizeof(void*)*2, v___y_2221_);
v___x_2224_ = lean_array_push(v_b_2217_, v___x_2223_);
v___x_2225_ = ((size_t)1ULL);
v___x_2226_ = lean_usize_add(v_i_2216_, v___x_2225_);
v_i_2216_ = v___x_2226_;
v_b_2217_ = v___x_2224_;
goto _start;
}
v___jp_2228_:
{
if (lean_obj_tag(v___y_2229_) == 0)
{
uint64_t v___x_2230_; 
v___x_2230_ = 1723ULL;
v___y_2221_ = v___x_2230_;
goto v___jp_2220_;
}
else
{
uint64_t v_hash_2231_; 
v_hash_2231_ = lean_ctor_get_uint64(v___y_2229_, sizeof(void*)*2);
v___y_2221_ = v_hash_2231_;
goto v___jp_2220_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_p_2233_, lean_object* v_as_2234_, lean_object* v_sz_2235_, lean_object* v_i_2236_, lean_object* v_b_2237_){
_start:
{
size_t v_sz_boxed_2238_; size_t v_i_boxed_2239_; lean_object* v_res_2240_; 
v_sz_boxed_2238_ = lean_unbox_usize(v_sz_2235_);
lean_dec(v_sz_2235_);
v_i_boxed_2239_ = lean_unbox_usize(v_i_2236_);
lean_dec(v_i_2236_);
v_res_2240_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2233_, v_as_2234_, v_sz_boxed_2238_, v_i_boxed_2239_, v_b_2237_);
lean_dec_ref(v_as_2234_);
lean_dec_ref(v_p_2233_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2241_, lean_object* v_as_2242_, size_t v_sz_2243_, size_t v_i_2244_, lean_object* v_b_2245_){
_start:
{
uint8_t v___x_2246_; 
v___x_2246_ = lean_usize_dec_lt(v_i_2244_, v_sz_2243_);
if (v___x_2246_ == 0)
{
return v_b_2245_;
}
else
{
lean_object* v_a_2247_; lean_object* v___y_2249_; lean_object* v_snd_2256_; 
v_a_2247_ = lean_array_uget_borrowed(v_as_2242_, v_i_2244_);
v_snd_2256_ = lean_ctor_get(v_a_2247_, 1);
switch(lean_obj_tag(v_snd_2256_))
{
case 0:
{
lean_object* v___x_2257_; 
v___x_2257_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2249_ = v___x_2257_;
goto v___jp_2248_;
}
case 1:
{
lean_object* v_children_2258_; 
v_children_2258_ = lean_ctor_get(v_snd_2256_, 1);
v___y_2249_ = v_children_2258_;
goto v___jp_2248_;
}
default: 
{
lean_object* v_children_2259_; 
v_children_2259_ = lean_ctor_get(v_snd_2256_, 2);
v___y_2249_ = v_children_2259_;
goto v___jp_2248_;
}
}
v___jp_2248_:
{
size_t v_sz_2250_; size_t v___x_2251_; lean_object* v___x_2252_; size_t v___x_2253_; size_t v___x_2254_; 
v_sz_2250_ = lean_array_size(v___y_2249_);
v___x_2251_ = ((size_t)0ULL);
v___x_2252_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_a_2247_, v___y_2249_, v_sz_2250_, v___x_2251_, v_b_2245_);
v___x_2253_ = ((size_t)1ULL);
v___x_2254_ = lean_usize_add(v_i_2244_, v___x_2253_);
v_i_2244_ = v___x_2254_;
v_b_2245_ = v___x_2252_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2260_, lean_object* v_as_2261_, lean_object* v_sz_2262_, lean_object* v_i_2263_, lean_object* v_b_2264_){
_start:
{
size_t v_sz_boxed_2265_; size_t v_i_boxed_2266_; lean_object* v_res_2267_; 
v_sz_boxed_2265_ = lean_unbox_usize(v_sz_2262_);
lean_dec(v_sz_2262_);
v_i_boxed_2266_ = lean_unbox_usize(v_i_2263_);
lean_dec(v_i_2263_);
v_res_2267_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2260_, v_as_2261_, v_sz_boxed_2265_, v_i_boxed_2266_, v_b_2264_);
lean_dec_ref(v_as_2261_);
lean_dec_ref(v_cands_2260_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object* v_as_2268_, size_t v_i_2269_, size_t v_stop_2270_, lean_object* v_b_2271_){
_start:
{
lean_object* v___y_2273_; uint8_t v___x_2277_; 
v___x_2277_ = lean_usize_dec_eq(v_i_2269_, v_stop_2270_);
if (v___x_2277_ == 0)
{
lean_object* v___x_2278_; lean_object* v_fst_2279_; lean_object* v_snd_2280_; lean_object* v___x_2282_; uint8_t v_isShared_2283_; uint8_t v_isSharedCheck_2291_; 
v___x_2278_ = lean_array_uget(v_as_2268_, v_i_2269_);
v_fst_2279_ = lean_ctor_get(v___x_2278_, 0);
v_snd_2280_ = lean_ctor_get(v___x_2278_, 1);
v_isSharedCheck_2291_ = !lean_is_exclusive(v___x_2278_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2282_ = v___x_2278_;
v_isShared_2283_ = v_isSharedCheck_2291_;
goto v_resetjp_2281_;
}
else
{
lean_inc(v_snd_2280_);
lean_inc(v_fst_2279_);
lean_dec(v___x_2278_);
v___x_2282_ = lean_box(0);
v_isShared_2283_ = v_isSharedCheck_2291_;
goto v_resetjp_2281_;
}
v_resetjp_2281_:
{
lean_object* v_val_2285_; 
if (lean_obj_tag(v_snd_2280_) == 1)
{
lean_dec_ref_known(v_snd_2280_, 2);
lean_del_object(v___x_2282_);
lean_dec(v_fst_2279_);
v___y_2273_ = v_b_2271_;
goto v___jp_2272_;
}
else
{
lean_object* v_val_2290_; 
v_val_2290_ = lean_ctor_get(v_snd_2280_, 1);
lean_inc(v_val_2290_);
lean_dec(v_snd_2280_);
v_val_2285_ = v_val_2290_;
goto v___jp_2284_;
}
v___jp_2284_:
{
lean_object* v___x_2287_; 
if (v_isShared_2283_ == 0)
{
lean_ctor_set(v___x_2282_, 1, v_fst_2279_);
lean_ctor_set(v___x_2282_, 0, v_val_2285_);
v___x_2287_ = v___x_2282_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v_val_2285_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_fst_2279_);
v___x_2287_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
lean_object* v___x_2288_; 
v___x_2288_ = lean_array_push(v_b_2271_, v___x_2287_);
v___y_2273_ = v___x_2288_;
goto v___jp_2272_;
}
}
}
}
else
{
return v_b_2271_;
}
v___jp_2272_:
{
size_t v___x_2274_; size_t v___x_2275_; 
v___x_2274_ = ((size_t)1ULL);
v___x_2275_ = lean_usize_add(v_i_2269_, v___x_2274_);
v_i_2269_ = v___x_2275_;
v_b_2271_ = v___y_2273_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object* v_as_2292_, lean_object* v_i_2293_, lean_object* v_stop_2294_, lean_object* v_b_2295_){
_start:
{
size_t v_i_boxed_2296_; size_t v_stop_boxed_2297_; lean_object* v_res_2298_; 
v_i_boxed_2296_ = lean_unbox_usize(v_i_2293_);
lean_dec(v_i_2293_);
v_stop_boxed_2297_ = lean_unbox_usize(v_stop_2294_);
lean_dec(v_stop_2294_);
v_res_2298_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2292_, v_i_boxed_2296_, v_stop_boxed_2297_, v_b_2295_);
lean_dec_ref(v_as_2292_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2301_, lean_object* v_start_2302_, lean_object* v_stop_2303_){
_start:
{
lean_object* v___x_2304_; uint8_t v___x_2305_; 
v___x_2304_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2305_ = lean_nat_dec_lt(v_start_2302_, v_stop_2303_);
if (v___x_2305_ == 0)
{
return v___x_2304_;
}
else
{
lean_object* v___x_2306_; uint8_t v___x_2307_; 
v___x_2306_ = lean_array_get_size(v_as_2301_);
v___x_2307_ = lean_nat_dec_le(v_stop_2303_, v___x_2306_);
if (v___x_2307_ == 0)
{
uint8_t v___x_2308_; 
v___x_2308_ = lean_nat_dec_lt(v_start_2302_, v___x_2306_);
if (v___x_2308_ == 0)
{
return v___x_2304_;
}
else
{
size_t v___x_2309_; size_t v___x_2310_; lean_object* v___x_2311_; 
v___x_2309_ = lean_usize_of_nat(v_start_2302_);
v___x_2310_ = lean_usize_of_nat(v___x_2306_);
v___x_2311_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2301_, v___x_2309_, v___x_2310_, v___x_2304_);
return v___x_2311_;
}
}
else
{
size_t v___x_2312_; size_t v___x_2313_; lean_object* v___x_2314_; 
v___x_2312_ = lean_usize_of_nat(v_start_2302_);
v___x_2313_ = lean_usize_of_nat(v_stop_2303_);
v___x_2314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2301_, v___x_2312_, v___x_2313_, v___x_2304_);
return v___x_2314_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2315_, lean_object* v_start_2316_, lean_object* v_stop_2317_){
_start:
{
lean_object* v_res_2318_; 
v_res_2318_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2315_, v_start_2316_, v_stop_2317_);
lean_dec(v_stop_2317_);
lean_dec(v_start_2316_);
lean_dec_ref(v_as_2315_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_hi_2319_, lean_object* v_pivot_2320_, lean_object* v_as_2321_, lean_object* v_i_2322_, lean_object* v_k_2323_){
_start:
{
uint8_t v___x_2334_; 
v___x_2334_ = lean_nat_dec_lt(v_k_2323_, v_hi_2319_);
if (v___x_2334_ == 0)
{
lean_object* v___x_2335_; lean_object* v___x_2336_; 
lean_dec(v_k_2323_);
v___x_2335_ = lean_array_fswap(v_as_2321_, v_i_2322_, v_hi_2319_);
v___x_2336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2336_, 0, v_i_2322_);
lean_ctor_set(v___x_2336_, 1, v___x_2335_);
return v___x_2336_;
}
else
{
lean_object* v___x_2337_; uint64_t v_hash_2338_; lean_object* v_idx_2339_; uint64_t v_hash_2340_; lean_object* v_idx_2341_; uint8_t v___x_2342_; 
v___x_2337_ = lean_array_fget_borrowed(v_as_2321_, v_k_2323_);
v_hash_2338_ = lean_ctor_get_uint64(v___x_2337_, sizeof(void*)*2);
v_idx_2339_ = lean_ctor_get(v___x_2337_, 0);
v_hash_2340_ = lean_ctor_get_uint64(v_pivot_2320_, sizeof(void*)*2);
v_idx_2341_ = lean_ctor_get(v_pivot_2320_, 0);
v___x_2342_ = lean_uint64_dec_lt(v_hash_2338_, v_hash_2340_);
if (v___x_2342_ == 0)
{
uint8_t v___x_2343_; 
v___x_2343_ = lean_uint64_dec_eq(v_hash_2338_, v_hash_2340_);
if (v___x_2343_ == 0)
{
goto v___jp_2330_;
}
else
{
uint8_t v___x_2344_; 
v___x_2344_ = lean_nat_dec_lt(v_idx_2339_, v_idx_2341_);
if (v___x_2344_ == 0)
{
goto v___jp_2330_;
}
else
{
goto v___jp_2324_;
}
}
}
else
{
goto v___jp_2324_;
}
}
v___jp_2324_:
{
lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v___x_2325_ = lean_array_fswap(v_as_2321_, v_i_2322_, v_k_2323_);
v___x_2326_ = lean_unsigned_to_nat(1u);
v___x_2327_ = lean_nat_add(v_i_2322_, v___x_2326_);
lean_dec(v_i_2322_);
v___x_2328_ = lean_nat_add(v_k_2323_, v___x_2326_);
lean_dec(v_k_2323_);
v_as_2321_ = v___x_2325_;
v_i_2322_ = v___x_2327_;
v_k_2323_ = v___x_2328_;
goto _start;
}
v___jp_2330_:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2331_ = lean_unsigned_to_nat(1u);
v___x_2332_ = lean_nat_add(v_k_2323_, v___x_2331_);
lean_dec(v_k_2323_);
v_k_2323_ = v___x_2332_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2345_, lean_object* v_pivot_2346_, lean_object* v_as_2347_, lean_object* v_i_2348_, lean_object* v_k_2349_){
_start:
{
lean_object* v_res_2350_; 
v_res_2350_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2345_, v_pivot_2346_, v_as_2347_, v_i_2348_, v_k_2349_);
lean_dec_ref(v_pivot_2346_);
lean_dec(v_hi_2345_);
return v_res_2350_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_n_2351_, lean_object* v_as_2352_, lean_object* v_lo_2353_, lean_object* v_hi_2354_){
_start:
{
lean_object* v___y_2356_; uint8_t v___x_2366_; 
v___x_2366_ = lean_nat_dec_lt(v_lo_2353_, v_hi_2354_);
if (v___x_2366_ == 0)
{
lean_dec(v_lo_2353_);
return v_as_2352_;
}
else
{
lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v_mid_2369_; lean_object* v___y_2371_; lean_object* v___y_2377_; lean_object* v___x_2382_; lean_object* v___x_2383_; uint8_t v___x_2384_; 
v___x_2367_ = lean_nat_add(v_lo_2353_, v_hi_2354_);
v___x_2368_ = lean_unsigned_to_nat(1u);
v_mid_2369_ = lean_nat_shiftr(v___x_2367_, v___x_2368_);
lean_dec(v___x_2367_);
v___x_2382_ = lean_array_fget_borrowed(v_as_2352_, v_mid_2369_);
v___x_2383_ = lean_array_fget_borrowed(v_as_2352_, v_lo_2353_);
v___x_2384_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2382_, v___x_2383_);
if (v___x_2384_ == 0)
{
v___y_2377_ = v_as_2352_;
goto v___jp_2376_;
}
else
{
lean_object* v___x_2385_; 
v___x_2385_ = lean_array_fswap(v_as_2352_, v_lo_2353_, v_mid_2369_);
v___y_2377_ = v___x_2385_;
goto v___jp_2376_;
}
v___jp_2370_:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v___x_2372_ = lean_array_fget_borrowed(v___y_2371_, v_mid_2369_);
v___x_2373_ = lean_array_fget_borrowed(v___y_2371_, v_hi_2354_);
v___x_2374_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2372_, v___x_2373_);
if (v___x_2374_ == 0)
{
lean_dec(v_mid_2369_);
v___y_2356_ = v___y_2371_;
goto v___jp_2355_;
}
else
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_array_fswap(v___y_2371_, v_mid_2369_, v_hi_2354_);
lean_dec(v_mid_2369_);
v___y_2356_ = v___x_2375_;
goto v___jp_2355_;
}
}
v___jp_2376_:
{
lean_object* v___x_2378_; lean_object* v___x_2379_; uint8_t v___x_2380_; 
v___x_2378_ = lean_array_fget_borrowed(v___y_2377_, v_hi_2354_);
v___x_2379_ = lean_array_fget_borrowed(v___y_2377_, v_lo_2353_);
v___x_2380_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2378_, v___x_2379_);
if (v___x_2380_ == 0)
{
v___y_2371_ = v___y_2377_;
goto v___jp_2370_;
}
else
{
lean_object* v___x_2381_; 
v___x_2381_ = lean_array_fswap(v___y_2377_, v_lo_2353_, v_hi_2354_);
v___y_2371_ = v___x_2381_;
goto v___jp_2370_;
}
}
}
v___jp_2355_:
{
lean_object* v_pivot_2357_; lean_object* v___x_2358_; lean_object* v_fst_2359_; lean_object* v_snd_2360_; uint8_t v___x_2361_; 
v_pivot_2357_ = lean_array_fget(v___y_2356_, v_hi_2354_);
lean_inc_n(v_lo_2353_, 2);
v___x_2358_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2354_, v_pivot_2357_, v___y_2356_, v_lo_2353_, v_lo_2353_);
lean_dec(v_pivot_2357_);
v_fst_2359_ = lean_ctor_get(v___x_2358_, 0);
lean_inc(v_fst_2359_);
v_snd_2360_ = lean_ctor_get(v___x_2358_, 1);
lean_inc(v_snd_2360_);
lean_dec_ref(v___x_2358_);
v___x_2361_ = lean_nat_dec_le(v_hi_2354_, v_fst_2359_);
if (v___x_2361_ == 0)
{
lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
v___x_2362_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2351_, v_snd_2360_, v_lo_2353_, v_fst_2359_);
v___x_2363_ = lean_unsigned_to_nat(1u);
v___x_2364_ = lean_nat_add(v_fst_2359_, v___x_2363_);
lean_dec(v_fst_2359_);
v_as_2352_ = v___x_2362_;
v_lo_2353_ = v___x_2364_;
goto _start;
}
else
{
lean_dec(v_fst_2359_);
lean_dec(v_lo_2353_);
return v_snd_2360_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_n_2386_, lean_object* v_as_2387_, lean_object* v_lo_2388_, lean_object* v_hi_2389_){
_start:
{
lean_object* v_res_2390_; 
v_res_2390_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2386_, v_as_2387_, v_lo_2388_, v_hi_2389_);
lean_dec(v_hi_2389_);
lean_dec(v_n_2386_);
return v_res_2390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_as_2391_, size_t v_sz_2392_, size_t v_i_2393_, lean_object* v_b_2394_){
_start:
{
lean_object* v___y_2396_; uint8_t v___x_2402_; 
v___x_2402_ = lean_usize_dec_lt(v_i_2393_, v_sz_2392_);
if (v___x_2402_ == 0)
{
return v_b_2394_;
}
else
{
lean_object* v_a_2403_; lean_object* v_snd_2404_; 
v_a_2403_ = lean_array_uget_borrowed(v_as_2391_, v_i_2393_);
v_snd_2404_ = lean_ctor_get(v_a_2403_, 1);
switch(lean_obj_tag(v_snd_2404_))
{
case 0:
{
lean_object* v___x_2405_; 
v___x_2405_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2396_ = v___x_2405_;
goto v___jp_2395_;
}
case 1:
{
lean_object* v_children_2406_; 
v_children_2406_ = lean_ctor_get(v_snd_2404_, 1);
v___y_2396_ = v_children_2406_;
goto v___jp_2395_;
}
default: 
{
lean_object* v_children_2407_; 
v_children_2407_ = lean_ctor_get(v_snd_2404_, 2);
v___y_2396_ = v_children_2407_;
goto v___jp_2395_;
}
}
}
v___jp_2395_:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; size_t v___x_2399_; size_t v___x_2400_; 
v___x_2397_ = lean_array_get_size(v___y_2396_);
v___x_2398_ = lean_nat_add(v_b_2394_, v___x_2397_);
lean_dec(v_b_2394_);
v___x_2399_ = ((size_t)1ULL);
v___x_2400_ = lean_usize_add(v_i_2393_, v___x_2399_);
v_i_2393_ = v___x_2400_;
v_b_2394_ = v___x_2398_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_as_2408_, lean_object* v_sz_2409_, lean_object* v_i_2410_, lean_object* v_b_2411_){
_start:
{
size_t v_sz_boxed_2412_; size_t v_i_boxed_2413_; lean_object* v_res_2414_; 
v_sz_boxed_2412_ = lean_unbox_usize(v_sz_2409_);
lean_dec(v_sz_2409_);
v_i_boxed_2413_ = lean_unbox_usize(v_i_2410_);
lean_dec(v_i_2410_);
v_res_2414_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2408_, v_sz_boxed_2412_, v_i_boxed_2413_, v_b_2411_);
lean_dec_ref(v_as_2408_);
return v_res_2414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_covered_2415_, lean_object* v_cands_2416_, lean_object* v_sorted_2417_, lean_object* v_idx_2418_, lean_object* v_s_2419_){
_start:
{
lean_object* v___x_2420_; uint8_t v___x_2421_; 
v___x_2420_ = lean_array_get_size(v_sorted_2417_);
v___x_2421_ = lean_nat_dec_lt(v_idx_2418_, v___x_2420_);
if (v___x_2421_ == 0)
{
lean_dec(v_idx_2418_);
return v_s_2419_;
}
else
{
lean_object* v___x_2422_; uint64_t v_hash_2423_; lean_object* v_idx_2424_; lean_object* v_c_2425_; lean_object* v___x_2426_; lean_object* v_idx_2427_; uint8_t v___x_2428_; 
v___x_2422_ = lean_array_fget_borrowed(v_sorted_2417_, v_idx_2418_);
v_hash_2423_ = lean_ctor_get_uint64(v___x_2422_, sizeof(void*)*2);
v_idx_2424_ = lean_ctor_get(v___x_2422_, 0);
v_c_2425_ = lean_ctor_get(v___x_2422_, 1);
v___x_2426_ = lean_unsigned_to_nat(1u);
v_idx_2427_ = lean_nat_add(v_idx_2418_, v___x_2426_);
lean_dec(v_idx_2418_);
v___x_2428_ = lean_nat_dec_lt(v_idx_2427_, v___x_2420_);
if (v___x_2428_ == 0)
{
v_idx_2418_ = v_idx_2427_;
goto _start;
}
else
{
lean_object* v___x_2430_; uint64_t v_hash_2431_; uint8_t v___x_2432_; 
v___x_2430_ = lean_array_fget_borrowed(v_sorted_2417_, v_idx_2427_);
v_hash_2431_ = lean_ctor_get_uint64(v___x_2430_, sizeof(void*)*2);
v___x_2432_ = lean_uint64_dec_eq(v_hash_2431_, v_hash_2423_);
if (v___x_2432_ == 0)
{
v_idx_2418_ = v_idx_2427_;
goto _start;
}
else
{
lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v_val_2438_; lean_object* v_fst_2439_; lean_object* v_snd_2440_; lean_object* v___x_2441_; lean_object* v___x_2442_; 
lean_inc_ref(v_c_2425_);
lean_inc(v_idx_2424_);
v___x_2434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2434_, 0, v_idx_2424_);
lean_ctor_set(v___x_2434_, 1, v_c_2425_);
v___x_2435_ = lean_mk_empty_array_with_capacity(v___x_2426_);
lean_inc_ref(v___x_2435_);
v___x_2436_ = lean_array_push(v___x_2435_, v___x_2434_);
v___x_2437_ = lean_array_push(v___x_2435_, v___x_2436_);
v_val_2438_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2417_, v_hash_2423_, v_idx_2427_, v___x_2437_);
v_fst_2439_ = lean_ctor_get(v_val_2438_, 0);
lean_inc(v_fst_2439_);
v_snd_2440_ = lean_ctor_get(v_val_2438_, 1);
lean_inc(v_snd_2440_);
lean_dec_ref(v_val_2438_);
v___x_2441_ = lean_unsigned_to_nat(0u);
v___x_2442_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2415_, v_fst_2439_, v___x_2441_, v_s_2419_);
lean_dec(v_fst_2439_);
v_idx_2418_ = v_snd_2440_;
v_s_2419_ = v___x_2442_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2444_, lean_object* v_key_2445_, lean_object* v_cands_2446_, lean_object* v_acc_2447_){
_start:
{
lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2453_; lean_object* v___y_2454_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2466_; lean_object* v_acc_2467_; lean_object* v___x_2488_; lean_object* v___x_2489_; uint8_t v___x_2490_; 
v___x_2488_ = lean_array_get_size(v_covered_2444_);
v___x_2489_ = lean_unsigned_to_nat(0u);
v___x_2490_ = lean_nat_dec_eq(v___x_2488_, v___x_2489_);
if (v___x_2490_ == 0)
{
uint64_t v_common_2491_; size_t v_sz_2492_; size_t v___x_2493_; uint64_t v___x_2494_; uint64_t v___x_2495_; uint8_t v___x_2496_; 
v_common_2491_ = 18446744073709551615ULL;
v_sz_2492_ = lean_array_size(v_cands_2446_);
v___x_2493_ = ((size_t)0ULL);
v___x_2494_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2444_, v_cands_2446_, v_sz_2492_, v___x_2493_, v_common_2491_);
v___x_2495_ = 0ULL;
v___x_2496_ = lean_uint64_dec_eq(v___x_2494_, v___x_2495_);
if (v___x_2496_ == 0)
{
lean_dec(v_key_2445_);
return v_acc_2447_;
}
else
{
goto v___jp_2479_;
}
}
else
{
goto v___jp_2479_;
}
v___jp_2448_:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2455_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_2449_, v___y_2451_, v___y_2452_, v___y_2454_);
lean_dec(v___y_2454_);
lean_dec(v___y_2449_);
v___x_2456_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2444_, v_cands_2446_, v___x_2455_, v___y_2453_, v___y_2450_);
lean_dec_ref(v___x_2455_);
return v___x_2456_;
}
v___jp_2457_:
{
uint8_t v___x_2464_; 
v___x_2464_ = lean_nat_dec_le(v___y_2463_, v___y_2461_);
if (v___x_2464_ == 0)
{
lean_dec(v___y_2461_);
lean_inc(v___y_2463_);
v___y_2449_ = v___y_2458_;
v___y_2450_ = v___y_2459_;
v___y_2451_ = v___y_2460_;
v___y_2452_ = v___y_2463_;
v___y_2453_ = v___y_2462_;
v___y_2454_ = v___y_2463_;
goto v___jp_2448_;
}
else
{
v___y_2449_ = v___y_2458_;
v___y_2450_ = v___y_2459_;
v___y_2451_ = v___y_2460_;
v___y_2452_ = v___y_2463_;
v___y_2453_ = v___y_2462_;
v___y_2454_ = v___y_2461_;
goto v___jp_2448_;
}
}
v___jp_2465_:
{
size_t v_sz_2468_; size_t v___x_2469_; lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; uint8_t v___x_2474_; 
v_sz_2468_ = lean_array_size(v_cands_2446_);
v___x_2469_ = ((size_t)0ULL);
lean_inc(v___y_2466_);
v___x_2470_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2446_, v_sz_2468_, v___x_2469_, v___y_2466_);
v___x_2471_ = lean_mk_empty_array_with_capacity(v___x_2470_);
lean_dec(v___x_2470_);
v___x_2472_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2446_, v_cands_2446_, v_sz_2468_, v___x_2469_, v___x_2471_);
v___x_2473_ = lean_array_get_size(v___x_2472_);
v___x_2474_ = lean_nat_dec_eq(v___x_2473_, v___y_2466_);
if (v___x_2474_ == 0)
{
lean_object* v___x_2475_; lean_object* v___x_2476_; uint8_t v___x_2477_; 
v___x_2475_ = lean_unsigned_to_nat(1u);
v___x_2476_ = lean_nat_sub(v___x_2473_, v___x_2475_);
v___x_2477_ = lean_nat_dec_le(v___y_2466_, v___x_2476_);
if (v___x_2477_ == 0)
{
lean_inc(v___x_2476_);
v___y_2458_ = v___x_2473_;
v___y_2459_ = v_acc_2467_;
v___y_2460_ = v___x_2472_;
v___y_2461_ = v___x_2476_;
v___y_2462_ = v___y_2466_;
v___y_2463_ = v___x_2476_;
goto v___jp_2457_;
}
else
{
lean_inc(v___y_2466_);
v___y_2458_ = v___x_2473_;
v___y_2459_ = v_acc_2467_;
v___y_2460_ = v___x_2472_;
v___y_2461_ = v___x_2476_;
v___y_2462_ = v___y_2466_;
v___y_2463_ = v___y_2466_;
goto v___jp_2457_;
}
}
else
{
lean_object* v___x_2478_; 
v___x_2478_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2444_, v_cands_2446_, v___x_2472_, v___y_2466_, v_acc_2467_);
lean_dec_ref(v___x_2472_);
return v___x_2478_;
}
}
v___jp_2479_:
{
lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v_entries_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; 
v___x_2480_ = lean_unsigned_to_nat(0u);
v___x_2481_ = lean_array_get_size(v_cands_2446_);
v_entries_2482_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2446_, v___x_2480_, v___x_2481_);
v___x_2483_ = lean_unsigned_to_nat(1u);
v___x_2484_ = lean_array_get_size(v_entries_2482_);
v___x_2485_ = lean_nat_dec_lt(v___x_2483_, v___x_2484_);
if (v___x_2485_ == 0)
{
lean_dec_ref(v_entries_2482_);
lean_dec(v_key_2445_);
v___y_2466_ = v___x_2480_;
v_acc_2467_ = v_acc_2447_;
goto v___jp_2465_;
}
else
{
lean_object* v___x_2486_; lean_object* v_acc_2487_; 
v___x_2486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2486_, 0, v_key_2445_);
lean_ctor_set(v___x_2486_, 1, v_entries_2482_);
v_acc_2487_ = lean_array_push(v_acc_2447_, v___x_2486_);
v___y_2466_ = v___x_2480_;
v_acc_2467_ = v_acc_2487_;
goto v___jp_2465_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object* v_covered_2497_, lean_object* v_groups_2498_, lean_object* v_k_2499_, lean_object* v_s_2500_){
_start:
{
lean_object* v___x_2501_; uint8_t v___x_2502_; 
v___x_2501_ = lean_array_get_size(v_groups_2498_);
v___x_2502_ = lean_nat_dec_lt(v_k_2499_, v___x_2501_);
if (v___x_2502_ == 0)
{
lean_dec(v_k_2499_);
return v_s_2500_;
}
else
{
lean_object* v_g_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; uint8_t v___x_2507_; 
v_g_2503_ = lean_array_fget_borrowed(v_groups_2498_, v_k_2499_);
v___x_2504_ = lean_unsigned_to_nat(1u);
v___x_2505_ = lean_nat_add(v_k_2499_, v___x_2504_);
lean_dec(v_k_2499_);
v___x_2506_ = lean_array_get_size(v_g_2503_);
v___x_2507_ = lean_nat_dec_eq(v___x_2506_, v___x_2504_);
if (v___x_2507_ == 0)
{
lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v_snd_2511_; lean_object* v_key_2512_; lean_object* v___x_2513_; 
v___x_2508_ = lean_unsigned_to_nat(0u);
v___x_2509_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2510_ = lean_array_get_borrowed(v___x_2509_, v_g_2503_, v___x_2508_);
v_snd_2511_ = lean_ctor_get(v___x_2510_, 1);
v_key_2512_ = lean_ctor_get(v_snd_2511_, 0);
lean_inc(v_key_2512_);
v___x_2513_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2497_, v_key_2512_, v_g_2503_, v_s_2500_);
v_k_2499_ = v___x_2505_;
v_s_2500_ = v___x_2513_;
goto _start;
}
else
{
v_k_2499_ = v___x_2505_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object* v_covered_2516_, lean_object* v_groups_2517_, lean_object* v_k_2518_, lean_object* v_s_2519_){
_start:
{
lean_object* v_res_2520_; 
v_res_2520_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2516_, v_groups_2517_, v_k_2518_, v_s_2519_);
lean_dec_ref(v_groups_2517_);
lean_dec_ref(v_covered_2516_);
return v_res_2520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_covered_2521_, lean_object* v_cands_2522_, lean_object* v_sorted_2523_, lean_object* v_idx_2524_, lean_object* v_s_2525_){
_start:
{
lean_object* v_res_2526_; 
v_res_2526_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2521_, v_cands_2522_, v_sorted_2523_, v_idx_2524_, v_s_2525_);
lean_dec_ref(v_sorted_2523_);
lean_dec_ref(v_cands_2522_);
lean_dec_ref(v_covered_2521_);
return v_res_2526_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2527_, lean_object* v_key_2528_, lean_object* v_cands_2529_, lean_object* v_acc_2530_){
_start:
{
lean_object* v_res_2531_; 
v_res_2531_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2527_, v_key_2528_, v_cands_2529_, v_acc_2530_);
lean_dec_ref(v_cands_2529_);
lean_dec_ref(v_covered_2527_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2532_, lean_object* v_covered_2533_, lean_object* v_key_2534_, lean_object* v_cands_2535_, lean_object* v_acc_2536_){
_start:
{
lean_object* v___x_2537_; 
v___x_2537_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2533_, v_key_2534_, v_cands_2535_, v_acc_2536_);
return v___x_2537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2538_, lean_object* v_covered_2539_, lean_object* v_key_2540_, lean_object* v_cands_2541_, lean_object* v_acc_2542_){
_start:
{
lean_object* v_res_2543_; 
v_res_2543_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2538_, v_covered_2539_, v_key_2540_, v_cands_2541_, v_acc_2542_);
lean_dec_ref(v_cands_2541_);
lean_dec_ref(v_covered_2539_);
return v_res_2543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2544_, lean_object* v_p_2545_, lean_object* v_cands_2546_, lean_object* v_as_2547_, size_t v_sz_2548_, size_t v_i_2549_, lean_object* v_b_2550_){
_start:
{
lean_object* v___x_2551_; 
v___x_2551_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2545_, v_as_2547_, v_sz_2548_, v_i_2549_, v_b_2550_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2552_, lean_object* v_p_2553_, lean_object* v_cands_2554_, lean_object* v_as_2555_, lean_object* v_sz_2556_, lean_object* v_i_2557_, lean_object* v_b_2558_){
_start:
{
size_t v_sz_boxed_2559_; size_t v_i_boxed_2560_; lean_object* v_res_2561_; 
v_sz_boxed_2559_ = lean_unbox_usize(v_sz_2556_);
lean_dec(v_sz_2556_);
v_i_boxed_2560_ = lean_unbox_usize(v_i_2557_);
lean_dec(v_i_2557_);
v_res_2561_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2552_, v_p_2553_, v_cands_2554_, v_as_2555_, v_sz_boxed_2559_, v_i_boxed_2560_, v_b_2558_);
lean_dec_ref(v_as_2555_);
lean_dec_ref(v_cands_2554_);
lean_dec_ref(v_p_2553_);
return v_res_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2562_, lean_object* v_as_2563_, size_t v_sz_2564_, size_t v_i_2565_, lean_object* v_b_2566_){
_start:
{
lean_object* v___x_2567_; 
v___x_2567_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2563_, v_sz_2564_, v_i_2565_, v_b_2566_);
return v___x_2567_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_2568_, lean_object* v_as_2569_, lean_object* v_sz_2570_, lean_object* v_i_2571_, lean_object* v_b_2572_){
_start:
{
size_t v_sz_boxed_2573_; size_t v_i_boxed_2574_; lean_object* v_res_2575_; 
v_sz_boxed_2573_ = lean_unbox_usize(v_sz_2570_);
lean_dec(v_sz_2570_);
v_i_boxed_2574_ = lean_unbox_usize(v_i_2571_);
lean_dec(v_i_2571_);
v_res_2575_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_2568_, v_as_2569_, v_sz_boxed_2573_, v_i_boxed_2574_, v_b_2572_);
lean_dec_ref(v_as_2569_);
return v_res_2575_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_2576_, lean_object* v_cands_2577_, lean_object* v_as_2578_, size_t v_sz_2579_, size_t v_i_2580_, lean_object* v_b_2581_){
_start:
{
lean_object* v___x_2582_; 
v___x_2582_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2577_, v_as_2578_, v_sz_2579_, v_i_2580_, v_b_2581_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_2583_, lean_object* v_cands_2584_, lean_object* v_as_2585_, lean_object* v_sz_2586_, lean_object* v_i_2587_, lean_object* v_b_2588_){
_start:
{
size_t v_sz_boxed_2589_; size_t v_i_boxed_2590_; lean_object* v_res_2591_; 
v_sz_boxed_2589_ = lean_unbox_usize(v_sz_2586_);
lean_dec(v_sz_2586_);
v_i_boxed_2590_ = lean_unbox_usize(v_i_2587_);
lean_dec(v_i_2587_);
v_res_2591_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_2583_, v_cands_2584_, v_as_2585_, v_sz_boxed_2589_, v_i_boxed_2590_, v_b_2588_);
lean_dec_ref(v_as_2585_);
lean_dec_ref(v_cands_2584_);
return v_res_2591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_2592_, lean_object* v_n_2593_, lean_object* v_as_2594_, lean_object* v_lo_2595_, lean_object* v_hi_2596_, lean_object* v_w_2597_, lean_object* v_hlo_2598_, lean_object* v_hhi_2599_){
_start:
{
lean_object* v___x_2600_; 
v___x_2600_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2593_, v_as_2594_, v_lo_2595_, v_hi_2596_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_2601_, lean_object* v_n_2602_, lean_object* v_as_2603_, lean_object* v_lo_2604_, lean_object* v_hi_2605_, lean_object* v_w_2606_, lean_object* v_hlo_2607_, lean_object* v_hhi_2608_){
_start:
{
lean_object* v_res_2609_; 
v_res_2609_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_2601_, v_n_2602_, v_as_2603_, v_lo_2604_, v_hi_2605_, v_w_2606_, v_hlo_2607_, v_hhi_2608_);
lean_dec(v_hi_2605_);
lean_dec(v_n_2602_);
return v_res_2609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_2610_, lean_object* v_covered_2611_, lean_object* v_cands_2612_, lean_object* v_sorted_2613_, lean_object* v_idx_2614_, lean_object* v_s_2615_){
_start:
{
lean_object* v___x_2616_; 
v___x_2616_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2611_, v_cands_2612_, v_sorted_2613_, v_idx_2614_, v_s_2615_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_2617_, lean_object* v_covered_2618_, lean_object* v_cands_2619_, lean_object* v_sorted_2620_, lean_object* v_idx_2621_, lean_object* v_s_2622_){
_start:
{
lean_object* v_res_2623_; 
v_res_2623_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_2617_, v_covered_2618_, v_cands_2619_, v_sorted_2620_, v_idx_2621_, v_s_2622_);
lean_dec_ref(v_sorted_2620_);
lean_dec_ref(v_cands_2619_);
lean_dec_ref(v_covered_2618_);
return v_res_2623_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_2624_, lean_object* v_as_2625_, lean_object* v_start_2626_, lean_object* v_stop_2627_){
_start:
{
lean_object* v___x_2628_; 
v___x_2628_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2625_, v_start_2626_, v_stop_2627_);
return v___x_2628_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_2629_, lean_object* v_as_2630_, lean_object* v_start_2631_, lean_object* v_stop_2632_){
_start:
{
lean_object* v_res_2633_; 
v_res_2633_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_2629_, v_as_2630_, v_start_2631_, v_stop_2632_);
lean_dec(v_stop_2632_);
lean_dec(v_start_2631_);
lean_dec_ref(v_as_2630_);
return v_res_2633_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_2634_, lean_object* v_covered_2635_, lean_object* v_as_2636_, size_t v_sz_2637_, size_t v_i_2638_, uint64_t v_b_2639_){
_start:
{
uint64_t v___x_2640_; 
v___x_2640_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2635_, v_as_2636_, v_sz_2637_, v_i_2638_, v_b_2639_);
return v___x_2640_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_2641_, lean_object* v_covered_2642_, lean_object* v_as_2643_, lean_object* v_sz_2644_, lean_object* v_i_2645_, lean_object* v_b_2646_){
_start:
{
size_t v_sz_boxed_2647_; size_t v_i_boxed_2648_; uint64_t v_b_boxed_2649_; uint64_t v_res_2650_; lean_object* v_r_2651_; 
v_sz_boxed_2647_ = lean_unbox_usize(v_sz_2644_);
lean_dec(v_sz_2644_);
v_i_boxed_2648_ = lean_unbox_usize(v_i_2645_);
lean_dec(v_i_2645_);
v_b_boxed_2649_ = lean_unbox_uint64(v_b_2646_);
lean_dec_ref(v_b_2646_);
v_res_2650_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_2641_, v_covered_2642_, v_as_2643_, v_sz_boxed_2647_, v_i_boxed_2648_, v_b_boxed_2649_);
lean_dec_ref(v_as_2643_);
lean_dec_ref(v_covered_2642_);
v_r_2651_ = lean_box_uint64(v_res_2650_);
return v_r_2651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_2652_, lean_object* v_n_2653_, lean_object* v_lo_2654_, lean_object* v_hi_2655_, lean_object* v_hhi_2656_, lean_object* v_pivot_2657_, lean_object* v_as_2658_, lean_object* v_i_2659_, lean_object* v_k_2660_, lean_object* v_ilo_2661_, lean_object* v_ik_2662_, lean_object* v_w_2663_){
_start:
{
lean_object* v___x_2664_; 
v___x_2664_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2655_, v_pivot_2657_, v_as_2658_, v_i_2659_, v_k_2660_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_2665_, lean_object* v_n_2666_, lean_object* v_lo_2667_, lean_object* v_hi_2668_, lean_object* v_hhi_2669_, lean_object* v_pivot_2670_, lean_object* v_as_2671_, lean_object* v_i_2672_, lean_object* v_k_2673_, lean_object* v_ilo_2674_, lean_object* v_ik_2675_, lean_object* v_w_2676_){
_start:
{
lean_object* v_res_2677_; 
v_res_2677_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_2665_, v_n_2666_, v_lo_2667_, v_hi_2668_, v_hhi_2669_, v_pivot_2670_, v_as_2671_, v_i_2672_, v_k_2673_, v_ilo_2674_, v_ik_2675_, v_w_2676_);
lean_dec_ref(v_pivot_2670_);
lean_dec(v_hi_2668_);
lean_dec(v_lo_2667_);
lean_dec(v_n_2666_);
return v_res_2677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object* v_00_u03b1_2678_, lean_object* v_covered_2679_, lean_object* v_cands_2680_, lean_object* v_groups_2681_, lean_object* v_hgroups_2682_, lean_object* v_k_2683_, lean_object* v_s_2684_){
_start:
{
lean_object* v___x_2685_; 
v___x_2685_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2679_, v_groups_2681_, v_k_2683_, v_s_2684_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2686_, lean_object* v_covered_2687_, lean_object* v_cands_2688_, lean_object* v_groups_2689_, lean_object* v_hgroups_2690_, lean_object* v_k_2691_, lean_object* v_s_2692_){
_start:
{
lean_object* v_res_2693_; 
v_res_2693_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(v_00_u03b1_2686_, v_covered_2687_, v_cands_2688_, v_groups_2689_, v_hgroups_2690_, v_k_2691_, v_s_2692_);
lean_dec_ref(v_groups_2689_);
lean_dec_ref(v_cands_2688_);
lean_dec_ref(v_covered_2687_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object* v_00_u03b1_2694_, lean_object* v_as_2695_, size_t v_i_2696_, size_t v_stop_2697_, lean_object* v_b_2698_){
_start:
{
lean_object* v___x_2699_; 
v___x_2699_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2695_, v_i_2696_, v_stop_2697_, v_b_2698_);
return v___x_2699_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2700_, lean_object* v_as_2701_, lean_object* v_i_2702_, lean_object* v_stop_2703_, lean_object* v_b_2704_){
_start:
{
size_t v_i_boxed_2705_; size_t v_stop_boxed_2706_; lean_object* v_res_2707_; 
v_i_boxed_2705_ = lean_unbox_usize(v_i_2702_);
lean_dec(v_i_2702_);
v_stop_boxed_2706_ = lean_unbox_usize(v_stop_2703_);
lean_dec(v_stop_2703_);
v_res_2707_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(v_00_u03b1_2700_, v_as_2701_, v_i_boxed_2705_, v_stop_boxed_2706_, v_b_2704_);
lean_dec_ref(v_as_2701_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_2710_, lean_object* v_covered_2711_){
_start:
{
lean_object* v___x_2712_; lean_object* v___x_2713_; uint8_t v___x_2714_; 
v___x_2712_ = lean_array_get_size(v_trees_2710_);
v___x_2713_ = lean_unsigned_to_nat(2u);
v___x_2714_ = lean_nat_dec_lt(v___x_2712_, v___x_2713_);
if (v___x_2714_ == 0)
{
lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2715_ = lean_box(0);
v___x_2716_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_2717_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2711_, v___x_2715_, v_trees_2710_, v___x_2716_);
return v___x_2717_;
}
else
{
lean_object* v___x_2718_; 
v___x_2718_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_2718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_2719_, lean_object* v_covered_2720_){
_start:
{
lean_object* v_res_2721_; 
v_res_2721_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2719_, v_covered_2720_);
lean_dec_ref(v_covered_2720_);
lean_dec_ref(v_trees_2719_);
return v_res_2721_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_2722_, lean_object* v_trees_2723_, lean_object* v_covered_2724_){
_start:
{
lean_object* v___x_2725_; 
v___x_2725_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2723_, v_covered_2724_);
return v___x_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_2726_, lean_object* v_trees_2727_, lean_object* v_covered_2728_){
_start:
{
lean_object* v_res_2729_; 
v_res_2729_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_2726_, v_trees_2727_, v_covered_2728_);
lean_dec_ref(v_covered_2728_);
lean_dec_ref(v_trees_2727_);
return v_res_2729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_2730_, lean_object* v_i_2731_, lean_object* v_c_2732_){
_start:
{
lean_object* v___x_2733_; lean_object* v___x_2734_; 
v___x_2733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2733_, 0, v_i_2731_);
lean_ctor_set(v___x_2733_, 1, v_c_2732_);
v___x_2734_ = lean_array_push(v_cs_2730_, v___x_2733_);
return v___x_2734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_2735_, lean_object* v_cands_2736_, lean_object* v_x_2737_){
_start:
{
lean_object* v_res_2738_; 
v_res_2738_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_2735_, v_cands_2736_, v_x_2737_);
lean_dec_ref(v_cands_2736_);
return v_res_2738_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_2739_, lean_object* v_key_2740_, lean_object* v_cands_2741_){
_start:
{
lean_object* v___x_2742_; lean_object* v___x_2743_; uint8_t v___x_2744_; 
v___x_2742_ = lean_array_get_size(v_cands_2741_);
v___x_2743_ = lean_unsigned_to_nat(1u);
v___x_2744_ = lean_nat_dec_eq(v___x_2742_, v___x_2743_);
if (v___x_2744_ == 0)
{
lean_object* v___f_2745_; lean_object* v___y_2747_; lean_object* v___x_2750_; lean_object* v_entries_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; uint8_t v___x_2754_; 
lean_inc_ref(v_cands_2741_);
lean_inc_ref(v_resolve_2739_);
v___f_2745_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2745_, 0, v_resolve_2739_);
lean_closure_set(v___f_2745_, 1, v_cands_2741_);
v___x_2750_ = lean_unsigned_to_nat(0u);
v_entries_2751_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2741_, v___x_2750_, v___x_2742_);
lean_dec_ref(v_cands_2741_);
v___x_2752_ = lean_array_get_size(v_entries_2751_);
v___x_2753_ = lean_unsigned_to_nat(2u);
v___x_2754_ = lean_nat_dec_lt(v___x_2752_, v___x_2753_);
if (v___x_2754_ == 0)
{
lean_object* v___x_2755_; 
v___x_2755_ = lean_apply_1(v_resolve_2739_, v_entries_2751_);
v___y_2747_ = v___x_2755_;
goto v___jp_2746_;
}
else
{
uint8_t v___x_2756_; 
lean_dec_ref(v_resolve_2739_);
v___x_2756_ = lean_nat_dec_lt(v___x_2750_, v___x_2752_);
if (v___x_2756_ == 0)
{
lean_object* v___x_2757_; 
lean_dec_ref(v_entries_2751_);
v___x_2757_ = lean_box(0);
v___y_2747_ = v___x_2757_;
goto v___jp_2746_;
}
else
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2758_ = lean_array_fget(v_entries_2751_, v___x_2750_);
lean_dec_ref(v_entries_2751_);
v___x_2759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2759_, 0, v___x_2758_);
v___y_2747_ = v___x_2759_;
goto v___jp_2746_;
}
}
v___jp_2746_:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; 
v___x_2748_ = lean_mk_thunk(v___f_2745_);
v___x_2749_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_2749_, 0, v_key_2740_);
lean_ctor_set(v___x_2749_, 1, v___y_2747_);
lean_ctor_set(v___x_2749_, 2, v___x_2748_);
return v___x_2749_;
}
}
else
{
lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v_fst_2763_; lean_object* v_snd_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2771_; 
lean_dec(v_key_2740_);
lean_dec_ref(v_resolve_2739_);
v___x_2760_ = lean_unsigned_to_nat(0u);
v___x_2761_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2762_ = lean_array_get(v___x_2761_, v_cands_2741_, v___x_2760_);
lean_dec_ref(v_cands_2741_);
v_fst_2763_ = lean_ctor_get(v___x_2762_, 0);
v_snd_2764_ = lean_ctor_get(v___x_2762_, 1);
v_isSharedCheck_2771_ = !lean_is_exclusive(v___x_2762_);
if (v_isSharedCheck_2771_ == 0)
{
v___x_2766_ = v___x_2762_;
v_isShared_2767_ = v_isSharedCheck_2771_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_snd_2764_);
lean_inc(v_fst_2763_);
lean_dec(v___x_2762_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2771_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v___x_2769_; 
if (v_isShared_2767_ == 0)
{
v___x_2769_ = v___x_2766_;
goto v_reusejp_2768_;
}
else
{
lean_object* v_reuseFailAlloc_2770_; 
v_reuseFailAlloc_2770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2770_, 0, v_fst_2763_);
lean_ctor_set(v_reuseFailAlloc_2770_, 1, v_snd_2764_);
v___x_2769_ = v_reuseFailAlloc_2770_;
goto v_reusejp_2768_;
}
v_reusejp_2768_:
{
return v___x_2769_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_2772_, lean_object* v_groups_2773_, lean_object* v_k_2774_, lean_object* v_s_2775_){
_start:
{
lean_object* v___x_2776_; uint8_t v___x_2777_; 
v___x_2776_ = lean_array_get_size(v_groups_2773_);
v___x_2777_ = lean_nat_dec_lt(v_k_2774_, v___x_2776_);
if (v___x_2777_ == 0)
{
lean_dec(v_k_2774_);
lean_dec_ref(v_resolve_2772_);
return v_s_2775_;
}
else
{
lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v_g_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___y_2784_; lean_object* v___x_2788_; uint8_t v___x_2789_; 
v___x_2778_ = lean_unsigned_to_nat(0u);
v___x_2779_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_2780_ = lean_array_fget_borrowed(v_groups_2773_, v_k_2774_);
v___x_2781_ = lean_unsigned_to_nat(1u);
v___x_2782_ = lean_nat_add(v_k_2774_, v___x_2781_);
lean_dec(v_k_2774_);
v___x_2788_ = lean_array_get_size(v_g_2780_);
v___x_2789_ = lean_nat_dec_eq(v___x_2788_, v___x_2781_);
if (v___x_2789_ == 0)
{
lean_object* v___x_2790_; lean_object* v_snd_2791_; lean_object* v_key_2792_; 
v___x_2790_ = lean_array_get_borrowed(v___x_2779_, v_g_2780_, v___x_2778_);
v_snd_2791_ = lean_ctor_get(v___x_2790_, 1);
v_key_2792_ = lean_ctor_get(v_snd_2791_, 0);
lean_inc(v_key_2792_);
v___y_2784_ = v_key_2792_;
goto v___jp_2783_;
}
else
{
lean_object* v___x_2793_; lean_object* v_fst_2794_; lean_object* v_snd_2795_; lean_object* v___x_2797_; uint8_t v_isShared_2798_; uint8_t v_isSharedCheck_2804_; 
v___x_2793_ = lean_array_get(v___x_2779_, v_g_2780_, v___x_2778_);
v_fst_2794_ = lean_ctor_get(v___x_2793_, 0);
v_snd_2795_ = lean_ctor_get(v___x_2793_, 1);
v_isSharedCheck_2804_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2804_ == 0)
{
v___x_2797_ = v___x_2793_;
v_isShared_2798_ = v_isSharedCheck_2804_;
goto v_resetjp_2796_;
}
else
{
lean_inc(v_snd_2795_);
lean_inc(v_fst_2794_);
lean_dec(v___x_2793_);
v___x_2797_ = lean_box(0);
v_isShared_2798_ = v_isSharedCheck_2804_;
goto v_resetjp_2796_;
}
v_resetjp_2796_:
{
lean_object* v___x_2800_; 
if (v_isShared_2798_ == 0)
{
v___x_2800_ = v___x_2797_;
goto v_reusejp_2799_;
}
else
{
lean_object* v_reuseFailAlloc_2803_; 
v_reuseFailAlloc_2803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2803_, 0, v_fst_2794_);
lean_ctor_set(v_reuseFailAlloc_2803_, 1, v_snd_2795_);
v___x_2800_ = v_reuseFailAlloc_2803_;
goto v_reusejp_2799_;
}
v_reusejp_2799_:
{
lean_object* v___x_2801_; 
v___x_2801_ = lean_array_push(v_s_2775_, v___x_2800_);
v_k_2774_ = v___x_2782_;
v_s_2775_ = v___x_2801_;
goto _start;
}
}
}
v___jp_2783_:
{
lean_object* v___x_2785_; lean_object* v___x_2786_; 
lean_inc(v_g_2780_);
lean_inc_ref(v_resolve_2772_);
v___x_2785_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2772_, v___y_2784_, v_g_2780_);
v___x_2786_ = lean_array_push(v_s_2775_, v___x_2785_);
v_k_2774_ = v___x_2782_;
v_s_2775_ = v___x_2786_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_2805_, lean_object* v_cands_2806_, lean_object* v_sorted_2807_, lean_object* v_idx_2808_, lean_object* v_s_2809_){
_start:
{
lean_object* v___x_2810_; uint8_t v___x_2811_; 
v___x_2810_ = lean_array_get_size(v_sorted_2807_);
v___x_2811_ = lean_nat_dec_lt(v_idx_2808_, v___x_2810_);
if (v___x_2811_ == 0)
{
lean_dec(v_idx_2808_);
lean_dec_ref(v_resolve_2805_);
return v_s_2809_;
}
else
{
lean_object* v___x_2812_; uint64_t v_hash_2813_; lean_object* v_idx_2814_; lean_object* v_c_2815_; lean_object* v___x_2816_; lean_object* v_idx_2817_; uint8_t v___x_2818_; 
v___x_2812_ = lean_array_fget_borrowed(v_sorted_2807_, v_idx_2808_);
v_hash_2813_ = lean_ctor_get_uint64(v___x_2812_, sizeof(void*)*2);
v_idx_2814_ = lean_ctor_get(v___x_2812_, 0);
v_c_2815_ = lean_ctor_get(v___x_2812_, 1);
v___x_2816_ = lean_unsigned_to_nat(1u);
v_idx_2817_ = lean_nat_add(v_idx_2808_, v___x_2816_);
lean_dec(v_idx_2808_);
v___x_2818_ = lean_nat_dec_lt(v_idx_2817_, v___x_2810_);
if (v___x_2818_ == 0)
{
lean_object* v___x_2819_; 
lean_inc_ref(v_c_2815_);
lean_inc(v_idx_2814_);
v___x_2819_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2809_, v_idx_2814_, v_c_2815_);
v_idx_2808_ = v_idx_2817_;
v_s_2809_ = v___x_2819_;
goto _start;
}
else
{
lean_object* v___x_2821_; uint64_t v_hash_2822_; uint8_t v___x_2823_; 
v___x_2821_ = lean_array_fget_borrowed(v_sorted_2807_, v_idx_2817_);
v_hash_2822_ = lean_ctor_get_uint64(v___x_2821_, sizeof(void*)*2);
v___x_2823_ = lean_uint64_dec_eq(v_hash_2822_, v_hash_2813_);
if (v___x_2823_ == 0)
{
lean_object* v___x_2824_; 
lean_inc_ref(v_c_2815_);
lean_inc(v_idx_2814_);
v___x_2824_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2809_, v_idx_2814_, v_c_2815_);
v_idx_2808_ = v_idx_2817_;
v_s_2809_ = v___x_2824_;
goto _start;
}
else
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v_val_2830_; lean_object* v_fst_2831_; lean_object* v_snd_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
lean_inc_ref(v_c_2815_);
lean_inc(v_idx_2814_);
v___x_2826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2826_, 0, v_idx_2814_);
lean_ctor_set(v___x_2826_, 1, v_c_2815_);
v___x_2827_ = lean_mk_empty_array_with_capacity(v___x_2816_);
lean_inc_ref(v___x_2827_);
v___x_2828_ = lean_array_push(v___x_2827_, v___x_2826_);
v___x_2829_ = lean_array_push(v___x_2827_, v___x_2828_);
v_val_2830_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2807_, v_hash_2813_, v_idx_2817_, v___x_2829_);
v_fst_2831_ = lean_ctor_get(v_val_2830_, 0);
lean_inc(v_fst_2831_);
v_snd_2832_ = lean_ctor_get(v_val_2830_, 1);
lean_inc(v_snd_2832_);
lean_dec_ref(v_val_2830_);
v___x_2833_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_2805_);
v___x_2834_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2805_, v_fst_2831_, v___x_2833_, v_s_2809_);
lean_dec(v_fst_2831_);
v_idx_2808_ = v_snd_2832_;
v_s_2809_ = v___x_2834_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_2836_, lean_object* v_cands_2837_){
_start:
{
lean_object* v___x_2838_; lean_object* v___x_2839_; size_t v_sz_2840_; size_t v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___y_2847_; lean_object* v___y_2848_; uint8_t v___x_2851_; 
v___x_2838_ = lean_unsigned_to_nat(0u);
v___x_2839_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_2840_ = lean_array_size(v_cands_2837_);
v___x_2841_ = ((size_t)0ULL);
v___x_2842_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2837_, v_sz_2840_, v___x_2841_, v___x_2838_);
v___x_2843_ = lean_mk_empty_array_with_capacity(v___x_2842_);
lean_dec(v___x_2842_);
v___x_2844_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2837_, v_cands_2837_, v_sz_2840_, v___x_2841_, v___x_2843_);
v___x_2845_ = lean_array_get_size(v___x_2844_);
v___x_2851_ = lean_nat_dec_eq(v___x_2845_, v___x_2838_);
if (v___x_2851_ == 0)
{
lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___y_2855_; uint8_t v___x_2857_; 
v___x_2852_ = lean_unsigned_to_nat(1u);
v___x_2853_ = lean_nat_sub(v___x_2845_, v___x_2852_);
v___x_2857_ = lean_nat_dec_le(v___x_2838_, v___x_2853_);
if (v___x_2857_ == 0)
{
lean_inc(v___x_2853_);
v___y_2855_ = v___x_2853_;
goto v___jp_2854_;
}
else
{
v___y_2855_ = v___x_2838_;
goto v___jp_2854_;
}
v___jp_2854_:
{
uint8_t v___x_2856_; 
v___x_2856_ = lean_nat_dec_le(v___y_2855_, v___x_2853_);
if (v___x_2856_ == 0)
{
lean_dec(v___x_2853_);
lean_inc(v___y_2855_);
v___y_2847_ = v___y_2855_;
v___y_2848_ = v___y_2855_;
goto v___jp_2846_;
}
else
{
v___y_2847_ = v___y_2855_;
v___y_2848_ = v___x_2853_;
goto v___jp_2846_;
}
}
}
else
{
lean_object* v___x_2858_; 
v___x_2858_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2836_, v_cands_2837_, v___x_2844_, v___x_2838_, v___x_2839_);
lean_dec_ref(v___x_2844_);
return v___x_2858_;
}
v___jp_2846_:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; 
v___x_2849_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___x_2845_, v___x_2844_, v___y_2847_, v___y_2848_);
lean_dec(v___y_2848_);
v___x_2850_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2836_, v_cands_2837_, v___x_2849_, v___x_2838_, v___x_2839_);
lean_dec_ref(v___x_2849_);
return v___x_2850_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_2859_, lean_object* v_cands_2860_, lean_object* v_x_2861_){
_start:
{
lean_object* v___x_2862_; 
v___x_2862_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2859_, v_cands_2860_);
return v___x_2862_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_2863_, lean_object* v_cands_2864_){
_start:
{
lean_object* v_res_2865_; 
v_res_2865_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2863_, v_cands_2864_);
lean_dec_ref(v_cands_2864_);
return v_res_2865_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_2866_, lean_object* v_cands_2867_, lean_object* v_sorted_2868_, lean_object* v_idx_2869_, lean_object* v_s_2870_){
_start:
{
lean_object* v_res_2871_; 
v_res_2871_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2866_, v_cands_2867_, v_sorted_2868_, v_idx_2869_, v_s_2870_);
lean_dec_ref(v_sorted_2868_);
lean_dec_ref(v_cands_2867_);
return v_res_2871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_2872_, lean_object* v_groups_2873_, lean_object* v_k_2874_, lean_object* v_s_2875_){
_start:
{
lean_object* v_res_2876_; 
v_res_2876_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2872_, v_groups_2873_, v_k_2874_, v_s_2875_);
lean_dec_ref(v_groups_2873_);
return v_res_2876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_2877_, lean_object* v_resolve_2878_, lean_object* v_cands_2879_){
_start:
{
lean_object* v___x_2880_; 
v___x_2880_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_2878_, v_cands_2879_);
return v___x_2880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_2881_, lean_object* v_resolve_2882_, lean_object* v_cands_2883_){
_start:
{
lean_object* v_res_2884_; 
v_res_2884_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_2881_, v_resolve_2882_, v_cands_2883_);
lean_dec_ref(v_cands_2883_);
return v_res_2884_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_2885_, lean_object* v_resolve_2886_, lean_object* v_key_2887_, lean_object* v_cands_2888_){
_start:
{
lean_object* v___x_2889_; 
v___x_2889_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2886_, v_key_2887_, v_cands_2888_);
return v___x_2889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_2890_, lean_object* v_resolve_2891_, lean_object* v_cands_2892_, lean_object* v_sorted_2893_, lean_object* v_idx_2894_, lean_object* v_s_2895_){
_start:
{
lean_object* v___x_2896_; 
v___x_2896_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_2891_, v_cands_2892_, v_sorted_2893_, v_idx_2894_, v_s_2895_);
return v___x_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_2897_, lean_object* v_resolve_2898_, lean_object* v_cands_2899_, lean_object* v_sorted_2900_, lean_object* v_idx_2901_, lean_object* v_s_2902_){
_start:
{
lean_object* v_res_2903_; 
v_res_2903_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_2897_, v_resolve_2898_, v_cands_2899_, v_sorted_2900_, v_idx_2901_, v_s_2902_);
lean_dec_ref(v_sorted_2900_);
lean_dec_ref(v_cands_2899_);
return v_res_2903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_2904_, lean_object* v_resolve_2905_, lean_object* v_cands_2906_, lean_object* v_groups_2907_, lean_object* v_hgroups_2908_, lean_object* v_k_2909_, lean_object* v_s_2910_){
_start:
{
lean_object* v___x_2911_; 
v___x_2911_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2905_, v_groups_2907_, v_k_2909_, v_s_2910_);
return v___x_2911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2912_, lean_object* v_resolve_2913_, lean_object* v_cands_2914_, lean_object* v_groups_2915_, lean_object* v_hgroups_2916_, lean_object* v_k_2917_, lean_object* v_s_2918_){
_start:
{
lean_object* v_res_2919_; 
v_res_2919_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_2912_, v_resolve_2913_, v_cands_2914_, v_groups_2915_, v_hgroups_2916_, v_k_2917_, v_s_2918_);
lean_dec_ref(v_groups_2915_);
lean_dec_ref(v_cands_2914_);
return v_res_2919_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_2920_, lean_object* v_resolve_2921_){
_start:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___x_2922_ = lean_box(0);
v___x_2923_ = lean_box(0);
v___x_2924_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2921_, v___x_2923_, v_trees_2920_);
v___x_2925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2922_);
lean_ctor_set(v___x_2925_, 1, v___x_2924_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_2926_, lean_object* v_trees_2927_, lean_object* v_resolve_2928_){
_start:
{
lean_object* v___x_2929_; 
v___x_2929_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_2927_, v_resolve_2928_);
return v___x_2929_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_2931_, lean_object* v_f_2932_, lean_object* v_a_2933_){
_start:
{
switch(lean_obj_tag(v_a_2933_))
{
case 0:
{
lean_dec_ref(v_f_2932_);
return v_a_2933_;
}
case 1:
{
lean_object* v_key_2934_; lean_object* v_entry_x3f_2935_; lean_object* v_children_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; 
v_key_2934_ = lean_ctor_get(v_a_2933_, 0);
v_entry_x3f_2935_ = lean_ctor_get(v_a_2933_, 1);
v_children_2936_ = lean_ctor_get(v_a_2933_, 2);
v___x_2937_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_2938_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_2939_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_2937_, v_children_2936_, v___x_2938_, v_n_2931_);
if (lean_obj_tag(v___x_2939_) == 0)
{
lean_dec_ref(v_f_2932_);
return v_a_2933_;
}
else
{
lean_object* v_val_2940_; lean_object* v___x_2941_; uint8_t v___x_2942_; 
v_val_2940_ = lean_ctor_get(v___x_2939_, 0);
lean_inc(v_val_2940_);
lean_dec_ref_known(v___x_2939_, 1);
v___x_2941_ = lean_array_get_size(v_children_2936_);
v___x_2942_ = lean_nat_dec_lt(v_val_2940_, v___x_2941_);
if (v___x_2942_ == 0)
{
lean_dec(v_val_2940_);
lean_dec_ref(v_f_2932_);
return v_a_2933_;
}
else
{
lean_object* v___x_2944_; uint8_t v_isShared_2945_; uint8_t v_isSharedCheck_2954_; 
lean_inc_ref(v_children_2936_);
lean_inc(v_entry_x3f_2935_);
lean_inc(v_key_2934_);
v_isSharedCheck_2954_ = !lean_is_exclusive(v_a_2933_);
if (v_isSharedCheck_2954_ == 0)
{
lean_object* v_unused_2955_; lean_object* v_unused_2956_; lean_object* v_unused_2957_; 
v_unused_2955_ = lean_ctor_get(v_a_2933_, 2);
lean_dec(v_unused_2955_);
v_unused_2956_ = lean_ctor_get(v_a_2933_, 1);
lean_dec(v_unused_2956_);
v_unused_2957_ = lean_ctor_get(v_a_2933_, 0);
lean_dec(v_unused_2957_);
v___x_2944_ = v_a_2933_;
v_isShared_2945_ = v_isSharedCheck_2954_;
goto v_resetjp_2943_;
}
else
{
lean_dec(v_a_2933_);
v___x_2944_ = lean_box(0);
v_isShared_2945_ = v_isSharedCheck_2954_;
goto v_resetjp_2943_;
}
v_resetjp_2943_:
{
lean_object* v_v_2946_; lean_object* v___x_2947_; lean_object* v_xs_x27_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2952_; 
v_v_2946_ = lean_array_fget(v_children_2936_, v_val_2940_);
v___x_2947_ = lean_box(0);
v_xs_x27_2948_ = lean_array_fset(v_children_2936_, v_val_2940_, v___x_2947_);
v___x_2949_ = lean_apply_1(v_f_2932_, v_v_2946_);
v___x_2950_ = lean_array_fset(v_xs_x27_2948_, v_val_2940_, v___x_2949_);
lean_dec(v_val_2940_);
if (v_isShared_2945_ == 0)
{
lean_ctor_set(v___x_2944_, 2, v___x_2950_);
v___x_2952_ = v___x_2944_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v_key_2934_);
lean_ctor_set(v_reuseFailAlloc_2953_, 1, v_entry_x3f_2935_);
lean_ctor_set(v_reuseFailAlloc_2953_, 2, v___x_2950_);
v___x_2952_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
return v___x_2952_;
}
}
}
}
}
default: 
{
lean_object* v_key_2958_; lean_object* v_entry_x3f_2959_; lean_object* v_children_2960_; lean_object* v___x_2962_; uint8_t v_isShared_2963_; uint8_t v_isSharedCheck_2969_; 
v_key_2958_ = lean_ctor_get(v_a_2933_, 0);
v_entry_x3f_2959_ = lean_ctor_get(v_a_2933_, 1);
v_children_2960_ = lean_ctor_get(v_a_2933_, 2);
v_isSharedCheck_2969_ = !lean_is_exclusive(v_a_2933_);
if (v_isSharedCheck_2969_ == 0)
{
v___x_2962_ = v_a_2933_;
v_isShared_2963_ = v_isSharedCheck_2969_;
goto v_resetjp_2961_;
}
else
{
lean_inc(v_children_2960_);
lean_inc(v_entry_x3f_2959_);
lean_inc(v_key_2958_);
lean_dec(v_a_2933_);
v___x_2962_ = lean_box(0);
v_isShared_2963_ = v_isSharedCheck_2969_;
goto v_resetjp_2961_;
}
v_resetjp_2961_:
{
lean_object* v___x_2964_; lean_object* v___x_2966_; 
v___x_2964_ = lean_thunk_get_own(v_children_2960_);
lean_dec_ref(v_children_2960_);
if (v_isShared_2963_ == 0)
{
lean_ctor_set_tag(v___x_2962_, 1);
lean_ctor_set(v___x_2962_, 2, v___x_2964_);
v___x_2966_ = v___x_2962_;
goto v_reusejp_2965_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_key_2958_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v_entry_x3f_2959_);
lean_ctor_set(v_reuseFailAlloc_2968_, 2, v___x_2964_);
v___x_2966_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2965_;
}
v_reusejp_2965_:
{
v_a_2933_ = v___x_2966_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_2970_, lean_object* v_f_2971_, lean_object* v_a_2972_){
_start:
{
lean_object* v_res_2973_; 
v_res_2973_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_2970_, v_f_2971_, v_a_2972_);
lean_dec(v_n_2970_);
return v_res_2973_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_2974_, lean_object* v_n_2975_, lean_object* v_f_2976_, lean_object* v_a_2977_){
_start:
{
lean_object* v___x_2978_; 
v___x_2978_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_2975_, v_f_2976_, v_a_2977_);
return v___x_2978_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_2979_, lean_object* v_n_2980_, lean_object* v_f_2981_, lean_object* v_a_2982_){
_start:
{
lean_object* v_res_2983_; 
v_res_2983_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_2979_, v_n_2980_, v_f_2981_, v_a_2982_);
lean_dec(v_n_2980_);
return v_res_2983_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_2984_, lean_object* v_n_2985_, lean_object* v_f_2986_){
_start:
{
if (lean_obj_tag(v_n_2985_) == 0)
{
lean_object* v___x_2987_; 
v___x_2987_ = lean_apply_1(v_f_2986_, v_t_2984_);
return v___x_2987_;
}
else
{
lean_object* v_pre_2988_; lean_object* v___x_2989_; 
v_pre_2988_ = lean_ctor_get(v_n_2985_, 0);
lean_inc(v_pre_2988_);
v___x_2989_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_2989_, 0, lean_box(0));
lean_closure_set(v___x_2989_, 1, v_n_2985_);
lean_closure_set(v___x_2989_, 2, v_f_2986_);
v_n_2985_ = v_pre_2988_;
v_f_2986_ = v___x_2989_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_2991_, lean_object* v_t_2992_, lean_object* v_n_2993_, lean_object* v_f_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_2992_, v_n_2993_, v_f_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_2996_, lean_object* v_____x_2997_){
_start:
{
lean_object* v___x_2998_; lean_object* v___x_2999_; 
v___x_2998_ = lean_box(0);
v___x_2999_ = lean_apply_2(v___f_2996_, v___x_2998_, v_____x_2997_);
return v___x_2999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3000_, lean_object* v_children_3001_, lean_object* v_inst_3002_, lean_object* v___f_3003_, lean_object* v_____r_3004_, lean_object* v_s_3005_){
_start:
{
lean_object* v_toPure_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; uint8_t v___x_3010_; 
v_toPure_3006_ = lean_ctor_get(v_toApplicative_3000_, 1);
lean_inc(v_toPure_3006_);
lean_dec_ref(v_toApplicative_3000_);
v___x_3007_ = lean_thunk_get_own(v_children_3001_);
v___x_3008_ = lean_unsigned_to_nat(0u);
v___x_3009_ = lean_array_get_size(v___x_3007_);
v___x_3010_ = lean_nat_dec_lt(v___x_3008_, v___x_3009_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; 
lean_dec(v___x_3007_);
lean_dec(v___f_3003_);
lean_dec_ref(v_inst_3002_);
v___x_3011_ = lean_apply_2(v_toPure_3006_, lean_box(0), v_s_3005_);
return v___x_3011_;
}
else
{
size_t v___x_3012_; size_t v___x_3013_; lean_object* v___x_3014_; 
lean_dec(v_toPure_3006_);
v___x_3012_ = ((size_t)0ULL);
v___x_3013_ = lean_usize_of_nat(v___x_3009_);
v___x_3014_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3002_, v___f_3003_, v___x_3007_, v___x_3012_, v___x_3013_, v_s_3005_);
return v___x_3014_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3015_, lean_object* v_children_3016_, lean_object* v_inst_3017_, lean_object* v___f_3018_, lean_object* v_____r_3019_, lean_object* v_s_3020_){
_start:
{
lean_object* v_res_3021_; 
v_res_3021_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3015_, v_children_3016_, v_inst_3017_, v___f_3018_, v_____r_3019_, v_s_3020_);
lean_dec_ref(v_children_3016_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3022_, lean_object* v_children_3023_, lean_object* v_inst_3024_, lean_object* v___f_3025_, lean_object* v_____r_3026_, lean_object* v_s_3027_){
_start:
{
lean_object* v_toPure_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; uint8_t v___x_3031_; 
v_toPure_3028_ = lean_ctor_get(v_toApplicative_3022_, 1);
lean_inc(v_toPure_3028_);
lean_dec_ref(v_toApplicative_3022_);
v___x_3029_ = lean_unsigned_to_nat(0u);
v___x_3030_ = lean_array_get_size(v_children_3023_);
v___x_3031_ = lean_nat_dec_lt(v___x_3029_, v___x_3030_);
if (v___x_3031_ == 0)
{
lean_object* v___x_3032_; 
lean_dec(v___f_3025_);
lean_dec_ref(v_inst_3024_);
lean_dec_ref(v_children_3023_);
v___x_3032_ = lean_apply_2(v_toPure_3028_, lean_box(0), v_s_3027_);
return v___x_3032_;
}
else
{
size_t v___x_3033_; size_t v___x_3034_; lean_object* v___x_3035_; 
lean_dec(v_toPure_3028_);
v___x_3033_ = ((size_t)0ULL);
v___x_3034_ = lean_usize_of_nat(v___x_3030_);
v___x_3035_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3024_, v___f_3025_, v_children_3023_, v___x_3033_, v___x_3034_, v_s_3027_);
return v___x_3035_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3036_, lean_object* v_t_3037_, lean_object* v_f_3038_, lean_object* v_init_3039_){
_start:
{
switch(lean_obj_tag(v_t_3037_))
{
case 0:
{
lean_object* v_tree_3040_; lean_object* v___x_3041_; 
v_tree_3040_ = lean_ctor_get(v_t_3037_, 1);
lean_inc_ref(v_tree_3040_);
lean_dec_ref_known(v_t_3037_, 2);
v___x_3041_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3036_, v_tree_3040_, v_f_3038_, v_init_3039_);
return v___x_3041_;
}
case 1:
{
lean_object* v_toApplicative_3042_; lean_object* v_toBind_3043_; lean_object* v_key_3044_; lean_object* v_entry_x3f_3045_; lean_object* v_children_3046_; lean_object* v___f_3047_; lean_object* v___f_3048_; 
v_toApplicative_3042_ = lean_ctor_get(v_inst_3036_, 0);
lean_inc_ref_n(v_toApplicative_3042_, 2);
v_toBind_3043_ = lean_ctor_get(v_inst_3036_, 1);
v_key_3044_ = lean_ctor_get(v_t_3037_, 0);
lean_inc(v_key_3044_);
v_entry_x3f_3045_ = lean_ctor_get(v_t_3037_, 1);
lean_inc(v_entry_x3f_3045_);
v_children_3046_ = lean_ctor_get(v_t_3037_, 2);
lean_inc_ref_n(v_children_3046_, 2);
lean_dec_ref_known(v_t_3037_, 3);
lean_inc(v_f_3038_);
lean_inc_ref_n(v_inst_3036_, 2);
v___f_3047_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3047_, 0, v_inst_3036_);
lean_closure_set(v___f_3047_, 1, v_f_3038_);
lean_inc_ref(v___f_3047_);
v___f_3048_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3048_, 0, v_toApplicative_3042_);
lean_closure_set(v___f_3048_, 1, v_children_3046_);
lean_closure_set(v___f_3048_, 2, v_inst_3036_);
lean_closure_set(v___f_3048_, 3, v___f_3047_);
if (lean_obj_tag(v_entry_x3f_3045_) == 1)
{
lean_object* v_val_3049_; lean_object* v_fst_3050_; lean_object* v___f_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; 
lean_inc(v_toBind_3043_);
lean_dec_ref(v___f_3047_);
lean_dec_ref(v_children_3046_);
lean_dec_ref(v_toApplicative_3042_);
lean_dec_ref(v_inst_3036_);
v_val_3049_ = lean_ctor_get(v_entry_x3f_3045_, 0);
lean_inc(v_val_3049_);
lean_dec_ref_known(v_entry_x3f_3045_, 1);
v_fst_3050_ = lean_ctor_get(v_val_3049_, 0);
lean_inc(v_fst_3050_);
lean_dec(v_val_3049_);
v___f_3051_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3051_, 0, v___f_3048_);
v___x_3052_ = lean_apply_3(v_f_3038_, v_init_3039_, v_key_3044_, v_fst_3050_);
v___x_3053_ = lean_apply_4(v_toBind_3043_, lean_box(0), lean_box(0), v___x_3052_, v___f_3051_);
return v___x_3053_;
}
else
{
lean_object* v___x_3054_; lean_object* v___x_3055_; 
lean_dec_ref(v___f_3048_);
lean_dec(v_entry_x3f_3045_);
lean_dec(v_key_3044_);
lean_dec(v_f_3038_);
v___x_3054_ = lean_box(0);
v___x_3055_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3042_, v_children_3046_, v_inst_3036_, v___f_3047_, v___x_3054_, v_init_3039_);
return v___x_3055_;
}
}
default: 
{
lean_object* v_toApplicative_3056_; lean_object* v_toBind_3057_; lean_object* v_key_3058_; lean_object* v_entry_x3f_3059_; lean_object* v_children_3060_; lean_object* v___f_3061_; lean_object* v___f_3062_; 
v_toApplicative_3056_ = lean_ctor_get(v_inst_3036_, 0);
lean_inc_ref_n(v_toApplicative_3056_, 2);
v_toBind_3057_ = lean_ctor_get(v_inst_3036_, 1);
v_key_3058_ = lean_ctor_get(v_t_3037_, 0);
lean_inc(v_key_3058_);
v_entry_x3f_3059_ = lean_ctor_get(v_t_3037_, 1);
lean_inc(v_entry_x3f_3059_);
v_children_3060_ = lean_ctor_get(v_t_3037_, 2);
lean_inc_ref_n(v_children_3060_, 2);
lean_dec_ref_known(v_t_3037_, 3);
lean_inc(v_f_3038_);
lean_inc_ref_n(v_inst_3036_, 2);
v___f_3061_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3061_, 0, v_inst_3036_);
lean_closure_set(v___f_3061_, 1, v_f_3038_);
lean_inc_ref(v___f_3061_);
v___f_3062_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3062_, 0, v_toApplicative_3056_);
lean_closure_set(v___f_3062_, 1, v_children_3060_);
lean_closure_set(v___f_3062_, 2, v_inst_3036_);
lean_closure_set(v___f_3062_, 3, v___f_3061_);
if (lean_obj_tag(v_entry_x3f_3059_) == 1)
{
lean_object* v_val_3063_; lean_object* v_fst_3064_; lean_object* v___f_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; 
lean_inc(v_toBind_3057_);
lean_dec_ref(v___f_3061_);
lean_dec_ref(v_children_3060_);
lean_dec_ref(v_toApplicative_3056_);
lean_dec_ref(v_inst_3036_);
v_val_3063_ = lean_ctor_get(v_entry_x3f_3059_, 0);
lean_inc(v_val_3063_);
lean_dec_ref_known(v_entry_x3f_3059_, 1);
v_fst_3064_ = lean_ctor_get(v_val_3063_, 0);
lean_inc(v_fst_3064_);
lean_dec(v_val_3063_);
v___f_3065_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3065_, 0, v___f_3062_);
v___x_3066_ = lean_apply_3(v_f_3038_, v_init_3039_, v_key_3058_, v_fst_3064_);
v___x_3067_ = lean_apply_4(v_toBind_3057_, lean_box(0), lean_box(0), v___x_3066_, v___f_3065_);
return v___x_3067_;
}
else
{
lean_object* v___x_3068_; lean_object* v___x_3069_; 
lean_dec_ref(v___f_3062_);
lean_dec(v_entry_x3f_3059_);
lean_dec(v_key_3058_);
lean_dec(v_f_3038_);
v___x_3068_ = lean_box(0);
v___x_3069_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3056_, v_children_3060_, v_inst_3036_, v___f_3061_, v___x_3068_, v_init_3039_);
lean_dec_ref(v_children_3060_);
return v___x_3069_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3070_, lean_object* v_f_3071_, lean_object* v_s_3072_, lean_object* v_c_3073_){
_start:
{
lean_object* v___x_3074_; 
v___x_3074_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3070_, v_c_3073_, v_f_3071_, v_s_3072_);
return v___x_3074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3075_, lean_object* v_00_u03b1_3076_, lean_object* v_00_u03c3_3077_, lean_object* v_inst_3078_, lean_object* v_t_3079_, lean_object* v_f_3080_, lean_object* v_init_3081_){
_start:
{
lean_object* v___x_3082_; 
v___x_3082_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3078_, v_t_3079_, v_f_3080_, v_init_3081_);
return v___x_3082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3083_, lean_object* v_f_3084_, lean_object* v_s_3085_, lean_object* v_n_3086_, lean_object* v_v_3087_){
_start:
{
lean_object* v___x_3088_; lean_object* v___x_3089_; 
v___x_3088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3088_, 0, v_v_3087_);
lean_ctor_set(v___x_3088_, 1, v_modIdx_3083_);
v___x_3089_ = lean_apply_3(v_f_3084_, v_s_3085_, v_n_3086_, v___x_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3090_, lean_object* v_t_3091_, lean_object* v_f_3092_, lean_object* v_init_3093_){
_start:
{
switch(lean_obj_tag(v_t_3091_))
{
case 0:
{
lean_object* v_modIdx_3094_; lean_object* v_tree_3095_; lean_object* v___f_3096_; lean_object* v___x_3097_; 
v_modIdx_3094_ = lean_ctor_get(v_t_3091_, 0);
lean_inc(v_modIdx_3094_);
v_tree_3095_ = lean_ctor_get(v_t_3091_, 1);
lean_inc_ref(v_tree_3095_);
lean_dec_ref_known(v_t_3091_, 2);
v___f_3096_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3096_, 0, v_modIdx_3094_);
lean_closure_set(v___f_3096_, 1, v_f_3092_);
v___x_3097_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3090_, v_tree_3095_, v___f_3096_, v_init_3093_);
return v___x_3097_;
}
case 1:
{
lean_object* v_toApplicative_3098_; lean_object* v_toBind_3099_; lean_object* v_key_3100_; lean_object* v_entry_x3f_3101_; lean_object* v_children_3102_; lean_object* v___f_3103_; lean_object* v___f_3104_; 
v_toApplicative_3098_ = lean_ctor_get(v_inst_3090_, 0);
lean_inc_ref_n(v_toApplicative_3098_, 2);
v_toBind_3099_ = lean_ctor_get(v_inst_3090_, 1);
v_key_3100_ = lean_ctor_get(v_t_3091_, 0);
lean_inc(v_key_3100_);
v_entry_x3f_3101_ = lean_ctor_get(v_t_3091_, 1);
lean_inc(v_entry_x3f_3101_);
v_children_3102_ = lean_ctor_get(v_t_3091_, 2);
lean_inc_ref_n(v_children_3102_, 2);
lean_dec_ref_known(v_t_3091_, 3);
lean_inc(v_f_3092_);
lean_inc_ref_n(v_inst_3090_, 2);
v___f_3103_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3103_, 0, v_inst_3090_);
lean_closure_set(v___f_3103_, 1, v_f_3092_);
lean_inc_ref(v___f_3103_);
v___f_3104_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3104_, 0, v_toApplicative_3098_);
lean_closure_set(v___f_3104_, 1, v_children_3102_);
lean_closure_set(v___f_3104_, 2, v_inst_3090_);
lean_closure_set(v___f_3104_, 3, v___f_3103_);
if (lean_obj_tag(v_entry_x3f_3101_) == 1)
{
lean_object* v_val_3105_; lean_object* v___f_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; 
lean_inc(v_toBind_3099_);
lean_dec_ref(v___f_3103_);
lean_dec_ref(v_children_3102_);
lean_dec_ref(v_toApplicative_3098_);
lean_dec_ref(v_inst_3090_);
v_val_3105_ = lean_ctor_get(v_entry_x3f_3101_, 0);
lean_inc(v_val_3105_);
lean_dec_ref_known(v_entry_x3f_3101_, 1);
v___f_3106_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3106_, 0, v___f_3104_);
v___x_3107_ = lean_apply_3(v_f_3092_, v_init_3093_, v_key_3100_, v_val_3105_);
v___x_3108_ = lean_apply_4(v_toBind_3099_, lean_box(0), lean_box(0), v___x_3107_, v___f_3106_);
return v___x_3108_;
}
else
{
lean_object* v___x_3109_; lean_object* v___x_3110_; 
lean_dec_ref(v___f_3104_);
lean_dec(v_entry_x3f_3101_);
lean_dec(v_key_3100_);
lean_dec(v_f_3092_);
v___x_3109_ = lean_box(0);
v___x_3110_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3098_, v_children_3102_, v_inst_3090_, v___f_3103_, v___x_3109_, v_init_3093_);
return v___x_3110_;
}
}
default: 
{
lean_object* v_toApplicative_3111_; lean_object* v_toBind_3112_; lean_object* v_key_3113_; lean_object* v_entry_x3f_3114_; lean_object* v_children_3115_; lean_object* v___f_3116_; lean_object* v___f_3117_; 
v_toApplicative_3111_ = lean_ctor_get(v_inst_3090_, 0);
lean_inc_ref_n(v_toApplicative_3111_, 2);
v_toBind_3112_ = lean_ctor_get(v_inst_3090_, 1);
v_key_3113_ = lean_ctor_get(v_t_3091_, 0);
lean_inc(v_key_3113_);
v_entry_x3f_3114_ = lean_ctor_get(v_t_3091_, 1);
lean_inc(v_entry_x3f_3114_);
v_children_3115_ = lean_ctor_get(v_t_3091_, 2);
lean_inc_ref_n(v_children_3115_, 2);
lean_dec_ref_known(v_t_3091_, 3);
lean_inc(v_f_3092_);
lean_inc_ref_n(v_inst_3090_, 2);
v___f_3116_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3116_, 0, v_inst_3090_);
lean_closure_set(v___f_3116_, 1, v_f_3092_);
lean_inc_ref(v___f_3116_);
v___f_3117_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3117_, 0, v_toApplicative_3111_);
lean_closure_set(v___f_3117_, 1, v_children_3115_);
lean_closure_set(v___f_3117_, 2, v_inst_3090_);
lean_closure_set(v___f_3117_, 3, v___f_3116_);
if (lean_obj_tag(v_entry_x3f_3114_) == 1)
{
lean_object* v_val_3118_; lean_object* v___f_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; 
lean_inc(v_toBind_3112_);
lean_dec_ref(v___f_3116_);
lean_dec_ref(v_children_3115_);
lean_dec_ref(v_toApplicative_3111_);
lean_dec_ref(v_inst_3090_);
v_val_3118_ = lean_ctor_get(v_entry_x3f_3114_, 0);
lean_inc(v_val_3118_);
lean_dec_ref_known(v_entry_x3f_3114_, 1);
v___f_3119_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3119_, 0, v___f_3117_);
v___x_3120_ = lean_apply_3(v_f_3092_, v_init_3093_, v_key_3113_, v_val_3118_);
v___x_3121_ = lean_apply_4(v_toBind_3112_, lean_box(0), lean_box(0), v___x_3120_, v___f_3119_);
return v___x_3121_;
}
else
{
lean_object* v___x_3122_; lean_object* v___x_3123_; 
lean_dec_ref(v___f_3117_);
lean_dec(v_entry_x3f_3114_);
lean_dec(v_key_3113_);
lean_dec(v_f_3092_);
v___x_3122_ = lean_box(0);
v___x_3123_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3111_, v_children_3115_, v_inst_3090_, v___f_3116_, v___x_3122_, v_init_3093_);
lean_dec_ref(v_children_3115_);
return v___x_3123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3124_, lean_object* v_f_3125_, lean_object* v_s_3126_, lean_object* v_c_3127_){
_start:
{
lean_object* v___x_3128_; 
v___x_3128_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3124_, v_c_3127_, v_f_3125_, v_s_3126_);
return v___x_3128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3129_, lean_object* v_00_u03b1_3130_, lean_object* v_00_u03c3_3131_, lean_object* v_inst_3132_, lean_object* v_t_3133_, lean_object* v_f_3134_, lean_object* v_init_3135_){
_start:
{
lean_object* v___x_3136_; 
v___x_3136_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3132_, v_t_3133_, v_f_3134_, v_init_3135_);
return v___x_3136_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3137_, lean_object* v_n_3138_, lean_object* v_f_3139_){
_start:
{
lean_object* v_tree_3140_; lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3149_; 
v_tree_3140_ = lean_ctor_get(v_t_3137_, 1);
v_isSharedCheck_3149_ = !lean_is_exclusive(v_t_3137_);
if (v_isSharedCheck_3149_ == 0)
{
lean_object* v_unused_3150_; 
v_unused_3150_ = lean_ctor_get(v_t_3137_, 0);
lean_dec(v_unused_3150_);
v___x_3142_ = v_t_3137_;
v_isShared_3143_ = v_isSharedCheck_3149_;
goto v_resetjp_3141_;
}
else
{
lean_inc(v_tree_3140_);
lean_dec(v_t_3137_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3149_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3147_; 
v___x_3144_ = lean_box(0);
v___x_3145_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3140_, v_n_3138_, v_f_3139_);
if (v_isShared_3143_ == 0)
{
lean_ctor_set(v___x_3142_, 1, v___x_3145_);
lean_ctor_set(v___x_3142_, 0, v___x_3144_);
v___x_3147_ = v___x_3142_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v___x_3144_);
lean_ctor_set(v_reuseFailAlloc_3148_, 1, v___x_3145_);
v___x_3147_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
return v___x_3147_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3151_, lean_object* v_t_3152_, lean_object* v_n_3153_, lean_object* v_f_3154_){
_start:
{
lean_object* v___x_3155_; 
v___x_3155_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3152_, v_n_3153_, v_f_3154_);
return v___x_3155_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3156_, lean_object* v_t_3157_, lean_object* v_f_3158_, lean_object* v_init_3159_){
_start:
{
lean_object* v_tree_3160_; lean_object* v___x_3161_; 
v_tree_3160_ = lean_ctor_get(v_t_3157_, 1);
lean_inc_ref(v_tree_3160_);
lean_dec_ref(v_t_3157_);
v___x_3161_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3156_, v_tree_3160_, v_f_3158_, v_init_3159_);
return v___x_3161_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3162_, lean_object* v_00_u03b1_3163_, lean_object* v_00_u03c3_3164_, lean_object* v_inst_3165_, lean_object* v_t_3166_, lean_object* v_f_3167_, lean_object* v_init_3168_){
_start:
{
lean_object* v___x_3169_; 
v___x_3169_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3165_, v_t_3166_, v_f_3167_, v_init_3168_);
return v___x_3169_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3170_, lean_object* v_f_3171_, lean_object* v_init_3172_){
_start:
{
switch(lean_obj_tag(v_t_3170_))
{
case 0:
{
lean_object* v_key_3173_; lean_object* v_val_3174_; lean_object* v___x_3175_; 
v_key_3173_ = lean_ctor_get(v_t_3170_, 0);
lean_inc(v_key_3173_);
v_val_3174_ = lean_ctor_get(v_t_3170_, 1);
lean_inc(v_val_3174_);
lean_dec_ref_known(v_t_3170_, 2);
v___x_3175_ = lean_apply_3(v_f_3171_, v_init_3172_, v_key_3173_, v_val_3174_);
return v___x_3175_;
}
case 1:
{
lean_object* v_children_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; uint8_t v___x_3179_; 
v_children_3176_ = lean_ctor_get(v_t_3170_, 1);
lean_inc_ref(v_children_3176_);
lean_dec_ref_known(v_t_3170_, 2);
v___x_3177_ = lean_unsigned_to_nat(0u);
v___x_3178_ = lean_array_get_size(v_children_3176_);
v___x_3179_ = lean_nat_dec_lt(v___x_3177_, v___x_3178_);
if (v___x_3179_ == 0)
{
lean_dec_ref(v_children_3176_);
lean_dec(v_f_3171_);
return v_init_3172_;
}
else
{
size_t v___x_3180_; size_t v___x_3181_; lean_object* v___x_3182_; 
v___x_3180_ = ((size_t)0ULL);
v___x_3181_ = lean_usize_of_nat(v___x_3178_);
v___x_3182_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3171_, v_children_3176_, v___x_3180_, v___x_3181_, v_init_3172_);
lean_dec_ref(v_children_3176_);
return v___x_3182_;
}
}
default: 
{
lean_object* v_key_3183_; lean_object* v_val_3184_; lean_object* v_children_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; uint8_t v___x_3189_; 
v_key_3183_ = lean_ctor_get(v_t_3170_, 0);
lean_inc(v_key_3183_);
v_val_3184_ = lean_ctor_get(v_t_3170_, 1);
lean_inc(v_val_3184_);
v_children_3185_ = lean_ctor_get(v_t_3170_, 2);
lean_inc_ref(v_children_3185_);
lean_dec_ref_known(v_t_3170_, 3);
lean_inc(v_f_3171_);
v___x_3186_ = lean_apply_3(v_f_3171_, v_init_3172_, v_key_3183_, v_val_3184_);
v___x_3187_ = lean_unsigned_to_nat(0u);
v___x_3188_ = lean_array_get_size(v_children_3185_);
v___x_3189_ = lean_nat_dec_lt(v___x_3187_, v___x_3188_);
if (v___x_3189_ == 0)
{
lean_dec_ref(v_children_3185_);
lean_dec(v_f_3171_);
return v___x_3186_;
}
else
{
size_t v___x_3190_; size_t v___x_3191_; lean_object* v___x_3192_; 
v___x_3190_ = ((size_t)0ULL);
v___x_3191_ = lean_usize_of_nat(v___x_3188_);
v___x_3192_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3171_, v_children_3185_, v___x_3190_, v___x_3191_, v___x_3186_);
lean_dec_ref(v_children_3185_);
return v___x_3192_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3193_, lean_object* v_as_3194_, size_t v_i_3195_, size_t v_stop_3196_, lean_object* v_b_3197_){
_start:
{
uint8_t v___x_3198_; 
v___x_3198_ = lean_usize_dec_eq(v_i_3195_, v_stop_3196_);
if (v___x_3198_ == 0)
{
lean_object* v___x_3199_; lean_object* v___x_3200_; size_t v___x_3201_; size_t v___x_3202_; 
v___x_3199_ = lean_array_uget_borrowed(v_as_3194_, v_i_3195_);
lean_inc(v_f_3193_);
lean_inc(v___x_3199_);
v___x_3200_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3199_, v_f_3193_, v_b_3197_);
v___x_3201_ = ((size_t)1ULL);
v___x_3202_ = lean_usize_add(v_i_3195_, v___x_3201_);
v_i_3195_ = v___x_3202_;
v_b_3197_ = v___x_3200_;
goto _start;
}
else
{
lean_dec(v_f_3193_);
return v_b_3197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3204_, lean_object* v_as_3205_, lean_object* v_i_3206_, lean_object* v_stop_3207_, lean_object* v_b_3208_){
_start:
{
size_t v_i_boxed_3209_; size_t v_stop_boxed_3210_; lean_object* v_res_3211_; 
v_i_boxed_3209_ = lean_unbox_usize(v_i_3206_);
lean_dec(v_i_3206_);
v_stop_boxed_3210_ = lean_unbox_usize(v_stop_3207_);
lean_dec(v_stop_3207_);
v_res_3211_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3204_, v_as_3205_, v_i_boxed_3209_, v_stop_boxed_3210_, v_b_3208_);
lean_dec_ref(v_as_3205_);
return v_res_3211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3212_, lean_object* v_f_3213_, lean_object* v_init_3214_){
_start:
{
switch(lean_obj_tag(v_t_3212_))
{
case 0:
{
lean_object* v_tree_3215_; lean_object* v___x_3216_; 
v_tree_3215_ = lean_ctor_get(v_t_3212_, 1);
lean_inc_ref(v_tree_3215_);
lean_dec_ref_known(v_t_3212_, 2);
v___x_3216_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3215_, v_f_3213_, v_init_3214_);
return v___x_3216_;
}
case 1:
{
lean_object* v_key_3217_; lean_object* v_entry_x3f_3218_; lean_object* v_children_3219_; lean_object* v_s_3221_; 
v_key_3217_ = lean_ctor_get(v_t_3212_, 0);
lean_inc(v_key_3217_);
v_entry_x3f_3218_ = lean_ctor_get(v_t_3212_, 1);
lean_inc(v_entry_x3f_3218_);
v_children_3219_ = lean_ctor_get(v_t_3212_, 2);
lean_inc_ref(v_children_3219_);
lean_dec_ref_known(v_t_3212_, 3);
if (lean_obj_tag(v_entry_x3f_3218_) == 1)
{
lean_object* v_val_3228_; lean_object* v_fst_3229_; lean_object* v___x_3230_; 
v_val_3228_ = lean_ctor_get(v_entry_x3f_3218_, 0);
lean_inc(v_val_3228_);
lean_dec_ref_known(v_entry_x3f_3218_, 1);
v_fst_3229_ = lean_ctor_get(v_val_3228_, 0);
lean_inc(v_fst_3229_);
lean_dec(v_val_3228_);
lean_inc(v_f_3213_);
v___x_3230_ = lean_apply_3(v_f_3213_, v_init_3214_, v_key_3217_, v_fst_3229_);
v_s_3221_ = v___x_3230_;
goto v___jp_3220_;
}
else
{
lean_dec(v_entry_x3f_3218_);
lean_dec(v_key_3217_);
v_s_3221_ = v_init_3214_;
goto v___jp_3220_;
}
v___jp_3220_:
{
lean_object* v___x_3222_; lean_object* v___x_3223_; uint8_t v___x_3224_; 
v___x_3222_ = lean_unsigned_to_nat(0u);
v___x_3223_ = lean_array_get_size(v_children_3219_);
v___x_3224_ = lean_nat_dec_lt(v___x_3222_, v___x_3223_);
if (v___x_3224_ == 0)
{
lean_dec_ref(v_children_3219_);
lean_dec(v_f_3213_);
return v_s_3221_;
}
else
{
size_t v___x_3225_; size_t v___x_3226_; lean_object* v___x_3227_; 
v___x_3225_ = ((size_t)0ULL);
v___x_3226_ = lean_usize_of_nat(v___x_3223_);
v___x_3227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3213_, v_children_3219_, v___x_3225_, v___x_3226_, v_s_3221_);
lean_dec_ref(v_children_3219_);
return v___x_3227_;
}
}
}
default: 
{
lean_object* v_key_3231_; lean_object* v_entry_x3f_3232_; lean_object* v_children_3233_; lean_object* v_s_3235_; 
v_key_3231_ = lean_ctor_get(v_t_3212_, 0);
lean_inc(v_key_3231_);
v_entry_x3f_3232_ = lean_ctor_get(v_t_3212_, 1);
lean_inc(v_entry_x3f_3232_);
v_children_3233_ = lean_ctor_get(v_t_3212_, 2);
lean_inc_ref(v_children_3233_);
lean_dec_ref_known(v_t_3212_, 3);
if (lean_obj_tag(v_entry_x3f_3232_) == 1)
{
lean_object* v_val_3243_; lean_object* v_fst_3244_; lean_object* v___x_3245_; 
v_val_3243_ = lean_ctor_get(v_entry_x3f_3232_, 0);
lean_inc(v_val_3243_);
lean_dec_ref_known(v_entry_x3f_3232_, 1);
v_fst_3244_ = lean_ctor_get(v_val_3243_, 0);
lean_inc(v_fst_3244_);
lean_dec(v_val_3243_);
lean_inc(v_f_3213_);
v___x_3245_ = lean_apply_3(v_f_3213_, v_init_3214_, v_key_3231_, v_fst_3244_);
v_s_3235_ = v___x_3245_;
goto v___jp_3234_;
}
else
{
lean_dec(v_entry_x3f_3232_);
lean_dec(v_key_3231_);
v_s_3235_ = v_init_3214_;
goto v___jp_3234_;
}
v___jp_3234_:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; uint8_t v___x_3239_; 
v___x_3236_ = lean_thunk_get_own(v_children_3233_);
lean_dec_ref(v_children_3233_);
v___x_3237_ = lean_unsigned_to_nat(0u);
v___x_3238_ = lean_array_get_size(v___x_3236_);
v___x_3239_ = lean_nat_dec_lt(v___x_3237_, v___x_3238_);
if (v___x_3239_ == 0)
{
lean_dec(v___x_3236_);
lean_dec(v_f_3213_);
return v_s_3235_;
}
else
{
size_t v___x_3240_; size_t v___x_3241_; lean_object* v___x_3242_; 
v___x_3240_ = ((size_t)0ULL);
v___x_3241_ = lean_usize_of_nat(v___x_3238_);
v___x_3242_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3213_, v___x_3236_, v___x_3240_, v___x_3241_, v_s_3235_);
lean_dec(v___x_3236_);
return v___x_3242_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3246_, lean_object* v_as_3247_, size_t v_i_3248_, size_t v_stop_3249_, lean_object* v_b_3250_){
_start:
{
uint8_t v___x_3251_; 
v___x_3251_ = lean_usize_dec_eq(v_i_3248_, v_stop_3249_);
if (v___x_3251_ == 0)
{
lean_object* v___x_3252_; lean_object* v___x_3253_; size_t v___x_3254_; size_t v___x_3255_; 
v___x_3252_ = lean_array_uget_borrowed(v_as_3247_, v_i_3248_);
lean_inc(v_f_3246_);
lean_inc(v___x_3252_);
v___x_3253_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3252_, v_f_3246_, v_b_3250_);
v___x_3254_ = ((size_t)1ULL);
v___x_3255_ = lean_usize_add(v_i_3248_, v___x_3254_);
v_i_3248_ = v___x_3255_;
v_b_3250_ = v___x_3253_;
goto _start;
}
else
{
lean_dec(v_f_3246_);
return v_b_3250_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3257_, lean_object* v_as_3258_, lean_object* v_i_3259_, lean_object* v_stop_3260_, lean_object* v_b_3261_){
_start:
{
size_t v_i_boxed_3262_; size_t v_stop_boxed_3263_; lean_object* v_res_3264_; 
v_i_boxed_3262_ = lean_unbox_usize(v_i_3259_);
lean_dec(v_i_3259_);
v_stop_boxed_3263_ = lean_unbox_usize(v_stop_3260_);
lean_dec(v_stop_3260_);
v_res_3264_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3257_, v_as_3258_, v_i_boxed_3262_, v_stop_boxed_3263_, v_b_3261_);
lean_dec_ref(v_as_3258_);
return v_res_3264_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3265_, lean_object* v_f_3266_, lean_object* v_init_3267_){
_start:
{
lean_object* v_tree_3268_; lean_object* v___x_3269_; 
v_tree_3268_ = lean_ctor_get(v_t_3265_, 1);
lean_inc_ref(v_tree_3268_);
lean_dec_ref(v_t_3265_);
v___x_3269_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3268_, v_f_3266_, v_init_3267_);
return v___x_3269_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3270_, lean_object* v_f_3271_, lean_object* v_init_3272_){
_start:
{
lean_object* v___x_3273_; 
v___x_3273_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3270_, v_f_3271_, v_init_3272_);
return v___x_3273_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3274_, lean_object* v_00_u03c3_3275_, lean_object* v_t_3276_, lean_object* v_f_3277_, lean_object* v_init_3278_){
_start:
{
lean_object* v___x_3279_; 
v___x_3279_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3276_, v_f_3277_, v_init_3278_);
return v___x_3279_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3280_, lean_object* v_00_u03c3_3281_, lean_object* v_t_3282_, lean_object* v_f_3283_, lean_object* v_init_3284_){
_start:
{
lean_object* v___x_3285_; 
v___x_3285_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3282_, v_f_3283_, v_init_3284_);
return v___x_3285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3286_, lean_object* v_00_u03c3_3287_, lean_object* v_t_3288_, lean_object* v_f_3289_, lean_object* v_init_3290_){
_start:
{
lean_object* v___x_3291_; 
v___x_3291_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3288_, v_f_3289_, v_init_3290_);
return v___x_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3292_, lean_object* v_00_u03c3_3293_, lean_object* v_t_3294_, lean_object* v_f_3295_, lean_object* v_init_3296_){
_start:
{
lean_object* v___x_3297_; 
v___x_3297_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3294_, v_f_3295_, v_init_3296_);
return v___x_3297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3298_, lean_object* v_00_u03c3_3299_, lean_object* v_f_3300_, lean_object* v_as_3301_, size_t v_i_3302_, size_t v_stop_3303_, lean_object* v_b_3304_){
_start:
{
lean_object* v___x_3305_; 
v___x_3305_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3300_, v_as_3301_, v_i_3302_, v_stop_3303_, v_b_3304_);
return v___x_3305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3306_, lean_object* v_00_u03c3_3307_, lean_object* v_f_3308_, lean_object* v_as_3309_, lean_object* v_i_3310_, lean_object* v_stop_3311_, lean_object* v_b_3312_){
_start:
{
size_t v_i_boxed_3313_; size_t v_stop_boxed_3314_; lean_object* v_res_3315_; 
v_i_boxed_3313_ = lean_unbox_usize(v_i_3310_);
lean_dec(v_i_3310_);
v_stop_boxed_3314_ = lean_unbox_usize(v_stop_3311_);
lean_dec(v_stop_3311_);
v_res_3315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3306_, v_00_u03c3_3307_, v_f_3308_, v_as_3309_, v_i_boxed_3313_, v_stop_boxed_3314_, v_b_3312_);
lean_dec_ref(v_as_3309_);
return v_res_3315_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3316_, lean_object* v_00_u03c3_3317_, lean_object* v_f_3318_, lean_object* v_as_3319_, size_t v_i_3320_, size_t v_stop_3321_, lean_object* v_b_3322_){
_start:
{
lean_object* v___x_3323_; 
v___x_3323_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3318_, v_as_3319_, v_i_3320_, v_stop_3321_, v_b_3322_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3324_, lean_object* v_00_u03c3_3325_, lean_object* v_f_3326_, lean_object* v_as_3327_, lean_object* v_i_3328_, lean_object* v_stop_3329_, lean_object* v_b_3330_){
_start:
{
size_t v_i_boxed_3331_; size_t v_stop_boxed_3332_; lean_object* v_res_3333_; 
v_i_boxed_3331_ = lean_unbox_usize(v_i_3328_);
lean_dec(v_i_3328_);
v_stop_boxed_3332_ = lean_unbox_usize(v_stop_3329_);
lean_dec(v_stop_3329_);
v_res_3333_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3324_, v_00_u03c3_3325_, v_f_3326_, v_as_3327_, v_i_boxed_3331_, v_stop_boxed_3332_, v_b_3330_);
lean_dec_ref(v_as_3327_);
return v_res_3333_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3334_, lean_object* v_t_3335_, lean_object* v_f_3336_, lean_object* v_init_3337_){
_start:
{
lean_object* v_tree_3338_; lean_object* v___x_3339_; 
v_tree_3338_ = lean_ctor_get(v_t_3335_, 1);
lean_inc_ref(v_tree_3338_);
lean_dec_ref(v_t_3335_);
v___x_3339_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3334_, v_tree_3338_, v_f_3336_, v_init_3337_);
return v___x_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3340_, lean_object* v_00_u03b1_3341_, lean_object* v_00_u03c3_3342_, lean_object* v_inst_3343_, lean_object* v_t_3344_, lean_object* v_f_3345_, lean_object* v_init_3346_){
_start:
{
lean_object* v___x_3347_; 
v___x_3347_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3343_, v_t_3344_, v_f_3345_, v_init_3346_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3348_, lean_object* v_x_3349_, lean_object* v_n_3350_, lean_object* v_v_3351_){
_start:
{
lean_object* v___x_3352_; 
v___x_3352_ = lean_apply_2(v_f_3348_, v_n_3350_, v_v_3351_);
return v___x_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3353_, lean_object* v_t_3354_, lean_object* v_f_3355_){
_start:
{
lean_object* v___f_3356_; lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___f_3356_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3356_, 0, v_f_3355_);
v___x_3357_ = lean_box(0);
v___x_3358_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3353_, v_t_3354_, v___f_3356_, v___x_3357_);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3359_, lean_object* v_00_u03b1_3360_, lean_object* v_inst_3361_, lean_object* v_t_3362_, lean_object* v_f_3363_){
_start:
{
lean_object* v___x_3364_; 
v___x_3364_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3361_, v_t_3362_, v_f_3363_);
return v___x_3364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3365_, lean_object* v_x_3366_, lean_object* v_x_3367_){
_start:
{
lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3368_ = lean_unsigned_to_nat(1u);
v___x_3369_ = lean_nat_add(v_n_3365_, v___x_3368_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3370_, lean_object* v_x_3371_, lean_object* v_x_3372_){
_start:
{
lean_object* v_res_3373_; 
v_res_3373_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3370_, v_x_3371_, v_x_3372_);
lean_dec(v_x_3372_);
lean_dec(v_x_3371_);
lean_dec(v_n_3370_);
return v_res_3373_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3374_, lean_object* v_x_3375_, lean_object* v_x_3376_){
_start:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
v___x_3377_ = lean_unsigned_to_nat(1u);
v___x_3378_ = lean_nat_add(v_n_3374_, v___x_3377_);
return v___x_3378_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3379_, lean_object* v_x_3380_, lean_object* v_x_3381_){
_start:
{
lean_object* v_res_3382_; 
v_res_3382_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3379_, v_x_3380_, v_x_3381_);
lean_dec(v_x_3381_);
lean_dec(v_x_3380_);
lean_dec(v_n_3379_);
return v_res_3382_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3383_, lean_object* v_init_3384_){
_start:
{
switch(lean_obj_tag(v_t_3383_))
{
case 0:
{
lean_object* v_key_3385_; lean_object* v_val_3386_; lean_object* v___x_3387_; 
v_key_3385_ = lean_ctor_get(v_t_3383_, 0);
v_val_3386_ = lean_ctor_get(v_t_3383_, 1);
v___x_3387_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3384_, v_key_3385_, v_val_3386_);
lean_dec(v_init_3384_);
return v___x_3387_;
}
case 1:
{
lean_object* v_children_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; uint8_t v___x_3391_; 
v_children_3388_ = lean_ctor_get(v_t_3383_, 1);
v___x_3389_ = lean_unsigned_to_nat(0u);
v___x_3390_ = lean_array_get_size(v_children_3388_);
v___x_3391_ = lean_nat_dec_lt(v___x_3389_, v___x_3390_);
if (v___x_3391_ == 0)
{
return v_init_3384_;
}
else
{
size_t v___x_3392_; size_t v___x_3393_; lean_object* v___x_3394_; 
v___x_3392_ = ((size_t)0ULL);
v___x_3393_ = lean_usize_of_nat(v___x_3390_);
v___x_3394_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3388_, v___x_3392_, v___x_3393_, v_init_3384_);
return v___x_3394_;
}
}
default: 
{
lean_object* v_key_3395_; lean_object* v_val_3396_; lean_object* v_children_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; uint8_t v___x_3401_; 
v_key_3395_ = lean_ctor_get(v_t_3383_, 0);
v_val_3396_ = lean_ctor_get(v_t_3383_, 1);
v_children_3397_ = lean_ctor_get(v_t_3383_, 2);
v___x_3398_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3384_, v_key_3395_, v_val_3396_);
lean_dec(v_init_3384_);
v___x_3399_ = lean_unsigned_to_nat(0u);
v___x_3400_ = lean_array_get_size(v_children_3397_);
v___x_3401_ = lean_nat_dec_lt(v___x_3399_, v___x_3400_);
if (v___x_3401_ == 0)
{
return v___x_3398_;
}
else
{
size_t v___x_3402_; size_t v___x_3403_; lean_object* v___x_3404_; 
v___x_3402_ = ((size_t)0ULL);
v___x_3403_ = lean_usize_of_nat(v___x_3400_);
v___x_3404_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3397_, v___x_3402_, v___x_3403_, v___x_3398_);
return v___x_3404_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3405_, size_t v_i_3406_, size_t v_stop_3407_, lean_object* v_b_3408_){
_start:
{
uint8_t v___x_3409_; 
v___x_3409_ = lean_usize_dec_eq(v_i_3406_, v_stop_3407_);
if (v___x_3409_ == 0)
{
lean_object* v___x_3410_; lean_object* v___x_3411_; size_t v___x_3412_; size_t v___x_3413_; 
v___x_3410_ = lean_array_uget_borrowed(v_as_3405_, v_i_3406_);
v___x_3411_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3410_, v_b_3408_);
v___x_3412_ = ((size_t)1ULL);
v___x_3413_ = lean_usize_add(v_i_3406_, v___x_3412_);
v_i_3406_ = v___x_3413_;
v_b_3408_ = v___x_3411_;
goto _start;
}
else
{
return v_b_3408_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3415_, lean_object* v_i_3416_, lean_object* v_stop_3417_, lean_object* v_b_3418_){
_start:
{
size_t v_i_boxed_3419_; size_t v_stop_boxed_3420_; lean_object* v_res_3421_; 
v_i_boxed_3419_ = lean_unbox_usize(v_i_3416_);
lean_dec(v_i_3416_);
v_stop_boxed_3420_ = lean_unbox_usize(v_stop_3417_);
lean_dec(v_stop_3417_);
v_res_3421_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3415_, v_i_boxed_3419_, v_stop_boxed_3420_, v_b_3418_);
lean_dec_ref(v_as_3415_);
return v_res_3421_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3422_, lean_object* v_init_3423_){
_start:
{
lean_object* v_res_3424_; 
v_res_3424_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3422_, v_init_3423_);
lean_dec_ref(v_t_3422_);
return v_res_3424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3425_, lean_object* v_init_3426_){
_start:
{
switch(lean_obj_tag(v_t_3425_))
{
case 0:
{
lean_object* v_tree_3427_; lean_object* v___x_3428_; 
v_tree_3427_ = lean_ctor_get(v_t_3425_, 1);
v___x_3428_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3427_, v_init_3426_);
return v___x_3428_;
}
case 1:
{
lean_object* v_key_3429_; lean_object* v_entry_x3f_3430_; lean_object* v_children_3431_; lean_object* v_s_3433_; 
v_key_3429_ = lean_ctor_get(v_t_3425_, 0);
v_entry_x3f_3430_ = lean_ctor_get(v_t_3425_, 1);
v_children_3431_ = lean_ctor_get(v_t_3425_, 2);
if (lean_obj_tag(v_entry_x3f_3430_) == 1)
{
lean_object* v_val_3440_; lean_object* v_fst_3441_; lean_object* v___x_3442_; 
v_val_3440_ = lean_ctor_get(v_entry_x3f_3430_, 0);
v_fst_3441_ = lean_ctor_get(v_val_3440_, 0);
v___x_3442_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3426_, v_key_3429_, v_fst_3441_);
lean_dec(v_init_3426_);
v_s_3433_ = v___x_3442_;
goto v___jp_3432_;
}
else
{
v_s_3433_ = v_init_3426_;
goto v___jp_3432_;
}
v___jp_3432_:
{
lean_object* v___x_3434_; lean_object* v___x_3435_; uint8_t v___x_3436_; 
v___x_3434_ = lean_unsigned_to_nat(0u);
v___x_3435_ = lean_array_get_size(v_children_3431_);
v___x_3436_ = lean_nat_dec_lt(v___x_3434_, v___x_3435_);
if (v___x_3436_ == 0)
{
return v_s_3433_;
}
else
{
size_t v___x_3437_; size_t v___x_3438_; lean_object* v___x_3439_; 
v___x_3437_ = ((size_t)0ULL);
v___x_3438_ = lean_usize_of_nat(v___x_3435_);
v___x_3439_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3431_, v___x_3437_, v___x_3438_, v_s_3433_);
return v___x_3439_;
}
}
}
default: 
{
lean_object* v_key_3443_; lean_object* v_entry_x3f_3444_; lean_object* v_children_3445_; lean_object* v_s_3447_; 
v_key_3443_ = lean_ctor_get(v_t_3425_, 0);
v_entry_x3f_3444_ = lean_ctor_get(v_t_3425_, 1);
v_children_3445_ = lean_ctor_get(v_t_3425_, 2);
if (lean_obj_tag(v_entry_x3f_3444_) == 1)
{
lean_object* v_val_3455_; lean_object* v_fst_3456_; lean_object* v___x_3457_; 
v_val_3455_ = lean_ctor_get(v_entry_x3f_3444_, 0);
v_fst_3456_ = lean_ctor_get(v_val_3455_, 0);
v___x_3457_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3426_, v_key_3443_, v_fst_3456_);
lean_dec(v_init_3426_);
v_s_3447_ = v___x_3457_;
goto v___jp_3446_;
}
else
{
v_s_3447_ = v_init_3426_;
goto v___jp_3446_;
}
v___jp_3446_:
{
lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; uint8_t v___x_3451_; 
v___x_3448_ = lean_thunk_get_own(v_children_3445_);
v___x_3449_ = lean_unsigned_to_nat(0u);
v___x_3450_ = lean_array_get_size(v___x_3448_);
v___x_3451_ = lean_nat_dec_lt(v___x_3449_, v___x_3450_);
if (v___x_3451_ == 0)
{
lean_dec(v___x_3448_);
return v_s_3447_;
}
else
{
size_t v___x_3452_; size_t v___x_3453_; lean_object* v___x_3454_; 
v___x_3452_ = ((size_t)0ULL);
v___x_3453_ = lean_usize_of_nat(v___x_3450_);
v___x_3454_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3448_, v___x_3452_, v___x_3453_, v_s_3447_);
lean_dec(v___x_3448_);
return v___x_3454_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3458_, size_t v_i_3459_, size_t v_stop_3460_, lean_object* v_b_3461_){
_start:
{
uint8_t v___x_3462_; 
v___x_3462_ = lean_usize_dec_eq(v_i_3459_, v_stop_3460_);
if (v___x_3462_ == 0)
{
lean_object* v___x_3463_; lean_object* v___x_3464_; size_t v___x_3465_; size_t v___x_3466_; 
v___x_3463_ = lean_array_uget_borrowed(v_as_3458_, v_i_3459_);
v___x_3464_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3463_, v_b_3461_);
v___x_3465_ = ((size_t)1ULL);
v___x_3466_ = lean_usize_add(v_i_3459_, v___x_3465_);
v_i_3459_ = v___x_3466_;
v_b_3461_ = v___x_3464_;
goto _start;
}
else
{
return v_b_3461_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3468_, lean_object* v_i_3469_, lean_object* v_stop_3470_, lean_object* v_b_3471_){
_start:
{
size_t v_i_boxed_3472_; size_t v_stop_boxed_3473_; lean_object* v_res_3474_; 
v_i_boxed_3472_ = lean_unbox_usize(v_i_3469_);
lean_dec(v_i_3469_);
v_stop_boxed_3473_ = lean_unbox_usize(v_stop_3470_);
lean_dec(v_stop_3470_);
v_res_3474_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3468_, v_i_boxed_3472_, v_stop_boxed_3473_, v_b_3471_);
lean_dec_ref(v_as_3468_);
return v_res_3474_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3475_, lean_object* v_init_3476_){
_start:
{
lean_object* v_res_3477_; 
v_res_3477_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3475_, v_init_3476_);
lean_dec_ref(v_t_3475_);
return v_res_3477_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3478_, lean_object* v_init_3479_){
_start:
{
lean_object* v_tree_3480_; lean_object* v___x_3481_; 
v_tree_3480_ = lean_ctor_get(v_t_3478_, 1);
v___x_3481_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3480_, v_init_3479_);
return v___x_3481_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3482_, lean_object* v_init_3483_){
_start:
{
lean_object* v_res_3484_; 
v_res_3484_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3482_, v_init_3483_);
lean_dec_ref(v_t_3482_);
return v_res_3484_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3485_){
_start:
{
lean_object* v___x_3486_; lean_object* v___x_3487_; 
v___x_3486_ = lean_unsigned_to_nat(0u);
v___x_3487_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3485_, v___x_3486_);
return v___x_3487_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3488_){
_start:
{
lean_object* v_res_3489_; 
v_res_3489_ = l_Lean_ImportedConsts_size___redArg(v_t_3488_);
lean_dec_ref(v_t_3488_);
return v_res_3489_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3490_, lean_object* v_t_3491_){
_start:
{
lean_object* v___x_3492_; 
v___x_3492_ = l_Lean_ImportedConsts_size___redArg(v_t_3491_);
return v___x_3492_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3493_, lean_object* v_t_3494_){
_start:
{
lean_object* v_res_3495_; 
v_res_3495_ = l_Lean_ImportedConsts_size(v_00_u03b1_3493_, v_t_3494_);
lean_dec_ref(v_t_3494_);
return v_res_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3496_, lean_object* v_t_3497_, lean_object* v_init_3498_){
_start:
{
lean_object* v___x_3499_; 
v___x_3499_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3497_, v_init_3498_);
return v___x_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3500_, lean_object* v_t_3501_, lean_object* v_init_3502_){
_start:
{
lean_object* v_res_3503_; 
v_res_3503_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3500_, v_t_3501_, v_init_3502_);
lean_dec_ref(v_t_3501_);
return v_res_3503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3504_, lean_object* v_t_3505_, lean_object* v_init_3506_){
_start:
{
lean_object* v___x_3507_; 
v___x_3507_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3505_, v_init_3506_);
return v___x_3507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3508_, lean_object* v_t_3509_, lean_object* v_init_3510_){
_start:
{
lean_object* v_res_3511_; 
v_res_3511_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3508_, v_t_3509_, v_init_3510_);
lean_dec_ref(v_t_3509_);
return v_res_3511_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3512_, lean_object* v_t_3513_, lean_object* v_init_3514_){
_start:
{
lean_object* v___x_3515_; 
v___x_3515_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3513_, v_init_3514_);
return v___x_3515_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3516_, lean_object* v_t_3517_, lean_object* v_init_3518_){
_start:
{
lean_object* v_res_3519_; 
v_res_3519_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3516_, v_t_3517_, v_init_3518_);
lean_dec_ref(v_t_3517_);
return v_res_3519_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3520_, lean_object* v_as_3521_, size_t v_i_3522_, size_t v_stop_3523_, lean_object* v_b_3524_){
_start:
{
lean_object* v___x_3525_; 
v___x_3525_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3521_, v_i_3522_, v_stop_3523_, v_b_3524_);
return v___x_3525_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3526_, lean_object* v_as_3527_, lean_object* v_i_3528_, lean_object* v_stop_3529_, lean_object* v_b_3530_){
_start:
{
size_t v_i_boxed_3531_; size_t v_stop_boxed_3532_; lean_object* v_res_3533_; 
v_i_boxed_3531_ = lean_unbox_usize(v_i_3528_);
lean_dec(v_i_3528_);
v_stop_boxed_3532_ = lean_unbox_usize(v_stop_3529_);
lean_dec(v_stop_3529_);
v_res_3533_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3526_, v_as_3527_, v_i_boxed_3531_, v_stop_boxed_3532_, v_b_3530_);
lean_dec_ref(v_as_3527_);
return v_res_3533_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3534_, lean_object* v_as_3535_, size_t v_i_3536_, size_t v_stop_3537_, lean_object* v_b_3538_){
_start:
{
lean_object* v___x_3539_; 
v___x_3539_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3535_, v_i_3536_, v_stop_3537_, v_b_3538_);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3540_, lean_object* v_as_3541_, lean_object* v_i_3542_, lean_object* v_stop_3543_, lean_object* v_b_3544_){
_start:
{
size_t v_i_boxed_3545_; size_t v_stop_boxed_3546_; lean_object* v_res_3547_; 
v_i_boxed_3545_ = lean_unbox_usize(v_i_3542_);
lean_dec(v_i_3542_);
v_stop_boxed_3546_ = lean_unbox_usize(v_stop_3543_);
lean_dec(v_stop_3543_);
v_res_3547_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3540_, v_as_3541_, v_i_boxed_3545_, v_stop_boxed_3546_, v_b_3544_);
lean_dec_ref(v_as_3541_);
return v_res_3547_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_3548_, lean_object* v_f_3549_, lean_object* v_init_3550_){
_start:
{
lean_object* v___x_3551_; 
v___x_3551_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3548_, v_f_3549_, v_init_3550_);
return v___x_3551_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_3552_, lean_object* v_00_u03c3_3553_, lean_object* v_t_3554_, lean_object* v_f_3555_, lean_object* v_init_3556_){
_start:
{
lean_object* v___x_3557_; 
v___x_3557_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3554_, v_f_3555_, v_init_3556_);
return v___x_3557_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_3558_, lean_object* v_t_3559_, lean_object* v_f_3560_, lean_object* v_init_3561_){
_start:
{
lean_object* v___x_3562_; 
v___x_3562_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3558_, v_t_3559_, v_f_3560_, v_init_3561_);
return v___x_3562_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_3563_, lean_object* v_00_u03b1_3564_, lean_object* v_00_u03c3_3565_, lean_object* v_inst_3566_, lean_object* v_t_3567_, lean_object* v_f_3568_, lean_object* v_init_3569_){
_start:
{
lean_object* v___x_3570_; 
v___x_3570_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3566_, v_t_3567_, v_f_3568_, v_init_3569_);
return v___x_3570_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_3571_, lean_object* v_n_3572_, lean_object* v_v_3573_){
_start:
{
lean_object* v___x_3574_; lean_object* v___x_3575_; 
v___x_3574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3574_, 0, v_n_3572_);
lean_ctor_set(v___x_3574_, 1, v_v_3573_);
v___x_3575_ = lean_array_push(v_l_3571_, v___x_3574_);
return v___x_3575_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_3576_, lean_object* v_n_3577_, lean_object* v_v_3578_){
_start:
{
lean_object* v___x_3579_; lean_object* v___x_3580_; 
v___x_3579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3579_, 0, v_n_3577_);
lean_ctor_set(v___x_3579_, 1, v_v_3578_);
v___x_3580_ = lean_array_push(v_l_3576_, v___x_3579_);
return v___x_3580_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3581_, lean_object* v_init_3582_){
_start:
{
switch(lean_obj_tag(v_t_3581_))
{
case 0:
{
lean_object* v_key_3583_; lean_object* v_val_3584_; lean_object* v___x_3585_; 
v_key_3583_ = lean_ctor_get(v_t_3581_, 0);
lean_inc(v_key_3583_);
v_val_3584_ = lean_ctor_get(v_t_3581_, 1);
lean_inc(v_val_3584_);
lean_dec_ref_known(v_t_3581_, 2);
v___x_3585_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3582_, v_key_3583_, v_val_3584_);
return v___x_3585_;
}
case 1:
{
lean_object* v_children_3586_; lean_object* v___x_3587_; lean_object* v___x_3588_; uint8_t v___x_3589_; 
v_children_3586_ = lean_ctor_get(v_t_3581_, 1);
lean_inc_ref(v_children_3586_);
lean_dec_ref_known(v_t_3581_, 2);
v___x_3587_ = lean_unsigned_to_nat(0u);
v___x_3588_ = lean_array_get_size(v_children_3586_);
v___x_3589_ = lean_nat_dec_lt(v___x_3587_, v___x_3588_);
if (v___x_3589_ == 0)
{
lean_dec_ref(v_children_3586_);
return v_init_3582_;
}
else
{
size_t v___x_3590_; size_t v___x_3591_; lean_object* v___x_3592_; 
v___x_3590_ = ((size_t)0ULL);
v___x_3591_ = lean_usize_of_nat(v___x_3588_);
v___x_3592_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3586_, v___x_3590_, v___x_3591_, v_init_3582_);
lean_dec_ref(v_children_3586_);
return v___x_3592_;
}
}
default: 
{
lean_object* v_key_3593_; lean_object* v_val_3594_; lean_object* v_children_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; uint8_t v___x_3599_; 
v_key_3593_ = lean_ctor_get(v_t_3581_, 0);
lean_inc(v_key_3593_);
v_val_3594_ = lean_ctor_get(v_t_3581_, 1);
lean_inc(v_val_3594_);
v_children_3595_ = lean_ctor_get(v_t_3581_, 2);
lean_inc_ref(v_children_3595_);
lean_dec_ref_known(v_t_3581_, 3);
v___x_3596_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3582_, v_key_3593_, v_val_3594_);
v___x_3597_ = lean_unsigned_to_nat(0u);
v___x_3598_ = lean_array_get_size(v_children_3595_);
v___x_3599_ = lean_nat_dec_lt(v___x_3597_, v___x_3598_);
if (v___x_3599_ == 0)
{
lean_dec_ref(v_children_3595_);
return v___x_3596_;
}
else
{
size_t v___x_3600_; size_t v___x_3601_; lean_object* v___x_3602_; 
v___x_3600_ = ((size_t)0ULL);
v___x_3601_ = lean_usize_of_nat(v___x_3598_);
v___x_3602_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3595_, v___x_3600_, v___x_3601_, v___x_3596_);
lean_dec_ref(v_children_3595_);
return v___x_3602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3603_, size_t v_i_3604_, size_t v_stop_3605_, lean_object* v_b_3606_){
_start:
{
uint8_t v___x_3607_; 
v___x_3607_ = lean_usize_dec_eq(v_i_3604_, v_stop_3605_);
if (v___x_3607_ == 0)
{
lean_object* v___x_3608_; lean_object* v___x_3609_; size_t v___x_3610_; size_t v___x_3611_; 
v___x_3608_ = lean_array_uget_borrowed(v_as_3603_, v_i_3604_);
lean_inc(v___x_3608_);
v___x_3609_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_3608_, v_b_3606_);
v___x_3610_ = ((size_t)1ULL);
v___x_3611_ = lean_usize_add(v_i_3604_, v___x_3610_);
v_i_3604_ = v___x_3611_;
v_b_3606_ = v___x_3609_;
goto _start;
}
else
{
return v_b_3606_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3613_, lean_object* v_i_3614_, lean_object* v_stop_3615_, lean_object* v_b_3616_){
_start:
{
size_t v_i_boxed_3617_; size_t v_stop_boxed_3618_; lean_object* v_res_3619_; 
v_i_boxed_3617_ = lean_unbox_usize(v_i_3614_);
lean_dec(v_i_3614_);
v_stop_boxed_3618_ = lean_unbox_usize(v_stop_3615_);
lean_dec(v_stop_3615_);
v_res_3619_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3613_, v_i_boxed_3617_, v_stop_boxed_3618_, v_b_3616_);
lean_dec_ref(v_as_3613_);
return v_res_3619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_3620_, lean_object* v_init_3621_){
_start:
{
switch(lean_obj_tag(v_t_3620_))
{
case 0:
{
lean_object* v_tree_3622_; lean_object* v___x_3623_; 
v_tree_3622_ = lean_ctor_get(v_t_3620_, 1);
lean_inc_ref(v_tree_3622_);
lean_dec_ref_known(v_t_3620_, 2);
v___x_3623_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_3622_, v_init_3621_);
return v___x_3623_;
}
case 1:
{
lean_object* v_key_3624_; lean_object* v_entry_x3f_3625_; lean_object* v_children_3626_; lean_object* v_s_3628_; 
v_key_3624_ = lean_ctor_get(v_t_3620_, 0);
lean_inc(v_key_3624_);
v_entry_x3f_3625_ = lean_ctor_get(v_t_3620_, 1);
lean_inc(v_entry_x3f_3625_);
v_children_3626_ = lean_ctor_get(v_t_3620_, 2);
lean_inc_ref(v_children_3626_);
lean_dec_ref_known(v_t_3620_, 3);
if (lean_obj_tag(v_entry_x3f_3625_) == 1)
{
lean_object* v_val_3635_; lean_object* v_fst_3636_; lean_object* v___x_3637_; 
v_val_3635_ = lean_ctor_get(v_entry_x3f_3625_, 0);
lean_inc(v_val_3635_);
lean_dec_ref_known(v_entry_x3f_3625_, 1);
v_fst_3636_ = lean_ctor_get(v_val_3635_, 0);
lean_inc(v_fst_3636_);
lean_dec(v_val_3635_);
v___x_3637_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3621_, v_key_3624_, v_fst_3636_);
v_s_3628_ = v___x_3637_;
goto v___jp_3627_;
}
else
{
lean_dec(v_entry_x3f_3625_);
lean_dec(v_key_3624_);
v_s_3628_ = v_init_3621_;
goto v___jp_3627_;
}
v___jp_3627_:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; uint8_t v___x_3631_; 
v___x_3629_ = lean_unsigned_to_nat(0u);
v___x_3630_ = lean_array_get_size(v_children_3626_);
v___x_3631_ = lean_nat_dec_lt(v___x_3629_, v___x_3630_);
if (v___x_3631_ == 0)
{
lean_dec_ref(v_children_3626_);
return v_s_3628_;
}
else
{
size_t v___x_3632_; size_t v___x_3633_; lean_object* v___x_3634_; 
v___x_3632_ = ((size_t)0ULL);
v___x_3633_ = lean_usize_of_nat(v___x_3630_);
v___x_3634_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_3626_, v___x_3632_, v___x_3633_, v_s_3628_);
lean_dec_ref(v_children_3626_);
return v___x_3634_;
}
}
}
default: 
{
lean_object* v_key_3638_; lean_object* v_entry_x3f_3639_; lean_object* v_children_3640_; lean_object* v_s_3642_; 
v_key_3638_ = lean_ctor_get(v_t_3620_, 0);
lean_inc(v_key_3638_);
v_entry_x3f_3639_ = lean_ctor_get(v_t_3620_, 1);
lean_inc(v_entry_x3f_3639_);
v_children_3640_ = lean_ctor_get(v_t_3620_, 2);
lean_inc_ref(v_children_3640_);
lean_dec_ref_known(v_t_3620_, 3);
if (lean_obj_tag(v_entry_x3f_3639_) == 1)
{
lean_object* v_val_3650_; lean_object* v_fst_3651_; lean_object* v___x_3652_; 
v_val_3650_ = lean_ctor_get(v_entry_x3f_3639_, 0);
lean_inc(v_val_3650_);
lean_dec_ref_known(v_entry_x3f_3639_, 1);
v_fst_3651_ = lean_ctor_get(v_val_3650_, 0);
lean_inc(v_fst_3651_);
lean_dec(v_val_3650_);
v___x_3652_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3621_, v_key_3638_, v_fst_3651_);
v_s_3642_ = v___x_3652_;
goto v___jp_3641_;
}
else
{
lean_dec(v_entry_x3f_3639_);
lean_dec(v_key_3638_);
v_s_3642_ = v_init_3621_;
goto v___jp_3641_;
}
v___jp_3641_:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; uint8_t v___x_3646_; 
v___x_3643_ = lean_thunk_get_own(v_children_3640_);
lean_dec_ref(v_children_3640_);
v___x_3644_ = lean_unsigned_to_nat(0u);
v___x_3645_ = lean_array_get_size(v___x_3643_);
v___x_3646_ = lean_nat_dec_lt(v___x_3644_, v___x_3645_);
if (v___x_3646_ == 0)
{
lean_dec(v___x_3643_);
return v_s_3642_;
}
else
{
size_t v___x_3647_; size_t v___x_3648_; lean_object* v___x_3649_; 
v___x_3647_ = ((size_t)0ULL);
v___x_3648_ = lean_usize_of_nat(v___x_3645_);
v___x_3649_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_3643_, v___x_3647_, v___x_3648_, v_s_3642_);
lean_dec(v___x_3643_);
return v___x_3649_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3653_, size_t v_i_3654_, size_t v_stop_3655_, lean_object* v_b_3656_){
_start:
{
uint8_t v___x_3657_; 
v___x_3657_ = lean_usize_dec_eq(v_i_3654_, v_stop_3655_);
if (v___x_3657_ == 0)
{
lean_object* v___x_3658_; lean_object* v___x_3659_; size_t v___x_3660_; size_t v___x_3661_; 
v___x_3658_ = lean_array_uget_borrowed(v_as_3653_, v_i_3654_);
lean_inc(v___x_3658_);
v___x_3659_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_3658_, v_b_3656_);
v___x_3660_ = ((size_t)1ULL);
v___x_3661_ = lean_usize_add(v_i_3654_, v___x_3660_);
v_i_3654_ = v___x_3661_;
v_b_3656_ = v___x_3659_;
goto _start;
}
else
{
return v_b_3656_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3663_, lean_object* v_i_3664_, lean_object* v_stop_3665_, lean_object* v_b_3666_){
_start:
{
size_t v_i_boxed_3667_; size_t v_stop_boxed_3668_; lean_object* v_res_3669_; 
v_i_boxed_3667_ = lean_unbox_usize(v_i_3664_);
lean_dec(v_i_3664_);
v_stop_boxed_3668_ = lean_unbox_usize(v_stop_3665_);
lean_dec(v_stop_3665_);
v_res_3669_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3663_, v_i_boxed_3667_, v_stop_boxed_3668_, v_b_3666_);
lean_dec_ref(v_as_3663_);
return v_res_3669_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_3670_, lean_object* v_init_3671_){
_start:
{
lean_object* v_tree_3672_; lean_object* v___x_3673_; 
v_tree_3672_ = lean_ctor_get(v_t_3670_, 1);
lean_inc_ref(v_tree_3672_);
lean_dec_ref(v_t_3670_);
v___x_3673_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_3672_, v_init_3671_);
return v___x_3673_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_3676_){
_start:
{
lean_object* v___x_3677_; lean_object* v___x_3678_; 
v___x_3677_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_3678_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3676_, v___x_3677_);
return v___x_3678_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_3679_, lean_object* v_t_3680_){
_start:
{
lean_object* v___x_3681_; 
v___x_3681_ = l_Lean_ImportedConsts_toArray___redArg(v_t_3680_);
return v___x_3681_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_3682_, lean_object* v_t_3683_, lean_object* v_init_3684_){
_start:
{
lean_object* v___x_3685_; 
v___x_3685_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3683_, v_init_3684_);
return v___x_3685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_3686_, lean_object* v_t_3687_, lean_object* v_init_3688_){
_start:
{
lean_object* v___x_3689_; 
v___x_3689_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_3687_, v_init_3688_);
return v___x_3689_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3690_, lean_object* v_t_3691_, lean_object* v_init_3692_){
_start:
{
lean_object* v___x_3693_; 
v___x_3693_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_3691_, v_init_3692_);
return v___x_3693_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3694_, lean_object* v_as_3695_, size_t v_i_3696_, size_t v_stop_3697_, lean_object* v_b_3698_){
_start:
{
lean_object* v___x_3699_; 
v___x_3699_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3695_, v_i_3696_, v_stop_3697_, v_b_3698_);
return v___x_3699_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3700_, lean_object* v_as_3701_, lean_object* v_i_3702_, lean_object* v_stop_3703_, lean_object* v_b_3704_){
_start:
{
size_t v_i_boxed_3705_; size_t v_stop_boxed_3706_; lean_object* v_res_3707_; 
v_i_boxed_3705_ = lean_unbox_usize(v_i_3702_);
lean_dec(v_i_3702_);
v_stop_boxed_3706_ = lean_unbox_usize(v_stop_3703_);
lean_dec(v_stop_3703_);
v_res_3707_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_3700_, v_as_3701_, v_i_boxed_3705_, v_stop_boxed_3706_, v_b_3704_);
lean_dec_ref(v_as_3701_);
return v_res_3707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3708_, lean_object* v_as_3709_, size_t v_i_3710_, size_t v_stop_3711_, lean_object* v_b_3712_){
_start:
{
lean_object* v___x_3713_; 
v___x_3713_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3709_, v_i_3710_, v_stop_3711_, v_b_3712_);
return v___x_3713_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3714_, lean_object* v_as_3715_, lean_object* v_i_3716_, lean_object* v_stop_3717_, lean_object* v_b_3718_){
_start:
{
size_t v_i_boxed_3719_; size_t v_stop_boxed_3720_; lean_object* v_res_3721_; 
v_i_boxed_3719_ = lean_unbox_usize(v_i_3716_);
lean_dec(v_i_3716_);
v_stop_boxed_3720_ = lean_unbox_usize(v_stop_3717_);
lean_dec(v_stop_3717_);
v_res_3721_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3714_, v_as_3715_, v_i_boxed_3719_, v_stop_boxed_3720_, v_b_3718_);
lean_dec_ref(v_as_3715_);
return v_res_3721_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3722_, lean_object* v_init_3723_){
_start:
{
switch(lean_obj_tag(v_t_3722_))
{
case 0:
{
lean_object* v_val_3724_; lean_object* v___x_3726_; uint8_t v_isShared_3727_; uint8_t v_isSharedCheck_3731_; 
v_val_3724_ = lean_ctor_get(v_t_3722_, 1);
v_isSharedCheck_3731_ = !lean_is_exclusive(v_t_3722_);
if (v_isSharedCheck_3731_ == 0)
{
lean_object* v_unused_3732_; 
v_unused_3732_ = lean_ctor_get(v_t_3722_, 0);
lean_dec(v_unused_3732_);
v___x_3726_ = v_t_3722_;
v_isShared_3727_ = v_isSharedCheck_3731_;
goto v_resetjp_3725_;
}
else
{
lean_inc(v_val_3724_);
lean_dec(v_t_3722_);
v___x_3726_ = lean_box(0);
v_isShared_3727_ = v_isSharedCheck_3731_;
goto v_resetjp_3725_;
}
v_resetjp_3725_:
{
lean_object* v___x_3729_; 
if (v_isShared_3727_ == 0)
{
lean_ctor_set_tag(v___x_3726_, 1);
lean_ctor_set(v___x_3726_, 1, v_init_3723_);
lean_ctor_set(v___x_3726_, 0, v_val_3724_);
v___x_3729_ = v___x_3726_;
goto v_reusejp_3728_;
}
else
{
lean_object* v_reuseFailAlloc_3730_; 
v_reuseFailAlloc_3730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3730_, 0, v_val_3724_);
lean_ctor_set(v_reuseFailAlloc_3730_, 1, v_init_3723_);
v___x_3729_ = v_reuseFailAlloc_3730_;
goto v_reusejp_3728_;
}
v_reusejp_3728_:
{
return v___x_3729_;
}
}
}
case 1:
{
lean_object* v_children_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; uint8_t v___x_3736_; 
v_children_3733_ = lean_ctor_get(v_t_3722_, 1);
lean_inc_ref(v_children_3733_);
lean_dec_ref_known(v_t_3722_, 2);
v___x_3734_ = lean_unsigned_to_nat(0u);
v___x_3735_ = lean_array_get_size(v_children_3733_);
v___x_3736_ = lean_nat_dec_lt(v___x_3734_, v___x_3735_);
if (v___x_3736_ == 0)
{
lean_dec_ref(v_children_3733_);
return v_init_3723_;
}
else
{
size_t v___x_3737_; size_t v___x_3738_; lean_object* v___x_3739_; 
v___x_3737_ = ((size_t)0ULL);
v___x_3738_ = lean_usize_of_nat(v___x_3735_);
v___x_3739_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3733_, v___x_3737_, v___x_3738_, v_init_3723_);
lean_dec_ref(v_children_3733_);
return v___x_3739_;
}
}
default: 
{
lean_object* v_val_3740_; lean_object* v_children_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; uint8_t v___x_3745_; 
v_val_3740_ = lean_ctor_get(v_t_3722_, 1);
lean_inc(v_val_3740_);
v_children_3741_ = lean_ctor_get(v_t_3722_, 2);
lean_inc_ref(v_children_3741_);
lean_dec_ref_known(v_t_3722_, 3);
v___x_3742_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3742_, 0, v_val_3740_);
lean_ctor_set(v___x_3742_, 1, v_init_3723_);
v___x_3743_ = lean_unsigned_to_nat(0u);
v___x_3744_ = lean_array_get_size(v_children_3741_);
v___x_3745_ = lean_nat_dec_lt(v___x_3743_, v___x_3744_);
if (v___x_3745_ == 0)
{
lean_dec_ref(v_children_3741_);
return v___x_3742_;
}
else
{
size_t v___x_3746_; size_t v___x_3747_; lean_object* v___x_3748_; 
v___x_3746_ = ((size_t)0ULL);
v___x_3747_ = lean_usize_of_nat(v___x_3744_);
v___x_3748_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3741_, v___x_3746_, v___x_3747_, v___x_3742_);
lean_dec_ref(v_children_3741_);
return v___x_3748_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3749_, size_t v_i_3750_, size_t v_stop_3751_, lean_object* v_b_3752_){
_start:
{
uint8_t v___x_3753_; 
v___x_3753_ = lean_usize_dec_eq(v_i_3750_, v_stop_3751_);
if (v___x_3753_ == 0)
{
lean_object* v___x_3754_; lean_object* v___x_3755_; size_t v___x_3756_; size_t v___x_3757_; 
v___x_3754_ = lean_array_uget_borrowed(v_as_3749_, v_i_3750_);
lean_inc(v___x_3754_);
v___x_3755_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_3754_, v_b_3752_);
v___x_3756_ = ((size_t)1ULL);
v___x_3757_ = lean_usize_add(v_i_3750_, v___x_3756_);
v_i_3750_ = v___x_3757_;
v_b_3752_ = v___x_3755_;
goto _start;
}
else
{
return v_b_3752_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3759_, lean_object* v_i_3760_, lean_object* v_stop_3761_, lean_object* v_b_3762_){
_start:
{
size_t v_i_boxed_3763_; size_t v_stop_boxed_3764_; lean_object* v_res_3765_; 
v_i_boxed_3763_ = lean_unbox_usize(v_i_3760_);
lean_dec(v_i_3760_);
v_stop_boxed_3764_ = lean_unbox_usize(v_stop_3761_);
lean_dec(v_stop_3761_);
v_res_3765_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3759_, v_i_boxed_3763_, v_stop_boxed_3764_, v_b_3762_);
lean_dec_ref(v_as_3759_);
return v_res_3765_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_3766_, lean_object* v_init_3767_){
_start:
{
switch(lean_obj_tag(v_t_3766_))
{
case 0:
{
lean_object* v_tree_3768_; lean_object* v___x_3769_; 
v_tree_3768_ = lean_ctor_get(v_t_3766_, 1);
lean_inc_ref(v_tree_3768_);
lean_dec_ref_known(v_t_3766_, 2);
v___x_3769_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_3768_, v_init_3767_);
return v___x_3769_;
}
case 1:
{
lean_object* v_entry_x3f_3770_; lean_object* v_children_3771_; lean_object* v_s_3773_; 
v_entry_x3f_3770_ = lean_ctor_get(v_t_3766_, 1);
lean_inc(v_entry_x3f_3770_);
v_children_3771_ = lean_ctor_get(v_t_3766_, 2);
lean_inc_ref(v_children_3771_);
lean_dec_ref_known(v_t_3766_, 3);
if (lean_obj_tag(v_entry_x3f_3770_) == 1)
{
lean_object* v_val_3780_; lean_object* v_fst_3781_; lean_object* v___x_3783_; uint8_t v_isShared_3784_; uint8_t v_isSharedCheck_3788_; 
v_val_3780_ = lean_ctor_get(v_entry_x3f_3770_, 0);
lean_inc(v_val_3780_);
lean_dec_ref_known(v_entry_x3f_3770_, 1);
v_fst_3781_ = lean_ctor_get(v_val_3780_, 0);
v_isSharedCheck_3788_ = !lean_is_exclusive(v_val_3780_);
if (v_isSharedCheck_3788_ == 0)
{
lean_object* v_unused_3789_; 
v_unused_3789_ = lean_ctor_get(v_val_3780_, 1);
lean_dec(v_unused_3789_);
v___x_3783_ = v_val_3780_;
v_isShared_3784_ = v_isSharedCheck_3788_;
goto v_resetjp_3782_;
}
else
{
lean_inc(v_fst_3781_);
lean_dec(v_val_3780_);
v___x_3783_ = lean_box(0);
v_isShared_3784_ = v_isSharedCheck_3788_;
goto v_resetjp_3782_;
}
v_resetjp_3782_:
{
lean_object* v___x_3786_; 
if (v_isShared_3784_ == 0)
{
lean_ctor_set_tag(v___x_3783_, 1);
lean_ctor_set(v___x_3783_, 1, v_init_3767_);
v___x_3786_ = v___x_3783_;
goto v_reusejp_3785_;
}
else
{
lean_object* v_reuseFailAlloc_3787_; 
v_reuseFailAlloc_3787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3787_, 0, v_fst_3781_);
lean_ctor_set(v_reuseFailAlloc_3787_, 1, v_init_3767_);
v___x_3786_ = v_reuseFailAlloc_3787_;
goto v_reusejp_3785_;
}
v_reusejp_3785_:
{
v_s_3773_ = v___x_3786_;
goto v___jp_3772_;
}
}
}
else
{
lean_dec(v_entry_x3f_3770_);
v_s_3773_ = v_init_3767_;
goto v___jp_3772_;
}
v___jp_3772_:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; uint8_t v___x_3776_; 
v___x_3774_ = lean_unsigned_to_nat(0u);
v___x_3775_ = lean_array_get_size(v_children_3771_);
v___x_3776_ = lean_nat_dec_lt(v___x_3774_, v___x_3775_);
if (v___x_3776_ == 0)
{
lean_dec_ref(v_children_3771_);
return v_s_3773_;
}
else
{
size_t v___x_3777_; size_t v___x_3778_; lean_object* v___x_3779_; 
v___x_3777_ = ((size_t)0ULL);
v___x_3778_ = lean_usize_of_nat(v___x_3775_);
v___x_3779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_3771_, v___x_3777_, v___x_3778_, v_s_3773_);
lean_dec_ref(v_children_3771_);
return v___x_3779_;
}
}
}
default: 
{
lean_object* v_entry_x3f_3790_; lean_object* v_children_3791_; lean_object* v_s_3793_; 
v_entry_x3f_3790_ = lean_ctor_get(v_t_3766_, 1);
lean_inc(v_entry_x3f_3790_);
v_children_3791_ = lean_ctor_get(v_t_3766_, 2);
lean_inc_ref(v_children_3791_);
lean_dec_ref_known(v_t_3766_, 3);
if (lean_obj_tag(v_entry_x3f_3790_) == 1)
{
lean_object* v_val_3801_; lean_object* v_fst_3802_; lean_object* v___x_3804_; uint8_t v_isShared_3805_; uint8_t v_isSharedCheck_3809_; 
v_val_3801_ = lean_ctor_get(v_entry_x3f_3790_, 0);
lean_inc(v_val_3801_);
lean_dec_ref_known(v_entry_x3f_3790_, 1);
v_fst_3802_ = lean_ctor_get(v_val_3801_, 0);
v_isSharedCheck_3809_ = !lean_is_exclusive(v_val_3801_);
if (v_isSharedCheck_3809_ == 0)
{
lean_object* v_unused_3810_; 
v_unused_3810_ = lean_ctor_get(v_val_3801_, 1);
lean_dec(v_unused_3810_);
v___x_3804_ = v_val_3801_;
v_isShared_3805_ = v_isSharedCheck_3809_;
goto v_resetjp_3803_;
}
else
{
lean_inc(v_fst_3802_);
lean_dec(v_val_3801_);
v___x_3804_ = lean_box(0);
v_isShared_3805_ = v_isSharedCheck_3809_;
goto v_resetjp_3803_;
}
v_resetjp_3803_:
{
lean_object* v___x_3807_; 
if (v_isShared_3805_ == 0)
{
lean_ctor_set_tag(v___x_3804_, 1);
lean_ctor_set(v___x_3804_, 1, v_init_3767_);
v___x_3807_ = v___x_3804_;
goto v_reusejp_3806_;
}
else
{
lean_object* v_reuseFailAlloc_3808_; 
v_reuseFailAlloc_3808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3808_, 0, v_fst_3802_);
lean_ctor_set(v_reuseFailAlloc_3808_, 1, v_init_3767_);
v___x_3807_ = v_reuseFailAlloc_3808_;
goto v_reusejp_3806_;
}
v_reusejp_3806_:
{
v_s_3793_ = v___x_3807_;
goto v___jp_3792_;
}
}
}
else
{
lean_dec(v_entry_x3f_3790_);
v_s_3793_ = v_init_3767_;
goto v___jp_3792_;
}
v___jp_3792_:
{
lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; uint8_t v___x_3797_; 
v___x_3794_ = lean_thunk_get_own(v_children_3791_);
lean_dec_ref(v_children_3791_);
v___x_3795_ = lean_unsigned_to_nat(0u);
v___x_3796_ = lean_array_get_size(v___x_3794_);
v___x_3797_ = lean_nat_dec_lt(v___x_3795_, v___x_3796_);
if (v___x_3797_ == 0)
{
lean_dec(v___x_3794_);
return v_s_3793_;
}
else
{
size_t v___x_3798_; size_t v___x_3799_; lean_object* v___x_3800_; 
v___x_3798_ = ((size_t)0ULL);
v___x_3799_ = lean_usize_of_nat(v___x_3796_);
v___x_3800_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_3794_, v___x_3798_, v___x_3799_, v_s_3793_);
lean_dec(v___x_3794_);
return v___x_3800_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3811_, size_t v_i_3812_, size_t v_stop_3813_, lean_object* v_b_3814_){
_start:
{
uint8_t v___x_3815_; 
v___x_3815_ = lean_usize_dec_eq(v_i_3812_, v_stop_3813_);
if (v___x_3815_ == 0)
{
lean_object* v___x_3816_; lean_object* v___x_3817_; size_t v___x_3818_; size_t v___x_3819_; 
v___x_3816_ = lean_array_uget_borrowed(v_as_3811_, v_i_3812_);
lean_inc(v___x_3816_);
v___x_3817_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_3816_, v_b_3814_);
v___x_3818_ = ((size_t)1ULL);
v___x_3819_ = lean_usize_add(v_i_3812_, v___x_3818_);
v_i_3812_ = v___x_3819_;
v_b_3814_ = v___x_3817_;
goto _start;
}
else
{
return v_b_3814_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3821_, lean_object* v_i_3822_, lean_object* v_stop_3823_, lean_object* v_b_3824_){
_start:
{
size_t v_i_boxed_3825_; size_t v_stop_boxed_3826_; lean_object* v_res_3827_; 
v_i_boxed_3825_ = lean_unbox_usize(v_i_3822_);
lean_dec(v_i_3822_);
v_stop_boxed_3826_ = lean_unbox_usize(v_stop_3823_);
lean_dec(v_stop_3823_);
v_res_3827_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_3821_, v_i_boxed_3825_, v_stop_boxed_3826_, v_b_3824_);
lean_dec_ref(v_as_3821_);
return v_res_3827_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_3828_, lean_object* v_init_3829_){
_start:
{
lean_object* v_tree_3830_; lean_object* v___x_3831_; 
v_tree_3830_ = lean_ctor_get(v_t_3828_, 1);
lean_inc_ref(v_tree_3830_);
lean_dec_ref(v_t_3828_);
v___x_3831_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_3830_, v_init_3829_);
return v___x_3831_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_3832_){
_start:
{
lean_object* v___x_3833_; lean_object* v___x_3834_; 
v___x_3833_ = lean_box(0);
v___x_3834_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_3832_, v___x_3833_);
return v___x_3834_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_3835_, lean_object* v_t_3836_){
_start:
{
lean_object* v___x_3837_; 
v___x_3837_ = l_Lean_ImportedConsts_values___redArg(v_t_3836_);
return v___x_3837_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_3838_, lean_object* v_t_3839_, lean_object* v_init_3840_){
_start:
{
lean_object* v___x_3841_; 
v___x_3841_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_3839_, v_init_3840_);
return v___x_3841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_3842_, lean_object* v_t_3843_, lean_object* v_init_3844_){
_start:
{
lean_object* v___x_3845_; 
v___x_3845_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_3843_, v_init_3844_);
return v___x_3845_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3846_, lean_object* v_t_3847_, lean_object* v_init_3848_){
_start:
{
lean_object* v___x_3849_; 
v___x_3849_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_3847_, v_init_3848_);
return v___x_3849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3850_, lean_object* v_as_3851_, size_t v_i_3852_, size_t v_stop_3853_, lean_object* v_b_3854_){
_start:
{
lean_object* v___x_3855_; 
v___x_3855_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_3851_, v_i_3852_, v_stop_3853_, v_b_3854_);
return v___x_3855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3856_, lean_object* v_as_3857_, lean_object* v_i_3858_, lean_object* v_stop_3859_, lean_object* v_b_3860_){
_start:
{
size_t v_i_boxed_3861_; size_t v_stop_boxed_3862_; lean_object* v_res_3863_; 
v_i_boxed_3861_ = lean_unbox_usize(v_i_3858_);
lean_dec(v_i_3858_);
v_stop_boxed_3862_ = lean_unbox_usize(v_stop_3859_);
lean_dec(v_stop_3859_);
v_res_3863_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_3856_, v_as_3857_, v_i_boxed_3861_, v_stop_boxed_3862_, v_b_3860_);
lean_dec_ref(v_as_3857_);
return v_res_3863_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3864_, lean_object* v_as_3865_, size_t v_i_3866_, size_t v_stop_3867_, lean_object* v_b_3868_){
_start:
{
lean_object* v___x_3869_; 
v___x_3869_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3865_, v_i_3866_, v_stop_3867_, v_b_3868_);
return v___x_3869_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3870_, lean_object* v_as_3871_, lean_object* v_i_3872_, lean_object* v_stop_3873_, lean_object* v_b_3874_){
_start:
{
size_t v_i_boxed_3875_; size_t v_stop_boxed_3876_; lean_object* v_res_3877_; 
v_i_boxed_3875_ = lean_unbox_usize(v_i_3872_);
lean_dec(v_i_3872_);
v_stop_boxed_3876_ = lean_unbox_usize(v_stop_3873_);
lean_dec(v_stop_3873_);
v_res_3877_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3870_, v_as_3871_, v_i_boxed_3875_, v_stop_boxed_3876_, v_b_3874_);
lean_dec_ref(v_as_3871_);
return v_res_3877_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; lean_object* v___x_3886_; 
v___x_3881_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_3882_ = lean_unsigned_to_nat(14u);
v___x_3883_ = lean_unsigned_to_nat(22u);
v___x_3884_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_3885_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_3886_ = l_mkPanicMessageWithDecl(v___x_3885_, v___x_3884_, v___x_3883_, v___x_3882_, v___x_3881_);
return v___x_3886_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_3887_, lean_object* v_t_3888_, lean_object* v_n_3889_, lean_object* v_x_3890_){
_start:
{
lean_object* v___x_3891_; 
v___x_3891_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_3888_, v_n_3889_);
if (lean_obj_tag(v___x_3891_) == 0)
{
lean_object* v___x_3892_; lean_object* v___x_3893_; 
v___x_3892_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_3893_ = l_panic___redArg(v_inst_3887_, v___x_3892_);
return v___x_3893_;
}
else
{
lean_object* v_val_3894_; 
v_val_3894_ = lean_ctor_get(v___x_3891_, 0);
lean_inc(v_val_3894_);
lean_dec_ref_known(v___x_3891_, 1);
return v_val_3894_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_3895_, lean_object* v_t_3896_, lean_object* v_n_3897_, lean_object* v_x_3898_){
_start:
{
lean_object* v_res_3899_; 
v_res_3899_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_3895_, v_t_3896_, v_n_3897_, v_x_3898_);
lean_dec(v_inst_3895_);
return v_res_3899_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_3900_, lean_object* v_xs_3901_, lean_object* v_i_3902_){
_start:
{
lean_object* v___x_3903_; 
v___x_3903_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_3901_, v_i_3902_);
if (lean_obj_tag(v___x_3903_) == 0)
{
lean_object* v___x_3904_; 
v___x_3904_ = l_outOfBounds___redArg(v_inst_3900_);
return v___x_3904_;
}
else
{
lean_object* v_val_3905_; 
v_val_3905_ = lean_ctor_get(v___x_3903_, 0);
lean_inc(v_val_3905_);
lean_dec_ref_known(v___x_3903_, 1);
return v_val_3905_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_3906_, lean_object* v_xs_3907_, lean_object* v_i_3908_){
_start:
{
lean_object* v_res_3909_; 
v_res_3909_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_3906_, v_xs_3907_, v_i_3908_);
lean_dec(v_inst_3906_);
return v_res_3909_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_3912_){
_start:
{
lean_object* v___f_3913_; lean_object* v___f_3914_; lean_object* v___f_3915_; lean_object* v___x_3916_; 
v___f_3913_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_3913_, 0, v_inst_3912_);
v___f_3914_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_3915_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_3916_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3916_, 0, v___f_3913_);
lean_ctor_set(v___x_3916_, 1, v___f_3914_);
lean_ctor_set(v___x_3916_, 2, v___f_3915_);
return v___x_3916_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_3917_, lean_object* v_inst_3918_){
_start:
{
lean_object* v___x_3919_; 
v___x_3919_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_3918_);
return v___x_3919_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_3920_, lean_object* v_n_3921_, lean_object* v_v_3922_){
_start:
{
lean_object* v___x_3923_; lean_object* v___x_3924_; 
v___x_3923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3923_, 0, v_n_3921_);
lean_ctor_set(v___x_3923_, 1, v_v_3922_);
v___x_3924_ = lean_apply_1(v_f_3920_, v___x_3923_);
return v___x_3924_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_3925_, lean_object* v_t_3926_, lean_object* v_f_3927_){
_start:
{
lean_object* v___f_3928_; lean_object* v___x_3929_; 
v___f_3928_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_3928_, 0, v_f_3927_);
v___x_3929_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3925_, v_t_3926_, v___f_3928_);
return v___x_3929_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_3930_){
_start:
{
lean_object* v___f_3931_; 
v___f_3931_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_3931_, 0, v_inst_3930_);
return v___f_3931_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_3932_, lean_object* v_00_u03b1_3933_, lean_object* v_inst_3934_){
_start:
{
lean_object* v___f_3935_; 
v___f_3935_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_3935_, 0, v_inst_3934_);
return v___f_3935_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_3936_, lean_object* v_____do__lift_3937_){
_start:
{
if (lean_obj_tag(v_____do__lift_3937_) == 0)
{
lean_object* v_a_3938_; lean_object* v___x_3939_; 
v_a_3938_ = lean_ctor_get(v_____do__lift_3937_, 0);
lean_inc(v_a_3938_);
lean_dec_ref_known(v_____do__lift_3937_, 1);
v___x_3939_ = lean_apply_2(v_toPure_3936_, lean_box(0), v_a_3938_);
return v___x_3939_;
}
else
{
lean_object* v_a_3940_; lean_object* v_snd_3941_; lean_object* v___x_3942_; 
v_a_3940_ = lean_ctor_get(v_____do__lift_3937_, 0);
lean_inc(v_a_3940_);
lean_dec_ref_known(v_____do__lift_3937_, 1);
v_snd_3941_ = lean_ctor_get(v_a_3940_, 1);
lean_inc(v_snd_3941_);
lean_dec(v_a_3940_);
v___x_3942_ = lean_apply_2(v_toPure_3936_, lean_box(0), v_snd_3941_);
return v___x_3942_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_3943_, lean_object* v_____do__lift_3944_){
_start:
{
if (lean_obj_tag(v_____do__lift_3944_) == 0)
{
lean_object* v_a_3945_; lean_object* v___x_3947_; uint8_t v_isShared_3948_; uint8_t v_isSharedCheck_3953_; 
v_a_3945_ = lean_ctor_get(v_____do__lift_3944_, 0);
v_isSharedCheck_3953_ = !lean_is_exclusive(v_____do__lift_3944_);
if (v_isSharedCheck_3953_ == 0)
{
v___x_3947_ = v_____do__lift_3944_;
v_isShared_3948_ = v_isSharedCheck_3953_;
goto v_resetjp_3946_;
}
else
{
lean_inc(v_a_3945_);
lean_dec(v_____do__lift_3944_);
v___x_3947_ = lean_box(0);
v_isShared_3948_ = v_isSharedCheck_3953_;
goto v_resetjp_3946_;
}
v_resetjp_3946_:
{
lean_object* v___x_3950_; 
if (v_isShared_3948_ == 0)
{
v___x_3950_ = v___x_3947_;
goto v_reusejp_3949_;
}
else
{
lean_object* v_reuseFailAlloc_3952_; 
v_reuseFailAlloc_3952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3952_, 0, v_a_3945_);
v___x_3950_ = v_reuseFailAlloc_3952_;
goto v_reusejp_3949_;
}
v_reusejp_3949_:
{
lean_object* v___x_3951_; 
v___x_3951_ = lean_apply_2(v_toPure_3943_, lean_box(0), v___x_3950_);
return v___x_3951_;
}
}
}
else
{
lean_object* v_a_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3964_; 
v_a_3954_ = lean_ctor_get(v_____do__lift_3944_, 0);
v_isSharedCheck_3964_ = !lean_is_exclusive(v_____do__lift_3944_);
if (v_isSharedCheck_3964_ == 0)
{
v___x_3956_ = v_____do__lift_3944_;
v_isShared_3957_ = v_isSharedCheck_3964_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_a_3954_);
lean_dec(v_____do__lift_3944_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3964_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v___x_3958_; lean_object* v___x_3959_; lean_object* v___x_3961_; 
v___x_3958_ = lean_box(0);
v___x_3959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3959_, 0, v___x_3958_);
lean_ctor_set(v___x_3959_, 1, v_a_3954_);
if (v_isShared_3957_ == 0)
{
lean_ctor_set(v___x_3956_, 0, v___x_3959_);
v___x_3961_ = v___x_3956_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_3963_; 
v_reuseFailAlloc_3963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3963_, 0, v___x_3959_);
v___x_3961_ = v_reuseFailAlloc_3963_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
lean_object* v___x_3962_; 
v___x_3962_ = lean_apply_2(v_toPure_3943_, lean_box(0), v___x_3961_);
return v___x_3962_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_3965_, lean_object* v_toBind_3966_, lean_object* v___f_3967_, lean_object* v_n_3968_, lean_object* v_v_3969_, lean_object* v___y_3970_){
_start:
{
lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; 
v___x_3971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3971_, 0, v_n_3968_);
lean_ctor_set(v___x_3971_, 1, v_v_3969_);
v___x_3972_ = lean_apply_2(v___y_3965_, v___x_3971_, v___y_3970_);
v___x_3973_ = lean_apply_4(v_toBind_3966_, lean_box(0), lean_box(0), v___x_3972_, v___f_3967_);
return v___x_3973_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_3974_, lean_object* v_00_u03b2_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_){
_start:
{
lean_object* v___f_3979_; lean_object* v___f_3980_; lean_object* v___f_3981_; lean_object* v___f_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___f_3989_; lean_object* v___f_3990_; lean_object* v___f_3991_; lean_object* v___f_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v_toApplicative_3999_; lean_object* v_toBind_4000_; lean_object* v_toPure_4001_; lean_object* v___f_4002_; lean_object* v___f_4003_; lean_object* v___f_4004_; lean_object* v___x_138__overap_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; 
lean_inc_ref_n(v_inst_3974_, 7);
v___f_3979_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3979_, 0, v_inst_3974_);
v___f_3980_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_3980_, 0, v_inst_3974_);
v___f_3981_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_3981_, 0, v_inst_3974_);
v___f_3982_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3982_, 0, v_inst_3974_);
v___x_3983_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_3983_, 0, lean_box(0));
lean_closure_set(v___x_3983_, 1, lean_box(0));
lean_closure_set(v___x_3983_, 2, v_inst_3974_);
v___x_3984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3984_, 0, v___x_3983_);
lean_ctor_set(v___x_3984_, 1, v___f_3979_);
v___x_3985_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_3985_, 0, lean_box(0));
lean_closure_set(v___x_3985_, 1, lean_box(0));
lean_closure_set(v___x_3985_, 2, v_inst_3974_);
v___x_3986_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3986_, 0, v___x_3984_);
lean_ctor_set(v___x_3986_, 1, v___x_3985_);
lean_ctor_set(v___x_3986_, 2, v___f_3980_);
lean_ctor_set(v___x_3986_, 3, v___f_3981_);
lean_ctor_set(v___x_3986_, 4, v___f_3982_);
v___x_3987_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_3987_, 0, lean_box(0));
lean_closure_set(v___x_3987_, 1, lean_box(0));
lean_closure_set(v___x_3987_, 2, v_inst_3974_);
v___x_3988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3986_);
lean_ctor_set(v___x_3988_, 1, v___x_3987_);
lean_inc_ref_n(v___x_3988_, 6);
v___f_3989_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3989_, 0, v___x_3988_);
v___f_3990_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3990_, 0, v___x_3988_);
v___f_3991_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_3991_, 0, v___x_3988_);
v___f_3992_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_3992_, 0, v___x_3988_);
v___x_3993_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_3993_, 0, lean_box(0));
lean_closure_set(v___x_3993_, 1, lean_box(0));
lean_closure_set(v___x_3993_, 2, v___x_3988_);
v___x_3994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3994_, 0, v___x_3993_);
lean_ctor_set(v___x_3994_, 1, v___f_3989_);
v___x_3995_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_3995_, 0, lean_box(0));
lean_closure_set(v___x_3995_, 1, lean_box(0));
lean_closure_set(v___x_3995_, 2, v___x_3988_);
v___x_3996_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3996_, 0, v___x_3994_);
lean_ctor_set(v___x_3996_, 1, v___x_3995_);
lean_ctor_set(v___x_3996_, 2, v___f_3990_);
lean_ctor_set(v___x_3996_, 3, v___f_3991_);
lean_ctor_set(v___x_3996_, 4, v___f_3992_);
v___x_3997_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_3997_, 0, lean_box(0));
lean_closure_set(v___x_3997_, 1, lean_box(0));
lean_closure_set(v___x_3997_, 2, v___x_3988_);
v___x_3998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3996_);
lean_ctor_set(v___x_3998_, 1, v___x_3997_);
v_toApplicative_3999_ = lean_ctor_get(v_inst_3974_, 0);
lean_inc_ref(v_toApplicative_3999_);
v_toBind_4000_ = lean_ctor_get(v_inst_3974_, 1);
lean_inc_n(v_toBind_4000_, 2);
lean_dec_ref(v_inst_3974_);
v_toPure_4001_ = lean_ctor_get(v_toApplicative_3999_, 1);
lean_inc_n(v_toPure_4001_, 2);
lean_dec_ref(v_toApplicative_3999_);
v___f_4002_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4002_, 0, v_toPure_4001_);
v___f_4003_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4003_, 0, v_toPure_4001_);
v___f_4004_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4004_, 0, v___y_3978_);
lean_closure_set(v___f_4004_, 1, v_toBind_4000_);
lean_closure_set(v___f_4004_, 2, v___f_4003_);
v___x_138__overap_4005_ = l_Lean_ImportedConsts_forM___redArg(v___x_3998_, v___y_3976_, v___f_4004_);
v___x_4006_ = lean_apply_1(v___x_138__overap_4005_, v___y_3977_);
v___x_4007_ = lean_apply_4(v_toBind_4000_, lean_box(0), lean_box(0), v___x_4006_, v___f_4002_);
return v___x_4007_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4008_){
_start:
{
lean_object* v___f_4009_; 
v___f_4009_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4009_, 0, v_inst_4008_);
return v___f_4009_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4010_, lean_object* v_00_u03b1_4011_, lean_object* v_inst_4012_){
_start:
{
lean_object* v___f_4013_; 
v___f_4013_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4013_, 0, v_inst_4012_);
return v___f_4013_;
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
