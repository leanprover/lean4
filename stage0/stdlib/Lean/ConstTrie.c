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
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_foldlM__unattach_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_foldlM__unattach_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_map__unattach_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_map__unattach_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findFirst_x3f_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findFirst_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter___redArg(lean_object* v_x_590_, lean_object* v_h__1_591_, lean_object* v_h__2_592_, lean_object* v_h__3_593_){
_start:
{
switch(lean_obj_tag(v_x_590_))
{
case 0:
{
lean_object* v_key_594_; lean_object* v_val_595_; lean_object* v___x_596_; 
lean_dec(v_h__3_593_);
lean_dec(v_h__2_592_);
v_key_594_ = lean_ctor_get(v_x_590_, 0);
lean_inc(v_key_594_);
v_val_595_ = lean_ctor_get(v_x_590_, 1);
lean_inc(v_val_595_);
lean_dec_ref_known(v_x_590_, 2);
v___x_596_ = lean_apply_2(v_h__1_591_, v_key_594_, v_val_595_);
return v___x_596_;
}
case 1:
{
lean_object* v_key_597_; lean_object* v_children_598_; lean_object* v___x_599_; 
lean_dec(v_h__3_593_);
lean_dec(v_h__1_591_);
v_key_597_ = lean_ctor_get(v_x_590_, 0);
lean_inc(v_key_597_);
v_children_598_ = lean_ctor_get(v_x_590_, 1);
lean_inc_ref(v_children_598_);
lean_dec_ref_known(v_x_590_, 2);
v___x_599_ = lean_apply_2(v_h__2_592_, v_key_597_, v_children_598_);
return v___x_599_;
}
default: 
{
lean_object* v_key_600_; lean_object* v_val_601_; lean_object* v_children_602_; lean_object* v___x_603_; 
lean_dec(v_h__2_592_);
lean_dec(v_h__1_591_);
v_key_600_ = lean_ctor_get(v_x_590_, 0);
lean_inc(v_key_600_);
v_val_601_ = lean_ctor_get(v_x_590_, 1);
lean_inc(v_val_601_);
v_children_602_ = lean_ctor_get(v_x_590_, 2);
lean_inc_ref(v_children_602_);
lean_dec_ref_known(v_x_590_, 3);
v___x_603_ = lean_apply_3(v_h__3_593_, v_key_600_, v_val_601_, v_children_602_);
return v___x_603_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_key_match__1_splitter(lean_object* v_00_u03b1_604_, lean_object* v_motive_605_, lean_object* v_x_606_, lean_object* v_h__1_607_, lean_object* v_h__2_608_, lean_object* v_h__3_609_){
_start:
{
switch(lean_obj_tag(v_x_606_))
{
case 0:
{
lean_object* v_key_610_; lean_object* v_val_611_; lean_object* v___x_612_; 
lean_dec(v_h__3_609_);
lean_dec(v_h__2_608_);
v_key_610_ = lean_ctor_get(v_x_606_, 0);
lean_inc(v_key_610_);
v_val_611_ = lean_ctor_get(v_x_606_, 1);
lean_inc(v_val_611_);
lean_dec_ref_known(v_x_606_, 2);
v___x_612_ = lean_apply_2(v_h__1_607_, v_key_610_, v_val_611_);
return v___x_612_;
}
case 1:
{
lean_object* v_key_613_; lean_object* v_children_614_; lean_object* v___x_615_; 
lean_dec(v_h__3_609_);
lean_dec(v_h__1_607_);
v_key_613_ = lean_ctor_get(v_x_606_, 0);
lean_inc(v_key_613_);
v_children_614_ = lean_ctor_get(v_x_606_, 1);
lean_inc_ref(v_children_614_);
lean_dec_ref_known(v_x_606_, 2);
v___x_615_ = lean_apply_2(v_h__2_608_, v_key_613_, v_children_614_);
return v___x_615_;
}
default: 
{
lean_object* v_key_616_; lean_object* v_val_617_; lean_object* v_children_618_; lean_object* v___x_619_; 
lean_dec(v_h__2_608_);
lean_dec(v_h__1_607_);
v_key_616_ = lean_ctor_get(v_x_606_, 0);
lean_inc(v_key_616_);
v_val_617_ = lean_ctor_get(v_x_606_, 1);
lean_inc(v_val_617_);
v_children_618_ = lean_ctor_get(v_x_606_, 2);
lean_inc_ref(v_children_618_);
lean_dec_ref_known(v_x_606_, 3);
v___x_619_ = lean_apply_3(v_h__3_609_, v_key_616_, v_val_617_, v_children_618_);
return v___x_619_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_foldlM__unattach_match__1_splitter___redArg(lean_object* v_x_620_, lean_object* v_h__1_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = lean_apply_2(v_h__1_621_, v_x_620_, lean_box(0));
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_foldlM__unattach_match__1_splitter(lean_object* v_00_u03b1_623_, lean_object* v_P_624_, lean_object* v_motive_625_, lean_object* v_x_626_, lean_object* v_h__1_627_){
_start:
{
lean_object* v___x_628_; 
v___x_628_ = lean_apply_2(v_h__1_627_, v_x_626_, lean_box(0));
return v___x_628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(lean_object* v_x_629_){
_start:
{
if (lean_obj_tag(v_x_629_) == 0)
{
return v_x_629_;
}
else
{
lean_object* v_pre_630_; 
v_pre_630_ = lean_ctor_get(v_x_629_, 0);
lean_inc(v_pre_630_);
return v_pre_630_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf___boxed(lean_object* v_x_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(v_x_631_);
lean_dec(v_x_631_);
return v_res_632_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(lean_object* v_a_633_, lean_object* v_x_634_){
_start:
{
if (lean_obj_tag(v_x_634_) == 0)
{
uint8_t v___x_635_; 
v___x_635_ = 0;
return v___x_635_;
}
else
{
lean_object* v_key_636_; lean_object* v_tail_637_; uint8_t v___x_638_; 
v_key_636_ = lean_ctor_get(v_x_634_, 0);
v_tail_637_ = lean_ctor_get(v_x_634_, 2);
v___x_638_ = lean_name_eq(v_key_636_, v_a_633_);
if (v___x_638_ == 0)
{
v_x_634_ = v_tail_637_;
goto _start;
}
else
{
return v___x_638_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg___boxed(lean_object* v_a_640_, lean_object* v_x_641_){
_start:
{
uint8_t v_res_642_; lean_object* v_r_643_; 
v_res_642_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_640_, v_x_641_);
lean_dec(v_x_641_);
lean_dec(v_a_640_);
v_r_643_ = lean_box(v_res_642_);
return v_r_643_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(lean_object* v_m_644_, lean_object* v_a_645_){
_start:
{
lean_object* v_buckets_646_; lean_object* v___x_647_; uint64_t v___y_649_; 
v_buckets_646_ = lean_ctor_get(v_m_644_, 1);
v___x_647_ = lean_array_get_size(v_buckets_646_);
if (lean_obj_tag(v_a_645_) == 0)
{
uint64_t v___x_663_; 
v___x_663_ = 1723ULL;
v___y_649_ = v___x_663_;
goto v___jp_648_;
}
else
{
uint64_t v_hash_664_; 
v_hash_664_ = lean_ctor_get_uint64(v_a_645_, sizeof(void*)*2);
v___y_649_ = v_hash_664_;
goto v___jp_648_;
}
v___jp_648_:
{
uint64_t v___x_650_; uint64_t v___x_651_; uint64_t v_fold_652_; uint64_t v___x_653_; uint64_t v___x_654_; uint64_t v___x_655_; size_t v___x_656_; size_t v___x_657_; size_t v___x_658_; size_t v___x_659_; size_t v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v___x_650_ = 32ULL;
v___x_651_ = lean_uint64_shift_right(v___y_649_, v___x_650_);
v_fold_652_ = lean_uint64_xor(v___y_649_, v___x_651_);
v___x_653_ = 16ULL;
v___x_654_ = lean_uint64_shift_right(v_fold_652_, v___x_653_);
v___x_655_ = lean_uint64_xor(v_fold_652_, v___x_654_);
v___x_656_ = lean_uint64_to_usize(v___x_655_);
v___x_657_ = lean_usize_of_nat(v___x_647_);
v___x_658_ = ((size_t)1ULL);
v___x_659_ = lean_usize_sub(v___x_657_, v___x_658_);
v___x_660_ = lean_usize_land(v___x_656_, v___x_659_);
v___x_661_ = lean_array_uget_borrowed(v_buckets_646_, v___x_660_);
v___x_662_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_645_, v___x_661_);
return v___x_662_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg___boxed(lean_object* v_m_665_, lean_object* v_a_666_){
_start:
{
uint8_t v_res_667_; lean_object* v_r_668_; 
v_res_667_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_665_, v_a_666_);
lean_dec(v_a_666_);
lean_dec_ref(v_m_665_);
v_r_668_ = lean_box(v_res_667_);
return v_r_668_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_669_, lean_object* v_x_670_){
_start:
{
if (lean_obj_tag(v_x_670_) == 0)
{
return v_x_669_;
}
else
{
lean_object* v_key_671_; lean_object* v_value_672_; lean_object* v_tail_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_699_; 
v_key_671_ = lean_ctor_get(v_x_670_, 0);
v_value_672_ = lean_ctor_get(v_x_670_, 1);
v_tail_673_ = lean_ctor_get(v_x_670_, 2);
v_isSharedCheck_699_ = !lean_is_exclusive(v_x_670_);
if (v_isSharedCheck_699_ == 0)
{
v___x_675_ = v_x_670_;
v_isShared_676_ = v_isSharedCheck_699_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_tail_673_);
lean_inc(v_value_672_);
lean_inc(v_key_671_);
lean_dec(v_x_670_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_699_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_677_; uint64_t v___y_679_; 
v___x_677_ = lean_array_get_size(v_x_669_);
if (lean_obj_tag(v_key_671_) == 0)
{
uint64_t v___x_697_; 
v___x_697_ = 1723ULL;
v___y_679_ = v___x_697_;
goto v___jp_678_;
}
else
{
uint64_t v_hash_698_; 
v_hash_698_ = lean_ctor_get_uint64(v_key_671_, sizeof(void*)*2);
v___y_679_ = v_hash_698_;
goto v___jp_678_;
}
v___jp_678_:
{
uint64_t v___x_680_; uint64_t v___x_681_; uint64_t v_fold_682_; uint64_t v___x_683_; uint64_t v___x_684_; uint64_t v___x_685_; size_t v___x_686_; size_t v___x_687_; size_t v___x_688_; size_t v___x_689_; size_t v___x_690_; lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_680_ = 32ULL;
v___x_681_ = lean_uint64_shift_right(v___y_679_, v___x_680_);
v_fold_682_ = lean_uint64_xor(v___y_679_, v___x_681_);
v___x_683_ = 16ULL;
v___x_684_ = lean_uint64_shift_right(v_fold_682_, v___x_683_);
v___x_685_ = lean_uint64_xor(v_fold_682_, v___x_684_);
v___x_686_ = lean_uint64_to_usize(v___x_685_);
v___x_687_ = lean_usize_of_nat(v___x_677_);
v___x_688_ = ((size_t)1ULL);
v___x_689_ = lean_usize_sub(v___x_687_, v___x_688_);
v___x_690_ = lean_usize_land(v___x_686_, v___x_689_);
v___x_691_ = lean_array_uget_borrowed(v_x_669_, v___x_690_);
lean_inc(v___x_691_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 2, v___x_691_);
v___x_693_ = v___x_675_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_key_671_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_value_672_);
lean_ctor_set(v_reuseFailAlloc_696_, 2, v___x_691_);
v___x_693_ = v_reuseFailAlloc_696_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_694_; 
v___x_694_ = lean_array_uset(v_x_669_, v___x_690_, v___x_693_);
v_x_669_ = v___x_694_;
v_x_670_ = v_tail_673_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(lean_object* v_i_700_, lean_object* v_source_701_, lean_object* v_target_702_){
_start:
{
lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_703_ = lean_array_get_size(v_source_701_);
v___x_704_ = lean_nat_dec_lt(v_i_700_, v___x_703_);
if (v___x_704_ == 0)
{
lean_dec_ref(v_source_701_);
lean_dec(v_i_700_);
return v_target_702_;
}
else
{
lean_object* v_es_705_; lean_object* v___x_706_; lean_object* v_source_707_; lean_object* v_target_708_; lean_object* v___x_709_; lean_object* v___x_710_; 
v_es_705_ = lean_array_fget(v_source_701_, v_i_700_);
v___x_706_ = lean_box(0);
v_source_707_ = lean_array_fset(v_source_701_, v_i_700_, v___x_706_);
v_target_708_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_target_702_, v_es_705_);
v___x_709_ = lean_unsigned_to_nat(1u);
v___x_710_ = lean_nat_add(v_i_700_, v___x_709_);
lean_dec(v_i_700_);
v_i_700_ = v___x_710_;
v_source_701_ = v_source_707_;
v_target_702_ = v_target_708_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(lean_object* v_data_712_){
_start:
{
lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v_nbuckets_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_713_ = lean_array_get_size(v_data_712_);
v___x_714_ = lean_unsigned_to_nat(2u);
v_nbuckets_715_ = lean_nat_mul(v___x_713_, v___x_714_);
v___x_716_ = lean_unsigned_to_nat(0u);
v___x_717_ = lean_box(0);
v___x_718_ = lean_mk_array(v_nbuckets_715_, v___x_717_);
v___x_719_ = lean_array_propagate_mark(v_data_712_, v___x_718_);
v___x_720_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v___x_716_, v_data_712_, v___x_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(lean_object* v_m_721_, lean_object* v_a_722_, lean_object* v_b_723_){
_start:
{
lean_object* v_size_724_; lean_object* v_buckets_725_; lean_object* v___x_726_; uint64_t v___y_728_; 
v_size_724_ = lean_ctor_get(v_m_721_, 0);
v_buckets_725_ = lean_ctor_get(v_m_721_, 1);
v___x_726_ = lean_array_get_size(v_buckets_725_);
if (lean_obj_tag(v_a_722_) == 0)
{
uint64_t v___x_765_; 
v___x_765_ = 1723ULL;
v___y_728_ = v___x_765_;
goto v___jp_727_;
}
else
{
uint64_t v_hash_766_; 
v_hash_766_ = lean_ctor_get_uint64(v_a_722_, sizeof(void*)*2);
v___y_728_ = v_hash_766_;
goto v___jp_727_;
}
v___jp_727_:
{
uint64_t v___x_729_; uint64_t v___x_730_; uint64_t v_fold_731_; uint64_t v___x_732_; uint64_t v___x_733_; uint64_t v___x_734_; size_t v___x_735_; size_t v___x_736_; size_t v___x_737_; size_t v___x_738_; size_t v___x_739_; lean_object* v_bkt_740_; uint8_t v___x_741_; 
v___x_729_ = 32ULL;
v___x_730_ = lean_uint64_shift_right(v___y_728_, v___x_729_);
v_fold_731_ = lean_uint64_xor(v___y_728_, v___x_730_);
v___x_732_ = 16ULL;
v___x_733_ = lean_uint64_shift_right(v_fold_731_, v___x_732_);
v___x_734_ = lean_uint64_xor(v_fold_731_, v___x_733_);
v___x_735_ = lean_uint64_to_usize(v___x_734_);
v___x_736_ = lean_usize_of_nat(v___x_726_);
v___x_737_ = ((size_t)1ULL);
v___x_738_ = lean_usize_sub(v___x_736_, v___x_737_);
v___x_739_ = lean_usize_land(v___x_735_, v___x_738_);
v_bkt_740_ = lean_array_uget_borrowed(v_buckets_725_, v___x_739_);
v___x_741_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_722_, v_bkt_740_);
if (v___x_741_ == 0)
{
lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_762_; 
lean_inc_ref(v_buckets_725_);
lean_inc(v_size_724_);
v_isSharedCheck_762_ = !lean_is_exclusive(v_m_721_);
if (v_isSharedCheck_762_ == 0)
{
lean_object* v_unused_763_; lean_object* v_unused_764_; 
v_unused_763_ = lean_ctor_get(v_m_721_, 1);
lean_dec(v_unused_763_);
v_unused_764_ = lean_ctor_get(v_m_721_, 0);
lean_dec(v_unused_764_);
v___x_743_ = v_m_721_;
v_isShared_744_ = v_isSharedCheck_762_;
goto v_resetjp_742_;
}
else
{
lean_dec(v_m_721_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_762_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_745_; lean_object* v_size_x27_746_; lean_object* v___x_747_; lean_object* v_buckets_x27_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_745_ = lean_unsigned_to_nat(1u);
v_size_x27_746_ = lean_nat_add(v_size_724_, v___x_745_);
lean_dec(v_size_724_);
lean_inc(v_bkt_740_);
v___x_747_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_747_, 0, v_a_722_);
lean_ctor_set(v___x_747_, 1, v_b_723_);
lean_ctor_set(v___x_747_, 2, v_bkt_740_);
v_buckets_x27_748_ = lean_array_uset(v_buckets_725_, v___x_739_, v___x_747_);
v___x_749_ = lean_unsigned_to_nat(4u);
v___x_750_ = lean_nat_mul(v_size_x27_746_, v___x_749_);
v___x_751_ = lean_unsigned_to_nat(3u);
v___x_752_ = lean_nat_div(v___x_750_, v___x_751_);
lean_dec(v___x_750_);
v___x_753_ = lean_array_get_size(v_buckets_x27_748_);
v___x_754_ = lean_nat_dec_le(v___x_752_, v___x_753_);
lean_dec(v___x_752_);
if (v___x_754_ == 0)
{
lean_object* v_val_755_; lean_object* v___x_757_; 
v_val_755_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_748_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 1, v_val_755_);
lean_ctor_set(v___x_743_, 0, v_size_x27_746_);
v___x_757_ = v___x_743_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_size_x27_746_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_val_755_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
else
{
lean_object* v___x_760_; 
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 1, v_buckets_x27_748_);
lean_ctor_set(v___x_743_, 0, v_size_x27_746_);
v___x_760_ = v___x_743_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v_size_x27_746_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_buckets_x27_748_);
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
else
{
lean_dec(v_b_723_);
lean_dec(v_a_722_);
return v_m_721_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(lean_object* v_cur_769_, lean_object* v_cs_x3f_770_){
_start:
{
lean_object* v___y_772_; 
if (lean_obj_tag(v_cs_x3f_770_) == 0)
{
lean_object* v___x_775_; 
v___x_775_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_772_ = v___x_775_;
goto v___jp_771_;
}
else
{
lean_object* v_val_776_; 
v_val_776_ = lean_ctor_get(v_cs_x3f_770_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v_cs_x3f_770_, 1);
v___y_772_ = v_val_776_;
goto v___jp_771_;
}
v___jp_771_:
{
lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_773_ = lean_array_push(v___y_772_, v_cur_769_);
v___x_774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_774_, 0, v___x_773_);
return v___x_774_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(lean_object* v_cur_777_, lean_object* v_a_778_, lean_object* v_x_779_){
_start:
{
if (lean_obj_tag(v_x_779_) == 0)
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v_val_782_; lean_object* v___x_783_; 
v___x_780_ = lean_box(0);
v___x_781_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_777_, v___x_780_);
v_val_782_ = lean_ctor_get(v___x_781_, 0);
lean_inc(v_val_782_);
lean_dec(v___x_781_);
v___x_783_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_783_, 0, v_a_778_);
lean_ctor_set(v___x_783_, 1, v_val_782_);
lean_ctor_set(v___x_783_, 2, v_x_779_);
return v___x_783_;
}
else
{
lean_object* v_key_784_; lean_object* v_value_785_; lean_object* v_tail_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_801_; 
v_key_784_ = lean_ctor_get(v_x_779_, 0);
v_value_785_ = lean_ctor_get(v_x_779_, 1);
v_tail_786_ = lean_ctor_get(v_x_779_, 2);
v_isSharedCheck_801_ = !lean_is_exclusive(v_x_779_);
if (v_isSharedCheck_801_ == 0)
{
v___x_788_ = v_x_779_;
v_isShared_789_ = v_isSharedCheck_801_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_tail_786_);
lean_inc(v_value_785_);
lean_inc(v_key_784_);
lean_dec(v_x_779_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_801_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
uint8_t v___x_790_; 
v___x_790_ = lean_name_eq(v_key_784_, v_a_778_);
if (v___x_790_ == 0)
{
lean_object* v_tail_791_; lean_object* v___x_793_; 
v_tail_791_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_777_, v_a_778_, v_tail_786_);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 2, v_tail_791_);
v___x_793_ = v___x_788_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v_key_784_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v_value_785_);
lean_ctor_set(v_reuseFailAlloc_794_, 2, v_tail_791_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v_val_797_; lean_object* v___x_799_; 
lean_dec(v_key_784_);
v___x_795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_795_, 0, v_value_785_);
v___x_796_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_777_, v___x_795_);
v_val_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc(v_val_797_);
lean_dec(v___x_796_);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 1, v_val_797_);
lean_ctor_set(v___x_788_, 0, v_a_778_);
v___x_799_ = v___x_788_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v_a_778_);
lean_ctor_set(v_reuseFailAlloc_800_, 1, v_val_797_);
lean_ctor_set(v_reuseFailAlloc_800_, 2, v_tail_786_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(lean_object* v_cur_802_, lean_object* v_m_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___y_806_; size_t v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v_size_812_; lean_object* v_buckets_813_; lean_object* v___x_815_; uint8_t v_isShared_816_; uint8_t v_isSharedCheck_860_; 
v_size_812_ = lean_ctor_get(v_m_803_, 0);
v_buckets_813_ = lean_ctor_get(v_m_803_, 1);
v_isSharedCheck_860_ = !lean_is_exclusive(v_m_803_);
if (v_isSharedCheck_860_ == 0)
{
v___x_815_ = v_m_803_;
v_isShared_816_ = v_isSharedCheck_860_;
goto v_resetjp_814_;
}
else
{
lean_inc(v_buckets_813_);
lean_inc(v_size_812_);
lean_dec(v_m_803_);
v___x_815_ = lean_box(0);
v_isShared_816_ = v_isSharedCheck_860_;
goto v_resetjp_814_;
}
v___jp_805_:
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = lean_array_uset(v___y_808_, v___y_807_, v___y_806_);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v___y_809_);
lean_ctor_set(v___x_811_, 1, v___x_810_);
return v___x_811_;
}
v_resetjp_814_:
{
lean_object* v___x_817_; uint64_t v___y_819_; 
v___x_817_ = lean_array_get_size(v_buckets_813_);
if (lean_obj_tag(v_a_804_) == 0)
{
uint64_t v___x_858_; 
v___x_858_ = 1723ULL;
v___y_819_ = v___x_858_;
goto v___jp_818_;
}
else
{
uint64_t v_hash_859_; 
v_hash_859_ = lean_ctor_get_uint64(v_a_804_, sizeof(void*)*2);
v___y_819_ = v_hash_859_;
goto v___jp_818_;
}
v___jp_818_:
{
uint64_t v___x_820_; uint64_t v___x_821_; uint64_t v_fold_822_; uint64_t v___x_823_; uint64_t v___x_824_; uint64_t v___x_825_; size_t v___x_826_; size_t v___x_827_; size_t v___x_828_; size_t v___x_829_; size_t v___x_830_; lean_object* v_bkt_831_; uint8_t v___x_832_; 
v___x_820_ = 32ULL;
v___x_821_ = lean_uint64_shift_right(v___y_819_, v___x_820_);
v_fold_822_ = lean_uint64_xor(v___y_819_, v___x_821_);
v___x_823_ = 16ULL;
v___x_824_ = lean_uint64_shift_right(v_fold_822_, v___x_823_);
v___x_825_ = lean_uint64_xor(v_fold_822_, v___x_824_);
v___x_826_ = lean_uint64_to_usize(v___x_825_);
v___x_827_ = lean_usize_of_nat(v___x_817_);
v___x_828_ = ((size_t)1ULL);
v___x_829_ = lean_usize_sub(v___x_827_, v___x_828_);
v___x_830_ = lean_usize_land(v___x_826_, v___x_829_);
v_bkt_831_ = lean_array_uget_borrowed(v_buckets_813_, v___x_830_);
v___x_832_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_804_, v_bkt_831_);
if (v___x_832_ == 0)
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v_size_x27_836_; lean_object* v___x_837_; lean_object* v_buckets_x27_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; uint8_t v___x_844_; 
v___x_833_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___x_834_ = lean_array_push(v___x_833_, v_cur_802_);
v___x_835_ = lean_unsigned_to_nat(1u);
v_size_x27_836_ = lean_nat_add(v_size_812_, v___x_835_);
lean_dec(v_size_812_);
lean_inc(v_bkt_831_);
v___x_837_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_837_, 0, v_a_804_);
lean_ctor_set(v___x_837_, 1, v___x_834_);
lean_ctor_set(v___x_837_, 2, v_bkt_831_);
v_buckets_x27_838_ = lean_array_uset(v_buckets_813_, v___x_830_, v___x_837_);
v___x_839_ = lean_unsigned_to_nat(4u);
v___x_840_ = lean_nat_mul(v_size_x27_836_, v___x_839_);
v___x_841_ = lean_unsigned_to_nat(3u);
v___x_842_ = lean_nat_div(v___x_840_, v___x_841_);
lean_dec(v___x_840_);
v___x_843_ = lean_array_get_size(v_buckets_x27_838_);
v___x_844_ = lean_nat_dec_le(v___x_842_, v___x_843_);
lean_dec(v___x_842_);
if (v___x_844_ == 0)
{
lean_object* v_val_845_; lean_object* v___x_847_; 
v_val_845_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_838_);
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 1, v_val_845_);
lean_ctor_set(v___x_815_, 0, v_size_x27_836_);
v___x_847_ = v___x_815_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_size_x27_836_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_val_845_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
else
{
lean_object* v___x_850_; 
if (v_isShared_816_ == 0)
{
lean_ctor_set(v___x_815_, 1, v_buckets_x27_838_);
lean_ctor_set(v___x_815_, 0, v_size_x27_836_);
v___x_850_ = v___x_815_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_size_x27_836_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_buckets_x27_838_);
v___x_850_ = v_reuseFailAlloc_851_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
return v___x_850_;
}
}
}
else
{
lean_object* v___x_852_; lean_object* v_buckets_x27_853_; lean_object* v_bkt_x27_854_; uint8_t v___x_855_; 
lean_inc(v_bkt_831_);
lean_del_object(v___x_815_);
v___x_852_ = lean_box(0);
v_buckets_x27_853_ = lean_array_uset(v_buckets_813_, v___x_830_, v___x_852_);
lean_inc(v_a_804_);
v_bkt_x27_854_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_802_, v_a_804_, v_bkt_831_);
v___x_855_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_804_, v_bkt_x27_854_);
lean_dec(v_a_804_);
if (v___x_855_ == 0)
{
lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_856_ = lean_unsigned_to_nat(1u);
v___x_857_ = lean_nat_sub(v_size_812_, v___x_856_);
lean_dec(v_size_812_);
v___y_806_ = v_bkt_x27_854_;
v___y_807_ = v___x_830_;
v___y_808_ = v_buckets_x27_853_;
v___y_809_ = v___x_857_;
goto v___jp_805_;
}
else
{
v___y_806_ = v_bkt_x27_854_;
v___y_807_ = v___x_830_;
v___y_808_ = v_buckets_x27_853_;
v___y_809_ = v_size_812_;
goto v___jp_805_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(lean_object* v_b_861_, lean_object* v_cur_862_){
_start:
{
lean_object* v___x_863_; uint8_t v___x_864_; 
v___x_863_ = lean_box(0);
v___x_864_ = lean_name_eq(v_cur_862_, v___x_863_);
if (v___x_864_ == 0)
{
lean_object* v_values_865_; lean_object* v_seen_866_; lean_object* v_children_867_; uint8_t v___x_868_; 
v_values_865_ = lean_ctor_get(v_b_861_, 0);
v_seen_866_ = lean_ctor_get(v_b_861_, 1);
v_children_867_ = lean_ctor_get(v_b_861_, 2);
v___x_868_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_seen_866_, v_cur_862_);
if (v___x_868_ == 0)
{
lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_882_; 
lean_inc_ref(v_children_867_);
lean_inc_ref(v_seen_866_);
lean_inc_ref(v_values_865_);
v_isSharedCheck_882_ = !lean_is_exclusive(v_b_861_);
if (v_isSharedCheck_882_ == 0)
{
lean_object* v_unused_883_; lean_object* v_unused_884_; lean_object* v_unused_885_; 
v_unused_883_ = lean_ctor_get(v_b_861_, 2);
lean_dec(v_unused_883_);
v_unused_884_ = lean_ctor_get(v_b_861_, 1);
lean_dec(v_unused_884_);
v_unused_885_ = lean_ctor_get(v_b_861_, 0);
lean_dec(v_unused_885_);
v___x_870_ = v_b_861_;
v_isShared_871_ = v_isSharedCheck_882_;
goto v_resetjp_869_;
}
else
{
lean_dec(v_b_861_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_882_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___y_875_; 
v___x_872_ = lean_box(0);
lean_inc(v_cur_862_);
v___x_873_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_seen_866_, v_cur_862_, v___x_872_);
if (lean_obj_tag(v_cur_862_) == 0)
{
v___y_875_ = v_cur_862_;
goto v___jp_874_;
}
else
{
lean_object* v_pre_881_; 
v_pre_881_ = lean_ctor_get(v_cur_862_, 0);
lean_inc(v_pre_881_);
v___y_875_ = v_pre_881_;
goto v___jp_874_;
}
v___jp_874_:
{
lean_object* v___x_876_; lean_object* v___x_878_; 
lean_inc(v___y_875_);
v___x_876_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(v_cur_862_, v_children_867_, v___y_875_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 2, v___x_876_);
lean_ctor_set(v___x_870_, 1, v___x_873_);
v___x_878_ = v___x_870_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_values_865_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v___x_873_);
lean_ctor_set(v_reuseFailAlloc_880_, 2, v___x_876_);
v___x_878_ = v_reuseFailAlloc_880_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
v_b_861_ = v___x_878_;
v_cur_862_ = v___y_875_;
goto _start;
}
}
}
}
else
{
lean_dec(v_cur_862_);
return v_b_861_;
}
}
else
{
lean_dec(v_cur_862_);
return v_b_861_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName(lean_object* v_00_u03b1_886_, lean_object* v_b_887_, lean_object* v_cur_888_){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_887_, v_cur_888_);
return v___x_889_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(lean_object* v_00_u03b2_890_, lean_object* v_m_891_, lean_object* v_a_892_){
_start:
{
uint8_t v___x_893_; 
v___x_893_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_891_, v_a_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___boxed(lean_object* v_00_u03b2_894_, lean_object* v_m_895_, lean_object* v_a_896_){
_start:
{
uint8_t v_res_897_; lean_object* v_r_898_; 
v_res_897_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(v_00_u03b2_894_, v_m_895_, v_a_896_);
lean_dec(v_a_896_);
lean_dec_ref(v_m_895_);
v_r_898_ = lean_box(v_res_897_);
return v_r_898_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1(lean_object* v_00_u03b2_899_, lean_object* v_m_900_, lean_object* v_a_901_, lean_object* v_b_902_){
_start:
{
lean_object* v___x_903_; 
v___x_903_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_m_900_, v_a_901_, v_b_902_);
return v___x_903_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(lean_object* v_00_u03b2_904_, lean_object* v_a_905_, lean_object* v_x_906_){
_start:
{
uint8_t v___x_907_; 
v___x_907_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_905_, v_x_906_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_908_, lean_object* v_a_909_, lean_object* v_x_910_){
_start:
{
uint8_t v_res_911_; lean_object* v_r_912_; 
v_res_911_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(v_00_u03b2_908_, v_a_909_, v_x_910_);
lean_dec(v_x_910_);
lean_dec(v_a_909_);
v_r_912_ = lean_box(v_res_911_);
return v_r_912_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2(lean_object* v_00_u03b2_913_, lean_object* v_data_914_){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_data_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_916_, lean_object* v_i_917_, lean_object* v_source_918_, lean_object* v_target_919_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v_i_917_, v_source_918_, v_target_919_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_921_, lean_object* v_x_922_, lean_object* v_x_923_){
_start:
{
lean_object* v___x_924_; 
v___x_924_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_x_922_, v_x_923_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object* v_a_925_, lean_object* v_x_926_){
_start:
{
if (lean_obj_tag(v_x_926_) == 0)
{
lean_object* v___x_927_; 
v___x_927_ = lean_box(0);
return v___x_927_;
}
else
{
lean_object* v_key_928_; lean_object* v_value_929_; lean_object* v_tail_930_; uint8_t v___x_931_; 
v_key_928_ = lean_ctor_get(v_x_926_, 0);
v_value_929_ = lean_ctor_get(v_x_926_, 1);
v_tail_930_ = lean_ctor_get(v_x_926_, 2);
v___x_931_ = lean_name_eq(v_key_928_, v_a_925_);
if (v___x_931_ == 0)
{
v_x_926_ = v_tail_930_;
goto _start;
}
else
{
lean_object* v___x_933_; 
lean_inc(v_value_929_);
v___x_933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_933_, 0, v_value_929_);
return v___x_933_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object* v_a_934_, lean_object* v_x_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_934_, v_x_935_);
lean_dec(v_x_935_);
lean_dec(v_a_934_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object* v_m_937_, lean_object* v_a_938_){
_start:
{
lean_object* v_buckets_939_; lean_object* v___x_940_; uint64_t v___y_942_; 
v_buckets_939_ = lean_ctor_get(v_m_937_, 1);
v___x_940_ = lean_array_get_size(v_buckets_939_);
if (lean_obj_tag(v_a_938_) == 0)
{
uint64_t v___x_956_; 
v___x_956_ = 1723ULL;
v___y_942_ = v___x_956_;
goto v___jp_941_;
}
else
{
uint64_t v_hash_957_; 
v_hash_957_ = lean_ctor_get_uint64(v_a_938_, sizeof(void*)*2);
v___y_942_ = v_hash_957_;
goto v___jp_941_;
}
v___jp_941_:
{
uint64_t v___x_943_; uint64_t v___x_944_; uint64_t v_fold_945_; uint64_t v___x_946_; uint64_t v___x_947_; uint64_t v___x_948_; size_t v___x_949_; size_t v___x_950_; size_t v___x_951_; size_t v___x_952_; size_t v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_943_ = 32ULL;
v___x_944_ = lean_uint64_shift_right(v___y_942_, v___x_943_);
v_fold_945_ = lean_uint64_xor(v___y_942_, v___x_944_);
v___x_946_ = 16ULL;
v___x_947_ = lean_uint64_shift_right(v_fold_945_, v___x_946_);
v___x_948_ = lean_uint64_xor(v_fold_945_, v___x_947_);
v___x_949_ = lean_uint64_to_usize(v___x_948_);
v___x_950_ = lean_usize_of_nat(v___x_940_);
v___x_951_ = ((size_t)1ULL);
v___x_952_ = lean_usize_sub(v___x_950_, v___x_951_);
v___x_953_ = lean_usize_land(v___x_949_, v___x_952_);
v___x_954_ = lean_array_uget_borrowed(v_buckets_939_, v___x_953_);
v___x_955_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_938_, v___x_954_);
return v___x_955_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object* v_m_958_, lean_object* v_a_959_){
_start:
{
lean_object* v_res_960_; 
v_res_960_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_958_, v_a_959_);
lean_dec(v_a_959_);
lean_dec_ref(v_m_958_);
return v_res_960_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(lean_object* v_hi_961_, lean_object* v_pivot_962_, lean_object* v_as_963_, lean_object* v_i_964_, lean_object* v_k_965_){
_start:
{
uint64_t v___y_967_; uint64_t v___y_968_; uint64_t v___y_979_; lean_object* v___y_980_; uint64_t v___y_984_; lean_object* v___y_987_; uint8_t v___x_990_; 
v___x_990_ = lean_nat_dec_lt(v_k_965_, v_hi_961_);
if (v___x_990_ == 0)
{
lean_object* v___x_991_; lean_object* v___x_992_; 
lean_dec(v_k_965_);
v___x_991_ = lean_array_fswap(v_as_963_, v_i_964_, v_hi_961_);
v___x_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_992_, 0, v_i_964_);
lean_ctor_set(v___x_992_, 1, v___x_991_);
return v___x_992_;
}
else
{
lean_object* v___x_993_; lean_object* v_key_994_; 
v___x_993_ = lean_array_fget_borrowed(v_as_963_, v_k_965_);
v_key_994_ = lean_ctor_get(v___x_993_, 0);
lean_inc(v_key_994_);
v___y_987_ = v_key_994_;
goto v___jp_986_;
}
v___jp_966_:
{
uint8_t v___x_969_; 
v___x_969_ = lean_uint64_dec_lt(v___y_967_, v___y_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_970_ = lean_unsigned_to_nat(1u);
v___x_971_ = lean_nat_add(v_k_965_, v___x_970_);
lean_dec(v_k_965_);
v_k_965_ = v___x_971_;
goto _start;
}
else
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_973_ = lean_array_fswap(v_as_963_, v_i_964_, v_k_965_);
v___x_974_ = lean_unsigned_to_nat(1u);
v___x_975_ = lean_nat_add(v_i_964_, v___x_974_);
lean_dec(v_i_964_);
v___x_976_ = lean_nat_add(v_k_965_, v___x_974_);
lean_dec(v_k_965_);
v_as_963_ = v___x_973_;
v_i_964_ = v___x_975_;
v_k_965_ = v___x_976_;
goto _start;
}
}
v___jp_978_:
{
if (lean_obj_tag(v___y_980_) == 0)
{
uint64_t v___x_981_; 
v___x_981_ = 1723ULL;
v___y_967_ = v___y_979_;
v___y_968_ = v___x_981_;
goto v___jp_966_;
}
else
{
uint64_t v_hash_982_; 
v_hash_982_ = lean_ctor_get_uint64(v___y_980_, sizeof(void*)*2);
v___y_967_ = v___y_979_;
v___y_968_ = v_hash_982_;
goto v___jp_966_;
}
}
v___jp_983_:
{
lean_object* v_key_985_; 
v_key_985_ = lean_ctor_get(v_pivot_962_, 0);
v___y_979_ = v___y_984_;
v___y_980_ = v_key_985_;
goto v___jp_978_;
}
v___jp_986_:
{
if (lean_obj_tag(v___y_987_) == 0)
{
uint64_t v___x_988_; 
v___x_988_ = 1723ULL;
v___y_984_ = v___x_988_;
goto v___jp_983_;
}
else
{
uint64_t v_hash_989_; 
v_hash_989_ = lean_ctor_get_uint64(v___y_987_, sizeof(void*)*2);
lean_dec(v___y_987_);
v___y_984_ = v_hash_989_;
goto v___jp_983_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg___boxed(lean_object* v_hi_995_, lean_object* v_pivot_996_, lean_object* v_as_997_, lean_object* v_i_998_, lean_object* v_k_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_995_, v_pivot_996_, v_as_997_, v_i_998_, v_k_999_);
lean_dec_ref(v_pivot_996_);
lean_dec(v_hi_995_);
return v_res_1000_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(lean_object* v_c_u2081_1001_, lean_object* v_c_u2082_1002_){
_start:
{
uint64_t v___y_1004_; lean_object* v___y_1005_; uint64_t v___y_1011_; lean_object* v___y_1014_; lean_object* v_key_1017_; 
v_key_1017_ = lean_ctor_get(v_c_u2081_1001_, 0);
v___y_1014_ = v_key_1017_;
goto v___jp_1013_;
v___jp_1003_:
{
if (lean_obj_tag(v___y_1005_) == 0)
{
uint64_t v___x_1006_; uint8_t v___x_1007_; 
v___x_1006_ = 1723ULL;
v___x_1007_ = lean_uint64_dec_lt(v___y_1004_, v___x_1006_);
return v___x_1007_;
}
else
{
uint64_t v_hash_1008_; uint8_t v___x_1009_; 
v_hash_1008_ = lean_ctor_get_uint64(v___y_1005_, sizeof(void*)*2);
v___x_1009_ = lean_uint64_dec_lt(v___y_1004_, v_hash_1008_);
return v___x_1009_;
}
}
v___jp_1010_:
{
lean_object* v_key_1012_; 
v_key_1012_ = lean_ctor_get(v_c_u2082_1002_, 0);
v___y_1004_ = v___y_1011_;
v___y_1005_ = v_key_1012_;
goto v___jp_1003_;
}
v___jp_1013_:
{
if (lean_obj_tag(v___y_1014_) == 0)
{
uint64_t v___x_1015_; 
v___x_1015_ = 1723ULL;
v___y_1011_ = v___x_1015_;
goto v___jp_1010_;
}
else
{
uint64_t v_hash_1016_; 
v_hash_1016_ = lean_ctor_get_uint64(v___y_1014_, sizeof(void*)*2);
v___y_1011_ = v_hash_1016_;
goto v___jp_1010_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0___boxed(lean_object* v_c_u2081_1018_, lean_object* v_c_u2082_1019_){
_start:
{
uint8_t v_res_1020_; lean_object* v_r_1021_; 
v_res_1020_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v_c_u2081_1018_, v_c_u2082_1019_);
lean_dec_ref(v_c_u2082_1019_);
lean_dec_ref(v_c_u2081_1018_);
v_r_1021_ = lean_box(v_res_1020_);
return v_r_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object* v_n_1022_, lean_object* v_as_1023_, lean_object* v_lo_1024_, lean_object* v_hi_1025_){
_start:
{
lean_object* v___y_1027_; uint8_t v___x_1037_; 
v___x_1037_ = lean_nat_dec_lt(v_lo_1024_, v_hi_1025_);
if (v___x_1037_ == 0)
{
lean_dec(v_lo_1024_);
return v_as_1023_;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v_mid_1040_; lean_object* v___y_1042_; lean_object* v___y_1048_; lean_object* v___x_1053_; lean_object* v___x_1054_; uint8_t v___x_1055_; 
v___x_1038_ = lean_nat_add(v_lo_1024_, v_hi_1025_);
v___x_1039_ = lean_unsigned_to_nat(1u);
v_mid_1040_ = lean_nat_shiftr(v___x_1038_, v___x_1039_);
lean_dec(v___x_1038_);
v___x_1053_ = lean_array_fget_borrowed(v_as_1023_, v_mid_1040_);
v___x_1054_ = lean_array_fget_borrowed(v_as_1023_, v_lo_1024_);
v___x_1055_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1053_, v___x_1054_);
if (v___x_1055_ == 0)
{
v___y_1048_ = v_as_1023_;
goto v___jp_1047_;
}
else
{
lean_object* v___x_1056_; 
v___x_1056_ = lean_array_fswap(v_as_1023_, v_lo_1024_, v_mid_1040_);
v___y_1048_ = v___x_1056_;
goto v___jp_1047_;
}
v___jp_1041_:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; uint8_t v___x_1045_; 
v___x_1043_ = lean_array_fget_borrowed(v___y_1042_, v_mid_1040_);
v___x_1044_ = lean_array_fget_borrowed(v___y_1042_, v_hi_1025_);
v___x_1045_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1043_, v___x_1044_);
if (v___x_1045_ == 0)
{
lean_dec(v_mid_1040_);
v___y_1027_ = v___y_1042_;
goto v___jp_1026_;
}
else
{
lean_object* v___x_1046_; 
v___x_1046_ = lean_array_fswap(v___y_1042_, v_mid_1040_, v_hi_1025_);
lean_dec(v_mid_1040_);
v___y_1027_ = v___x_1046_;
goto v___jp_1026_;
}
}
v___jp_1047_:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1049_ = lean_array_fget_borrowed(v___y_1048_, v_hi_1025_);
v___x_1050_ = lean_array_fget_borrowed(v___y_1048_, v_lo_1024_);
v___x_1051_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1049_, v___x_1050_);
if (v___x_1051_ == 0)
{
v___y_1042_ = v___y_1048_;
goto v___jp_1041_;
}
else
{
lean_object* v___x_1052_; 
v___x_1052_ = lean_array_fswap(v___y_1048_, v_lo_1024_, v_hi_1025_);
v___y_1042_ = v___x_1052_;
goto v___jp_1041_;
}
}
}
v___jp_1026_:
{
lean_object* v_pivot_1028_; lean_object* v___x_1029_; lean_object* v_fst_1030_; lean_object* v_snd_1031_; uint8_t v___x_1032_; 
v_pivot_1028_ = lean_array_fget(v___y_1027_, v_hi_1025_);
lean_inc_n(v_lo_1024_, 2);
v___x_1029_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1025_, v_pivot_1028_, v___y_1027_, v_lo_1024_, v_lo_1024_);
lean_dec(v_pivot_1028_);
v_fst_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_fst_1030_);
v_snd_1031_ = lean_ctor_get(v___x_1029_, 1);
lean_inc(v_snd_1031_);
lean_dec_ref(v___x_1029_);
v___x_1032_ = lean_nat_dec_le(v_hi_1025_, v_fst_1030_);
if (v___x_1032_ == 0)
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1033_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1022_, v_snd_1031_, v_lo_1024_, v_fst_1030_);
v___x_1034_ = lean_unsigned_to_nat(1u);
v___x_1035_ = lean_nat_add(v_fst_1030_, v___x_1034_);
lean_dec(v_fst_1030_);
v_as_1023_ = v___x_1033_;
v_lo_1024_ = v___x_1035_;
goto _start;
}
else
{
lean_dec(v_fst_1030_);
lean_dec(v_lo_1024_);
return v_snd_1031_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object* v_n_1057_, lean_object* v_as_1058_, lean_object* v_lo_1059_, lean_object* v_hi_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1057_, v_as_1058_, v_lo_1059_, v_hi_1060_);
lean_dec(v_hi_1060_);
lean_dec(v_n_1057_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object* v_b_1062_, lean_object* v_key_1063_, lean_object* v_x_1064_){
_start:
{
lean_object* v_zero_1065_; uint8_t v_isZero_1066_; 
v_zero_1065_ = lean_unsigned_to_nat(0u);
v_isZero_1066_ = lean_nat_dec_eq(v_x_1064_, v_zero_1065_);
if (v_isZero_1066_ == 1)
{
lean_object* v_values_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; 
v_values_1067_ = lean_ctor_get(v_b_1062_, 0);
v___x_1068_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1067_, v_key_1063_);
v___x_1069_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___x_1070_ = l_Lean_ConstTrie_mk___redArg(v_key_1063_, v___x_1068_, v___x_1069_);
lean_dec(v___x_1068_);
return v___x_1070_;
}
else
{
lean_object* v_values_1071_; lean_object* v_children_1072_; lean_object* v___y_1074_; lean_object* v___y_1078_; lean_object* v___y_1079_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v_one_1089_; lean_object* v_n_1090_; lean_object* v___y_1092_; lean_object* v___x_1100_; 
v_values_1071_ = lean_ctor_get(v_b_1062_, 0);
v_children_1072_ = lean_ctor_get(v_b_1062_, 2);
v_one_1089_ = lean_unsigned_to_nat(1u);
v_n_1090_ = lean_nat_sub(v_x_1064_, v_one_1089_);
v___x_1100_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_children_1072_, v_key_1063_);
if (lean_obj_tag(v___x_1100_) == 0)
{
lean_object* v___x_1101_; 
v___x_1101_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_1092_ = v___x_1101_;
goto v___jp_1091_;
}
else
{
lean_object* v_val_1102_; 
v_val_1102_ = lean_ctor_get(v___x_1100_, 0);
lean_inc(v_val_1102_);
lean_dec_ref_known(v___x_1100_, 1);
v___y_1092_ = v_val_1102_;
goto v___jp_1091_;
}
v___jp_1073_:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1075_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1071_, v_key_1063_);
v___x_1076_ = l_Lean_ConstTrie_mk___redArg(v_key_1063_, v___x_1075_, v___y_1074_);
lean_dec(v___x_1075_);
return v___x_1076_;
}
v___jp_1077_:
{
lean_object* v___x_1082_; 
v___x_1082_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v___y_1080_, v___y_1078_, v___y_1079_, v___y_1081_);
lean_dec(v___y_1081_);
lean_dec(v___y_1080_);
v___y_1074_ = v___x_1082_;
goto v___jp_1073_;
}
v___jp_1083_:
{
uint8_t v___x_1088_; 
v___x_1088_ = lean_nat_dec_le(v___y_1087_, v___y_1085_);
if (v___x_1088_ == 0)
{
lean_dec(v___y_1085_);
lean_inc(v___y_1087_);
v___y_1078_ = v___y_1084_;
v___y_1079_ = v___y_1087_;
v___y_1080_ = v___y_1086_;
v___y_1081_ = v___y_1087_;
goto v___jp_1077_;
}
else
{
v___y_1078_ = v___y_1084_;
v___y_1079_ = v___y_1087_;
v___y_1080_ = v___y_1086_;
v___y_1081_ = v___y_1085_;
goto v___jp_1077_;
}
}
v___jp_1091_:
{
size_t v_sz_1093_; size_t v___x_1094_; lean_object* v_children_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v_sz_1093_ = lean_array_size(v___y_1092_);
v___x_1094_ = ((size_t)0ULL);
v_children_1095_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1062_, v_n_1090_, v_sz_1093_, v___x_1094_, v___y_1092_);
lean_dec(v_n_1090_);
v___x_1096_ = lean_array_get_size(v_children_1095_);
v___x_1097_ = lean_nat_dec_eq(v___x_1096_, v_zero_1065_);
if (v___x_1097_ == 0)
{
lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1098_ = lean_nat_sub(v___x_1096_, v_one_1089_);
v___x_1099_ = lean_nat_dec_le(v_zero_1065_, v___x_1098_);
if (v___x_1099_ == 0)
{
lean_inc(v___x_1098_);
v___y_1084_ = v_children_1095_;
v___y_1085_ = v___x_1098_;
v___y_1086_ = v___x_1096_;
v___y_1087_ = v___x_1098_;
goto v___jp_1083_;
}
else
{
v___y_1084_ = v_children_1095_;
v___y_1085_ = v___x_1098_;
v___y_1086_ = v___x_1096_;
v___y_1087_ = v_zero_1065_;
goto v___jp_1083_;
}
}
else
{
v___y_1074_ = v_children_1095_;
goto v___jp_1073_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object* v_b_1103_, lean_object* v_n_1104_, size_t v_sz_1105_, size_t v_i_1106_, lean_object* v_bs_1107_){
_start:
{
uint8_t v___x_1108_; 
v___x_1108_ = lean_usize_dec_lt(v_i_1106_, v_sz_1105_);
if (v___x_1108_ == 0)
{
return v_bs_1107_;
}
else
{
lean_object* v_v_1109_; lean_object* v___x_1110_; lean_object* v_bs_x27_1111_; lean_object* v___x_1112_; size_t v___x_1113_; size_t v___x_1114_; lean_object* v___x_1115_; 
v_v_1109_ = lean_array_uget(v_bs_1107_, v_i_1106_);
v___x_1110_ = lean_unsigned_to_nat(0u);
v_bs_x27_1111_ = lean_array_uset(v_bs_1107_, v_i_1106_, v___x_1110_);
v___x_1112_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1103_, v_v_1109_, v_n_1104_);
v___x_1113_ = ((size_t)1ULL);
v___x_1114_ = lean_usize_add(v_i_1106_, v___x_1113_);
v___x_1115_ = lean_array_uset(v_bs_x27_1111_, v_i_1106_, v___x_1112_);
v_i_1106_ = v___x_1114_;
v_bs_1107_ = v___x_1115_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object* v_b_1117_, lean_object* v_n_1118_, lean_object* v_sz_1119_, lean_object* v_i_1120_, lean_object* v_bs_1121_){
_start:
{
size_t v_sz_boxed_1122_; size_t v_i_boxed_1123_; lean_object* v_res_1124_; 
v_sz_boxed_1122_ = lean_unbox_usize(v_sz_1119_);
lean_dec(v_sz_1119_);
v_i_boxed_1123_ = lean_unbox_usize(v_i_1120_);
lean_dec(v_i_1120_);
v_res_1124_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1117_, v_n_1118_, v_sz_boxed_1122_, v_i_boxed_1123_, v_bs_1121_);
lean_dec(v_n_1118_);
lean_dec_ref(v_b_1117_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object* v_b_1125_, lean_object* v_key_1126_, lean_object* v_x_1127_){
_start:
{
lean_object* v_res_1128_; 
v_res_1128_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1125_, v_key_1126_, v_x_1127_);
lean_dec(v_x_1127_);
lean_dec_ref(v_b_1125_);
return v_res_1128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object* v_00_u03b1_1129_, lean_object* v_b_1130_, lean_object* v_key_1131_, lean_object* v_x_1132_){
_start:
{
lean_object* v___x_1133_; 
v___x_1133_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1130_, v_key_1131_, v_x_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_b_1135_, lean_object* v_key_1136_, lean_object* v_x_1137_){
_start:
{
lean_object* v_res_1138_; 
v_res_1138_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(v_00_u03b1_1134_, v_b_1135_, v_key_1136_, v_x_1137_);
lean_dec(v_x_1137_);
lean_dec_ref(v_b_1135_);
return v_res_1138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object* v_00_u03b2_1139_, lean_object* v_m_1140_, lean_object* v_a_1141_){
_start:
{
lean_object* v___x_1142_; 
v___x_1142_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_1140_, v_a_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object* v_00_u03b2_1143_, lean_object* v_m_1144_, lean_object* v_a_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(v_00_u03b2_1143_, v_m_1144_, v_a_1145_);
lean_dec(v_a_1145_);
lean_dec_ref(v_m_1144_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object* v_00_u03b1_1147_, lean_object* v_b_1148_, lean_object* v_n_1149_, size_t v_sz_1150_, size_t v_i_1151_, lean_object* v_bs_1152_){
_start:
{
lean_object* v___x_1153_; 
v___x_1153_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1148_, v_n_1149_, v_sz_1150_, v_i_1151_, v_bs_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object* v_00_u03b1_1154_, lean_object* v_b_1155_, lean_object* v_n_1156_, lean_object* v_sz_1157_, lean_object* v_i_1158_, lean_object* v_bs_1159_){
_start:
{
size_t v_sz_boxed_1160_; size_t v_i_boxed_1161_; lean_object* v_res_1162_; 
v_sz_boxed_1160_ = lean_unbox_usize(v_sz_1157_);
lean_dec(v_sz_1157_);
v_i_boxed_1161_ = lean_unbox_usize(v_i_1158_);
lean_dec(v_i_1158_);
v_res_1162_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(v_00_u03b1_1154_, v_b_1155_, v_n_1156_, v_sz_boxed_1160_, v_i_boxed_1161_, v_bs_1159_);
lean_dec(v_n_1156_);
lean_dec_ref(v_b_1155_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object* v_00_u03b1_1163_, lean_object* v_n_1164_, lean_object* v_as_1165_, lean_object* v_lo_1166_, lean_object* v_hi_1167_, lean_object* v_w_1168_, lean_object* v_hlo_1169_, lean_object* v_hhi_1170_){
_start:
{
lean_object* v___x_1171_; 
v___x_1171_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1164_, v_as_1165_, v_lo_1166_, v_hi_1167_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object* v_00_u03b1_1172_, lean_object* v_n_1173_, lean_object* v_as_1174_, lean_object* v_lo_1175_, lean_object* v_hi_1176_, lean_object* v_w_1177_, lean_object* v_hlo_1178_, lean_object* v_hhi_1179_){
_start:
{
lean_object* v_res_1180_; 
v_res_1180_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(v_00_u03b1_1172_, v_n_1173_, v_as_1174_, v_lo_1175_, v_hi_1176_, v_w_1177_, v_hlo_1178_, v_hhi_1179_);
lean_dec(v_hi_1176_);
lean_dec(v_n_1173_);
return v_res_1180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object* v_00_u03b2_1181_, lean_object* v_a_1182_, lean_object* v_x_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_1182_, v_x_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1185_, lean_object* v_a_1186_, lean_object* v_x_1187_){
_start:
{
lean_object* v_res_1188_; 
v_res_1188_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(v_00_u03b2_1185_, v_a_1186_, v_x_1187_);
lean_dec(v_x_1187_);
lean_dec(v_a_1186_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(lean_object* v_00_u03b1_1189_, lean_object* v_n_1190_, lean_object* v_lo_1191_, lean_object* v_hi_1192_, lean_object* v_hhi_1193_, lean_object* v_pivot_1194_, lean_object* v_as_1195_, lean_object* v_i_1196_, lean_object* v_k_1197_, lean_object* v_ilo_1198_, lean_object* v_ik_1199_, lean_object* v_w_1200_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1192_, v_pivot_1194_, v_as_1195_, v_i_1196_, v_k_1197_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1202_, lean_object* v_n_1203_, lean_object* v_lo_1204_, lean_object* v_hi_1205_, lean_object* v_hhi_1206_, lean_object* v_pivot_1207_, lean_object* v_as_1208_, lean_object* v_i_1209_, lean_object* v_k_1210_, lean_object* v_ilo_1211_, lean_object* v_ik_1212_, lean_object* v_w_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(v_00_u03b1_1202_, v_n_1203_, v_lo_1204_, v_hi_1205_, v_hhi_1206_, v_pivot_1207_, v_as_1208_, v_i_1209_, v_k_1210_, v_ilo_1211_, v_ik_1212_, v_w_1213_);
lean_dec_ref(v_pivot_1207_);
lean_dec(v_hi_1205_);
lean_dec(v_lo_1204_);
lean_dec(v_n_1203_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object* v_as_1215_, size_t v_i_1216_, size_t v_stop_1217_, lean_object* v_b_1218_){
_start:
{
lean_object* v___y_1220_; uint8_t v___x_1224_; 
v___x_1224_ = lean_usize_dec_eq(v_i_1216_, v_stop_1217_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1225_ = lean_array_uget_borrowed(v_as_1215_, v_i_1216_);
v___x_1226_ = l_Lean_Name_getNumParts(v___x_1225_);
v___x_1227_ = lean_nat_dec_le(v_b_1218_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_dec(v___x_1226_);
v___y_1220_ = v_b_1218_;
goto v___jp_1219_;
}
else
{
lean_dec(v_b_1218_);
v___y_1220_ = v___x_1226_;
goto v___jp_1219_;
}
}
else
{
return v_b_1218_;
}
v___jp_1219_:
{
size_t v___x_1221_; size_t v___x_1222_; 
v___x_1221_ = ((size_t)1ULL);
v___x_1222_ = lean_usize_add(v_i_1216_, v___x_1221_);
v_i_1216_ = v___x_1222_;
v_b_1218_ = v___y_1220_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object* v_as_1228_, lean_object* v_i_1229_, lean_object* v_stop_1230_, lean_object* v_b_1231_){
_start:
{
size_t v_i_boxed_1232_; size_t v_stop_boxed_1233_; lean_object* v_res_1234_; 
v_i_boxed_1232_ = lean_unbox_usize(v_i_1229_);
lean_dec(v_i_1229_);
v_stop_boxed_1233_ = lean_unbox_usize(v_stop_1230_);
lean_dec(v_stop_1230_);
v_res_1234_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_as_1228_, v_i_boxed_1232_, v_stop_boxed_1233_, v_b_1231_);
lean_dec_ref(v_as_1228_);
return v_res_1234_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object* v_names_1235_){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; uint8_t v___x_1238_; 
v___x_1236_ = lean_unsigned_to_nat(0u);
v___x_1237_ = lean_array_get_size(v_names_1235_);
v___x_1238_ = lean_nat_dec_lt(v___x_1236_, v___x_1237_);
if (v___x_1238_ == 0)
{
return v___x_1236_;
}
else
{
size_t v___x_1239_; size_t v___x_1240_; lean_object* v___x_1241_; 
v___x_1239_ = ((size_t)0ULL);
v___x_1240_ = lean_usize_of_nat(v___x_1237_);
v___x_1241_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_names_1235_, v___x_1239_, v___x_1240_, v___x_1236_);
return v___x_1241_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object* v_names_1242_){
_start:
{
lean_object* v_res_1243_; 
v_res_1243_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1242_);
lean_dec_ref(v_names_1242_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object* v_a_1244_, lean_object* v_b_1245_, lean_object* v_x_1246_){
_start:
{
if (lean_obj_tag(v_x_1246_) == 0)
{
lean_dec(v_b_1245_);
lean_dec(v_a_1244_);
return v_x_1246_;
}
else
{
lean_object* v_key_1247_; lean_object* v_value_1248_; lean_object* v_tail_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1261_; 
v_key_1247_ = lean_ctor_get(v_x_1246_, 0);
v_value_1248_ = lean_ctor_get(v_x_1246_, 1);
v_tail_1249_ = lean_ctor_get(v_x_1246_, 2);
v_isSharedCheck_1261_ = !lean_is_exclusive(v_x_1246_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1251_ = v_x_1246_;
v_isShared_1252_ = v_isSharedCheck_1261_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_tail_1249_);
lean_inc(v_value_1248_);
lean_inc(v_key_1247_);
lean_dec(v_x_1246_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1261_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
uint8_t v___x_1253_; 
v___x_1253_ = lean_name_eq(v_key_1247_, v_a_1244_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; lean_object* v___x_1256_; 
v___x_1254_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1244_, v_b_1245_, v_tail_1249_);
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 2, v___x_1254_);
v___x_1256_ = v___x_1251_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_key_1247_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_value_1248_);
lean_ctor_set(v_reuseFailAlloc_1257_, 2, v___x_1254_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
else
{
lean_object* v___x_1259_; 
lean_dec(v_value_1248_);
lean_dec(v_key_1247_);
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 1, v_b_1245_);
lean_ctor_set(v___x_1251_, 0, v_a_1244_);
v___x_1259_ = v___x_1251_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_a_1244_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v_b_1245_);
lean_ctor_set(v_reuseFailAlloc_1260_, 2, v_tail_1249_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object* v_m_1262_, lean_object* v_a_1263_, lean_object* v_b_1264_){
_start:
{
lean_object* v_size_1265_; lean_object* v_buckets_1266_; lean_object* v___x_1268_; uint8_t v_isShared_1269_; uint8_t v_isSharedCheck_1312_; 
v_size_1265_ = lean_ctor_get(v_m_1262_, 0);
v_buckets_1266_ = lean_ctor_get(v_m_1262_, 1);
v_isSharedCheck_1312_ = !lean_is_exclusive(v_m_1262_);
if (v_isSharedCheck_1312_ == 0)
{
v___x_1268_ = v_m_1262_;
v_isShared_1269_ = v_isSharedCheck_1312_;
goto v_resetjp_1267_;
}
else
{
lean_inc(v_buckets_1266_);
lean_inc(v_size_1265_);
lean_dec(v_m_1262_);
v___x_1268_ = lean_box(0);
v_isShared_1269_ = v_isSharedCheck_1312_;
goto v_resetjp_1267_;
}
v_resetjp_1267_:
{
lean_object* v___x_1270_; uint64_t v___y_1272_; 
v___x_1270_ = lean_array_get_size(v_buckets_1266_);
if (lean_obj_tag(v_a_1263_) == 0)
{
uint64_t v___x_1310_; 
v___x_1310_ = 1723ULL;
v___y_1272_ = v___x_1310_;
goto v___jp_1271_;
}
else
{
uint64_t v_hash_1311_; 
v_hash_1311_ = lean_ctor_get_uint64(v_a_1263_, sizeof(void*)*2);
v___y_1272_ = v_hash_1311_;
goto v___jp_1271_;
}
v___jp_1271_:
{
uint64_t v___x_1273_; uint64_t v___x_1274_; uint64_t v_fold_1275_; uint64_t v___x_1276_; uint64_t v___x_1277_; uint64_t v___x_1278_; size_t v___x_1279_; size_t v___x_1280_; size_t v___x_1281_; size_t v___x_1282_; size_t v___x_1283_; lean_object* v_bkt_1284_; uint8_t v___x_1285_; 
v___x_1273_ = 32ULL;
v___x_1274_ = lean_uint64_shift_right(v___y_1272_, v___x_1273_);
v_fold_1275_ = lean_uint64_xor(v___y_1272_, v___x_1274_);
v___x_1276_ = 16ULL;
v___x_1277_ = lean_uint64_shift_right(v_fold_1275_, v___x_1276_);
v___x_1278_ = lean_uint64_xor(v_fold_1275_, v___x_1277_);
v___x_1279_ = lean_uint64_to_usize(v___x_1278_);
v___x_1280_ = lean_usize_of_nat(v___x_1270_);
v___x_1281_ = ((size_t)1ULL);
v___x_1282_ = lean_usize_sub(v___x_1280_, v___x_1281_);
v___x_1283_ = lean_usize_land(v___x_1279_, v___x_1282_);
v_bkt_1284_ = lean_array_uget_borrowed(v_buckets_1266_, v___x_1283_);
v___x_1285_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_1263_, v_bkt_1284_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; lean_object* v_size_x27_1287_; lean_object* v___x_1288_; lean_object* v_buckets_x27_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v___x_1286_ = lean_unsigned_to_nat(1u);
v_size_x27_1287_ = lean_nat_add(v_size_1265_, v___x_1286_);
lean_dec(v_size_1265_);
lean_inc(v_bkt_1284_);
v___x_1288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1288_, 0, v_a_1263_);
lean_ctor_set(v___x_1288_, 1, v_b_1264_);
lean_ctor_set(v___x_1288_, 2, v_bkt_1284_);
v_buckets_x27_1289_ = lean_array_uset(v_buckets_1266_, v___x_1283_, v___x_1288_);
v___x_1290_ = lean_unsigned_to_nat(4u);
v___x_1291_ = lean_nat_mul(v_size_x27_1287_, v___x_1290_);
v___x_1292_ = lean_unsigned_to_nat(3u);
v___x_1293_ = lean_nat_div(v___x_1291_, v___x_1292_);
lean_dec(v___x_1291_);
v___x_1294_ = lean_array_get_size(v_buckets_x27_1289_);
v___x_1295_ = lean_nat_dec_le(v___x_1293_, v___x_1294_);
lean_dec(v___x_1293_);
if (v___x_1295_ == 0)
{
lean_object* v_val_1296_; lean_object* v___x_1298_; 
v_val_1296_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_1289_);
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 1, v_val_1296_);
lean_ctor_set(v___x_1268_, 0, v_size_x27_1287_);
v___x_1298_ = v___x_1268_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v_size_x27_1287_);
lean_ctor_set(v_reuseFailAlloc_1299_, 1, v_val_1296_);
v___x_1298_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
return v___x_1298_;
}
}
else
{
lean_object* v___x_1301_; 
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 1, v_buckets_x27_1289_);
lean_ctor_set(v___x_1268_, 0, v_size_x27_1287_);
v___x_1301_ = v___x_1268_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v_size_x27_1287_);
lean_ctor_set(v_reuseFailAlloc_1302_, 1, v_buckets_x27_1289_);
v___x_1301_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
return v___x_1301_;
}
}
}
else
{
lean_object* v___x_1303_; lean_object* v_buckets_x27_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1308_; 
lean_inc(v_bkt_1284_);
v___x_1303_ = lean_box(0);
v_buckets_x27_1304_ = lean_array_uset(v_buckets_1266_, v___x_1283_, v___x_1303_);
v___x_1305_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1263_, v_b_1264_, v_bkt_1284_);
v___x_1306_ = lean_array_uset(v_buckets_x27_1304_, v___x_1283_, v___x_1305_);
if (v_isShared_1269_ == 0)
{
lean_ctor_set(v___x_1268_, 1, v___x_1306_);
v___x_1308_ = v___x_1268_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1309_; 
v_reuseFailAlloc_1309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1309_, 0, v_size_1265_);
lean_ctor_set(v_reuseFailAlloc_1309_, 1, v___x_1306_);
v___x_1308_ = v_reuseFailAlloc_1309_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
return v___x_1308_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object* v_names_1313_, lean_object* v_vals_1314_, lean_object* v_i_1315_, lean_object* v_b_1316_){
_start:
{
lean_object* v___x_1317_; uint8_t v___x_1318_; 
v___x_1317_ = lean_array_get_size(v_names_1313_);
v___x_1318_ = lean_nat_dec_lt(v_i_1315_, v___x_1317_);
if (v___x_1318_ == 0)
{
lean_dec(v_i_1315_);
return v_b_1316_;
}
else
{
lean_object* v___x_1319_; uint8_t v___x_1320_; 
v___x_1319_ = lean_array_get_size(v_vals_1314_);
v___x_1320_ = lean_nat_dec_lt(v_i_1315_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_dec(v_i_1315_);
return v_b_1316_;
}
else
{
lean_object* v_values_1321_; lean_object* v_seen_1322_; lean_object* v_children_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1337_; 
v_values_1321_ = lean_ctor_get(v_b_1316_, 0);
v_seen_1322_ = lean_ctor_get(v_b_1316_, 1);
v_children_1323_ = lean_ctor_get(v_b_1316_, 2);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_b_1316_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1325_ = v_b_1316_;
v_isShared_1326_ = v_isSharedCheck_1337_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_children_1323_);
lean_inc(v_seen_1322_);
lean_inc(v_values_1321_);
lean_dec(v_b_1316_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1337_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v_b_1331_; 
v___x_1327_ = lean_array_fget_borrowed(v_names_1313_, v_i_1315_);
v___x_1328_ = lean_array_fget_borrowed(v_vals_1314_, v_i_1315_);
lean_inc(v___x_1328_);
lean_inc(v___x_1327_);
v___x_1329_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1321_, v___x_1327_, v___x_1328_);
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 0, v___x_1329_);
v_b_1331_ = v___x_1325_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1329_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v_seen_1322_);
lean_ctor_set(v_reuseFailAlloc_1336_, 2, v_children_1323_);
v_b_1331_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; 
v___x_1332_ = lean_unsigned_to_nat(1u);
v___x_1333_ = lean_nat_add(v_i_1315_, v___x_1332_);
lean_dec(v_i_1315_);
lean_inc(v___x_1327_);
v___x_1334_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_1331_, v___x_1327_);
v_i_1315_ = v___x_1333_;
v_b_1316_ = v___x_1334_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object* v_names_1338_, lean_object* v_vals_1339_, lean_object* v_i_1340_, lean_object* v_b_1341_){
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1338_, v_vals_1339_, v_i_1340_, v_b_1341_);
lean_dec_ref(v_vals_1339_);
lean_dec_ref(v_names_1338_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object* v_00_u03b1_1343_, lean_object* v_names_1344_, lean_object* v_vals_1345_, lean_object* v_i_1346_, lean_object* v_b_1347_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1344_, v_vals_1345_, v_i_1346_, v_b_1347_);
return v___x_1348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object* v_00_u03b1_1349_, lean_object* v_names_1350_, lean_object* v_vals_1351_, lean_object* v_i_1352_, lean_object* v_b_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(v_00_u03b1_1349_, v_names_1350_, v_vals_1351_, v_i_1352_, v_b_1353_);
lean_dec_ref(v_vals_1351_);
lean_dec_ref(v_names_1350_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object* v_00_u03b2_1355_, lean_object* v_m_1356_, lean_object* v_a_1357_, lean_object* v_b_1358_){
_start:
{
lean_object* v___x_1359_; 
v___x_1359_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_m_1356_, v_a_1357_, v_b_1358_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object* v_00_u03b2_1360_, lean_object* v_a_1361_, lean_object* v_b_1362_, lean_object* v_x_1363_){
_start:
{
lean_object* v___x_1364_; 
v___x_1364_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1361_, v_b_1362_, v_x_1363_);
return v___x_1364_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0(void){
_start:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1365_ = lean_box(0);
v___x_1366_ = lean_unsigned_to_nat(16u);
v___x_1367_ = lean_mk_array(v___x_1366_, v___x_1365_);
return v___x_1367_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1368_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__0, &l_Lean_ConstTrie_ofArrays___redArg___closed__0_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0);
v___x_1369_ = lean_unsigned_to_nat(0u);
v___x_1370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
lean_ctor_set(v___x_1370_, 1, v___x_1368_);
return v___x_1370_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v___x_1372_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1371_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
lean_ctor_set(v___x_1372_, 2, v___x_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object* v_names_1373_, lean_object* v_vals_1374_){
_start:
{
lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1375_ = lean_unsigned_to_nat(0u);
v___x_1376_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__2, &l_Lean_ConstTrie_ofArrays___redArg___closed__2_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2);
v___x_1377_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1373_, v_vals_1374_, v___x_1375_, v___x_1376_);
v___x_1378_ = lean_box(0);
v___x_1379_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1373_);
v___x_1380_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1377_, v___x_1378_, v___x_1379_);
lean_dec(v___x_1379_);
lean_dec_ref(v___x_1377_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object* v_names_1381_, lean_object* v_vals_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1381_, v_vals_1382_);
lean_dec_ref(v_vals_1382_);
lean_dec_ref(v_names_1381_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object* v_00_u03b1_1384_, lean_object* v_names_1385_, lean_object* v_vals_1386_){
_start:
{
lean_object* v___x_1387_; 
v___x_1387_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1385_, v_vals_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object* v_00_u03b1_1388_, lean_object* v_names_1389_, lean_object* v_vals_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_Lean_ConstTrie_ofArrays(v_00_u03b1_1388_, v_names_1389_, v_vals_1390_);
lean_dec_ref(v_vals_1390_);
lean_dec_ref(v_names_1389_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object* v_as_1392_, size_t v_sz_1393_, size_t v_i_1394_, lean_object* v_b_1395_){
_start:
{
uint8_t v___x_1396_; 
v___x_1396_ = lean_usize_dec_lt(v_i_1394_, v_sz_1393_);
if (v___x_1396_ == 0)
{
return v_b_1395_;
}
else
{
lean_object* v_values_1397_; lean_object* v_seen_1398_; lean_object* v_children_1399_; lean_object* v___x_1401_; uint8_t v_isShared_1402_; uint8_t v_isSharedCheck_1413_; 
v_values_1397_ = lean_ctor_get(v_b_1395_, 0);
v_seen_1398_ = lean_ctor_get(v_b_1395_, 1);
v_children_1399_ = lean_ctor_get(v_b_1395_, 2);
v_isSharedCheck_1413_ = !lean_is_exclusive(v_b_1395_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1401_ = v_b_1395_;
v_isShared_1402_ = v_isSharedCheck_1413_;
goto v_resetjp_1400_;
}
else
{
lean_inc(v_children_1399_);
lean_inc(v_seen_1398_);
lean_inc(v_values_1397_);
lean_dec(v_b_1395_);
v___x_1401_ = lean_box(0);
v_isShared_1402_ = v_isSharedCheck_1413_;
goto v_resetjp_1400_;
}
v_resetjp_1400_:
{
lean_object* v_a_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1407_; 
v_a_1403_ = lean_array_uget_borrowed(v_as_1392_, v_i_1394_);
v___x_1404_ = lean_box(0);
lean_inc(v_a_1403_);
v___x_1405_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1397_, v_a_1403_, v___x_1404_);
if (v_isShared_1402_ == 0)
{
lean_ctor_set(v___x_1401_, 0, v___x_1405_);
v___x_1407_ = v___x_1401_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_seen_1398_);
lean_ctor_set(v_reuseFailAlloc_1412_, 2, v_children_1399_);
v___x_1407_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
lean_object* v___x_1408_; size_t v___x_1409_; size_t v___x_1410_; 
lean_inc(v_a_1403_);
v___x_1408_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v___x_1407_, v_a_1403_);
v___x_1409_ = ((size_t)1ULL);
v___x_1410_ = lean_usize_add(v_i_1394_, v___x_1409_);
v_i_1394_ = v___x_1410_;
v_b_1395_ = v___x_1408_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object* v_as_1414_, lean_object* v_sz_1415_, lean_object* v_i_1416_, lean_object* v_b_1417_){
_start:
{
size_t v_sz_boxed_1418_; size_t v_i_boxed_1419_; lean_object* v_res_1420_; 
v_sz_boxed_1418_ = lean_unbox_usize(v_sz_1415_);
lean_dec(v_sz_1415_);
v_i_boxed_1419_ = lean_unbox_usize(v_i_1416_);
lean_dec(v_i_1416_);
v_res_1420_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_as_1414_, v_sz_boxed_1418_, v_i_boxed_1419_, v_b_1417_);
lean_dec_ref(v_as_1414_);
return v_res_1420_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofNames___closed__0(void){
_start:
{
lean_object* v___x_1421_; lean_object* v_b_1422_; 
v___x_1421_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v_b_1422_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_b_1422_, 0, v___x_1421_);
lean_ctor_set(v_b_1422_, 1, v___x_1421_);
lean_ctor_set(v_b_1422_, 2, v___x_1421_);
return v_b_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object* v_names_1423_){
_start:
{
lean_object* v_b_1424_; size_t v_sz_1425_; size_t v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v_b_1424_ = lean_obj_once(&l_Lean_ConstTrie_ofNames___closed__0, &l_Lean_ConstTrie_ofNames___closed__0_once, _init_l_Lean_ConstTrie_ofNames___closed__0);
v_sz_1425_ = lean_array_size(v_names_1423_);
v___x_1426_ = ((size_t)0ULL);
v___x_1427_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_names_1423_, v_sz_1425_, v___x_1426_, v_b_1424_);
v___x_1428_ = lean_box(0);
v___x_1429_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1423_);
v___x_1430_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1427_, v___x_1428_, v___x_1429_);
lean_dec(v___x_1429_);
lean_dec_ref(v___x_1427_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object* v_names_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_Lean_ConstTrie_ofNames(v_names_1431_);
lean_dec_ref(v_names_1431_);
return v_res_1432_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl(void){
_start:
{
lean_object* v___x_1433_; 
v___x_1433_ = lean_box(0);
return v___x_1433_;
}
}
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object* v_a_00___x40___internal___hyg_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = lean_imported_consts_cache_new();
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object* v_x_1437_){
_start:
{
lean_object* v___x_1438_; 
v___x_1438_ = lean_obj_tag_nat(v_x_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object* v_x_1439_){
_start:
{
lean_object* v_res_1440_; 
v_res_1440_ = l_Lean_ImportedTree_ctorIdx___impl___redArg(v_x_1439_);
lean_dec_ref(v_x_1439_);
return v_res_1440_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object* v_00_u03b1_1441_, lean_object* v_x_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = lean_obj_tag_nat(v_x_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object* v_00_u03b1_1444_, lean_object* v_x_1445_){
_start:
{
lean_object* v_res_1446_; 
v_res_1446_ = l_Lean_ImportedTree_ctorIdx___impl(v_00_u03b1_1444_, v_x_1445_);
lean_dec_ref(v_x_1445_);
return v_res_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object* v_t_1447_, lean_object* v_k_1448_){
_start:
{
if (lean_obj_tag(v_t_1447_) == 0)
{
lean_object* v_modIdx_1449_; lean_object* v_tree_1450_; lean_object* v___x_1451_; 
v_modIdx_1449_ = lean_ctor_get(v_t_1447_, 0);
lean_inc(v_modIdx_1449_);
v_tree_1450_ = lean_ctor_get(v_t_1447_, 1);
lean_inc_ref(v_tree_1450_);
lean_dec_ref_known(v_t_1447_, 2);
v___x_1451_ = lean_apply_2(v_k_1448_, v_modIdx_1449_, v_tree_1450_);
return v___x_1451_;
}
else
{
lean_object* v_key_1452_; lean_object* v_entry_x3f_1453_; lean_object* v_children_1454_; lean_object* v___x_1455_; 
v_key_1452_ = lean_ctor_get(v_t_1447_, 0);
lean_inc(v_key_1452_);
v_entry_x3f_1453_ = lean_ctor_get(v_t_1447_, 1);
lean_inc(v_entry_x3f_1453_);
v_children_1454_ = lean_ctor_get(v_t_1447_, 2);
lean_inc_ref(v_children_1454_);
lean_dec_ref(v_t_1447_);
v___x_1455_ = lean_apply_3(v_k_1448_, v_key_1452_, v_entry_x3f_1453_, v_children_1454_);
return v___x_1455_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object* v_00_u03b1_1456_, lean_object* v_motive__1_1457_, lean_object* v_ctorIdx_1458_, lean_object* v_t_1459_, lean_object* v_h_1460_, lean_object* v_k_1461_){
_start:
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1459_, v_k_1461_);
return v___x_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object* v_00_u03b1_1463_, lean_object* v_motive__1_1464_, lean_object* v_ctorIdx_1465_, lean_object* v_t_1466_, lean_object* v_h_1467_, lean_object* v_k_1468_){
_start:
{
lean_object* v_res_1469_; 
v_res_1469_ = l_Lean_ImportedTree_ctorElim(v_00_u03b1_1463_, v_motive__1_1464_, v_ctorIdx_1465_, v_t_1466_, v_h_1467_, v_k_1468_);
lean_dec(v_ctorIdx_1465_);
return v_res_1469_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object* v_t_1470_, lean_object* v_mod_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1470_, v_mod_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object* v_00_u03b1_1473_, lean_object* v_motive__1_1474_, lean_object* v_t_1475_, lean_object* v_h_1476_, lean_object* v_mod_1477_){
_start:
{
lean_object* v___x_1478_; 
v___x_1478_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1475_, v_mod_1477_);
return v___x_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object* v_t_1479_, lean_object* v_merged_1480_){
_start:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1479_, v_merged_1480_);
return v___x_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object* v_00_u03b1_1482_, lean_object* v_motive__1_1483_, lean_object* v_t_1484_, lean_object* v_h_1485_, lean_object* v_merged_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1484_, v_merged_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object* v_t_1488_, lean_object* v_lazy_1489_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1488_, v_lazy_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object* v_00_u03b1_1491_, lean_object* v_motive__1_1492_, lean_object* v_t_1493_, lean_object* v_h_1494_, lean_object* v_lazy_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1493_, v_lazy_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg(){
_start:
{
lean_object* v___x_1504_; 
v___x_1504_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__1));
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object* v___dummy_1505_){
_start:
{
lean_object* v_res_1506_; 
v_res_1506_ = l_Lean_instInhabitedImportedTree___redArg();
return v_res_1506_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedTree___closed__0(void){
_start:
{
lean_object* v___x_1507_; 
v___x_1507_ = l_Lean_instInhabitedImportedTree___redArg();
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object* v_00_u03b1_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg(){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object* v___dummy_1519_){
_start:
{
lean_object* v_res_1520_; 
v_res_1520_ = l_Lean_instInhabitedImportedConsts___redArg();
return v_res_1520_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedConsts___closed__0(void){
_start:
{
lean_object* v___x_1521_; 
v___x_1521_ = l_Lean_instInhabitedImportedConsts___redArg();
return v___x_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object* v_00_u03b1_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = lean_obj_once(&l_Lean_instInhabitedImportedConsts___closed__0, &l_Lean_instInhabitedImportedConsts___closed__0_once, _init_l_Lean_instInhabitedImportedConsts___closed__0);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object* v_x_1524_){
_start:
{
if (lean_obj_tag(v_x_1524_) == 0)
{
lean_object* v_tree_1525_; lean_object* v_key_1526_; 
v_tree_1525_ = lean_ctor_get(v_x_1524_, 1);
v_key_1526_ = lean_ctor_get(v_tree_1525_, 0);
lean_inc(v_key_1526_);
return v_key_1526_;
}
else
{
lean_object* v_key_1527_; 
v_key_1527_ = lean_ctor_get(v_x_1524_, 0);
lean_inc(v_key_1527_);
return v_key_1527_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object* v_x_1528_){
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1528_);
lean_dec_ref(v_x_1528_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object* v_00_u03b1_1530_, lean_object* v_x_1531_){
_start:
{
lean_object* v___x_1532_; 
v___x_1532_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object* v_00_u03b1_1533_, lean_object* v_x_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(v_00_u03b1_1533_, v_x_1534_);
lean_dec_ref(v_x_1534_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object* v_cs_1536_, uint64_t v_h_1537_, lean_object* v_lo_1538_, lean_object* v_hi_1539_){
_start:
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_nat_dec_lt(v_lo_1538_, v_hi_1539_);
if (v___x_1540_ == 0)
{
lean_dec(v_hi_1539_);
return v_lo_1538_;
}
else
{
lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v_mid_1544_; uint64_t v___y_1546_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v___x_1541_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1542_ = lean_nat_add(v_lo_1538_, v_hi_1539_);
v___x_1543_ = lean_unsigned_to_nat(1u);
v_mid_1544_ = lean_nat_shiftr(v___x_1542_, v___x_1543_);
lean_dec(v___x_1542_);
v___x_1551_ = lean_array_get_borrowed(v___x_1541_, v_cs_1536_, v_mid_1544_);
v___x_1552_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1551_);
if (lean_obj_tag(v___x_1552_) == 0)
{
uint64_t v___x_1553_; 
v___x_1553_ = 1723ULL;
v___y_1546_ = v___x_1553_;
goto v___jp_1545_;
}
else
{
uint64_t v_hash_1554_; 
v_hash_1554_ = lean_ctor_get_uint64(v___x_1552_, sizeof(void*)*2);
lean_dec(v___x_1552_);
v___y_1546_ = v_hash_1554_;
goto v___jp_1545_;
}
v___jp_1545_:
{
uint8_t v___x_1547_; 
v___x_1547_ = lean_uint64_dec_lt(v___y_1546_, v_h_1537_);
if (v___x_1547_ == 0)
{
lean_dec(v_hi_1539_);
v_hi_1539_ = v_mid_1544_;
goto _start;
}
else
{
lean_object* v___x_1549_; 
lean_dec(v_lo_1538_);
v___x_1549_ = lean_nat_add(v_mid_1544_, v___x_1543_);
lean_dec(v_mid_1544_);
v_lo_1538_ = v___x_1549_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_1555_, lean_object* v_h_1556_, lean_object* v_lo_1557_, lean_object* v_hi_1558_){
_start:
{
uint64_t v_h_boxed_1559_; lean_object* v_res_1560_; 
v_h_boxed_1559_ = lean_unbox_uint64(v_h_1556_);
lean_dec_ref(v_h_1556_);
v_res_1560_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1555_, v_h_boxed_1559_, v_lo_1557_, v_hi_1558_);
lean_dec_ref(v_cs_1555_);
return v_res_1560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object* v_cs_1561_, lean_object* v_k_1562_, uint64_t v_h_1563_, lean_object* v_j_1564_){
_start:
{
uint8_t v___y_1570_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
v___x_1572_ = lean_array_get_size(v_cs_1561_);
v___x_1573_ = lean_nat_dec_lt(v_j_1564_, v___x_1572_);
if (v___x_1573_ == 0)
{
lean_object* v___x_1574_; 
lean_dec(v_j_1564_);
v___x_1574_ = lean_box(0);
return v___x_1574_;
}
else
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v_c_1577_; uint64_t v___y_1579_; 
v___x_1575_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1576_ = lean_array_get_borrowed(v___x_1575_, v_cs_1561_, v_j_1564_);
v_c_1577_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1576_);
if (lean_obj_tag(v_c_1577_) == 0)
{
uint64_t v___x_1589_; 
v___x_1589_ = 1723ULL;
v___y_1579_ = v___x_1589_;
goto v___jp_1578_;
}
else
{
uint64_t v_hash_1590_; 
v_hash_1590_ = lean_ctor_get_uint64(v_c_1577_, sizeof(void*)*2);
v___y_1579_ = v_hash_1590_;
goto v___jp_1578_;
}
v___jp_1578_:
{
uint8_t v___x_1580_; 
v___x_1580_ = lean_uint64_dec_eq(v___y_1579_, v_h_1563_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; 
lean_dec(v_c_1577_);
lean_dec(v_j_1564_);
v___x_1581_ = lean_box(0);
return v___x_1581_;
}
else
{
switch(lean_obj_tag(v_c_1577_))
{
case 0:
{
if (lean_obj_tag(v_k_1562_) == 0)
{
lean_object* v___x_1582_; 
v___x_1582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1582_, 0, v_j_1564_);
return v___x_1582_;
}
else
{
goto v___jp_1565_;
}
}
case 1:
{
if (lean_obj_tag(v_k_1562_) == 1)
{
lean_object* v_str_1583_; lean_object* v_str_1584_; uint8_t v___x_1585_; 
v_str_1583_ = lean_ctor_get(v_c_1577_, 1);
lean_inc_ref(v_str_1583_);
lean_dec_ref_known(v_c_1577_, 2);
v_str_1584_ = lean_ctor_get(v_k_1562_, 1);
v___x_1585_ = lean_string_dec_eq(v_str_1583_, v_str_1584_);
lean_dec_ref(v_str_1583_);
v___y_1570_ = v___x_1585_;
goto v___jp_1569_;
}
else
{
lean_dec_ref_known(v_c_1577_, 2);
goto v___jp_1565_;
}
}
default: 
{
if (lean_obj_tag(v_k_1562_) == 2)
{
lean_object* v_i_1586_; lean_object* v_i_1587_; uint8_t v___x_1588_; 
v_i_1586_ = lean_ctor_get(v_c_1577_, 1);
lean_inc(v_i_1586_);
lean_dec_ref_known(v_c_1577_, 2);
v_i_1587_ = lean_ctor_get(v_k_1562_, 1);
v___x_1588_ = lean_nat_dec_eq(v_i_1586_, v_i_1587_);
lean_dec(v_i_1586_);
v___y_1570_ = v___x_1588_;
goto v___jp_1569_;
}
else
{
lean_dec_ref_known(v_c_1577_, 2);
goto v___jp_1565_;
}
}
}
}
}
}
v___jp_1565_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1566_ = lean_unsigned_to_nat(1u);
v___x_1567_ = lean_nat_add(v_j_1564_, v___x_1566_);
lean_dec(v_j_1564_);
v_j_1564_ = v___x_1567_;
goto _start;
}
v___jp_1569_:
{
if (v___y_1570_ == 0)
{
goto v___jp_1565_;
}
else
{
lean_object* v___x_1571_; 
v___x_1571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1571_, 0, v_j_1564_);
return v___x_1571_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_1591_, lean_object* v_k_1592_, lean_object* v_h_1593_, lean_object* v_j_1594_){
_start:
{
uint64_t v_h_boxed_1595_; lean_object* v_res_1596_; 
v_h_boxed_1595_ = lean_unbox_uint64(v_h_1593_);
lean_dec_ref(v_h_1593_);
v_res_1596_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1591_, v_k_1592_, v_h_boxed_1595_, v_j_1594_);
lean_dec(v_k_1592_);
lean_dec_ref(v_cs_1591_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object* v_cs_1597_, lean_object* v_k_1598_){
_start:
{
uint64_t v___y_1600_; 
if (lean_obj_tag(v_k_1598_) == 0)
{
uint64_t v___x_1605_; 
v___x_1605_ = 1723ULL;
v___y_1600_ = v___x_1605_;
goto v___jp_1599_;
}
else
{
uint64_t v_hash_1606_; 
v_hash_1606_ = lean_ctor_get_uint64(v_k_1598_, sizeof(void*)*2);
v___y_1600_ = v_hash_1606_;
goto v___jp_1599_;
}
v___jp_1599_:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1601_ = lean_unsigned_to_nat(0u);
v___x_1602_ = lean_array_get_size(v_cs_1597_);
v___x_1603_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1597_, v___y_1600_, v___x_1601_, v___x_1602_);
v___x_1604_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1597_, v_k_1598_, v___y_1600_, v___x_1603_);
return v___x_1604_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object* v_cs_1607_, lean_object* v_k_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1607_, v_k_1608_);
lean_dec(v_k_1608_);
lean_dec_ref(v_cs_1607_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object* v_x_1610_, lean_object* v_x_1611_, lean_object* v_x_1612_){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1613_ = lean_box(0);
v___x_1614_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1610_))
{
case 0:
{
lean_object* v_tree_1615_; lean_object* v___x_1616_; 
v_tree_1615_ = lean_ctor_get(v_x_1610_, 1);
lean_inc_ref(v_tree_1615_);
lean_dec_ref_known(v_x_1610_, 2);
v___x_1616_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1615_, v_x_1611_, v_x_1612_);
lean_dec_ref(v_tree_1615_);
return v___x_1616_;
}
case 1:
{
lean_object* v_entry_x3f_1617_; lean_object* v_children_1618_; lean_object* v___x_1619_; uint8_t v___x_1620_; 
v_entry_x3f_1617_ = lean_ctor_get(v_x_1610_, 1);
lean_inc(v_entry_x3f_1617_);
v_children_1618_ = lean_ctor_get(v_x_1610_, 2);
lean_inc_ref(v_children_1618_);
lean_dec_ref_known(v_x_1610_, 3);
v___x_1619_ = lean_unsigned_to_nat(0u);
v___x_1620_ = lean_nat_dec_eq(v_x_1612_, v___x_1619_);
if (v___x_1620_ == 0)
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_dec(v_entry_x3f_1617_);
v___x_1621_ = lean_unsigned_to_nat(1u);
v___x_1622_ = lean_nat_sub(v_x_1612_, v___x_1621_);
lean_dec(v_x_1612_);
v___x_1623_ = lean_array_get_borrowed(v___x_1613_, v_x_1611_, v___x_1622_);
v___x_1624_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1618_, v___x_1623_);
if (lean_obj_tag(v___x_1624_) == 0)
{
lean_object* v___x_1625_; 
lean_dec(v___x_1622_);
lean_dec_ref(v_children_1618_);
v___x_1625_ = lean_box(0);
return v___x_1625_;
}
else
{
lean_object* v_val_1626_; lean_object* v___x_1627_; 
v_val_1626_ = lean_ctor_get(v___x_1624_, 0);
lean_inc(v_val_1626_);
lean_dec_ref_known(v___x_1624_, 1);
v___x_1627_ = lean_array_get(v___x_1614_, v_children_1618_, v_val_1626_);
lean_dec(v_val_1626_);
lean_dec_ref(v_children_1618_);
v_x_1610_ = v___x_1627_;
v_x_1612_ = v___x_1622_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1618_);
lean_dec(v_x_1612_);
if (lean_obj_tag(v_entry_x3f_1617_) == 0)
{
lean_object* v___x_1629_; 
v___x_1629_ = lean_box(0);
return v___x_1629_;
}
else
{
lean_object* v_val_1630_; lean_object* v___x_1632_; uint8_t v_isShared_1633_; uint8_t v_isSharedCheck_1638_; 
v_val_1630_ = lean_ctor_get(v_entry_x3f_1617_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v_entry_x3f_1617_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1632_ = v_entry_x3f_1617_;
v_isShared_1633_ = v_isSharedCheck_1638_;
goto v_resetjp_1631_;
}
else
{
lean_inc(v_val_1630_);
lean_dec(v_entry_x3f_1617_);
v___x_1632_ = lean_box(0);
v_isShared_1633_ = v_isSharedCheck_1638_;
goto v_resetjp_1631_;
}
v_resetjp_1631_:
{
lean_object* v_fst_1634_; lean_object* v___x_1636_; 
v_fst_1634_ = lean_ctor_get(v_val_1630_, 0);
lean_inc(v_fst_1634_);
lean_dec(v_val_1630_);
if (v_isShared_1633_ == 0)
{
lean_ctor_set(v___x_1632_, 0, v_fst_1634_);
v___x_1636_ = v___x_1632_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_fst_1634_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
}
default: 
{
lean_object* v_entry_x3f_1639_; lean_object* v_children_1640_; lean_object* v___x_1641_; uint8_t v___x_1642_; 
v_entry_x3f_1639_ = lean_ctor_get(v_x_1610_, 1);
lean_inc(v_entry_x3f_1639_);
v_children_1640_ = lean_ctor_get(v_x_1610_, 2);
lean_inc_ref(v_children_1640_);
lean_dec_ref_known(v_x_1610_, 3);
v___x_1641_ = lean_unsigned_to_nat(0u);
v___x_1642_ = lean_nat_dec_eq(v_x_1612_, v___x_1641_);
if (v___x_1642_ == 0)
{
lean_object* v_cs_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
lean_dec(v_entry_x3f_1639_);
v_cs_1643_ = lean_thunk_get_own(v_children_1640_);
lean_dec_ref(v_children_1640_);
v___x_1644_ = lean_unsigned_to_nat(1u);
v___x_1645_ = lean_nat_sub(v_x_1612_, v___x_1644_);
lean_dec(v_x_1612_);
v___x_1646_ = lean_array_get_borrowed(v___x_1613_, v_x_1611_, v___x_1645_);
v___x_1647_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1643_, v___x_1646_);
if (lean_obj_tag(v___x_1647_) == 0)
{
lean_object* v___x_1648_; 
lean_dec(v___x_1645_);
lean_dec(v_cs_1643_);
v___x_1648_ = lean_box(0);
return v___x_1648_;
}
else
{
lean_object* v_val_1649_; lean_object* v___x_1650_; 
v_val_1649_ = lean_ctor_get(v___x_1647_, 0);
lean_inc(v_val_1649_);
lean_dec_ref_known(v___x_1647_, 1);
v___x_1650_ = lean_array_get(v___x_1614_, v_cs_1643_, v_val_1649_);
lean_dec(v_val_1649_);
lean_dec(v_cs_1643_);
v_x_1610_ = v___x_1650_;
v_x_1612_ = v___x_1645_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1640_);
lean_dec(v_x_1612_);
if (lean_obj_tag(v_entry_x3f_1639_) == 0)
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_box(0);
return v___x_1652_;
}
else
{
lean_object* v_val_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1661_; 
v_val_1653_ = lean_ctor_get(v_entry_x3f_1639_, 0);
v_isSharedCheck_1661_ = !lean_is_exclusive(v_entry_x3f_1639_);
if (v_isSharedCheck_1661_ == 0)
{
v___x_1655_ = v_entry_x3f_1639_;
v_isShared_1656_ = v_isSharedCheck_1661_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_val_1653_);
lean_dec(v_entry_x3f_1639_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1661_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v_fst_1657_; lean_object* v___x_1659_; 
v_fst_1657_ = lean_ctor_get(v_val_1653_, 0);
lean_inc(v_fst_1657_);
lean_dec(v_val_1653_);
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 0, v_fst_1657_);
v___x_1659_ = v___x_1655_;
goto v_reusejp_1658_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v_fst_1657_);
v___x_1659_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1658_;
}
v_reusejp_1658_:
{
return v___x_1659_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object* v_x_1662_, lean_object* v_x_1663_, lean_object* v_x_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1662_, v_x_1663_, v_x_1664_);
lean_dec_ref(v_x_1663_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object* v_00_u03b1_1666_, lean_object* v_x_1667_, lean_object* v_x_1668_, lean_object* v_x_1669_){
_start:
{
lean_object* v___x_1670_; 
v___x_1670_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1667_, v_x_1668_, v_x_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object* v_00_u03b1_1671_, lean_object* v_x_1672_, lean_object* v_x_1673_, lean_object* v_x_1674_){
_start:
{
lean_object* v_res_1675_; 
v_res_1675_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(v_00_u03b1_1671_, v_x_1672_, v_x_1673_, v_x_1674_);
lean_dec_ref(v_x_1673_);
return v_res_1675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object* v_00_u03b1_1676_, lean_object* v_cs_1677_, lean_object* v_k_1678_){
_start:
{
lean_object* v___x_1679_; 
v___x_1679_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1677_, v_k_1678_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object* v_00_u03b1_1680_, lean_object* v_cs_1681_, lean_object* v_k_1682_){
_start:
{
lean_object* v_res_1683_; 
v_res_1683_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(v_00_u03b1_1680_, v_cs_1681_, v_k_1682_);
lean_dec(v_k_1682_);
lean_dec_ref(v_cs_1681_);
return v_res_1683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object* v_00_u03b1_1684_, lean_object* v_cs_1685_, uint64_t v_h_1686_, lean_object* v_lo_1687_, lean_object* v_hi_1688_){
_start:
{
lean_object* v___x_1689_; 
v___x_1689_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1685_, v_h_1686_, v_lo_1687_, v_hi_1688_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1690_, lean_object* v_cs_1691_, lean_object* v_h_1692_, lean_object* v_lo_1693_, lean_object* v_hi_1694_){
_start:
{
uint64_t v_h_boxed_1695_; lean_object* v_res_1696_; 
v_h_boxed_1695_ = lean_unbox_uint64(v_h_1692_);
lean_dec_ref(v_h_1692_);
v_res_1696_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(v_00_u03b1_1690_, v_cs_1691_, v_h_boxed_1695_, v_lo_1693_, v_hi_1694_);
lean_dec_ref(v_cs_1691_);
return v_res_1696_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object* v_00_u03b1_1697_, lean_object* v_cs_1698_, lean_object* v_k_1699_, uint64_t v_h_1700_, lean_object* v_j_1701_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1698_, v_k_1699_, v_h_1700_, v_j_1701_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1703_, lean_object* v_cs_1704_, lean_object* v_k_1705_, lean_object* v_h_1706_, lean_object* v_j_1707_){
_start:
{
uint64_t v_h_boxed_1708_; lean_object* v_res_1709_; 
v_h_boxed_1708_ = lean_unbox_uint64(v_h_1706_);
lean_dec_ref(v_h_1706_);
v_res_1709_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(v_00_u03b1_1703_, v_cs_1704_, v_k_1705_, v_h_boxed_1708_, v_j_1707_);
lean_dec(v_k_1705_);
lean_dec_ref(v_cs_1704_);
return v_res_1709_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter___redArg(lean_object* v_x_1710_, lean_object* v_x_1711_, lean_object* v_x_1712_, lean_object* v_h__1_1713_, lean_object* v_h__2_1714_, lean_object* v_h__3_1715_){
_start:
{
switch(lean_obj_tag(v_x_1710_))
{
case 0:
{
lean_object* v_modIdx_1716_; lean_object* v_tree_1717_; lean_object* v___x_1718_; 
lean_dec(v_h__3_1715_);
lean_dec(v_h__2_1714_);
v_modIdx_1716_ = lean_ctor_get(v_x_1710_, 0);
lean_inc(v_modIdx_1716_);
v_tree_1717_ = lean_ctor_get(v_x_1710_, 1);
lean_inc_ref(v_tree_1717_);
lean_dec_ref_known(v_x_1710_, 2);
v___x_1718_ = lean_apply_4(v_h__1_1713_, v_modIdx_1716_, v_tree_1717_, v_x_1711_, v_x_1712_);
return v___x_1718_;
}
case 1:
{
lean_object* v_key_1719_; lean_object* v_entry_x3f_1720_; lean_object* v_children_1721_; lean_object* v___x_1722_; 
lean_dec(v_h__2_1714_);
lean_dec(v_h__1_1713_);
v_key_1719_ = lean_ctor_get(v_x_1710_, 0);
lean_inc(v_key_1719_);
v_entry_x3f_1720_ = lean_ctor_get(v_x_1710_, 1);
lean_inc(v_entry_x3f_1720_);
v_children_1721_ = lean_ctor_get(v_x_1710_, 2);
lean_inc_ref(v_children_1721_);
lean_dec_ref_known(v_x_1710_, 3);
v___x_1722_ = lean_apply_5(v_h__3_1715_, v_key_1719_, v_entry_x3f_1720_, v_children_1721_, v_x_1711_, v_x_1712_);
return v___x_1722_;
}
default: 
{
lean_object* v_key_1723_; lean_object* v_entry_x3f_1724_; lean_object* v_children_1725_; lean_object* v___x_1726_; 
lean_dec(v_h__3_1715_);
lean_dec(v_h__1_1713_);
v_key_1723_ = lean_ctor_get(v_x_1710_, 0);
lean_inc(v_key_1723_);
v_entry_x3f_1724_ = lean_ctor_get(v_x_1710_, 1);
lean_inc(v_entry_x3f_1724_);
v_children_1725_ = lean_ctor_get(v_x_1710_, 2);
lean_inc_ref(v_children_1725_);
lean_dec_ref_known(v_x_1710_, 3);
v___x_1726_ = lean_apply_5(v_h__2_1714_, v_key_1723_, v_entry_x3f_1724_, v_children_1725_, v_x_1711_, v_x_1712_);
return v___x_1726_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter(lean_object* v_00_u03b1_1727_, lean_object* v_motive_1728_, lean_object* v_x_1729_, lean_object* v_x_1730_, lean_object* v_x_1731_, lean_object* v_h__1_1732_, lean_object* v_h__2_1733_, lean_object* v_h__3_1734_){
_start:
{
switch(lean_obj_tag(v_x_1729_))
{
case 0:
{
lean_object* v_modIdx_1735_; lean_object* v_tree_1736_; lean_object* v___x_1737_; 
lean_dec(v_h__3_1734_);
lean_dec(v_h__2_1733_);
v_modIdx_1735_ = lean_ctor_get(v_x_1729_, 0);
lean_inc(v_modIdx_1735_);
v_tree_1736_ = lean_ctor_get(v_x_1729_, 1);
lean_inc_ref(v_tree_1736_);
lean_dec_ref_known(v_x_1729_, 2);
v___x_1737_ = lean_apply_4(v_h__1_1732_, v_modIdx_1735_, v_tree_1736_, v_x_1730_, v_x_1731_);
return v___x_1737_;
}
case 1:
{
lean_object* v_key_1738_; lean_object* v_entry_x3f_1739_; lean_object* v_children_1740_; lean_object* v___x_1741_; 
lean_dec(v_h__2_1733_);
lean_dec(v_h__1_1732_);
v_key_1738_ = lean_ctor_get(v_x_1729_, 0);
lean_inc(v_key_1738_);
v_entry_x3f_1739_ = lean_ctor_get(v_x_1729_, 1);
lean_inc(v_entry_x3f_1739_);
v_children_1740_ = lean_ctor_get(v_x_1729_, 2);
lean_inc_ref(v_children_1740_);
lean_dec_ref_known(v_x_1729_, 3);
v___x_1741_ = lean_apply_5(v_h__3_1734_, v_key_1738_, v_entry_x3f_1739_, v_children_1740_, v_x_1730_, v_x_1731_);
return v___x_1741_;
}
default: 
{
lean_object* v_key_1742_; lean_object* v_entry_x3f_1743_; lean_object* v_children_1744_; lean_object* v___x_1745_; 
lean_dec(v_h__3_1734_);
lean_dec(v_h__1_1732_);
v_key_1742_ = lean_ctor_get(v_x_1729_, 0);
lean_inc(v_key_1742_);
v_entry_x3f_1743_ = lean_ctor_get(v_x_1729_, 1);
lean_inc(v_entry_x3f_1743_);
v_children_1744_ = lean_ctor_get(v_x_1729_, 2);
lean_inc_ref(v_children_1744_);
lean_dec_ref_known(v_x_1729_, 3);
v___x_1745_ = lean_apply_5(v_h__2_1733_, v_key_1742_, v_entry_x3f_1743_, v_children_1744_, v_x_1730_, v_x_1731_);
return v___x_1745_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object* v_x_1746_, lean_object* v_x_1747_, lean_object* v_x_1748_){
_start:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1749_ = lean_box(0);
v___x_1750_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1746_))
{
case 0:
{
lean_object* v_modIdx_1751_; lean_object* v_tree_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1769_; 
v_modIdx_1751_ = lean_ctor_get(v_x_1746_, 0);
v_tree_1752_ = lean_ctor_get(v_x_1746_, 1);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_x_1746_);
if (v_isSharedCheck_1769_ == 0)
{
v___x_1754_ = v_x_1746_;
v_isShared_1755_ = v_isSharedCheck_1769_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_tree_1752_);
lean_inc(v_modIdx_1751_);
lean_dec(v_x_1746_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1769_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
lean_object* v___x_1756_; 
v___x_1756_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1752_, v_x_1747_, v_x_1748_);
lean_dec_ref(v_tree_1752_);
if (lean_obj_tag(v___x_1756_) == 0)
{
lean_object* v___x_1757_; 
lean_del_object(v___x_1754_);
lean_dec(v_modIdx_1751_);
v___x_1757_ = lean_box(0);
return v___x_1757_;
}
else
{
lean_object* v_val_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1768_; 
v_val_1758_ = lean_ctor_get(v___x_1756_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1760_ = v___x_1756_;
v_isShared_1761_ = v_isSharedCheck_1768_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_val_1758_);
lean_dec(v___x_1756_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1768_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1763_; 
if (v_isShared_1755_ == 0)
{
lean_ctor_set(v___x_1754_, 1, v_modIdx_1751_);
lean_ctor_set(v___x_1754_, 0, v_val_1758_);
v___x_1763_ = v___x_1754_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_val_1758_);
lean_ctor_set(v_reuseFailAlloc_1767_, 1, v_modIdx_1751_);
v___x_1763_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
lean_object* v___x_1765_; 
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 0, v___x_1763_);
v___x_1765_ = v___x_1760_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1763_);
v___x_1765_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
return v___x_1765_;
}
}
}
}
}
}
case 1:
{
lean_object* v_entry_x3f_1770_; lean_object* v_children_1771_; lean_object* v___x_1772_; uint8_t v___x_1773_; 
v_entry_x3f_1770_ = lean_ctor_get(v_x_1746_, 1);
lean_inc(v_entry_x3f_1770_);
v_children_1771_ = lean_ctor_get(v_x_1746_, 2);
lean_inc_ref(v_children_1771_);
lean_dec_ref_known(v_x_1746_, 3);
v___x_1772_ = lean_unsigned_to_nat(0u);
v___x_1773_ = lean_nat_dec_eq(v_x_1748_, v___x_1772_);
if (v___x_1773_ == 0)
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
lean_dec(v_entry_x3f_1770_);
v___x_1774_ = lean_unsigned_to_nat(1u);
v___x_1775_ = lean_nat_sub(v_x_1748_, v___x_1774_);
lean_dec(v_x_1748_);
v___x_1776_ = lean_array_get_borrowed(v___x_1749_, v_x_1747_, v___x_1775_);
v___x_1777_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1771_, v___x_1776_);
if (lean_obj_tag(v___x_1777_) == 0)
{
lean_object* v___x_1778_; 
lean_dec(v___x_1775_);
lean_dec_ref(v_children_1771_);
v___x_1778_ = lean_box(0);
return v___x_1778_;
}
else
{
lean_object* v_val_1779_; lean_object* v___x_1780_; 
v_val_1779_ = lean_ctor_get(v___x_1777_, 0);
lean_inc(v_val_1779_);
lean_dec_ref_known(v___x_1777_, 1);
v___x_1780_ = lean_array_get(v___x_1750_, v_children_1771_, v_val_1779_);
lean_dec(v_val_1779_);
lean_dec_ref(v_children_1771_);
v_x_1746_ = v___x_1780_;
v_x_1748_ = v___x_1775_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1771_);
lean_dec(v_x_1748_);
return v_entry_x3f_1770_;
}
}
default: 
{
lean_object* v_entry_x3f_1782_; lean_object* v_children_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; 
v_entry_x3f_1782_ = lean_ctor_get(v_x_1746_, 1);
lean_inc(v_entry_x3f_1782_);
v_children_1783_ = lean_ctor_get(v_x_1746_, 2);
lean_inc_ref(v_children_1783_);
lean_dec_ref_known(v_x_1746_, 3);
v___x_1784_ = lean_unsigned_to_nat(0u);
v___x_1785_ = lean_nat_dec_eq(v_x_1748_, v___x_1784_);
if (v___x_1785_ == 0)
{
lean_object* v_cs_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; 
lean_dec(v_entry_x3f_1782_);
v_cs_1786_ = lean_thunk_get_own(v_children_1783_);
lean_dec_ref(v_children_1783_);
v___x_1787_ = lean_unsigned_to_nat(1u);
v___x_1788_ = lean_nat_sub(v_x_1748_, v___x_1787_);
lean_dec(v_x_1748_);
v___x_1789_ = lean_array_get_borrowed(v___x_1749_, v_x_1747_, v___x_1788_);
v___x_1790_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1786_, v___x_1789_);
if (lean_obj_tag(v___x_1790_) == 0)
{
lean_object* v___x_1791_; 
lean_dec(v___x_1788_);
lean_dec(v_cs_1786_);
v___x_1791_ = lean_box(0);
return v___x_1791_;
}
else
{
lean_object* v_val_1792_; lean_object* v___x_1793_; 
v_val_1792_ = lean_ctor_get(v___x_1790_, 0);
lean_inc(v_val_1792_);
lean_dec_ref_known(v___x_1790_, 1);
v___x_1793_ = lean_array_get(v___x_1750_, v_cs_1786_, v_val_1792_);
lean_dec(v_val_1792_);
lean_dec(v_cs_1786_);
v_x_1746_ = v___x_1793_;
v_x_1748_ = v___x_1788_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1783_);
lean_dec(v_x_1748_);
return v_entry_x3f_1782_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object* v_x_1795_, lean_object* v_x_1796_, lean_object* v_x_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1795_, v_x_1796_, v_x_1797_);
lean_dec_ref(v_x_1796_);
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object* v_00_u03b1_1799_, lean_object* v_x_1800_, lean_object* v_x_1801_, lean_object* v_x_1802_){
_start:
{
lean_object* v___x_1803_; 
v___x_1803_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1800_, v_x_1801_, v_x_1802_);
return v___x_1803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object* v_00_u03b1_1804_, lean_object* v_x_1805_, lean_object* v_x_1806_, lean_object* v_x_1807_){
_start:
{
lean_object* v_res_1808_; 
v_res_1808_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(v_00_u03b1_1804_, v_x_1805_, v_x_1806_, v_x_1807_);
lean_dec_ref(v_x_1806_);
return v_res_1808_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg(){
_start:
{
lean_object* v___x_1810_; 
v___x_1810_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object* v___dummy_1811_){
_start:
{
lean_object* v_res_1812_; 
v_res_1812_ = l_Lean_ImportedConsts_empty___redArg();
return v_res_1812_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_empty___closed__0(void){
_start:
{
lean_object* v___x_1813_; 
v___x_1813_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object* v_00_u03b1_1814_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = lean_obj_once(&l_Lean_ImportedConsts_empty___closed__0, &l_Lean_ImportedConsts_empty___closed__0_once, _init_l_Lean_ImportedConsts_empty___closed__0);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object* v_t_1816_){
_start:
{
lean_object* v___x_1818_; lean_object* v_tree_1819_; lean_object* v___x_1821_; uint8_t v_isShared_1822_; uint8_t v_isSharedCheck_1827_; 
v___x_1818_ = lean_imported_consts_cache_new();
v_tree_1819_ = lean_ctor_get(v_t_1816_, 1);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_t_1816_);
if (v_isSharedCheck_1827_ == 0)
{
lean_object* v_unused_1828_; 
v_unused_1828_ = lean_ctor_get(v_t_1816_, 0);
lean_dec(v_unused_1828_);
v___x_1821_ = v_t_1816_;
v_isShared_1822_ = v_isSharedCheck_1827_;
goto v_resetjp_1820_;
}
else
{
lean_inc(v_tree_1819_);
lean_dec(v_t_1816_);
v___x_1821_ = lean_box(0);
v_isShared_1822_ = v_isSharedCheck_1827_;
goto v_resetjp_1820_;
}
v_resetjp_1820_:
{
lean_object* v___x_1823_; lean_object* v___x_1825_; 
v___x_1823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1818_);
if (v_isShared_1822_ == 0)
{
lean_ctor_set(v___x_1821_, 0, v___x_1823_);
v___x_1825_ = v___x_1821_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v___x_1823_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v_tree_1819_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object* v_t_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1829_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object* v_00_u03b1_1832_, lean_object* v_t_1833_){
_start:
{
lean_object* v___x_1835_; 
v___x_1835_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1833_);
return v___x_1835_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object* v_00_u03b1_1836_, lean_object* v_t_1837_, lean_object* v_a_1838_){
_start:
{
lean_object* v_res_1839_; 
v_res_1839_ = l_Lean_ImportedConsts_withCache(v_00_u03b1_1836_, v_t_1837_);
return v_res_1839_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object* v_t_1840_, lean_object* v_n_1841_){
_start:
{
lean_object* v_tree_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v_path_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v_tree_1842_ = lean_ctor_get(v_t_1840_, 1);
lean_inc_ref(v_tree_1842_);
lean_dec_ref(v_t_1840_);
v___x_1843_ = lean_unsigned_to_nat(8u);
v___x_1844_ = lean_mk_empty_array_with_capacity(v___x_1843_);
v_path_1845_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1841_, v___x_1844_);
v___x_1846_ = lean_array_get_size(v_path_1845_);
v___x_1847_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_tree_1842_, v_path_1845_, v___x_1846_);
lean_dec_ref(v_path_1845_);
return v___x_1847_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object* v_00_u03b1_1848_, lean_object* v_t_1849_, lean_object* v_n_1850_){
_start:
{
lean_object* v___x_1851_; 
v___x_1851_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1849_, v_n_1850_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object* v_t_1852_, lean_object* v_n_1853_){
_start:
{
lean_object* v___x_1854_; 
v___x_1854_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1852_, v_n_1853_);
return v___x_1854_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object* v_cache_x3f_1858_, lean_object* v_t_1859_, lean_object* v_n_1860_){
_start:
{
lean_object* v_res_1861_; 
v_res_1861_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1858_, v_t_1859_, v_n_1860_);
lean_dec(v_n_1860_);
lean_dec_ref(v_t_1859_);
lean_dec(v_cache_x3f_1858_);
return v_res_1861_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object* v_t_1862_, lean_object* v_n_1863_){
_start:
{
lean_object* v_cache_x3f_1864_; lean_object* v___x_1865_; 
v_cache_x3f_1864_ = lean_ctor_get(v_t_1862_, 0);
v___x_1865_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1864_, v_t_1862_, v_n_1863_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object* v_t_1866_, lean_object* v_n_1867_){
_start:
{
lean_object* v_res_1868_; 
v_res_1868_ = l_Lean_ImportedConsts_findExtraEntryCached_x3f(v_t_1866_, v_n_1867_);
lean_dec(v_n_1867_);
lean_dec_ref(v_t_1866_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object* v_cache_x3f_1872_, lean_object* v_t_1873_, lean_object* v_n_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1872_, v_t_1873_, v_n_1874_);
lean_dec(v_n_1874_);
lean_dec_ref(v_t_1873_);
lean_dec(v_cache_x3f_1872_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object* v_t_1876_, lean_object* v_n_1877_){
_start:
{
lean_object* v_cache_x3f_1878_; lean_object* v___x_1879_; lean_object* v_zero_1880_; uint8_t v_isZero_1881_; 
v_cache_x3f_1878_ = lean_ctor_get(v_t_1876_, 0);
v___x_1879_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1878_, v_t_1876_, v_n_1877_);
v_zero_1880_ = lean_unsigned_to_nat(0u);
v_isZero_1881_ = lean_nat_dec_eq(v___x_1879_, v_zero_1880_);
if (v_isZero_1881_ == 1)
{
lean_object* v___x_1882_; 
lean_dec(v___x_1879_);
v___x_1882_ = lean_box(0);
return v___x_1882_;
}
else
{
lean_object* v_one_1883_; lean_object* v_n_1884_; lean_object* v___x_1885_; 
v_one_1883_ = lean_unsigned_to_nat(1u);
v_n_1884_ = lean_nat_sub(v___x_1879_, v_one_1883_);
lean_dec(v___x_1879_);
v___x_1885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1885_, 0, v_n_1884_);
return v___x_1885_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object* v_t_1886_, lean_object* v_n_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = l_Lean_ImportedConsts_findExtraModIdxCached_x3f(v_t_1886_, v_n_1887_);
lean_dec(v_n_1887_);
lean_dec_ref(v_t_1886_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object* v_t_1889_, lean_object* v_n_1890_){
_start:
{
lean_object* v_tree_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v_path_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; 
v_tree_1891_ = lean_ctor_get(v_t_1889_, 1);
lean_inc_ref(v_tree_1891_);
lean_dec_ref(v_t_1889_);
v___x_1892_ = lean_unsigned_to_nat(8u);
v___x_1893_ = lean_mk_empty_array_with_capacity(v___x_1892_);
v_path_1894_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1890_, v___x_1893_);
v___x_1895_ = lean_array_get_size(v_path_1894_);
v___x_1896_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_tree_1891_, v_path_1894_, v___x_1895_);
lean_dec_ref(v_path_1894_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object* v_00_u03b1_1897_, lean_object* v_t_1898_, lean_object* v_n_1899_){
_start:
{
lean_object* v___x_1900_; 
v___x_1900_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_1898_, v_n_1899_);
return v___x_1900_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; 
v___x_1901_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_1902_ = lean_unsigned_to_nat(0u);
v___x_1903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1902_);
lean_ctor_set(v___x_1903_, 1, v___x_1901_);
return v___x_1903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_1904_, lean_object* v_multi_1905_, lean_object* v_groups_1906_, lean_object* v_k_1907_, lean_object* v_s_1908_){
_start:
{
lean_object* v___x_1909_; uint8_t v___x_1910_; 
v___x_1909_ = lean_array_get_size(v_groups_1906_);
v___x_1910_ = lean_nat_dec_lt(v_k_1907_, v___x_1909_);
if (v___x_1910_ == 0)
{
lean_dec(v_k_1907_);
lean_dec(v_multi_1905_);
lean_dec(v_single_1904_);
return v_s_1908_;
}
else
{
lean_object* v_g_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; uint8_t v___x_1915_; 
v_g_1911_ = lean_array_fget_borrowed(v_groups_1906_, v_k_1907_);
v___x_1912_ = lean_unsigned_to_nat(1u);
v___x_1913_ = lean_nat_add(v_k_1907_, v___x_1912_);
lean_dec(v_k_1907_);
v___x_1914_ = lean_array_get_size(v_g_1911_);
v___x_1915_ = lean_nat_dec_eq(v___x_1914_, v___x_1912_);
if (v___x_1915_ == 0)
{
lean_object* v___x_1916_; 
lean_inc(v_multi_1905_);
lean_inc(v_g_1911_);
v___x_1916_ = lean_apply_4(v_multi_1905_, v_s_1908_, v_g_1911_, lean_box(0), lean_box(0));
v_k_1907_ = v___x_1913_;
v_s_1908_ = v___x_1916_;
goto _start;
}
else
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v_fst_1921_; lean_object* v_snd_1922_; lean_object* v___x_1923_; 
v___x_1918_ = lean_unsigned_to_nat(0u);
v___x_1919_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1920_ = lean_array_get_borrowed(v___x_1919_, v_g_1911_, v___x_1918_);
v_fst_1921_ = lean_ctor_get(v___x_1920_, 0);
v_snd_1922_ = lean_ctor_get(v___x_1920_, 1);
lean_inc(v_single_1904_);
lean_inc(v_snd_1922_);
lean_inc(v_fst_1921_);
v___x_1923_ = lean_apply_3(v_single_1904_, v_s_1908_, v_fst_1921_, v_snd_1922_);
v_k_1907_ = v___x_1913_;
v_s_1908_ = v___x_1923_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_1925_, lean_object* v_multi_1926_, lean_object* v_groups_1927_, lean_object* v_k_1928_, lean_object* v_s_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1925_, v_multi_1926_, v_groups_1927_, v_k_1928_, v_s_1929_);
lean_dec_ref(v_groups_1927_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_1931_, lean_object* v_00_u03c3_1932_, lean_object* v_cands_1933_, lean_object* v_single_1934_, lean_object* v_multi_1935_, lean_object* v_groups_1936_, lean_object* v_hgroups_1937_, lean_object* v_k_1938_, lean_object* v_s_1939_){
_start:
{
lean_object* v___x_1940_; 
v___x_1940_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1934_, v_multi_1935_, v_groups_1936_, v_k_1938_, v_s_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_1941_, lean_object* v_00_u03c3_1942_, lean_object* v_cands_1943_, lean_object* v_single_1944_, lean_object* v_multi_1945_, lean_object* v_groups_1946_, lean_object* v_hgroups_1947_, lean_object* v_k_1948_, lean_object* v_s_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_1941_, v_00_u03c3_1942_, v_cands_1943_, v_single_1944_, v_multi_1945_, v_groups_1946_, v_hgroups_1947_, v_k_1948_, v_s_1949_);
lean_dec_ref(v_groups_1946_);
lean_dec_ref(v_cands_1943_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_1951_, uint64_t v_hash_u2080_1952_, lean_object* v_c_1953_, lean_object* v_as_1954_, lean_object* v_j_1955_){
_start:
{
uint8_t v___y_1961_; lean_object* v___x_1963_; uint8_t v___x_1964_; 
v___x_1963_ = lean_array_get_size(v_as_1954_);
v___x_1964_ = lean_nat_dec_lt(v_j_1955_, v___x_1963_);
if (v___x_1964_ == 0)
{
lean_object* v___x_1965_; 
lean_dec(v_j_1955_);
v___x_1965_ = lean_box(0);
return v___x_1965_;
}
else
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v_snd_1970_; uint8_t v___x_1971_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v___y_1982_; lean_object* v_key_1984_; 
v___x_1966_ = lean_unsigned_to_nat(0u);
v___x_1967_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1968_ = lean_array_fget_borrowed(v_as_1954_, v_j_1955_);
v___x_1969_ = lean_array_get_borrowed(v___x_1967_, v___x_1968_, v___x_1966_);
v_snd_1970_ = lean_ctor_get(v___x_1969_, 1);
v___x_1971_ = lean_uint64_dec_eq(v___x_1951_, v_hash_u2080_1952_);
v_key_1984_ = lean_ctor_get(v_snd_1970_, 0);
v___y_1982_ = v_key_1984_;
goto v___jp_1981_;
v___jp_1972_:
{
switch(lean_obj_tag(v___y_1973_))
{
case 0:
{
if (lean_obj_tag(v___y_1974_) == 0)
{
v___y_1961_ = v___x_1971_;
goto v___jp_1960_;
}
else
{
goto v___jp_1956_;
}
}
case 1:
{
if (lean_obj_tag(v___y_1974_) == 1)
{
lean_object* v_str_1975_; lean_object* v_str_1976_; uint8_t v___x_1977_; 
v_str_1975_ = lean_ctor_get(v___y_1973_, 1);
v_str_1976_ = lean_ctor_get(v___y_1974_, 1);
v___x_1977_ = lean_string_dec_eq(v_str_1975_, v_str_1976_);
v___y_1961_ = v___x_1977_;
goto v___jp_1960_;
}
else
{
goto v___jp_1956_;
}
}
default: 
{
if (lean_obj_tag(v___y_1974_) == 2)
{
lean_object* v_i_1978_; lean_object* v_i_1979_; uint8_t v___x_1980_; 
v_i_1978_ = lean_ctor_get(v___y_1973_, 1);
v_i_1979_ = lean_ctor_get(v___y_1974_, 1);
v___x_1980_ = lean_nat_dec_eq(v_i_1978_, v_i_1979_);
v___y_1961_ = v___x_1980_;
goto v___jp_1960_;
}
else
{
goto v___jp_1956_;
}
}
}
}
v___jp_1981_:
{
lean_object* v_key_1983_; 
v_key_1983_ = lean_ctor_get(v_c_1953_, 0);
v___y_1973_ = v___y_1982_;
v___y_1974_ = v_key_1983_;
goto v___jp_1972_;
}
}
v___jp_1956_:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; 
v___x_1957_ = lean_unsigned_to_nat(1u);
v___x_1958_ = lean_nat_add(v_j_1955_, v___x_1957_);
lean_dec(v_j_1955_);
v_j_1955_ = v___x_1958_;
goto _start;
}
v___jp_1960_:
{
if (v___y_1961_ == 0)
{
goto v___jp_1956_;
}
else
{
lean_object* v___x_1962_; 
v___x_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1962_, 0, v_j_1955_);
return v___x_1962_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_1985_, lean_object* v_hash_u2080_1986_, lean_object* v_c_1987_, lean_object* v_as_1988_, lean_object* v_j_1989_){
_start:
{
uint64_t v___x_486__boxed_1990_; uint64_t v_hash_u2080_boxed_1991_; lean_object* v_res_1992_; 
v___x_486__boxed_1990_ = lean_unbox_uint64(v___x_1985_);
lean_dec_ref(v___x_1985_);
v_hash_u2080_boxed_1991_ = lean_unbox_uint64(v_hash_u2080_1986_);
lean_dec_ref(v_hash_u2080_1986_);
v_res_1992_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_486__boxed_1990_, v_hash_u2080_boxed_1991_, v_c_1987_, v_as_1988_, v_j_1989_);
lean_dec_ref(v_as_1988_);
lean_dec_ref(v_c_1987_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_1993_, uint64_t v_hash_u2080_1994_, lean_object* v_idx_1995_, lean_object* v_groups_1996_){
_start:
{
lean_object* v_val_1998_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v___x_2002_ = lean_array_get_size(v_sorted_1993_);
v___x_2003_ = lean_nat_dec_lt(v_idx_1995_, v___x_2002_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; 
v___x_2004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2004_, 0, v_groups_1996_);
lean_ctor_set(v___x_2004_, 1, v_idx_1995_);
return v___x_2004_;
}
else
{
lean_object* v___x_2005_; uint64_t v_hash_2006_; lean_object* v_idx_2007_; lean_object* v_c_2008_; uint8_t v___x_2009_; 
v___x_2005_ = lean_array_fget_borrowed(v_sorted_1993_, v_idx_1995_);
v_hash_2006_ = lean_ctor_get_uint64(v___x_2005_, sizeof(void*)*2);
v_idx_2007_ = lean_ctor_get(v___x_2005_, 0);
v_c_2008_ = lean_ctor_get(v___x_2005_, 1);
v___x_2009_ = lean_uint64_dec_eq(v_hash_2006_, v_hash_u2080_1994_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; 
v___x_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2010_, 0, v_groups_1996_);
lean_ctor_set(v___x_2010_, 1, v_idx_1995_);
return v___x_2010_;
}
else
{
lean_object* v___x_2011_; lean_object* v___x_2012_; 
v___x_2011_ = lean_unsigned_to_nat(0u);
v___x_2012_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_2006_, v_hash_u2080_1994_, v_c_2008_, v_groups_1996_, v___x_2011_);
if (lean_obj_tag(v___x_2012_) == 0)
{
lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
lean_inc_ref(v_c_2008_);
lean_inc(v_idx_2007_);
v___x_2013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2013_, 0, v_idx_2007_);
lean_ctor_set(v___x_2013_, 1, v_c_2008_);
v___x_2014_ = lean_unsigned_to_nat(1u);
v___x_2015_ = lean_mk_empty_array_with_capacity(v___x_2014_);
v___x_2016_ = lean_array_push(v___x_2015_, v___x_2013_);
v___x_2017_ = lean_array_push(v_groups_1996_, v___x_2016_);
v_val_1998_ = v___x_2017_;
goto v___jp_1997_;
}
else
{
lean_object* v_val_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
v_val_2018_ = lean_ctor_get(v___x_2012_, 0);
lean_inc(v_val_2018_);
lean_dec_ref_known(v___x_2012_, 1);
v___x_2019_ = lean_array_get_size(v_groups_1996_);
v___x_2020_ = lean_nat_dec_lt(v_val_2018_, v___x_2019_);
if (v___x_2020_ == 0)
{
lean_dec(v_val_2018_);
v_val_1998_ = v_groups_1996_;
goto v___jp_1997_;
}
else
{
lean_object* v_v_2021_; lean_object* v___x_2022_; lean_object* v_xs_x27_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
v_v_2021_ = lean_array_fget(v_groups_1996_, v_val_2018_);
v___x_2022_ = lean_box(0);
v_xs_x27_2023_ = lean_array_fset(v_groups_1996_, v_val_2018_, v___x_2022_);
lean_inc_ref(v_c_2008_);
lean_inc(v_idx_2007_);
v___x_2024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2024_, 0, v_idx_2007_);
lean_ctor_set(v___x_2024_, 1, v_c_2008_);
v___x_2025_ = lean_array_push(v_v_2021_, v___x_2024_);
v___x_2026_ = lean_array_fset(v_xs_x27_2023_, v_val_2018_, v___x_2025_);
lean_dec(v_val_2018_);
v_val_1998_ = v___x_2026_;
goto v___jp_1997_;
}
}
}
}
v___jp_1997_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; 
v___x_1999_ = lean_unsigned_to_nat(1u);
v___x_2000_ = lean_nat_add(v_idx_1995_, v___x_1999_);
lean_dec(v_idx_1995_);
v_idx_1995_ = v___x_2000_;
v_groups_1996_ = v_val_1998_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_2027_, lean_object* v_hash_u2080_2028_, lean_object* v_idx_2029_, lean_object* v_groups_2030_){
_start:
{
uint64_t v_hash_u2080_boxed_2031_; lean_object* v_res_2032_; 
v_hash_u2080_boxed_2031_ = lean_unbox_uint64(v_hash_u2080_2028_);
lean_dec_ref(v_hash_u2080_2028_);
v_res_2032_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2027_, v_hash_u2080_boxed_2031_, v_idx_2029_, v_groups_2030_);
lean_dec_ref(v_sorted_2027_);
return v_res_2032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_2033_, lean_object* v_cands_2034_, lean_object* v_sorted_2035_, uint64_t v_hash_u2080_2036_, lean_object* v_idx_2037_, lean_object* v_groups_2038_, lean_object* v_hgroups_2039_){
_start:
{
lean_object* v___x_2040_; 
v___x_2040_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2035_, v_hash_u2080_2036_, v_idx_2037_, v_groups_2038_);
return v___x_2040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_2041_, lean_object* v_cands_2042_, lean_object* v_sorted_2043_, lean_object* v_hash_u2080_2044_, lean_object* v_idx_2045_, lean_object* v_groups_2046_, lean_object* v_hgroups_2047_){
_start:
{
uint64_t v_hash_u2080_boxed_2048_; lean_object* v_res_2049_; 
v_hash_u2080_boxed_2048_ = lean_unbox_uint64(v_hash_u2080_2044_);
lean_dec_ref(v_hash_u2080_2044_);
v_res_2049_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_2041_, v_cands_2042_, v_sorted_2043_, v_hash_u2080_boxed_2048_, v_idx_2045_, v_groups_2046_, v_hgroups_2047_);
lean_dec_ref(v_sorted_2043_);
lean_dec_ref(v_cands_2042_);
return v_res_2049_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_2050_, uint64_t v___x_2051_, uint64_t v_hash_u2080_2052_, lean_object* v_c_2053_, lean_object* v_as_2054_, lean_object* v_j_2055_){
_start:
{
lean_object* v___x_2056_; 
v___x_2056_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_2051_, v_hash_u2080_2052_, v_c_2053_, v_as_2054_, v_j_2055_);
return v___x_2056_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_2057_, lean_object* v___x_2058_, lean_object* v_hash_u2080_2059_, lean_object* v_c_2060_, lean_object* v_as_2061_, lean_object* v_j_2062_){
_start:
{
uint64_t v___x_615__boxed_2063_; uint64_t v_hash_u2080_boxed_2064_; lean_object* v_res_2065_; 
v___x_615__boxed_2063_ = lean_unbox_uint64(v___x_2058_);
lean_dec_ref(v___x_2058_);
v_hash_u2080_boxed_2064_ = lean_unbox_uint64(v_hash_u2080_2059_);
lean_dec_ref(v_hash_u2080_2059_);
v_res_2065_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_2057_, v___x_615__boxed_2063_, v_hash_u2080_boxed_2064_, v_c_2060_, v_as_2061_, v_j_2062_);
lean_dec_ref(v_as_2061_);
lean_dec_ref(v_c_2060_);
return v_res_2065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter___redArg(lean_object* v_x_2066_, lean_object* v_h__1_2067_){
_start:
{
uint64_t v_hash_2068_; lean_object* v_idx_2069_; lean_object* v_c_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; 
v_hash_2068_ = lean_ctor_get_uint64(v_x_2066_, sizeof(void*)*2);
v_idx_2069_ = lean_ctor_get(v_x_2066_, 0);
lean_inc(v_idx_2069_);
v_c_2070_ = lean_ctor_get(v_x_2066_, 1);
lean_inc_ref(v_c_2070_);
lean_dec_ref(v_x_2066_);
v___x_2071_ = lean_box_uint64(v_hash_2068_);
v___x_2072_ = lean_apply_3(v_h__1_2067_, v___x_2071_, v_idx_2069_, v_c_2070_);
return v___x_2072_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter(lean_object* v_00_u03b1_2073_, lean_object* v_cands_2074_, lean_object* v_motive_2075_, lean_object* v_x_2076_, lean_object* v_h__1_2077_){
_start:
{
uint64_t v_hash_2078_; lean_object* v_idx_2079_; lean_object* v_c_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
v_hash_2078_ = lean_ctor_get_uint64(v_x_2076_, sizeof(void*)*2);
v_idx_2079_ = lean_ctor_get(v_x_2076_, 0);
lean_inc(v_idx_2079_);
v_c_2080_ = lean_ctor_get(v_x_2076_, 1);
lean_inc_ref(v_c_2080_);
lean_dec_ref(v_x_2076_);
v___x_2081_ = lean_box_uint64(v_hash_2078_);
v___x_2082_ = lean_apply_3(v_h__1_2077_, v___x_2081_, v_idx_2079_, v_c_2080_);
return v___x_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter___boxed(lean_object* v_00_u03b1_2083_, lean_object* v_cands_2084_, lean_object* v_motive_2085_, lean_object* v_x_2086_, lean_object* v_h__1_2087_){
_start:
{
lean_object* v_res_2088_; 
v_res_2088_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter(v_00_u03b1_2083_, v_cands_2084_, v_motive_2085_, v_x_2086_, v_h__1_2087_);
lean_dec_ref(v_cands_2084_);
return v_res_2088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter___redArg(lean_object* v_x_2089_, lean_object* v_h__1_2090_){
_start:
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_apply_2(v_h__1_2090_, v_x_2089_, lean_box(0));
return v___x_2091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter(lean_object* v_00_u03b1_2092_, lean_object* v_cands_2093_, lean_object* v_motive_2094_, lean_object* v_x_2095_, lean_object* v_h__1_2096_){
_start:
{
lean_object* v___x_2097_; 
v___x_2097_ = lean_apply_2(v_h__1_2096_, v_x_2095_, lean_box(0));
return v___x_2097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter___boxed(lean_object* v_00_u03b1_2098_, lean_object* v_cands_2099_, lean_object* v_motive_2100_, lean_object* v_x_2101_, lean_object* v_h__1_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter(v_00_u03b1_2098_, v_cands_2099_, v_motive_2100_, v_x_2101_, v_h__1_2102_);
lean_dec_ref(v_cands_2099_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter___redArg(lean_object* v_x_2104_, lean_object* v_h__1_2105_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = lean_apply_3(v_h__1_2105_, v_x_2104_, lean_box(0), lean_box(0));
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter(lean_object* v_00_u03b1_2107_, lean_object* v_cands_2108_, lean_object* v_idx_2109_, lean_object* v_motive_2110_, lean_object* v_x_2111_, lean_object* v_h__1_2112_){
_start:
{
lean_object* v___x_2113_; 
v___x_2113_ = lean_apply_3(v_h__1_2112_, v_x_2111_, lean_box(0), lean_box(0));
return v___x_2113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter___boxed(lean_object* v_00_u03b1_2114_, lean_object* v_cands_2115_, lean_object* v_idx_2116_, lean_object* v_motive_2117_, lean_object* v_x_2118_, lean_object* v_h__1_2119_){
_start:
{
lean_object* v_res_2120_; 
v_res_2120_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter(v_00_u03b1_2114_, v_cands_2115_, v_idx_2116_, v_motive_2117_, v_x_2118_, v_h__1_2119_);
lean_dec(v_idx_2116_);
lean_dec_ref(v_cands_2115_);
return v_res_2120_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_2121_, lean_object* v_multi_2122_, lean_object* v_sorted_2123_, lean_object* v_idx_2124_, lean_object* v_s_2125_){
_start:
{
lean_object* v___x_2126_; uint8_t v___x_2127_; 
v___x_2126_ = lean_array_get_size(v_sorted_2123_);
v___x_2127_ = lean_nat_dec_lt(v_idx_2124_, v___x_2126_);
if (v___x_2127_ == 0)
{
lean_dec(v_idx_2124_);
lean_dec(v_multi_2122_);
lean_dec(v_single_2121_);
return v_s_2125_;
}
else
{
lean_object* v___x_2128_; uint64_t v_hash_2129_; lean_object* v_idx_2130_; lean_object* v_c_2131_; lean_object* v___x_2132_; lean_object* v_idx_2133_; uint8_t v___x_2134_; 
v___x_2128_ = lean_array_fget_borrowed(v_sorted_2123_, v_idx_2124_);
v_hash_2129_ = lean_ctor_get_uint64(v___x_2128_, sizeof(void*)*2);
v_idx_2130_ = lean_ctor_get(v___x_2128_, 0);
v_c_2131_ = lean_ctor_get(v___x_2128_, 1);
v___x_2132_ = lean_unsigned_to_nat(1u);
v_idx_2133_ = lean_nat_add(v_idx_2124_, v___x_2132_);
lean_dec(v_idx_2124_);
v___x_2134_ = lean_nat_dec_lt(v_idx_2133_, v___x_2126_);
if (v___x_2134_ == 0)
{
lean_object* v___x_2135_; 
lean_inc(v_single_2121_);
lean_inc_ref(v_c_2131_);
lean_inc(v_idx_2130_);
v___x_2135_ = lean_apply_3(v_single_2121_, v_s_2125_, v_idx_2130_, v_c_2131_);
v_idx_2124_ = v_idx_2133_;
v_s_2125_ = v___x_2135_;
goto _start;
}
else
{
lean_object* v___x_2137_; uint64_t v_hash_2138_; uint8_t v___x_2139_; 
v___x_2137_ = lean_array_fget_borrowed(v_sorted_2123_, v_idx_2133_);
v_hash_2138_ = lean_ctor_get_uint64(v___x_2137_, sizeof(void*)*2);
v___x_2139_ = lean_uint64_dec_eq(v_hash_2138_, v_hash_2129_);
if (v___x_2139_ == 0)
{
lean_object* v___x_2140_; 
lean_inc(v_single_2121_);
lean_inc_ref(v_c_2131_);
lean_inc(v_idx_2130_);
v___x_2140_ = lean_apply_3(v_single_2121_, v_s_2125_, v_idx_2130_, v_c_2131_);
v_idx_2124_ = v_idx_2133_;
v_s_2125_ = v___x_2140_;
goto _start;
}
else
{
lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v_val_2146_; lean_object* v_fst_2147_; lean_object* v_snd_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
lean_inc_ref(v_c_2131_);
lean_inc(v_idx_2130_);
v___x_2142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2142_, 0, v_idx_2130_);
lean_ctor_set(v___x_2142_, 1, v_c_2131_);
v___x_2143_ = lean_mk_empty_array_with_capacity(v___x_2132_);
lean_inc_ref(v___x_2143_);
v___x_2144_ = lean_array_push(v___x_2143_, v___x_2142_);
v___x_2145_ = lean_array_push(v___x_2143_, v___x_2144_);
v_val_2146_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2123_, v_hash_2129_, v_idx_2133_, v___x_2145_);
v_fst_2147_ = lean_ctor_get(v_val_2146_, 0);
lean_inc(v_fst_2147_);
v_snd_2148_ = lean_ctor_get(v_val_2146_, 1);
lean_inc(v_snd_2148_);
lean_dec_ref(v_val_2146_);
v___x_2149_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_2122_);
lean_inc(v_single_2121_);
v___x_2150_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2121_, v_multi_2122_, v_fst_2147_, v___x_2149_, v_s_2125_);
lean_dec(v_fst_2147_);
v_idx_2124_ = v_snd_2148_;
v_s_2125_ = v___x_2150_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2152_, lean_object* v_multi_2153_, lean_object* v_sorted_2154_, lean_object* v_idx_2155_, lean_object* v_s_2156_){
_start:
{
lean_object* v_res_2157_; 
v_res_2157_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2152_, v_multi_2153_, v_sorted_2154_, v_idx_2155_, v_s_2156_);
lean_dec_ref(v_sorted_2154_);
return v_res_2157_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2158_, lean_object* v_00_u03c3_2159_, lean_object* v_cands_2160_, lean_object* v_single_2161_, lean_object* v_multi_2162_, lean_object* v_sorted_2163_, lean_object* v_idx_2164_, lean_object* v_s_2165_){
_start:
{
lean_object* v___x_2166_; 
v___x_2166_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2161_, v_multi_2162_, v_sorted_2163_, v_idx_2164_, v_s_2165_);
return v___x_2166_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2167_, lean_object* v_00_u03c3_2168_, lean_object* v_cands_2169_, lean_object* v_single_2170_, lean_object* v_multi_2171_, lean_object* v_sorted_2172_, lean_object* v_idx_2173_, lean_object* v_s_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2167_, v_00_u03c3_2168_, v_cands_2169_, v_single_2170_, v_multi_2171_, v_sorted_2172_, v_idx_2173_, v_s_2174_);
lean_dec_ref(v_sorted_2172_);
lean_dec_ref(v_cands_2169_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter___redArg(lean_object* v_x_2176_, lean_object* v_h__1_2177_){
_start:
{
lean_object* v_fst_2178_; lean_object* v_snd_2179_; lean_object* v___x_2180_; 
v_fst_2178_ = lean_ctor_get(v_x_2176_, 0);
lean_inc(v_fst_2178_);
v_snd_2179_ = lean_ctor_get(v_x_2176_, 1);
lean_inc(v_snd_2179_);
lean_dec_ref(v_x_2176_);
v___x_2180_ = lean_apply_4(v_h__1_2177_, v_fst_2178_, v_snd_2179_, lean_box(0), lean_box(0));
return v___x_2180_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter(lean_object* v_00_u03b1_2181_, lean_object* v_cands_2182_, lean_object* v_idx_2183_, lean_object* v_motive_2184_, lean_object* v_x_2185_, lean_object* v_h__1_2186_){
_start:
{
lean_object* v_fst_2187_; lean_object* v_snd_2188_; lean_object* v___x_2189_; 
v_fst_2187_ = lean_ctor_get(v_x_2185_, 0);
lean_inc(v_fst_2187_);
v_snd_2188_ = lean_ctor_get(v_x_2185_, 1);
lean_inc(v_snd_2188_);
lean_dec_ref(v_x_2185_);
v___x_2189_ = lean_apply_4(v_h__1_2186_, v_fst_2187_, v_snd_2188_, lean_box(0), lean_box(0));
return v___x_2189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter___boxed(lean_object* v_00_u03b1_2190_, lean_object* v_cands_2191_, lean_object* v_idx_2192_, lean_object* v_motive_2193_, lean_object* v_x_2194_, lean_object* v_h__1_2195_){
_start:
{
lean_object* v_res_2196_; 
v_res_2196_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter(v_00_u03b1_2190_, v_cands_2191_, v_idx_2192_, v_motive_2193_, v_x_2194_, v_h__1_2195_);
lean_dec(v_idx_2192_);
lean_dec_ref(v_cands_2191_);
return v_res_2196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2197_, lean_object* v_x_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v___y_2201_; lean_object* v_snd_2205_; 
v_snd_2205_ = lean_ctor_get(v_a_2197_, 1);
switch(lean_obj_tag(v_snd_2205_))
{
case 0:
{
lean_object* v___x_2206_; 
v___x_2206_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2201_ = v___x_2206_;
goto v___jp_2200_;
}
case 1:
{
lean_object* v_children_2207_; 
v_children_2207_ = lean_ctor_get(v_snd_2205_, 1);
v___y_2201_ = v_children_2207_;
goto v___jp_2200_;
}
default: 
{
lean_object* v_children_2208_; 
v_children_2208_ = lean_ctor_get(v_snd_2205_, 2);
v___y_2201_ = v_children_2208_;
goto v___jp_2200_;
}
}
v___jp_2200_:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2202_ = lean_array_get_size(v___y_2201_);
v___x_2203_ = lean_nat_add(v___y_2199_, v___x_2202_);
v___x_2204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2204_, 0, v___x_2203_);
return v___x_2204_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2209_, lean_object* v_x_2210_, lean_object* v___y_2211_){
_start:
{
lean_object* v_res_2212_; 
v_res_2212_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2209_, v_x_2210_, v___y_2211_);
lean_dec(v___y_2211_);
lean_dec_ref(v_a_2209_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_fst_2213_, lean_object* v_c_2214_, lean_object* v_h_x27_2215_, lean_object* v_____s_2216_){
_start:
{
uint64_t v___y_2218_; lean_object* v___y_2223_; lean_object* v_key_2226_; 
v_key_2226_ = lean_ctor_get(v_c_2214_, 0);
lean_inc(v_key_2226_);
v___y_2223_ = v_key_2226_;
goto v___jp_2222_;
v___jp_2217_:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
v___x_2219_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2219_, 0, v_fst_2213_);
lean_ctor_set(v___x_2219_, 1, v_c_2214_);
lean_ctor_set_uint64(v___x_2219_, sizeof(void*)*2, v___y_2218_);
v___x_2220_ = lean_array_push(v_____s_2216_, v___x_2219_);
v___x_2221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2221_, 0, v___x_2220_);
return v___x_2221_;
}
v___jp_2222_:
{
if (lean_obj_tag(v___y_2223_) == 0)
{
uint64_t v___x_2224_; 
v___x_2224_ = 1723ULL;
v___y_2218_ = v___x_2224_;
goto v___jp_2217_;
}
else
{
uint64_t v_hash_2225_; 
v_hash_2225_ = lean_ctor_get_uint64(v___y_2223_, sizeof(void*)*2);
lean_dec(v___y_2223_);
v___y_2218_ = v_hash_2225_;
goto v___jp_2217_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v___x_2227_, lean_object* v_p_2228_, lean_object* v_h_2229_, lean_object* v_____s_2230_){
_start:
{
lean_object* v_fst_2231_; lean_object* v_snd_2232_; lean_object* v___f_2233_; lean_object* v___y_2235_; 
v_fst_2231_ = lean_ctor_get(v_p_2228_, 0);
lean_inc(v_fst_2231_);
v_snd_2232_ = lean_ctor_get(v_p_2228_, 1);
lean_inc(v_snd_2232_);
lean_dec_ref(v_p_2228_);
v___f_2233_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1), 4, 1);
lean_closure_set(v___f_2233_, 0, v_fst_2231_);
switch(lean_obj_tag(v_snd_2232_))
{
case 0:
{
lean_object* v___x_2240_; 
lean_dec_ref_known(v_snd_2232_, 2);
v___x_2240_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2235_ = v___x_2240_;
goto v___jp_2234_;
}
case 1:
{
lean_object* v_children_2241_; 
v_children_2241_ = lean_ctor_get(v_snd_2232_, 1);
lean_inc_ref(v_children_2241_);
lean_dec_ref_known(v_snd_2232_, 2);
v___y_2235_ = v_children_2241_;
goto v___jp_2234_;
}
default: 
{
lean_object* v_children_2242_; 
v_children_2242_ = lean_ctor_get(v_snd_2232_, 2);
lean_inc_ref(v_children_2242_);
lean_dec_ref_known(v_snd_2232_, 3);
v___y_2235_ = v_children_2242_;
goto v___jp_2234_;
}
}
v___jp_2234_:
{
size_t v_sz_2236_; size_t v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; 
v_sz_2236_ = lean_array_size(v___y_2235_);
v___x_2237_ = ((size_t)0ULL);
v___x_2238_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2227_, v___y_2235_, v___f_2233_, v_sz_2236_, v___x_2237_, v_____s_2230_);
v___x_2239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2239_, 0, v___x_2238_);
return v___x_2239_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v_a_2243_, lean_object* v_b_2244_){
_start:
{
uint64_t v_hash_2245_; lean_object* v_idx_2246_; uint64_t v_hash_2247_; lean_object* v_idx_2248_; uint8_t v___x_2249_; 
v_hash_2245_ = lean_ctor_get_uint64(v_a_2243_, sizeof(void*)*2);
v_idx_2246_ = lean_ctor_get(v_a_2243_, 0);
v_hash_2247_ = lean_ctor_get_uint64(v_b_2244_, sizeof(void*)*2);
v_idx_2248_ = lean_ctor_get(v_b_2244_, 0);
v___x_2249_ = lean_uint64_dec_lt(v_hash_2245_, v_hash_2247_);
if (v___x_2249_ == 0)
{
uint8_t v___x_2250_; 
v___x_2250_ = lean_uint64_dec_eq(v_hash_2245_, v_hash_2247_);
if (v___x_2250_ == 0)
{
return v___x_2250_;
}
else
{
uint8_t v___x_2251_; 
v___x_2251_ = lean_nat_dec_lt(v_idx_2246_, v_idx_2248_);
return v___x_2251_;
}
}
else
{
return v___x_2249_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v_a_2252_, lean_object* v_b_2253_){
_start:
{
uint8_t v_res_2254_; lean_object* v_r_2255_; 
v_res_2254_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v_a_2252_, v_b_2253_);
lean_dec_ref(v_b_2253_);
lean_dec_ref(v_a_2252_);
v_r_2255_ = lean_box(v_res_2254_);
return v_r_2255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2279_, lean_object* v_init_2280_, lean_object* v_single_2281_, lean_object* v_multi_2282_){
_start:
{
lean_object* v___f_2283_; lean_object* v___x_2284_; lean_object* v___f_2285_; lean_object* v_total_2286_; size_t v_sz_2287_; size_t v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; uint8_t v___x_2293_; 
v___f_2283_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2284_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2285_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2286_ = lean_unsigned_to_nat(0u);
v_sz_2287_ = lean_array_size(v_cands_2279_);
v___x_2288_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2279_);
v___x_2289_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2284_, v_cands_2279_, v___f_2283_, v_sz_2287_, v___x_2288_, v_total_2286_);
v___x_2290_ = lean_mk_empty_array_with_capacity(v___x_2289_);
lean_dec(v___x_2289_);
v___x_2291_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2284_, v_cands_2279_, v___f_2285_, v_sz_2287_, v___x_2288_, v___x_2290_);
v___x_2292_ = lean_array_get_size(v___x_2291_);
v___x_2293_ = lean_nat_dec_eq(v___x_2292_, v_total_2286_);
if (v___x_2293_ == 0)
{
lean_object* v___f_2294_; lean_object* v___y_2296_; lean_object* v___y_2297_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___y_2303_; uint8_t v___x_2305_; 
v___f_2294_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2300_ = lean_unsigned_to_nat(1u);
v___x_2301_ = lean_nat_sub(v___x_2292_, v___x_2300_);
v___x_2305_ = lean_nat_dec_le(v_total_2286_, v___x_2301_);
if (v___x_2305_ == 0)
{
lean_inc(v___x_2301_);
v___y_2303_ = v___x_2301_;
goto v___jp_2302_;
}
else
{
v___y_2303_ = v_total_2286_;
goto v___jp_2302_;
}
v___jp_2295_:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; 
v___x_2298_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2294_, v___x_2292_, v___x_2291_, v___y_2296_, v___y_2297_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2297_);
v___x_2299_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2281_, v_multi_2282_, v___x_2298_, v_total_2286_, v_init_2280_);
lean_dec_ref(v___x_2298_);
return v___x_2299_;
}
v___jp_2302_:
{
uint8_t v___x_2304_; 
v___x_2304_ = lean_nat_dec_le(v___y_2303_, v___x_2301_);
if (v___x_2304_ == 0)
{
lean_dec(v___x_2301_);
lean_inc(v___y_2303_);
v___y_2296_ = v___y_2303_;
v___y_2297_ = v___y_2303_;
goto v___jp_2295_;
}
else
{
v___y_2296_ = v___y_2303_;
v___y_2297_ = v___x_2301_;
goto v___jp_2295_;
}
}
}
else
{
lean_object* v___x_2306_; 
v___x_2306_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2281_, v_multi_2282_, v___x_2291_, v_total_2286_, v_init_2280_);
lean_dec(v___x_2291_);
return v___x_2306_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2307_, lean_object* v_00_u03c3_2308_, lean_object* v_cands_2309_, lean_object* v_init_2310_, lean_object* v_single_2311_, lean_object* v_multi_2312_){
_start:
{
lean_object* v___f_2313_; lean_object* v___x_2314_; lean_object* v___f_2315_; lean_object* v_total_2316_; size_t v_sz_2317_; size_t v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; uint8_t v___x_2323_; 
v___f_2313_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2314_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2315_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2316_ = lean_unsigned_to_nat(0u);
v_sz_2317_ = lean_array_size(v_cands_2309_);
v___x_2318_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2309_);
v___x_2319_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2314_, v_cands_2309_, v___f_2313_, v_sz_2317_, v___x_2318_, v_total_2316_);
v___x_2320_ = lean_mk_empty_array_with_capacity(v___x_2319_);
lean_dec(v___x_2319_);
v___x_2321_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2314_, v_cands_2309_, v___f_2315_, v_sz_2317_, v___x_2318_, v___x_2320_);
v___x_2322_ = lean_array_get_size(v___x_2321_);
v___x_2323_ = lean_nat_dec_eq(v___x_2322_, v_total_2316_);
if (v___x_2323_ == 0)
{
lean_object* v___f_2324_; lean_object* v___y_2326_; lean_object* v___y_2327_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___y_2333_; uint8_t v___x_2335_; 
v___f_2324_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2330_ = lean_unsigned_to_nat(1u);
v___x_2331_ = lean_nat_sub(v___x_2322_, v___x_2330_);
v___x_2335_ = lean_nat_dec_le(v_total_2316_, v___x_2331_);
if (v___x_2335_ == 0)
{
lean_inc(v___x_2331_);
v___y_2333_ = v___x_2331_;
goto v___jp_2332_;
}
else
{
v___y_2333_ = v_total_2316_;
goto v___jp_2332_;
}
v___jp_2325_:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
v___x_2328_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2324_, v___x_2322_, v___x_2321_, v___y_2326_, v___y_2327_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2327_);
v___x_2329_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2311_, v_multi_2312_, v___x_2328_, v_total_2316_, v_init_2310_);
lean_dec_ref(v___x_2328_);
return v___x_2329_;
}
v___jp_2332_:
{
uint8_t v___x_2334_; 
v___x_2334_ = lean_nat_dec_le(v___y_2333_, v___x_2331_);
if (v___x_2334_ == 0)
{
lean_dec(v___x_2331_);
lean_inc(v___y_2333_);
v___y_2326_ = v___y_2333_;
v___y_2327_ = v___y_2333_;
goto v___jp_2325_;
}
else
{
v___y_2326_ = v___y_2333_;
v___y_2327_ = v___x_2331_;
goto v___jp_2325_;
}
}
}
else
{
lean_object* v___x_2336_; 
v___x_2336_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2311_, v_multi_2312_, v___x_2321_, v_total_2316_, v_init_2310_);
lean_dec(v___x_2321_);
return v___x_2336_;
}
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2339_, lean_object* v_as_2340_, size_t v_sz_2341_, size_t v_i_2342_, uint64_t v_b_2343_){
_start:
{
uint8_t v___x_2344_; 
v___x_2344_ = lean_usize_dec_lt(v_i_2342_, v_sz_2341_);
if (v___x_2344_ == 0)
{
return v_b_2343_;
}
else
{
lean_object* v_a_2345_; lean_object* v_fst_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; uint64_t v___x_2349_; uint64_t v___x_2350_; size_t v___x_2351_; size_t v___x_2352_; 
v_a_2345_ = lean_array_uget_borrowed(v_as_2340_, v_i_2342_);
v_fst_2346_ = lean_ctor_get(v_a_2345_, 0);
v___x_2347_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1));
v___x_2348_ = lean_array_get_borrowed(v___x_2347_, v_covered_2339_, v_fst_2346_);
v___x_2349_ = lean_unbox_uint64(v___x_2348_);
v___x_2350_ = lean_uint64_land(v_b_2343_, v___x_2349_);
v___x_2351_ = ((size_t)1ULL);
v___x_2352_ = lean_usize_add(v_i_2342_, v___x_2351_);
v_i_2342_ = v___x_2352_;
v_b_2343_ = v___x_2350_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2354_, lean_object* v_as_2355_, lean_object* v_sz_2356_, lean_object* v_i_2357_, lean_object* v_b_2358_){
_start:
{
size_t v_sz_boxed_2359_; size_t v_i_boxed_2360_; uint64_t v_b_boxed_2361_; uint64_t v_res_2362_; lean_object* v_r_2363_; 
v_sz_boxed_2359_ = lean_unbox_usize(v_sz_2356_);
lean_dec(v_sz_2356_);
v_i_boxed_2360_ = lean_unbox_usize(v_i_2357_);
lean_dec(v_i_2357_);
v_b_boxed_2361_ = lean_unbox_uint64(v_b_2358_);
lean_dec_ref(v_b_2358_);
v_res_2362_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2354_, v_as_2355_, v_sz_boxed_2359_, v_i_boxed_2360_, v_b_boxed_2361_);
lean_dec_ref(v_as_2355_);
lean_dec_ref(v_covered_2354_);
v_r_2363_ = lean_box_uint64(v_res_2362_);
return v_r_2363_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_p_2364_, lean_object* v_as_2365_, size_t v_sz_2366_, size_t v_i_2367_, lean_object* v_b_2368_){
_start:
{
uint8_t v___x_2369_; 
v___x_2369_ = lean_usize_dec_lt(v_i_2367_, v_sz_2366_);
if (v___x_2369_ == 0)
{
return v_b_2368_;
}
else
{
lean_object* v_a_2370_; uint64_t v___y_2372_; lean_object* v___y_2380_; lean_object* v_key_2383_; 
v_a_2370_ = lean_array_uget_borrowed(v_as_2365_, v_i_2367_);
v_key_2383_ = lean_ctor_get(v_a_2370_, 0);
v___y_2380_ = v_key_2383_;
goto v___jp_2379_;
v___jp_2371_:
{
lean_object* v_fst_2373_; lean_object* v___x_2374_; lean_object* v___x_2375_; size_t v___x_2376_; size_t v___x_2377_; 
v_fst_2373_ = lean_ctor_get(v_p_2364_, 0);
lean_inc(v_a_2370_);
lean_inc(v_fst_2373_);
v___x_2374_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2374_, 0, v_fst_2373_);
lean_ctor_set(v___x_2374_, 1, v_a_2370_);
lean_ctor_set_uint64(v___x_2374_, sizeof(void*)*2, v___y_2372_);
v___x_2375_ = lean_array_push(v_b_2368_, v___x_2374_);
v___x_2376_ = ((size_t)1ULL);
v___x_2377_ = lean_usize_add(v_i_2367_, v___x_2376_);
v_i_2367_ = v___x_2377_;
v_b_2368_ = v___x_2375_;
goto _start;
}
v___jp_2379_:
{
if (lean_obj_tag(v___y_2380_) == 0)
{
uint64_t v___x_2381_; 
v___x_2381_ = 1723ULL;
v___y_2372_ = v___x_2381_;
goto v___jp_2371_;
}
else
{
uint64_t v_hash_2382_; 
v_hash_2382_ = lean_ctor_get_uint64(v___y_2380_, sizeof(void*)*2);
v___y_2372_ = v_hash_2382_;
goto v___jp_2371_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_p_2384_, lean_object* v_as_2385_, lean_object* v_sz_2386_, lean_object* v_i_2387_, lean_object* v_b_2388_){
_start:
{
size_t v_sz_boxed_2389_; size_t v_i_boxed_2390_; lean_object* v_res_2391_; 
v_sz_boxed_2389_ = lean_unbox_usize(v_sz_2386_);
lean_dec(v_sz_2386_);
v_i_boxed_2390_ = lean_unbox_usize(v_i_2387_);
lean_dec(v_i_2387_);
v_res_2391_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2384_, v_as_2385_, v_sz_boxed_2389_, v_i_boxed_2390_, v_b_2388_);
lean_dec_ref(v_as_2385_);
lean_dec_ref(v_p_2384_);
return v_res_2391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2392_, lean_object* v_as_2393_, size_t v_sz_2394_, size_t v_i_2395_, lean_object* v_b_2396_){
_start:
{
uint8_t v___x_2397_; 
v___x_2397_ = lean_usize_dec_lt(v_i_2395_, v_sz_2394_);
if (v___x_2397_ == 0)
{
return v_b_2396_;
}
else
{
lean_object* v_a_2398_; lean_object* v___y_2400_; lean_object* v_snd_2407_; 
v_a_2398_ = lean_array_uget_borrowed(v_as_2393_, v_i_2395_);
v_snd_2407_ = lean_ctor_get(v_a_2398_, 1);
switch(lean_obj_tag(v_snd_2407_))
{
case 0:
{
lean_object* v___x_2408_; 
v___x_2408_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2400_ = v___x_2408_;
goto v___jp_2399_;
}
case 1:
{
lean_object* v_children_2409_; 
v_children_2409_ = lean_ctor_get(v_snd_2407_, 1);
v___y_2400_ = v_children_2409_;
goto v___jp_2399_;
}
default: 
{
lean_object* v_children_2410_; 
v_children_2410_ = lean_ctor_get(v_snd_2407_, 2);
v___y_2400_ = v_children_2410_;
goto v___jp_2399_;
}
}
v___jp_2399_:
{
size_t v_sz_2401_; size_t v___x_2402_; lean_object* v___x_2403_; size_t v___x_2404_; size_t v___x_2405_; 
v_sz_2401_ = lean_array_size(v___y_2400_);
v___x_2402_ = ((size_t)0ULL);
v___x_2403_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_a_2398_, v___y_2400_, v_sz_2401_, v___x_2402_, v_b_2396_);
v___x_2404_ = ((size_t)1ULL);
v___x_2405_ = lean_usize_add(v_i_2395_, v___x_2404_);
v_i_2395_ = v___x_2405_;
v_b_2396_ = v___x_2403_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2411_, lean_object* v_as_2412_, lean_object* v_sz_2413_, lean_object* v_i_2414_, lean_object* v_b_2415_){
_start:
{
size_t v_sz_boxed_2416_; size_t v_i_boxed_2417_; lean_object* v_res_2418_; 
v_sz_boxed_2416_ = lean_unbox_usize(v_sz_2413_);
lean_dec(v_sz_2413_);
v_i_boxed_2417_ = lean_unbox_usize(v_i_2414_);
lean_dec(v_i_2414_);
v_res_2418_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2411_, v_as_2412_, v_sz_boxed_2416_, v_i_boxed_2417_, v_b_2415_);
lean_dec_ref(v_as_2412_);
lean_dec_ref(v_cands_2411_);
return v_res_2418_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object* v_as_2419_, size_t v_i_2420_, size_t v_stop_2421_, lean_object* v_b_2422_){
_start:
{
lean_object* v___y_2424_; uint8_t v___x_2428_; 
v___x_2428_ = lean_usize_dec_eq(v_i_2420_, v_stop_2421_);
if (v___x_2428_ == 0)
{
lean_object* v___x_2429_; lean_object* v_fst_2430_; lean_object* v_snd_2431_; lean_object* v___x_2433_; uint8_t v_isShared_2434_; uint8_t v_isSharedCheck_2442_; 
v___x_2429_ = lean_array_uget(v_as_2419_, v_i_2420_);
v_fst_2430_ = lean_ctor_get(v___x_2429_, 0);
v_snd_2431_ = lean_ctor_get(v___x_2429_, 1);
v_isSharedCheck_2442_ = !lean_is_exclusive(v___x_2429_);
if (v_isSharedCheck_2442_ == 0)
{
v___x_2433_ = v___x_2429_;
v_isShared_2434_ = v_isSharedCheck_2442_;
goto v_resetjp_2432_;
}
else
{
lean_inc(v_snd_2431_);
lean_inc(v_fst_2430_);
lean_dec(v___x_2429_);
v___x_2433_ = lean_box(0);
v_isShared_2434_ = v_isSharedCheck_2442_;
goto v_resetjp_2432_;
}
v_resetjp_2432_:
{
lean_object* v_val_2436_; 
if (lean_obj_tag(v_snd_2431_) == 1)
{
lean_dec_ref_known(v_snd_2431_, 2);
lean_del_object(v___x_2433_);
lean_dec(v_fst_2430_);
v___y_2424_ = v_b_2422_;
goto v___jp_2423_;
}
else
{
lean_object* v_val_2441_; 
v_val_2441_ = lean_ctor_get(v_snd_2431_, 1);
lean_inc(v_val_2441_);
lean_dec(v_snd_2431_);
v_val_2436_ = v_val_2441_;
goto v___jp_2435_;
}
v___jp_2435_:
{
lean_object* v___x_2438_; 
if (v_isShared_2434_ == 0)
{
lean_ctor_set(v___x_2433_, 1, v_fst_2430_);
lean_ctor_set(v___x_2433_, 0, v_val_2436_);
v___x_2438_ = v___x_2433_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v_val_2436_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v_fst_2430_);
v___x_2438_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
lean_object* v___x_2439_; 
v___x_2439_ = lean_array_push(v_b_2422_, v___x_2438_);
v___y_2424_ = v___x_2439_;
goto v___jp_2423_;
}
}
}
}
else
{
return v_b_2422_;
}
v___jp_2423_:
{
size_t v___x_2425_; size_t v___x_2426_; 
v___x_2425_ = ((size_t)1ULL);
v___x_2426_ = lean_usize_add(v_i_2420_, v___x_2425_);
v_i_2420_ = v___x_2426_;
v_b_2422_ = v___y_2424_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object* v_as_2443_, lean_object* v_i_2444_, lean_object* v_stop_2445_, lean_object* v_b_2446_){
_start:
{
size_t v_i_boxed_2447_; size_t v_stop_boxed_2448_; lean_object* v_res_2449_; 
v_i_boxed_2447_ = lean_unbox_usize(v_i_2444_);
lean_dec(v_i_2444_);
v_stop_boxed_2448_ = lean_unbox_usize(v_stop_2445_);
lean_dec(v_stop_2445_);
v_res_2449_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2443_, v_i_boxed_2447_, v_stop_boxed_2448_, v_b_2446_);
lean_dec_ref(v_as_2443_);
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2452_, lean_object* v_start_2453_, lean_object* v_stop_2454_){
_start:
{
lean_object* v___x_2455_; uint8_t v___x_2456_; 
v___x_2455_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2456_ = lean_nat_dec_lt(v_start_2453_, v_stop_2454_);
if (v___x_2456_ == 0)
{
return v___x_2455_;
}
else
{
lean_object* v___x_2457_; uint8_t v___x_2458_; 
v___x_2457_ = lean_array_get_size(v_as_2452_);
v___x_2458_ = lean_nat_dec_le(v_stop_2454_, v___x_2457_);
if (v___x_2458_ == 0)
{
uint8_t v___x_2459_; 
v___x_2459_ = lean_nat_dec_lt(v_start_2453_, v___x_2457_);
if (v___x_2459_ == 0)
{
return v___x_2455_;
}
else
{
size_t v___x_2460_; size_t v___x_2461_; lean_object* v___x_2462_; 
v___x_2460_ = lean_usize_of_nat(v_start_2453_);
v___x_2461_ = lean_usize_of_nat(v___x_2457_);
v___x_2462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2452_, v___x_2460_, v___x_2461_, v___x_2455_);
return v___x_2462_;
}
}
else
{
size_t v___x_2463_; size_t v___x_2464_; lean_object* v___x_2465_; 
v___x_2463_ = lean_usize_of_nat(v_start_2453_);
v___x_2464_ = lean_usize_of_nat(v_stop_2454_);
v___x_2465_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2452_, v___x_2463_, v___x_2464_, v___x_2455_);
return v___x_2465_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2466_, lean_object* v_start_2467_, lean_object* v_stop_2468_){
_start:
{
lean_object* v_res_2469_; 
v_res_2469_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2466_, v_start_2467_, v_stop_2468_);
lean_dec(v_stop_2468_);
lean_dec(v_start_2467_);
lean_dec_ref(v_as_2466_);
return v_res_2469_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_hi_2470_, lean_object* v_pivot_2471_, lean_object* v_as_2472_, lean_object* v_i_2473_, lean_object* v_k_2474_){
_start:
{
uint8_t v___x_2485_; 
v___x_2485_ = lean_nat_dec_lt(v_k_2474_, v_hi_2470_);
if (v___x_2485_ == 0)
{
lean_object* v___x_2486_; lean_object* v___x_2487_; 
lean_dec(v_k_2474_);
v___x_2486_ = lean_array_fswap(v_as_2472_, v_i_2473_, v_hi_2470_);
v___x_2487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2487_, 0, v_i_2473_);
lean_ctor_set(v___x_2487_, 1, v___x_2486_);
return v___x_2487_;
}
else
{
lean_object* v___x_2488_; uint64_t v_hash_2489_; lean_object* v_idx_2490_; uint64_t v_hash_2491_; lean_object* v_idx_2492_; uint8_t v___x_2493_; 
v___x_2488_ = lean_array_fget_borrowed(v_as_2472_, v_k_2474_);
v_hash_2489_ = lean_ctor_get_uint64(v___x_2488_, sizeof(void*)*2);
v_idx_2490_ = lean_ctor_get(v___x_2488_, 0);
v_hash_2491_ = lean_ctor_get_uint64(v_pivot_2471_, sizeof(void*)*2);
v_idx_2492_ = lean_ctor_get(v_pivot_2471_, 0);
v___x_2493_ = lean_uint64_dec_lt(v_hash_2489_, v_hash_2491_);
if (v___x_2493_ == 0)
{
uint8_t v___x_2494_; 
v___x_2494_ = lean_uint64_dec_eq(v_hash_2489_, v_hash_2491_);
if (v___x_2494_ == 0)
{
goto v___jp_2481_;
}
else
{
uint8_t v___x_2495_; 
v___x_2495_ = lean_nat_dec_lt(v_idx_2490_, v_idx_2492_);
if (v___x_2495_ == 0)
{
goto v___jp_2481_;
}
else
{
goto v___jp_2475_;
}
}
}
else
{
goto v___jp_2475_;
}
}
v___jp_2475_:
{
lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; 
v___x_2476_ = lean_array_fswap(v_as_2472_, v_i_2473_, v_k_2474_);
v___x_2477_ = lean_unsigned_to_nat(1u);
v___x_2478_ = lean_nat_add(v_i_2473_, v___x_2477_);
lean_dec(v_i_2473_);
v___x_2479_ = lean_nat_add(v_k_2474_, v___x_2477_);
lean_dec(v_k_2474_);
v_as_2472_ = v___x_2476_;
v_i_2473_ = v___x_2478_;
v_k_2474_ = v___x_2479_;
goto _start;
}
v___jp_2481_:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2482_ = lean_unsigned_to_nat(1u);
v___x_2483_ = lean_nat_add(v_k_2474_, v___x_2482_);
lean_dec(v_k_2474_);
v_k_2474_ = v___x_2483_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2496_, lean_object* v_pivot_2497_, lean_object* v_as_2498_, lean_object* v_i_2499_, lean_object* v_k_2500_){
_start:
{
lean_object* v_res_2501_; 
v_res_2501_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2496_, v_pivot_2497_, v_as_2498_, v_i_2499_, v_k_2500_);
lean_dec_ref(v_pivot_2497_);
lean_dec(v_hi_2496_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_n_2502_, lean_object* v_as_2503_, lean_object* v_lo_2504_, lean_object* v_hi_2505_){
_start:
{
lean_object* v___y_2507_; uint8_t v___x_2517_; 
v___x_2517_ = lean_nat_dec_lt(v_lo_2504_, v_hi_2505_);
if (v___x_2517_ == 0)
{
lean_dec(v_lo_2504_);
return v_as_2503_;
}
else
{
lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v_mid_2520_; lean_object* v___y_2522_; lean_object* v___y_2528_; lean_object* v___x_2533_; lean_object* v___x_2534_; uint8_t v___x_2535_; 
v___x_2518_ = lean_nat_add(v_lo_2504_, v_hi_2505_);
v___x_2519_ = lean_unsigned_to_nat(1u);
v_mid_2520_ = lean_nat_shiftr(v___x_2518_, v___x_2519_);
lean_dec(v___x_2518_);
v___x_2533_ = lean_array_fget_borrowed(v_as_2503_, v_mid_2520_);
v___x_2534_ = lean_array_fget_borrowed(v_as_2503_, v_lo_2504_);
v___x_2535_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2533_, v___x_2534_);
if (v___x_2535_ == 0)
{
v___y_2528_ = v_as_2503_;
goto v___jp_2527_;
}
else
{
lean_object* v___x_2536_; 
v___x_2536_ = lean_array_fswap(v_as_2503_, v_lo_2504_, v_mid_2520_);
v___y_2528_ = v___x_2536_;
goto v___jp_2527_;
}
v___jp_2521_:
{
lean_object* v___x_2523_; lean_object* v___x_2524_; uint8_t v___x_2525_; 
v___x_2523_ = lean_array_fget_borrowed(v___y_2522_, v_mid_2520_);
v___x_2524_ = lean_array_fget_borrowed(v___y_2522_, v_hi_2505_);
v___x_2525_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2523_, v___x_2524_);
if (v___x_2525_ == 0)
{
lean_dec(v_mid_2520_);
v___y_2507_ = v___y_2522_;
goto v___jp_2506_;
}
else
{
lean_object* v___x_2526_; 
v___x_2526_ = lean_array_fswap(v___y_2522_, v_mid_2520_, v_hi_2505_);
lean_dec(v_mid_2520_);
v___y_2507_ = v___x_2526_;
goto v___jp_2506_;
}
}
v___jp_2527_:
{
lean_object* v___x_2529_; lean_object* v___x_2530_; uint8_t v___x_2531_; 
v___x_2529_ = lean_array_fget_borrowed(v___y_2528_, v_hi_2505_);
v___x_2530_ = lean_array_fget_borrowed(v___y_2528_, v_lo_2504_);
v___x_2531_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2529_, v___x_2530_);
if (v___x_2531_ == 0)
{
v___y_2522_ = v___y_2528_;
goto v___jp_2521_;
}
else
{
lean_object* v___x_2532_; 
v___x_2532_ = lean_array_fswap(v___y_2528_, v_lo_2504_, v_hi_2505_);
v___y_2522_ = v___x_2532_;
goto v___jp_2521_;
}
}
}
v___jp_2506_:
{
lean_object* v_pivot_2508_; lean_object* v___x_2509_; lean_object* v_fst_2510_; lean_object* v_snd_2511_; uint8_t v___x_2512_; 
v_pivot_2508_ = lean_array_fget(v___y_2507_, v_hi_2505_);
lean_inc_n(v_lo_2504_, 2);
v___x_2509_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2505_, v_pivot_2508_, v___y_2507_, v_lo_2504_, v_lo_2504_);
lean_dec(v_pivot_2508_);
v_fst_2510_ = lean_ctor_get(v___x_2509_, 0);
lean_inc(v_fst_2510_);
v_snd_2511_ = lean_ctor_get(v___x_2509_, 1);
lean_inc(v_snd_2511_);
lean_dec_ref(v___x_2509_);
v___x_2512_ = lean_nat_dec_le(v_hi_2505_, v_fst_2510_);
if (v___x_2512_ == 0)
{
lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; 
v___x_2513_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2502_, v_snd_2511_, v_lo_2504_, v_fst_2510_);
v___x_2514_ = lean_unsigned_to_nat(1u);
v___x_2515_ = lean_nat_add(v_fst_2510_, v___x_2514_);
lean_dec(v_fst_2510_);
v_as_2503_ = v___x_2513_;
v_lo_2504_ = v___x_2515_;
goto _start;
}
else
{
lean_dec(v_fst_2510_);
lean_dec(v_lo_2504_);
return v_snd_2511_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_n_2537_, lean_object* v_as_2538_, lean_object* v_lo_2539_, lean_object* v_hi_2540_){
_start:
{
lean_object* v_res_2541_; 
v_res_2541_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2537_, v_as_2538_, v_lo_2539_, v_hi_2540_);
lean_dec(v_hi_2540_);
lean_dec(v_n_2537_);
return v_res_2541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_as_2542_, size_t v_sz_2543_, size_t v_i_2544_, lean_object* v_b_2545_){
_start:
{
lean_object* v___y_2547_; uint8_t v___x_2553_; 
v___x_2553_ = lean_usize_dec_lt(v_i_2544_, v_sz_2543_);
if (v___x_2553_ == 0)
{
return v_b_2545_;
}
else
{
lean_object* v_a_2554_; lean_object* v_snd_2555_; 
v_a_2554_ = lean_array_uget_borrowed(v_as_2542_, v_i_2544_);
v_snd_2555_ = lean_ctor_get(v_a_2554_, 1);
switch(lean_obj_tag(v_snd_2555_))
{
case 0:
{
lean_object* v___x_2556_; 
v___x_2556_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2547_ = v___x_2556_;
goto v___jp_2546_;
}
case 1:
{
lean_object* v_children_2557_; 
v_children_2557_ = lean_ctor_get(v_snd_2555_, 1);
v___y_2547_ = v_children_2557_;
goto v___jp_2546_;
}
default: 
{
lean_object* v_children_2558_; 
v_children_2558_ = lean_ctor_get(v_snd_2555_, 2);
v___y_2547_ = v_children_2558_;
goto v___jp_2546_;
}
}
}
v___jp_2546_:
{
lean_object* v___x_2548_; lean_object* v___x_2549_; size_t v___x_2550_; size_t v___x_2551_; 
v___x_2548_ = lean_array_get_size(v___y_2547_);
v___x_2549_ = lean_nat_add(v_b_2545_, v___x_2548_);
lean_dec(v_b_2545_);
v___x_2550_ = ((size_t)1ULL);
v___x_2551_ = lean_usize_add(v_i_2544_, v___x_2550_);
v_i_2544_ = v___x_2551_;
v_b_2545_ = v___x_2549_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_as_2559_, lean_object* v_sz_2560_, lean_object* v_i_2561_, lean_object* v_b_2562_){
_start:
{
size_t v_sz_boxed_2563_; size_t v_i_boxed_2564_; lean_object* v_res_2565_; 
v_sz_boxed_2563_ = lean_unbox_usize(v_sz_2560_);
lean_dec(v_sz_2560_);
v_i_boxed_2564_ = lean_unbox_usize(v_i_2561_);
lean_dec(v_i_2561_);
v_res_2565_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2559_, v_sz_boxed_2563_, v_i_boxed_2564_, v_b_2562_);
lean_dec_ref(v_as_2559_);
return v_res_2565_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_covered_2566_, lean_object* v_cands_2567_, lean_object* v_sorted_2568_, lean_object* v_idx_2569_, lean_object* v_s_2570_){
_start:
{
lean_object* v___x_2571_; uint8_t v___x_2572_; 
v___x_2571_ = lean_array_get_size(v_sorted_2568_);
v___x_2572_ = lean_nat_dec_lt(v_idx_2569_, v___x_2571_);
if (v___x_2572_ == 0)
{
lean_dec(v_idx_2569_);
return v_s_2570_;
}
else
{
lean_object* v___x_2573_; uint64_t v_hash_2574_; lean_object* v_idx_2575_; lean_object* v_c_2576_; lean_object* v___x_2577_; lean_object* v_idx_2578_; uint8_t v___x_2579_; 
v___x_2573_ = lean_array_fget_borrowed(v_sorted_2568_, v_idx_2569_);
v_hash_2574_ = lean_ctor_get_uint64(v___x_2573_, sizeof(void*)*2);
v_idx_2575_ = lean_ctor_get(v___x_2573_, 0);
v_c_2576_ = lean_ctor_get(v___x_2573_, 1);
v___x_2577_ = lean_unsigned_to_nat(1u);
v_idx_2578_ = lean_nat_add(v_idx_2569_, v___x_2577_);
lean_dec(v_idx_2569_);
v___x_2579_ = lean_nat_dec_lt(v_idx_2578_, v___x_2571_);
if (v___x_2579_ == 0)
{
v_idx_2569_ = v_idx_2578_;
goto _start;
}
else
{
lean_object* v___x_2581_; uint64_t v_hash_2582_; uint8_t v___x_2583_; 
v___x_2581_ = lean_array_fget_borrowed(v_sorted_2568_, v_idx_2578_);
v_hash_2582_ = lean_ctor_get_uint64(v___x_2581_, sizeof(void*)*2);
v___x_2583_ = lean_uint64_dec_eq(v_hash_2582_, v_hash_2574_);
if (v___x_2583_ == 0)
{
v_idx_2569_ = v_idx_2578_;
goto _start;
}
else
{
lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v_val_2589_; lean_object* v_fst_2590_; lean_object* v_snd_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; 
lean_inc_ref(v_c_2576_);
lean_inc(v_idx_2575_);
v___x_2585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2585_, 0, v_idx_2575_);
lean_ctor_set(v___x_2585_, 1, v_c_2576_);
v___x_2586_ = lean_mk_empty_array_with_capacity(v___x_2577_);
lean_inc_ref(v___x_2586_);
v___x_2587_ = lean_array_push(v___x_2586_, v___x_2585_);
v___x_2588_ = lean_array_push(v___x_2586_, v___x_2587_);
v_val_2589_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2568_, v_hash_2574_, v_idx_2578_, v___x_2588_);
v_fst_2590_ = lean_ctor_get(v_val_2589_, 0);
lean_inc(v_fst_2590_);
v_snd_2591_ = lean_ctor_get(v_val_2589_, 1);
lean_inc(v_snd_2591_);
lean_dec_ref(v_val_2589_);
v___x_2592_ = lean_unsigned_to_nat(0u);
v___x_2593_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2566_, v_fst_2590_, v___x_2592_, v_s_2570_);
lean_dec(v_fst_2590_);
v_idx_2569_ = v_snd_2591_;
v_s_2570_ = v___x_2593_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2595_, lean_object* v_key_2596_, lean_object* v_cands_2597_, lean_object* v_acc_2598_){
_start:
{
lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v___y_2605_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2617_; lean_object* v_acc_2618_; lean_object* v___x_2639_; lean_object* v___x_2640_; uint8_t v___x_2641_; 
v___x_2639_ = lean_array_get_size(v_covered_2595_);
v___x_2640_ = lean_unsigned_to_nat(0u);
v___x_2641_ = lean_nat_dec_eq(v___x_2639_, v___x_2640_);
if (v___x_2641_ == 0)
{
uint64_t v_common_2642_; size_t v_sz_2643_; size_t v___x_2644_; uint64_t v___x_2645_; uint64_t v___x_2646_; uint8_t v___x_2647_; 
v_common_2642_ = 18446744073709551615ULL;
v_sz_2643_ = lean_array_size(v_cands_2597_);
v___x_2644_ = ((size_t)0ULL);
v___x_2645_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2595_, v_cands_2597_, v_sz_2643_, v___x_2644_, v_common_2642_);
v___x_2646_ = 0ULL;
v___x_2647_ = lean_uint64_dec_eq(v___x_2645_, v___x_2646_);
if (v___x_2647_ == 0)
{
lean_dec(v_key_2596_);
return v_acc_2598_;
}
else
{
goto v___jp_2630_;
}
}
else
{
goto v___jp_2630_;
}
v___jp_2599_:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2606_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_2600_, v___y_2602_, v___y_2603_, v___y_2605_);
lean_dec(v___y_2605_);
lean_dec(v___y_2600_);
v___x_2607_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2595_, v_cands_2597_, v___x_2606_, v___y_2604_, v___y_2601_);
lean_dec_ref(v___x_2606_);
return v___x_2607_;
}
v___jp_2608_:
{
uint8_t v___x_2615_; 
v___x_2615_ = lean_nat_dec_le(v___y_2614_, v___y_2612_);
if (v___x_2615_ == 0)
{
lean_dec(v___y_2612_);
lean_inc(v___y_2614_);
v___y_2600_ = v___y_2609_;
v___y_2601_ = v___y_2610_;
v___y_2602_ = v___y_2611_;
v___y_2603_ = v___y_2614_;
v___y_2604_ = v___y_2613_;
v___y_2605_ = v___y_2614_;
goto v___jp_2599_;
}
else
{
v___y_2600_ = v___y_2609_;
v___y_2601_ = v___y_2610_;
v___y_2602_ = v___y_2611_;
v___y_2603_ = v___y_2614_;
v___y_2604_ = v___y_2613_;
v___y_2605_ = v___y_2612_;
goto v___jp_2599_;
}
}
v___jp_2616_:
{
size_t v_sz_2619_; size_t v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; 
v_sz_2619_ = lean_array_size(v_cands_2597_);
v___x_2620_ = ((size_t)0ULL);
lean_inc(v___y_2617_);
v___x_2621_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2597_, v_sz_2619_, v___x_2620_, v___y_2617_);
v___x_2622_ = lean_mk_empty_array_with_capacity(v___x_2621_);
lean_dec(v___x_2621_);
v___x_2623_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2597_, v_cands_2597_, v_sz_2619_, v___x_2620_, v___x_2622_);
v___x_2624_ = lean_array_get_size(v___x_2623_);
v___x_2625_ = lean_nat_dec_eq(v___x_2624_, v___y_2617_);
if (v___x_2625_ == 0)
{
lean_object* v___x_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2626_ = lean_unsigned_to_nat(1u);
v___x_2627_ = lean_nat_sub(v___x_2624_, v___x_2626_);
v___x_2628_ = lean_nat_dec_le(v___y_2617_, v___x_2627_);
if (v___x_2628_ == 0)
{
lean_inc(v___x_2627_);
v___y_2609_ = v___x_2624_;
v___y_2610_ = v_acc_2618_;
v___y_2611_ = v___x_2623_;
v___y_2612_ = v___x_2627_;
v___y_2613_ = v___y_2617_;
v___y_2614_ = v___x_2627_;
goto v___jp_2608_;
}
else
{
lean_inc(v___y_2617_);
v___y_2609_ = v___x_2624_;
v___y_2610_ = v_acc_2618_;
v___y_2611_ = v___x_2623_;
v___y_2612_ = v___x_2627_;
v___y_2613_ = v___y_2617_;
v___y_2614_ = v___y_2617_;
goto v___jp_2608_;
}
}
else
{
lean_object* v___x_2629_; 
v___x_2629_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2595_, v_cands_2597_, v___x_2623_, v___y_2617_, v_acc_2618_);
lean_dec_ref(v___x_2623_);
return v___x_2629_;
}
}
v___jp_2630_:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v_entries_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; uint8_t v___x_2636_; 
v___x_2631_ = lean_unsigned_to_nat(0u);
v___x_2632_ = lean_array_get_size(v_cands_2597_);
v_entries_2633_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2597_, v___x_2631_, v___x_2632_);
v___x_2634_ = lean_unsigned_to_nat(1u);
v___x_2635_ = lean_array_get_size(v_entries_2633_);
v___x_2636_ = lean_nat_dec_lt(v___x_2634_, v___x_2635_);
if (v___x_2636_ == 0)
{
lean_dec_ref(v_entries_2633_);
lean_dec(v_key_2596_);
v___y_2617_ = v___x_2631_;
v_acc_2618_ = v_acc_2598_;
goto v___jp_2616_;
}
else
{
lean_object* v___x_2637_; lean_object* v_acc_2638_; 
v___x_2637_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2637_, 0, v_key_2596_);
lean_ctor_set(v___x_2637_, 1, v_entries_2633_);
v_acc_2638_ = lean_array_push(v_acc_2598_, v___x_2637_);
v___y_2617_ = v___x_2631_;
v_acc_2618_ = v_acc_2638_;
goto v___jp_2616_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object* v_covered_2648_, lean_object* v_groups_2649_, lean_object* v_k_2650_, lean_object* v_s_2651_){
_start:
{
lean_object* v___x_2652_; uint8_t v___x_2653_; 
v___x_2652_ = lean_array_get_size(v_groups_2649_);
v___x_2653_ = lean_nat_dec_lt(v_k_2650_, v___x_2652_);
if (v___x_2653_ == 0)
{
lean_dec(v_k_2650_);
return v_s_2651_;
}
else
{
lean_object* v_g_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; uint8_t v___x_2658_; 
v_g_2654_ = lean_array_fget_borrowed(v_groups_2649_, v_k_2650_);
v___x_2655_ = lean_unsigned_to_nat(1u);
v___x_2656_ = lean_nat_add(v_k_2650_, v___x_2655_);
lean_dec(v_k_2650_);
v___x_2657_ = lean_array_get_size(v_g_2654_);
v___x_2658_ = lean_nat_dec_eq(v___x_2657_, v___x_2655_);
if (v___x_2658_ == 0)
{
lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v_snd_2662_; lean_object* v_key_2663_; lean_object* v___x_2664_; 
v___x_2659_ = lean_unsigned_to_nat(0u);
v___x_2660_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2661_ = lean_array_get_borrowed(v___x_2660_, v_g_2654_, v___x_2659_);
v_snd_2662_ = lean_ctor_get(v___x_2661_, 1);
v_key_2663_ = lean_ctor_get(v_snd_2662_, 0);
lean_inc(v_key_2663_);
v___x_2664_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2648_, v_key_2663_, v_g_2654_, v_s_2651_);
v_k_2650_ = v___x_2656_;
v_s_2651_ = v___x_2664_;
goto _start;
}
else
{
v_k_2650_ = v___x_2656_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object* v_covered_2667_, lean_object* v_groups_2668_, lean_object* v_k_2669_, lean_object* v_s_2670_){
_start:
{
lean_object* v_res_2671_; 
v_res_2671_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2667_, v_groups_2668_, v_k_2669_, v_s_2670_);
lean_dec_ref(v_groups_2668_);
lean_dec_ref(v_covered_2667_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_covered_2672_, lean_object* v_cands_2673_, lean_object* v_sorted_2674_, lean_object* v_idx_2675_, lean_object* v_s_2676_){
_start:
{
lean_object* v_res_2677_; 
v_res_2677_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2672_, v_cands_2673_, v_sorted_2674_, v_idx_2675_, v_s_2676_);
lean_dec_ref(v_sorted_2674_);
lean_dec_ref(v_cands_2673_);
lean_dec_ref(v_covered_2672_);
return v_res_2677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2678_, lean_object* v_key_2679_, lean_object* v_cands_2680_, lean_object* v_acc_2681_){
_start:
{
lean_object* v_res_2682_; 
v_res_2682_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2678_, v_key_2679_, v_cands_2680_, v_acc_2681_);
lean_dec_ref(v_cands_2680_);
lean_dec_ref(v_covered_2678_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2683_, lean_object* v_covered_2684_, lean_object* v_key_2685_, lean_object* v_cands_2686_, lean_object* v_acc_2687_){
_start:
{
lean_object* v___x_2688_; 
v___x_2688_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2684_, v_key_2685_, v_cands_2686_, v_acc_2687_);
return v___x_2688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2689_, lean_object* v_covered_2690_, lean_object* v_key_2691_, lean_object* v_cands_2692_, lean_object* v_acc_2693_){
_start:
{
lean_object* v_res_2694_; 
v_res_2694_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2689_, v_covered_2690_, v_key_2691_, v_cands_2692_, v_acc_2693_);
lean_dec_ref(v_cands_2692_);
lean_dec_ref(v_covered_2690_);
return v_res_2694_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2695_, lean_object* v_p_2696_, lean_object* v_cands_2697_, lean_object* v_as_2698_, size_t v_sz_2699_, size_t v_i_2700_, lean_object* v_b_2701_){
_start:
{
lean_object* v___x_2702_; 
v___x_2702_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2696_, v_as_2698_, v_sz_2699_, v_i_2700_, v_b_2701_);
return v___x_2702_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2703_, lean_object* v_p_2704_, lean_object* v_cands_2705_, lean_object* v_as_2706_, lean_object* v_sz_2707_, lean_object* v_i_2708_, lean_object* v_b_2709_){
_start:
{
size_t v_sz_boxed_2710_; size_t v_i_boxed_2711_; lean_object* v_res_2712_; 
v_sz_boxed_2710_ = lean_unbox_usize(v_sz_2707_);
lean_dec(v_sz_2707_);
v_i_boxed_2711_ = lean_unbox_usize(v_i_2708_);
lean_dec(v_i_2708_);
v_res_2712_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2703_, v_p_2704_, v_cands_2705_, v_as_2706_, v_sz_boxed_2710_, v_i_boxed_2711_, v_b_2709_);
lean_dec_ref(v_as_2706_);
lean_dec_ref(v_cands_2705_);
lean_dec_ref(v_p_2704_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2713_, lean_object* v_as_2714_, size_t v_sz_2715_, size_t v_i_2716_, lean_object* v_b_2717_){
_start:
{
lean_object* v___x_2718_; 
v___x_2718_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2714_, v_sz_2715_, v_i_2716_, v_b_2717_);
return v___x_2718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_2719_, lean_object* v_as_2720_, lean_object* v_sz_2721_, lean_object* v_i_2722_, lean_object* v_b_2723_){
_start:
{
size_t v_sz_boxed_2724_; size_t v_i_boxed_2725_; lean_object* v_res_2726_; 
v_sz_boxed_2724_ = lean_unbox_usize(v_sz_2721_);
lean_dec(v_sz_2721_);
v_i_boxed_2725_ = lean_unbox_usize(v_i_2722_);
lean_dec(v_i_2722_);
v_res_2726_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_2719_, v_as_2720_, v_sz_boxed_2724_, v_i_boxed_2725_, v_b_2723_);
lean_dec_ref(v_as_2720_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_2727_, lean_object* v_cands_2728_, lean_object* v_as_2729_, size_t v_sz_2730_, size_t v_i_2731_, lean_object* v_b_2732_){
_start:
{
lean_object* v___x_2733_; 
v___x_2733_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2728_, v_as_2729_, v_sz_2730_, v_i_2731_, v_b_2732_);
return v___x_2733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_2734_, lean_object* v_cands_2735_, lean_object* v_as_2736_, lean_object* v_sz_2737_, lean_object* v_i_2738_, lean_object* v_b_2739_){
_start:
{
size_t v_sz_boxed_2740_; size_t v_i_boxed_2741_; lean_object* v_res_2742_; 
v_sz_boxed_2740_ = lean_unbox_usize(v_sz_2737_);
lean_dec(v_sz_2737_);
v_i_boxed_2741_ = lean_unbox_usize(v_i_2738_);
lean_dec(v_i_2738_);
v_res_2742_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_2734_, v_cands_2735_, v_as_2736_, v_sz_boxed_2740_, v_i_boxed_2741_, v_b_2739_);
lean_dec_ref(v_as_2736_);
lean_dec_ref(v_cands_2735_);
return v_res_2742_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_2743_, lean_object* v_n_2744_, lean_object* v_as_2745_, lean_object* v_lo_2746_, lean_object* v_hi_2747_, lean_object* v_w_2748_, lean_object* v_hlo_2749_, lean_object* v_hhi_2750_){
_start:
{
lean_object* v___x_2751_; 
v___x_2751_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2744_, v_as_2745_, v_lo_2746_, v_hi_2747_);
return v___x_2751_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_2752_, lean_object* v_n_2753_, lean_object* v_as_2754_, lean_object* v_lo_2755_, lean_object* v_hi_2756_, lean_object* v_w_2757_, lean_object* v_hlo_2758_, lean_object* v_hhi_2759_){
_start:
{
lean_object* v_res_2760_; 
v_res_2760_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_2752_, v_n_2753_, v_as_2754_, v_lo_2755_, v_hi_2756_, v_w_2757_, v_hlo_2758_, v_hhi_2759_);
lean_dec(v_hi_2756_);
lean_dec(v_n_2753_);
return v_res_2760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_2761_, lean_object* v_covered_2762_, lean_object* v_cands_2763_, lean_object* v_sorted_2764_, lean_object* v_idx_2765_, lean_object* v_s_2766_){
_start:
{
lean_object* v___x_2767_; 
v___x_2767_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2762_, v_cands_2763_, v_sorted_2764_, v_idx_2765_, v_s_2766_);
return v___x_2767_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_2768_, lean_object* v_covered_2769_, lean_object* v_cands_2770_, lean_object* v_sorted_2771_, lean_object* v_idx_2772_, lean_object* v_s_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_2768_, v_covered_2769_, v_cands_2770_, v_sorted_2771_, v_idx_2772_, v_s_2773_);
lean_dec_ref(v_sorted_2771_);
lean_dec_ref(v_cands_2770_);
lean_dec_ref(v_covered_2769_);
return v_res_2774_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_2775_, lean_object* v_as_2776_, lean_object* v_start_2777_, lean_object* v_stop_2778_){
_start:
{
lean_object* v___x_2779_; 
v___x_2779_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2776_, v_start_2777_, v_stop_2778_);
return v___x_2779_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_2780_, lean_object* v_as_2781_, lean_object* v_start_2782_, lean_object* v_stop_2783_){
_start:
{
lean_object* v_res_2784_; 
v_res_2784_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_2780_, v_as_2781_, v_start_2782_, v_stop_2783_);
lean_dec(v_stop_2783_);
lean_dec(v_start_2782_);
lean_dec_ref(v_as_2781_);
return v_res_2784_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_2785_, lean_object* v_covered_2786_, lean_object* v_as_2787_, size_t v_sz_2788_, size_t v_i_2789_, uint64_t v_b_2790_){
_start:
{
uint64_t v___x_2791_; 
v___x_2791_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2786_, v_as_2787_, v_sz_2788_, v_i_2789_, v_b_2790_);
return v___x_2791_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_2792_, lean_object* v_covered_2793_, lean_object* v_as_2794_, lean_object* v_sz_2795_, lean_object* v_i_2796_, lean_object* v_b_2797_){
_start:
{
size_t v_sz_boxed_2798_; size_t v_i_boxed_2799_; uint64_t v_b_boxed_2800_; uint64_t v_res_2801_; lean_object* v_r_2802_; 
v_sz_boxed_2798_ = lean_unbox_usize(v_sz_2795_);
lean_dec(v_sz_2795_);
v_i_boxed_2799_ = lean_unbox_usize(v_i_2796_);
lean_dec(v_i_2796_);
v_b_boxed_2800_ = lean_unbox_uint64(v_b_2797_);
lean_dec_ref(v_b_2797_);
v_res_2801_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_2792_, v_covered_2793_, v_as_2794_, v_sz_boxed_2798_, v_i_boxed_2799_, v_b_boxed_2800_);
lean_dec_ref(v_as_2794_);
lean_dec_ref(v_covered_2793_);
v_r_2802_ = lean_box_uint64(v_res_2801_);
return v_r_2802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_2803_, lean_object* v_n_2804_, lean_object* v_lo_2805_, lean_object* v_hi_2806_, lean_object* v_hhi_2807_, lean_object* v_pivot_2808_, lean_object* v_as_2809_, lean_object* v_i_2810_, lean_object* v_k_2811_, lean_object* v_ilo_2812_, lean_object* v_ik_2813_, lean_object* v_w_2814_){
_start:
{
lean_object* v___x_2815_; 
v___x_2815_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2806_, v_pivot_2808_, v_as_2809_, v_i_2810_, v_k_2811_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_2816_, lean_object* v_n_2817_, lean_object* v_lo_2818_, lean_object* v_hi_2819_, lean_object* v_hhi_2820_, lean_object* v_pivot_2821_, lean_object* v_as_2822_, lean_object* v_i_2823_, lean_object* v_k_2824_, lean_object* v_ilo_2825_, lean_object* v_ik_2826_, lean_object* v_w_2827_){
_start:
{
lean_object* v_res_2828_; 
v_res_2828_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_2816_, v_n_2817_, v_lo_2818_, v_hi_2819_, v_hhi_2820_, v_pivot_2821_, v_as_2822_, v_i_2823_, v_k_2824_, v_ilo_2825_, v_ik_2826_, v_w_2827_);
lean_dec_ref(v_pivot_2821_);
lean_dec(v_hi_2819_);
lean_dec(v_lo_2818_);
lean_dec(v_n_2817_);
return v_res_2828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object* v_00_u03b1_2829_, lean_object* v_covered_2830_, lean_object* v_cands_2831_, lean_object* v_groups_2832_, lean_object* v_hgroups_2833_, lean_object* v_k_2834_, lean_object* v_s_2835_){
_start:
{
lean_object* v___x_2836_; 
v___x_2836_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2830_, v_groups_2832_, v_k_2834_, v_s_2835_);
return v___x_2836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2837_, lean_object* v_covered_2838_, lean_object* v_cands_2839_, lean_object* v_groups_2840_, lean_object* v_hgroups_2841_, lean_object* v_k_2842_, lean_object* v_s_2843_){
_start:
{
lean_object* v_res_2844_; 
v_res_2844_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(v_00_u03b1_2837_, v_covered_2838_, v_cands_2839_, v_groups_2840_, v_hgroups_2841_, v_k_2842_, v_s_2843_);
lean_dec_ref(v_groups_2840_);
lean_dec_ref(v_cands_2839_);
lean_dec_ref(v_covered_2838_);
return v_res_2844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object* v_00_u03b1_2845_, lean_object* v_as_2846_, size_t v_i_2847_, size_t v_stop_2848_, lean_object* v_b_2849_){
_start:
{
lean_object* v___x_2850_; 
v___x_2850_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2846_, v_i_2847_, v_stop_2848_, v_b_2849_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2851_, lean_object* v_as_2852_, lean_object* v_i_2853_, lean_object* v_stop_2854_, lean_object* v_b_2855_){
_start:
{
size_t v_i_boxed_2856_; size_t v_stop_boxed_2857_; lean_object* v_res_2858_; 
v_i_boxed_2856_ = lean_unbox_usize(v_i_2853_);
lean_dec(v_i_2853_);
v_stop_boxed_2857_ = lean_unbox_usize(v_stop_2854_);
lean_dec(v_stop_2854_);
v_res_2858_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(v_00_u03b1_2851_, v_as_2852_, v_i_boxed_2856_, v_stop_boxed_2857_, v_b_2855_);
lean_dec_ref(v_as_2852_);
return v_res_2858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_map__unattach_match__1_splitter___redArg(lean_object* v_x_2859_, lean_object* v_h__1_2860_){
_start:
{
lean_object* v___x_2861_; 
v___x_2861_ = lean_apply_2(v_h__1_2860_, v_x_2859_, lean_box(0));
return v___x_2861_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_map__unattach_match__1_splitter(lean_object* v_00_u03b1_2862_, lean_object* v_P_2863_, lean_object* v_motive_2864_, lean_object* v_x_2865_, lean_object* v_h__1_2866_){
_start:
{
lean_object* v___x_2867_; 
v___x_2867_ = lean_apply_2(v_h__1_2866_, v_x_2865_, lean_box(0));
return v___x_2867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findFirst_x3f_match__1_splitter___redArg(lean_object* v_x_2868_, lean_object* v_h__1_2869_){
_start:
{
lean_object* v_fst_2870_; lean_object* v_snd_2871_; lean_object* v___x_2872_; 
v_fst_2870_ = lean_ctor_get(v_x_2868_, 0);
lean_inc(v_fst_2870_);
v_snd_2871_ = lean_ctor_get(v_x_2868_, 1);
lean_inc(v_snd_2871_);
lean_dec_ref(v_x_2868_);
v___x_2872_ = lean_apply_2(v_h__1_2869_, v_fst_2870_, v_snd_2871_);
return v___x_2872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findFirst_x3f_match__1_splitter(lean_object* v_00_u03b1_2873_, lean_object* v_motive_2874_, lean_object* v_x_2875_, lean_object* v_h__1_2876_){
_start:
{
lean_object* v_fst_2877_; lean_object* v_snd_2878_; lean_object* v___x_2879_; 
v_fst_2877_ = lean_ctor_get(v_x_2875_, 0);
lean_inc(v_fst_2877_);
v_snd_2878_ = lean_ctor_get(v_x_2875_, 1);
lean_inc(v_snd_2878_);
lean_dec_ref(v_x_2875_);
v___x_2879_ = lean_apply_2(v_h__1_2876_, v_fst_2877_, v_snd_2878_);
return v___x_2879_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_2882_, lean_object* v_covered_2883_){
_start:
{
lean_object* v___x_2884_; lean_object* v___x_2885_; uint8_t v___x_2886_; 
v___x_2884_ = lean_array_get_size(v_trees_2882_);
v___x_2885_ = lean_unsigned_to_nat(2u);
v___x_2886_ = lean_nat_dec_lt(v___x_2884_, v___x_2885_);
if (v___x_2886_ == 0)
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v___x_2887_ = lean_box(0);
v___x_2888_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_2889_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2883_, v___x_2887_, v_trees_2882_, v___x_2888_);
return v___x_2889_;
}
else
{
lean_object* v___x_2890_; 
v___x_2890_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_2890_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_2891_, lean_object* v_covered_2892_){
_start:
{
lean_object* v_res_2893_; 
v_res_2893_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2891_, v_covered_2892_);
lean_dec_ref(v_covered_2892_);
lean_dec_ref(v_trees_2891_);
return v_res_2893_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_2894_, lean_object* v_trees_2895_, lean_object* v_covered_2896_){
_start:
{
lean_object* v___x_2897_; 
v___x_2897_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2895_, v_covered_2896_);
return v___x_2897_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_2898_, lean_object* v_trees_2899_, lean_object* v_covered_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_2898_, v_trees_2899_, v_covered_2900_);
lean_dec_ref(v_covered_2900_);
lean_dec_ref(v_trees_2899_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_2902_, lean_object* v_i_2903_, lean_object* v_c_2904_){
_start:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; 
v___x_2905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2905_, 0, v_i_2903_);
lean_ctor_set(v___x_2905_, 1, v_c_2904_);
v___x_2906_ = lean_array_push(v_cs_2902_, v___x_2905_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_2907_, lean_object* v_cands_2908_, lean_object* v_x_2909_){
_start:
{
lean_object* v_res_2910_; 
v_res_2910_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_2907_, v_cands_2908_, v_x_2909_);
lean_dec_ref(v_cands_2908_);
return v_res_2910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_2911_, lean_object* v_key_2912_, lean_object* v_cands_2913_){
_start:
{
lean_object* v___x_2914_; lean_object* v___x_2915_; uint8_t v___x_2916_; 
v___x_2914_ = lean_array_get_size(v_cands_2913_);
v___x_2915_ = lean_unsigned_to_nat(1u);
v___x_2916_ = lean_nat_dec_eq(v___x_2914_, v___x_2915_);
if (v___x_2916_ == 0)
{
lean_object* v___f_2917_; lean_object* v___y_2919_; lean_object* v___x_2922_; lean_object* v_entries_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; uint8_t v___x_2926_; 
lean_inc_ref(v_cands_2913_);
lean_inc_ref(v_resolve_2911_);
v___f_2917_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2917_, 0, v_resolve_2911_);
lean_closure_set(v___f_2917_, 1, v_cands_2913_);
v___x_2922_ = lean_unsigned_to_nat(0u);
v_entries_2923_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2913_, v___x_2922_, v___x_2914_);
lean_dec_ref(v_cands_2913_);
v___x_2924_ = lean_array_get_size(v_entries_2923_);
v___x_2925_ = lean_unsigned_to_nat(2u);
v___x_2926_ = lean_nat_dec_lt(v___x_2924_, v___x_2925_);
if (v___x_2926_ == 0)
{
lean_object* v___x_2927_; 
v___x_2927_ = lean_apply_1(v_resolve_2911_, v_entries_2923_);
v___y_2919_ = v___x_2927_;
goto v___jp_2918_;
}
else
{
uint8_t v___x_2928_; 
lean_dec_ref(v_resolve_2911_);
v___x_2928_ = lean_nat_dec_lt(v___x_2922_, v___x_2924_);
if (v___x_2928_ == 0)
{
lean_object* v___x_2929_; 
lean_dec_ref(v_entries_2923_);
v___x_2929_ = lean_box(0);
v___y_2919_ = v___x_2929_;
goto v___jp_2918_;
}
else
{
lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2930_ = lean_array_fget(v_entries_2923_, v___x_2922_);
lean_dec_ref(v_entries_2923_);
v___x_2931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2930_);
v___y_2919_ = v___x_2931_;
goto v___jp_2918_;
}
}
v___jp_2918_:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2920_ = lean_mk_thunk(v___f_2917_);
v___x_2921_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_2921_, 0, v_key_2912_);
lean_ctor_set(v___x_2921_, 1, v___y_2919_);
lean_ctor_set(v___x_2921_, 2, v___x_2920_);
return v___x_2921_;
}
}
else
{
lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v_fst_2935_; lean_object* v_snd_2936_; lean_object* v___x_2938_; uint8_t v_isShared_2939_; uint8_t v_isSharedCheck_2943_; 
lean_dec(v_key_2912_);
lean_dec_ref(v_resolve_2911_);
v___x_2932_ = lean_unsigned_to_nat(0u);
v___x_2933_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2934_ = lean_array_get(v___x_2933_, v_cands_2913_, v___x_2932_);
lean_dec_ref(v_cands_2913_);
v_fst_2935_ = lean_ctor_get(v___x_2934_, 0);
v_snd_2936_ = lean_ctor_get(v___x_2934_, 1);
v_isSharedCheck_2943_ = !lean_is_exclusive(v___x_2934_);
if (v_isSharedCheck_2943_ == 0)
{
v___x_2938_ = v___x_2934_;
v_isShared_2939_ = v_isSharedCheck_2943_;
goto v_resetjp_2937_;
}
else
{
lean_inc(v_snd_2936_);
lean_inc(v_fst_2935_);
lean_dec(v___x_2934_);
v___x_2938_ = lean_box(0);
v_isShared_2939_ = v_isSharedCheck_2943_;
goto v_resetjp_2937_;
}
v_resetjp_2937_:
{
lean_object* v___x_2941_; 
if (v_isShared_2939_ == 0)
{
v___x_2941_ = v___x_2938_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v_fst_2935_);
lean_ctor_set(v_reuseFailAlloc_2942_, 1, v_snd_2936_);
v___x_2941_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
return v___x_2941_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_2944_, lean_object* v_groups_2945_, lean_object* v_k_2946_, lean_object* v_s_2947_){
_start:
{
lean_object* v___x_2948_; uint8_t v___x_2949_; 
v___x_2948_ = lean_array_get_size(v_groups_2945_);
v___x_2949_ = lean_nat_dec_lt(v_k_2946_, v___x_2948_);
if (v___x_2949_ == 0)
{
lean_dec(v_k_2946_);
lean_dec_ref(v_resolve_2944_);
return v_s_2947_;
}
else
{
lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v_g_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___y_2956_; lean_object* v___x_2960_; uint8_t v___x_2961_; 
v___x_2950_ = lean_unsigned_to_nat(0u);
v___x_2951_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_2952_ = lean_array_fget_borrowed(v_groups_2945_, v_k_2946_);
v___x_2953_ = lean_unsigned_to_nat(1u);
v___x_2954_ = lean_nat_add(v_k_2946_, v___x_2953_);
lean_dec(v_k_2946_);
v___x_2960_ = lean_array_get_size(v_g_2952_);
v___x_2961_ = lean_nat_dec_eq(v___x_2960_, v___x_2953_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; lean_object* v_snd_2963_; lean_object* v_key_2964_; 
v___x_2962_ = lean_array_get_borrowed(v___x_2951_, v_g_2952_, v___x_2950_);
v_snd_2963_ = lean_ctor_get(v___x_2962_, 1);
v_key_2964_ = lean_ctor_get(v_snd_2963_, 0);
lean_inc(v_key_2964_);
v___y_2956_ = v_key_2964_;
goto v___jp_2955_;
}
else
{
lean_object* v___x_2965_; lean_object* v_fst_2966_; lean_object* v_snd_2967_; lean_object* v___x_2969_; uint8_t v_isShared_2970_; uint8_t v_isSharedCheck_2976_; 
v___x_2965_ = lean_array_get(v___x_2951_, v_g_2952_, v___x_2950_);
v_fst_2966_ = lean_ctor_get(v___x_2965_, 0);
v_snd_2967_ = lean_ctor_get(v___x_2965_, 1);
v_isSharedCheck_2976_ = !lean_is_exclusive(v___x_2965_);
if (v_isSharedCheck_2976_ == 0)
{
v___x_2969_ = v___x_2965_;
v_isShared_2970_ = v_isSharedCheck_2976_;
goto v_resetjp_2968_;
}
else
{
lean_inc(v_snd_2967_);
lean_inc(v_fst_2966_);
lean_dec(v___x_2965_);
v___x_2969_ = lean_box(0);
v_isShared_2970_ = v_isSharedCheck_2976_;
goto v_resetjp_2968_;
}
v_resetjp_2968_:
{
lean_object* v___x_2972_; 
if (v_isShared_2970_ == 0)
{
v___x_2972_ = v___x_2969_;
goto v_reusejp_2971_;
}
else
{
lean_object* v_reuseFailAlloc_2975_; 
v_reuseFailAlloc_2975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2975_, 0, v_fst_2966_);
lean_ctor_set(v_reuseFailAlloc_2975_, 1, v_snd_2967_);
v___x_2972_ = v_reuseFailAlloc_2975_;
goto v_reusejp_2971_;
}
v_reusejp_2971_:
{
lean_object* v___x_2973_; 
v___x_2973_ = lean_array_push(v_s_2947_, v___x_2972_);
v_k_2946_ = v___x_2954_;
v_s_2947_ = v___x_2973_;
goto _start;
}
}
}
v___jp_2955_:
{
lean_object* v___x_2957_; lean_object* v___x_2958_; 
lean_inc(v_g_2952_);
lean_inc_ref(v_resolve_2944_);
v___x_2957_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2944_, v___y_2956_, v_g_2952_);
v___x_2958_ = lean_array_push(v_s_2947_, v___x_2957_);
v_k_2946_ = v___x_2954_;
v_s_2947_ = v___x_2958_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_2977_, lean_object* v_cands_2978_, lean_object* v_sorted_2979_, lean_object* v_idx_2980_, lean_object* v_s_2981_){
_start:
{
lean_object* v___x_2982_; uint8_t v___x_2983_; 
v___x_2982_ = lean_array_get_size(v_sorted_2979_);
v___x_2983_ = lean_nat_dec_lt(v_idx_2980_, v___x_2982_);
if (v___x_2983_ == 0)
{
lean_dec(v_idx_2980_);
lean_dec_ref(v_resolve_2977_);
return v_s_2981_;
}
else
{
lean_object* v___x_2984_; uint64_t v_hash_2985_; lean_object* v_idx_2986_; lean_object* v_c_2987_; lean_object* v___x_2988_; lean_object* v_idx_2989_; uint8_t v___x_2990_; 
v___x_2984_ = lean_array_fget_borrowed(v_sorted_2979_, v_idx_2980_);
v_hash_2985_ = lean_ctor_get_uint64(v___x_2984_, sizeof(void*)*2);
v_idx_2986_ = lean_ctor_get(v___x_2984_, 0);
v_c_2987_ = lean_ctor_get(v___x_2984_, 1);
v___x_2988_ = lean_unsigned_to_nat(1u);
v_idx_2989_ = lean_nat_add(v_idx_2980_, v___x_2988_);
lean_dec(v_idx_2980_);
v___x_2990_ = lean_nat_dec_lt(v_idx_2989_, v___x_2982_);
if (v___x_2990_ == 0)
{
lean_object* v___x_2991_; 
lean_inc_ref(v_c_2987_);
lean_inc(v_idx_2986_);
v___x_2991_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2981_, v_idx_2986_, v_c_2987_);
v_idx_2980_ = v_idx_2989_;
v_s_2981_ = v___x_2991_;
goto _start;
}
else
{
lean_object* v___x_2993_; uint64_t v_hash_2994_; uint8_t v___x_2995_; 
v___x_2993_ = lean_array_fget_borrowed(v_sorted_2979_, v_idx_2989_);
v_hash_2994_ = lean_ctor_get_uint64(v___x_2993_, sizeof(void*)*2);
v___x_2995_ = lean_uint64_dec_eq(v_hash_2994_, v_hash_2985_);
if (v___x_2995_ == 0)
{
lean_object* v___x_2996_; 
lean_inc_ref(v_c_2987_);
lean_inc(v_idx_2986_);
v___x_2996_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2981_, v_idx_2986_, v_c_2987_);
v_idx_2980_ = v_idx_2989_;
v_s_2981_ = v___x_2996_;
goto _start;
}
else
{
lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v_val_3002_; lean_object* v_fst_3003_; lean_object* v_snd_3004_; lean_object* v___x_3005_; lean_object* v___x_3006_; 
lean_inc_ref(v_c_2987_);
lean_inc(v_idx_2986_);
v___x_2998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2998_, 0, v_idx_2986_);
lean_ctor_set(v___x_2998_, 1, v_c_2987_);
v___x_2999_ = lean_mk_empty_array_with_capacity(v___x_2988_);
lean_inc_ref(v___x_2999_);
v___x_3000_ = lean_array_push(v___x_2999_, v___x_2998_);
v___x_3001_ = lean_array_push(v___x_2999_, v___x_3000_);
v_val_3002_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2979_, v_hash_2985_, v_idx_2989_, v___x_3001_);
v_fst_3003_ = lean_ctor_get(v_val_3002_, 0);
lean_inc(v_fst_3003_);
v_snd_3004_ = lean_ctor_get(v_val_3002_, 1);
lean_inc(v_snd_3004_);
lean_dec_ref(v_val_3002_);
v___x_3005_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_2977_);
v___x_3006_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2977_, v_fst_3003_, v___x_3005_, v_s_2981_);
lean_dec(v_fst_3003_);
v_idx_2980_ = v_snd_3004_;
v_s_2981_ = v___x_3006_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_3008_, lean_object* v_cands_3009_){
_start:
{
lean_object* v___x_3010_; lean_object* v___x_3011_; size_t v_sz_3012_; size_t v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___y_3019_; lean_object* v___y_3020_; uint8_t v___x_3023_; 
v___x_3010_ = lean_unsigned_to_nat(0u);
v___x_3011_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_3012_ = lean_array_size(v_cands_3009_);
v___x_3013_ = ((size_t)0ULL);
v___x_3014_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_3009_, v_sz_3012_, v___x_3013_, v___x_3010_);
v___x_3015_ = lean_mk_empty_array_with_capacity(v___x_3014_);
lean_dec(v___x_3014_);
v___x_3016_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_3009_, v_cands_3009_, v_sz_3012_, v___x_3013_, v___x_3015_);
v___x_3017_ = lean_array_get_size(v___x_3016_);
v___x_3023_ = lean_nat_dec_eq(v___x_3017_, v___x_3010_);
if (v___x_3023_ == 0)
{
lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___y_3027_; uint8_t v___x_3029_; 
v___x_3024_ = lean_unsigned_to_nat(1u);
v___x_3025_ = lean_nat_sub(v___x_3017_, v___x_3024_);
v___x_3029_ = lean_nat_dec_le(v___x_3010_, v___x_3025_);
if (v___x_3029_ == 0)
{
lean_inc(v___x_3025_);
v___y_3027_ = v___x_3025_;
goto v___jp_3026_;
}
else
{
v___y_3027_ = v___x_3010_;
goto v___jp_3026_;
}
v___jp_3026_:
{
uint8_t v___x_3028_; 
v___x_3028_ = lean_nat_dec_le(v___y_3027_, v___x_3025_);
if (v___x_3028_ == 0)
{
lean_dec(v___x_3025_);
lean_inc(v___y_3027_);
v___y_3019_ = v___y_3027_;
v___y_3020_ = v___y_3027_;
goto v___jp_3018_;
}
else
{
v___y_3019_ = v___y_3027_;
v___y_3020_ = v___x_3025_;
goto v___jp_3018_;
}
}
}
else
{
lean_object* v___x_3030_; 
v___x_3030_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3008_, v_cands_3009_, v___x_3016_, v___x_3010_, v___x_3011_);
lean_dec_ref(v___x_3016_);
return v___x_3030_;
}
v___jp_3018_:
{
lean_object* v___x_3021_; lean_object* v___x_3022_; 
v___x_3021_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___x_3017_, v___x_3016_, v___y_3019_, v___y_3020_);
lean_dec(v___y_3020_);
v___x_3022_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3008_, v_cands_3009_, v___x_3021_, v___x_3010_, v___x_3011_);
lean_dec_ref(v___x_3021_);
return v___x_3022_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_3031_, lean_object* v_cands_3032_, lean_object* v_x_3033_){
_start:
{
lean_object* v___x_3034_; 
v___x_3034_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3031_, v_cands_3032_);
return v___x_3034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_3035_, lean_object* v_cands_3036_){
_start:
{
lean_object* v_res_3037_; 
v_res_3037_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3035_, v_cands_3036_);
lean_dec_ref(v_cands_3036_);
return v_res_3037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_3038_, lean_object* v_cands_3039_, lean_object* v_sorted_3040_, lean_object* v_idx_3041_, lean_object* v_s_3042_){
_start:
{
lean_object* v_res_3043_; 
v_res_3043_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3038_, v_cands_3039_, v_sorted_3040_, v_idx_3041_, v_s_3042_);
lean_dec_ref(v_sorted_3040_);
lean_dec_ref(v_cands_3039_);
return v_res_3043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_3044_, lean_object* v_groups_3045_, lean_object* v_k_3046_, lean_object* v_s_3047_){
_start:
{
lean_object* v_res_3048_; 
v_res_3048_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3044_, v_groups_3045_, v_k_3046_, v_s_3047_);
lean_dec_ref(v_groups_3045_);
return v_res_3048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_3049_, lean_object* v_resolve_3050_, lean_object* v_cands_3051_){
_start:
{
lean_object* v___x_3052_; 
v___x_3052_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3050_, v_cands_3051_);
return v___x_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_3053_, lean_object* v_resolve_3054_, lean_object* v_cands_3055_){
_start:
{
lean_object* v_res_3056_; 
v_res_3056_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_3053_, v_resolve_3054_, v_cands_3055_);
lean_dec_ref(v_cands_3055_);
return v_res_3056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_3057_, lean_object* v_resolve_3058_, lean_object* v_key_3059_, lean_object* v_cands_3060_){
_start:
{
lean_object* v___x_3061_; 
v___x_3061_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3058_, v_key_3059_, v_cands_3060_);
return v___x_3061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_3062_, lean_object* v_resolve_3063_, lean_object* v_cands_3064_, lean_object* v_sorted_3065_, lean_object* v_idx_3066_, lean_object* v_s_3067_){
_start:
{
lean_object* v___x_3068_; 
v___x_3068_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3063_, v_cands_3064_, v_sorted_3065_, v_idx_3066_, v_s_3067_);
return v___x_3068_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_3069_, lean_object* v_resolve_3070_, lean_object* v_cands_3071_, lean_object* v_sorted_3072_, lean_object* v_idx_3073_, lean_object* v_s_3074_){
_start:
{
lean_object* v_res_3075_; 
v_res_3075_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_3069_, v_resolve_3070_, v_cands_3071_, v_sorted_3072_, v_idx_3073_, v_s_3074_);
lean_dec_ref(v_sorted_3072_);
lean_dec_ref(v_cands_3071_);
return v_res_3075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_3076_, lean_object* v_resolve_3077_, lean_object* v_cands_3078_, lean_object* v_groups_3079_, lean_object* v_hgroups_3080_, lean_object* v_k_3081_, lean_object* v_s_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3077_, v_groups_3079_, v_k_3081_, v_s_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3084_, lean_object* v_resolve_3085_, lean_object* v_cands_3086_, lean_object* v_groups_3087_, lean_object* v_hgroups_3088_, lean_object* v_k_3089_, lean_object* v_s_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_3084_, v_resolve_3085_, v_cands_3086_, v_groups_3087_, v_hgroups_3088_, v_k_3089_, v_s_3090_);
lean_dec_ref(v_groups_3087_);
lean_dec_ref(v_cands_3086_);
return v_res_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_3092_, lean_object* v_resolve_3093_){
_start:
{
lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3094_ = lean_box(0);
v___x_3095_ = lean_box(0);
v___x_3096_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3093_, v___x_3095_, v_trees_3092_);
v___x_3097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3094_);
lean_ctor_set(v___x_3097_, 1, v___x_3096_);
return v___x_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_3098_, lean_object* v_trees_3099_, lean_object* v_resolve_3100_){
_start:
{
lean_object* v___x_3101_; 
v___x_3101_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_3099_, v_resolve_3100_);
return v___x_3101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_3103_, lean_object* v_f_3104_, lean_object* v_a_3105_){
_start:
{
switch(lean_obj_tag(v_a_3105_))
{
case 0:
{
lean_dec_ref(v_f_3104_);
return v_a_3105_;
}
case 1:
{
lean_object* v_key_3106_; lean_object* v_entry_x3f_3107_; lean_object* v_children_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; 
v_key_3106_ = lean_ctor_get(v_a_3105_, 0);
v_entry_x3f_3107_ = lean_ctor_get(v_a_3105_, 1);
v_children_3108_ = lean_ctor_get(v_a_3105_, 2);
v___x_3109_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_3110_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_3111_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_3109_, v_children_3108_, v___x_3110_, v_n_3103_);
if (lean_obj_tag(v___x_3111_) == 0)
{
lean_dec_ref(v_f_3104_);
return v_a_3105_;
}
else
{
lean_object* v_val_3112_; lean_object* v___x_3113_; uint8_t v___x_3114_; 
v_val_3112_ = lean_ctor_get(v___x_3111_, 0);
lean_inc(v_val_3112_);
lean_dec_ref_known(v___x_3111_, 1);
v___x_3113_ = lean_array_get_size(v_children_3108_);
v___x_3114_ = lean_nat_dec_lt(v_val_3112_, v___x_3113_);
if (v___x_3114_ == 0)
{
lean_dec(v_val_3112_);
lean_dec_ref(v_f_3104_);
return v_a_3105_;
}
else
{
lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3126_; 
lean_inc_ref(v_children_3108_);
lean_inc(v_entry_x3f_3107_);
lean_inc(v_key_3106_);
v_isSharedCheck_3126_ = !lean_is_exclusive(v_a_3105_);
if (v_isSharedCheck_3126_ == 0)
{
lean_object* v_unused_3127_; lean_object* v_unused_3128_; lean_object* v_unused_3129_; 
v_unused_3127_ = lean_ctor_get(v_a_3105_, 2);
lean_dec(v_unused_3127_);
v_unused_3128_ = lean_ctor_get(v_a_3105_, 1);
lean_dec(v_unused_3128_);
v_unused_3129_ = lean_ctor_get(v_a_3105_, 0);
lean_dec(v_unused_3129_);
v___x_3116_ = v_a_3105_;
v_isShared_3117_ = v_isSharedCheck_3126_;
goto v_resetjp_3115_;
}
else
{
lean_dec(v_a_3105_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3126_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v_v_3118_; lean_object* v___x_3119_; lean_object* v_xs_x27_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3124_; 
v_v_3118_ = lean_array_fget(v_children_3108_, v_val_3112_);
v___x_3119_ = lean_box(0);
v_xs_x27_3120_ = lean_array_fset(v_children_3108_, v_val_3112_, v___x_3119_);
v___x_3121_ = lean_apply_1(v_f_3104_, v_v_3118_);
v___x_3122_ = lean_array_fset(v_xs_x27_3120_, v_val_3112_, v___x_3121_);
lean_dec(v_val_3112_);
if (v_isShared_3117_ == 0)
{
lean_ctor_set(v___x_3116_, 2, v___x_3122_);
v___x_3124_ = v___x_3116_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3125_; 
v_reuseFailAlloc_3125_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3125_, 0, v_key_3106_);
lean_ctor_set(v_reuseFailAlloc_3125_, 1, v_entry_x3f_3107_);
lean_ctor_set(v_reuseFailAlloc_3125_, 2, v___x_3122_);
v___x_3124_ = v_reuseFailAlloc_3125_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
return v___x_3124_;
}
}
}
}
}
default: 
{
lean_object* v_key_3130_; lean_object* v_entry_x3f_3131_; lean_object* v_children_3132_; lean_object* v___x_3134_; uint8_t v_isShared_3135_; uint8_t v_isSharedCheck_3141_; 
v_key_3130_ = lean_ctor_get(v_a_3105_, 0);
v_entry_x3f_3131_ = lean_ctor_get(v_a_3105_, 1);
v_children_3132_ = lean_ctor_get(v_a_3105_, 2);
v_isSharedCheck_3141_ = !lean_is_exclusive(v_a_3105_);
if (v_isSharedCheck_3141_ == 0)
{
v___x_3134_ = v_a_3105_;
v_isShared_3135_ = v_isSharedCheck_3141_;
goto v_resetjp_3133_;
}
else
{
lean_inc(v_children_3132_);
lean_inc(v_entry_x3f_3131_);
lean_inc(v_key_3130_);
lean_dec(v_a_3105_);
v___x_3134_ = lean_box(0);
v_isShared_3135_ = v_isSharedCheck_3141_;
goto v_resetjp_3133_;
}
v_resetjp_3133_:
{
lean_object* v___x_3136_; lean_object* v___x_3138_; 
v___x_3136_ = lean_thunk_get_own(v_children_3132_);
lean_dec_ref(v_children_3132_);
if (v_isShared_3135_ == 0)
{
lean_ctor_set_tag(v___x_3134_, 1);
lean_ctor_set(v___x_3134_, 2, v___x_3136_);
v___x_3138_ = v___x_3134_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_key_3130_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v_entry_x3f_3131_);
lean_ctor_set(v_reuseFailAlloc_3140_, 2, v___x_3136_);
v___x_3138_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
v_a_3105_ = v___x_3138_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_3142_, lean_object* v_f_3143_, lean_object* v_a_3144_){
_start:
{
lean_object* v_res_3145_; 
v_res_3145_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3142_, v_f_3143_, v_a_3144_);
lean_dec(v_n_3142_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_3146_, lean_object* v_n_3147_, lean_object* v_f_3148_, lean_object* v_a_3149_){
_start:
{
lean_object* v___x_3150_; 
v___x_3150_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3147_, v_f_3148_, v_a_3149_);
return v___x_3150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_3151_, lean_object* v_n_3152_, lean_object* v_f_3153_, lean_object* v_a_3154_){
_start:
{
lean_object* v_res_3155_; 
v_res_3155_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_3151_, v_n_3152_, v_f_3153_, v_a_3154_);
lean_dec(v_n_3152_);
return v_res_3155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_3156_, lean_object* v_n_3157_, lean_object* v_f_3158_){
_start:
{
if (lean_obj_tag(v_n_3157_) == 0)
{
lean_object* v___x_3159_; 
v___x_3159_ = lean_apply_1(v_f_3158_, v_t_3156_);
return v___x_3159_;
}
else
{
lean_object* v_pre_3160_; lean_object* v___x_3161_; 
v_pre_3160_ = lean_ctor_get(v_n_3157_, 0);
lean_inc(v_pre_3160_);
v___x_3161_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_3161_, 0, lean_box(0));
lean_closure_set(v___x_3161_, 1, v_n_3157_);
lean_closure_set(v___x_3161_, 2, v_f_3158_);
v_n_3157_ = v_pre_3160_;
v_f_3158_ = v___x_3161_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_3163_, lean_object* v_t_3164_, lean_object* v_n_3165_, lean_object* v_f_3166_){
_start:
{
lean_object* v___x_3167_; 
v___x_3167_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_3164_, v_n_3165_, v_f_3166_);
return v___x_3167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_3168_, lean_object* v_____x_3169_){
_start:
{
lean_object* v___x_3170_; lean_object* v___x_3171_; 
v___x_3170_ = lean_box(0);
v___x_3171_ = lean_apply_2(v___f_3168_, v___x_3170_, v_____x_3169_);
return v___x_3171_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3172_, lean_object* v_children_3173_, lean_object* v_inst_3174_, lean_object* v___f_3175_, lean_object* v_____r_3176_, lean_object* v_s_3177_){
_start:
{
lean_object* v_toPure_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; uint8_t v___x_3182_; 
v_toPure_3178_ = lean_ctor_get(v_toApplicative_3172_, 1);
lean_inc(v_toPure_3178_);
lean_dec_ref(v_toApplicative_3172_);
v___x_3179_ = lean_thunk_get_own(v_children_3173_);
v___x_3180_ = lean_unsigned_to_nat(0u);
v___x_3181_ = lean_array_get_size(v___x_3179_);
v___x_3182_ = lean_nat_dec_lt(v___x_3180_, v___x_3181_);
if (v___x_3182_ == 0)
{
lean_object* v___x_3183_; 
lean_dec(v___x_3179_);
lean_dec(v___f_3175_);
lean_dec_ref(v_inst_3174_);
v___x_3183_ = lean_apply_2(v_toPure_3178_, lean_box(0), v_s_3177_);
return v___x_3183_;
}
else
{
size_t v___x_3184_; size_t v___x_3185_; lean_object* v___x_3186_; 
lean_dec(v_toPure_3178_);
v___x_3184_ = ((size_t)0ULL);
v___x_3185_ = lean_usize_of_nat(v___x_3181_);
v___x_3186_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3174_, v___f_3175_, v___x_3179_, v___x_3184_, v___x_3185_, v_s_3177_);
return v___x_3186_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3187_, lean_object* v_children_3188_, lean_object* v_inst_3189_, lean_object* v___f_3190_, lean_object* v_____r_3191_, lean_object* v_s_3192_){
_start:
{
lean_object* v_res_3193_; 
v_res_3193_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3187_, v_children_3188_, v_inst_3189_, v___f_3190_, v_____r_3191_, v_s_3192_);
lean_dec_ref(v_children_3188_);
return v_res_3193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3194_, lean_object* v_children_3195_, lean_object* v_inst_3196_, lean_object* v___f_3197_, lean_object* v_____r_3198_, lean_object* v_s_3199_){
_start:
{
lean_object* v_toPure_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; uint8_t v___x_3203_; 
v_toPure_3200_ = lean_ctor_get(v_toApplicative_3194_, 1);
lean_inc(v_toPure_3200_);
lean_dec_ref(v_toApplicative_3194_);
v___x_3201_ = lean_unsigned_to_nat(0u);
v___x_3202_ = lean_array_get_size(v_children_3195_);
v___x_3203_ = lean_nat_dec_lt(v___x_3201_, v___x_3202_);
if (v___x_3203_ == 0)
{
lean_object* v___x_3204_; 
lean_dec(v___f_3197_);
lean_dec_ref(v_inst_3196_);
lean_dec_ref(v_children_3195_);
v___x_3204_ = lean_apply_2(v_toPure_3200_, lean_box(0), v_s_3199_);
return v___x_3204_;
}
else
{
size_t v___x_3205_; size_t v___x_3206_; lean_object* v___x_3207_; 
lean_dec(v_toPure_3200_);
v___x_3205_ = ((size_t)0ULL);
v___x_3206_ = lean_usize_of_nat(v___x_3202_);
v___x_3207_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3196_, v___f_3197_, v_children_3195_, v___x_3205_, v___x_3206_, v_s_3199_);
return v___x_3207_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3208_, lean_object* v_t_3209_, lean_object* v_f_3210_, lean_object* v_init_3211_){
_start:
{
switch(lean_obj_tag(v_t_3209_))
{
case 0:
{
lean_object* v_tree_3212_; lean_object* v___x_3213_; 
v_tree_3212_ = lean_ctor_get(v_t_3209_, 1);
lean_inc_ref(v_tree_3212_);
lean_dec_ref_known(v_t_3209_, 2);
v___x_3213_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3208_, v_tree_3212_, v_f_3210_, v_init_3211_);
return v___x_3213_;
}
case 1:
{
lean_object* v_toApplicative_3214_; lean_object* v_toBind_3215_; lean_object* v_key_3216_; lean_object* v_entry_x3f_3217_; lean_object* v_children_3218_; lean_object* v___f_3219_; lean_object* v___f_3220_; 
v_toApplicative_3214_ = lean_ctor_get(v_inst_3208_, 0);
lean_inc_ref_n(v_toApplicative_3214_, 2);
v_toBind_3215_ = lean_ctor_get(v_inst_3208_, 1);
v_key_3216_ = lean_ctor_get(v_t_3209_, 0);
lean_inc(v_key_3216_);
v_entry_x3f_3217_ = lean_ctor_get(v_t_3209_, 1);
lean_inc(v_entry_x3f_3217_);
v_children_3218_ = lean_ctor_get(v_t_3209_, 2);
lean_inc_ref_n(v_children_3218_, 2);
lean_dec_ref_known(v_t_3209_, 3);
lean_inc(v_f_3210_);
lean_inc_ref_n(v_inst_3208_, 2);
v___f_3219_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3219_, 0, v_inst_3208_);
lean_closure_set(v___f_3219_, 1, v_f_3210_);
lean_inc_ref(v___f_3219_);
v___f_3220_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3220_, 0, v_toApplicative_3214_);
lean_closure_set(v___f_3220_, 1, v_children_3218_);
lean_closure_set(v___f_3220_, 2, v_inst_3208_);
lean_closure_set(v___f_3220_, 3, v___f_3219_);
if (lean_obj_tag(v_entry_x3f_3217_) == 1)
{
lean_object* v_val_3221_; lean_object* v_fst_3222_; lean_object* v___f_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
lean_inc(v_toBind_3215_);
lean_dec_ref(v___f_3219_);
lean_dec_ref(v_children_3218_);
lean_dec_ref(v_toApplicative_3214_);
lean_dec_ref(v_inst_3208_);
v_val_3221_ = lean_ctor_get(v_entry_x3f_3217_, 0);
lean_inc(v_val_3221_);
lean_dec_ref_known(v_entry_x3f_3217_, 1);
v_fst_3222_ = lean_ctor_get(v_val_3221_, 0);
lean_inc(v_fst_3222_);
lean_dec(v_val_3221_);
v___f_3223_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3223_, 0, v___f_3220_);
v___x_3224_ = lean_apply_3(v_f_3210_, v_init_3211_, v_key_3216_, v_fst_3222_);
v___x_3225_ = lean_apply_4(v_toBind_3215_, lean_box(0), lean_box(0), v___x_3224_, v___f_3223_);
return v___x_3225_;
}
else
{
lean_object* v___x_3226_; lean_object* v___x_3227_; 
lean_dec_ref(v___f_3220_);
lean_dec(v_entry_x3f_3217_);
lean_dec(v_key_3216_);
lean_dec(v_f_3210_);
v___x_3226_ = lean_box(0);
v___x_3227_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3214_, v_children_3218_, v_inst_3208_, v___f_3219_, v___x_3226_, v_init_3211_);
return v___x_3227_;
}
}
default: 
{
lean_object* v_toApplicative_3228_; lean_object* v_toBind_3229_; lean_object* v_key_3230_; lean_object* v_entry_x3f_3231_; lean_object* v_children_3232_; lean_object* v___f_3233_; lean_object* v___f_3234_; 
v_toApplicative_3228_ = lean_ctor_get(v_inst_3208_, 0);
lean_inc_ref_n(v_toApplicative_3228_, 2);
v_toBind_3229_ = lean_ctor_get(v_inst_3208_, 1);
v_key_3230_ = lean_ctor_get(v_t_3209_, 0);
lean_inc(v_key_3230_);
v_entry_x3f_3231_ = lean_ctor_get(v_t_3209_, 1);
lean_inc(v_entry_x3f_3231_);
v_children_3232_ = lean_ctor_get(v_t_3209_, 2);
lean_inc_ref_n(v_children_3232_, 2);
lean_dec_ref_known(v_t_3209_, 3);
lean_inc(v_f_3210_);
lean_inc_ref_n(v_inst_3208_, 2);
v___f_3233_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3233_, 0, v_inst_3208_);
lean_closure_set(v___f_3233_, 1, v_f_3210_);
lean_inc_ref(v___f_3233_);
v___f_3234_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3234_, 0, v_toApplicative_3228_);
lean_closure_set(v___f_3234_, 1, v_children_3232_);
lean_closure_set(v___f_3234_, 2, v_inst_3208_);
lean_closure_set(v___f_3234_, 3, v___f_3233_);
if (lean_obj_tag(v_entry_x3f_3231_) == 1)
{
lean_object* v_val_3235_; lean_object* v_fst_3236_; lean_object* v___f_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; 
lean_inc(v_toBind_3229_);
lean_dec_ref(v___f_3233_);
lean_dec_ref(v_children_3232_);
lean_dec_ref(v_toApplicative_3228_);
lean_dec_ref(v_inst_3208_);
v_val_3235_ = lean_ctor_get(v_entry_x3f_3231_, 0);
lean_inc(v_val_3235_);
lean_dec_ref_known(v_entry_x3f_3231_, 1);
v_fst_3236_ = lean_ctor_get(v_val_3235_, 0);
lean_inc(v_fst_3236_);
lean_dec(v_val_3235_);
v___f_3237_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3237_, 0, v___f_3234_);
v___x_3238_ = lean_apply_3(v_f_3210_, v_init_3211_, v_key_3230_, v_fst_3236_);
v___x_3239_ = lean_apply_4(v_toBind_3229_, lean_box(0), lean_box(0), v___x_3238_, v___f_3237_);
return v___x_3239_;
}
else
{
lean_object* v___x_3240_; lean_object* v___x_3241_; 
lean_dec_ref(v___f_3234_);
lean_dec(v_entry_x3f_3231_);
lean_dec(v_key_3230_);
lean_dec(v_f_3210_);
v___x_3240_ = lean_box(0);
v___x_3241_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3228_, v_children_3232_, v_inst_3208_, v___f_3233_, v___x_3240_, v_init_3211_);
lean_dec_ref(v_children_3232_);
return v___x_3241_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3242_, lean_object* v_f_3243_, lean_object* v_s_3244_, lean_object* v_c_3245_){
_start:
{
lean_object* v___x_3246_; 
v___x_3246_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3242_, v_c_3245_, v_f_3243_, v_s_3244_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3247_, lean_object* v_00_u03b1_3248_, lean_object* v_00_u03c3_3249_, lean_object* v_inst_3250_, lean_object* v_t_3251_, lean_object* v_f_3252_, lean_object* v_init_3253_){
_start:
{
lean_object* v___x_3254_; 
v___x_3254_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3250_, v_t_3251_, v_f_3252_, v_init_3253_);
return v___x_3254_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3255_, lean_object* v_f_3256_, lean_object* v_s_3257_, lean_object* v_n_3258_, lean_object* v_v_3259_){
_start:
{
lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3260_, 0, v_v_3259_);
lean_ctor_set(v___x_3260_, 1, v_modIdx_3255_);
v___x_3261_ = lean_apply_3(v_f_3256_, v_s_3257_, v_n_3258_, v___x_3260_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3262_, lean_object* v_t_3263_, lean_object* v_f_3264_, lean_object* v_init_3265_){
_start:
{
switch(lean_obj_tag(v_t_3263_))
{
case 0:
{
lean_object* v_modIdx_3266_; lean_object* v_tree_3267_; lean_object* v___f_3268_; lean_object* v___x_3269_; 
v_modIdx_3266_ = lean_ctor_get(v_t_3263_, 0);
lean_inc(v_modIdx_3266_);
v_tree_3267_ = lean_ctor_get(v_t_3263_, 1);
lean_inc_ref(v_tree_3267_);
lean_dec_ref_known(v_t_3263_, 2);
v___f_3268_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3268_, 0, v_modIdx_3266_);
lean_closure_set(v___f_3268_, 1, v_f_3264_);
v___x_3269_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3262_, v_tree_3267_, v___f_3268_, v_init_3265_);
return v___x_3269_;
}
case 1:
{
lean_object* v_toApplicative_3270_; lean_object* v_toBind_3271_; lean_object* v_key_3272_; lean_object* v_entry_x3f_3273_; lean_object* v_children_3274_; lean_object* v___f_3275_; lean_object* v___f_3276_; 
v_toApplicative_3270_ = lean_ctor_get(v_inst_3262_, 0);
lean_inc_ref_n(v_toApplicative_3270_, 2);
v_toBind_3271_ = lean_ctor_get(v_inst_3262_, 1);
v_key_3272_ = lean_ctor_get(v_t_3263_, 0);
lean_inc(v_key_3272_);
v_entry_x3f_3273_ = lean_ctor_get(v_t_3263_, 1);
lean_inc(v_entry_x3f_3273_);
v_children_3274_ = lean_ctor_get(v_t_3263_, 2);
lean_inc_ref_n(v_children_3274_, 2);
lean_dec_ref_known(v_t_3263_, 3);
lean_inc(v_f_3264_);
lean_inc_ref_n(v_inst_3262_, 2);
v___f_3275_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3275_, 0, v_inst_3262_);
lean_closure_set(v___f_3275_, 1, v_f_3264_);
lean_inc_ref(v___f_3275_);
v___f_3276_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3276_, 0, v_toApplicative_3270_);
lean_closure_set(v___f_3276_, 1, v_children_3274_);
lean_closure_set(v___f_3276_, 2, v_inst_3262_);
lean_closure_set(v___f_3276_, 3, v___f_3275_);
if (lean_obj_tag(v_entry_x3f_3273_) == 1)
{
lean_object* v_val_3277_; lean_object* v___f_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; 
lean_inc(v_toBind_3271_);
lean_dec_ref(v___f_3275_);
lean_dec_ref(v_children_3274_);
lean_dec_ref(v_toApplicative_3270_);
lean_dec_ref(v_inst_3262_);
v_val_3277_ = lean_ctor_get(v_entry_x3f_3273_, 0);
lean_inc(v_val_3277_);
lean_dec_ref_known(v_entry_x3f_3273_, 1);
v___f_3278_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3278_, 0, v___f_3276_);
v___x_3279_ = lean_apply_3(v_f_3264_, v_init_3265_, v_key_3272_, v_val_3277_);
v___x_3280_ = lean_apply_4(v_toBind_3271_, lean_box(0), lean_box(0), v___x_3279_, v___f_3278_);
return v___x_3280_;
}
else
{
lean_object* v___x_3281_; lean_object* v___x_3282_; 
lean_dec_ref(v___f_3276_);
lean_dec(v_entry_x3f_3273_);
lean_dec(v_key_3272_);
lean_dec(v_f_3264_);
v___x_3281_ = lean_box(0);
v___x_3282_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3270_, v_children_3274_, v_inst_3262_, v___f_3275_, v___x_3281_, v_init_3265_);
return v___x_3282_;
}
}
default: 
{
lean_object* v_toApplicative_3283_; lean_object* v_toBind_3284_; lean_object* v_key_3285_; lean_object* v_entry_x3f_3286_; lean_object* v_children_3287_; lean_object* v___f_3288_; lean_object* v___f_3289_; 
v_toApplicative_3283_ = lean_ctor_get(v_inst_3262_, 0);
lean_inc_ref_n(v_toApplicative_3283_, 2);
v_toBind_3284_ = lean_ctor_get(v_inst_3262_, 1);
v_key_3285_ = lean_ctor_get(v_t_3263_, 0);
lean_inc(v_key_3285_);
v_entry_x3f_3286_ = lean_ctor_get(v_t_3263_, 1);
lean_inc(v_entry_x3f_3286_);
v_children_3287_ = lean_ctor_get(v_t_3263_, 2);
lean_inc_ref_n(v_children_3287_, 2);
lean_dec_ref_known(v_t_3263_, 3);
lean_inc(v_f_3264_);
lean_inc_ref_n(v_inst_3262_, 2);
v___f_3288_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3288_, 0, v_inst_3262_);
lean_closure_set(v___f_3288_, 1, v_f_3264_);
lean_inc_ref(v___f_3288_);
v___f_3289_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3289_, 0, v_toApplicative_3283_);
lean_closure_set(v___f_3289_, 1, v_children_3287_);
lean_closure_set(v___f_3289_, 2, v_inst_3262_);
lean_closure_set(v___f_3289_, 3, v___f_3288_);
if (lean_obj_tag(v_entry_x3f_3286_) == 1)
{
lean_object* v_val_3290_; lean_object* v___f_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; 
lean_inc(v_toBind_3284_);
lean_dec_ref(v___f_3288_);
lean_dec_ref(v_children_3287_);
lean_dec_ref(v_toApplicative_3283_);
lean_dec_ref(v_inst_3262_);
v_val_3290_ = lean_ctor_get(v_entry_x3f_3286_, 0);
lean_inc(v_val_3290_);
lean_dec_ref_known(v_entry_x3f_3286_, 1);
v___f_3291_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3291_, 0, v___f_3289_);
v___x_3292_ = lean_apply_3(v_f_3264_, v_init_3265_, v_key_3285_, v_val_3290_);
v___x_3293_ = lean_apply_4(v_toBind_3284_, lean_box(0), lean_box(0), v___x_3292_, v___f_3291_);
return v___x_3293_;
}
else
{
lean_object* v___x_3294_; lean_object* v___x_3295_; 
lean_dec_ref(v___f_3289_);
lean_dec(v_entry_x3f_3286_);
lean_dec(v_key_3285_);
lean_dec(v_f_3264_);
v___x_3294_ = lean_box(0);
v___x_3295_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3283_, v_children_3287_, v_inst_3262_, v___f_3288_, v___x_3294_, v_init_3265_);
lean_dec_ref(v_children_3287_);
return v___x_3295_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3296_, lean_object* v_f_3297_, lean_object* v_s_3298_, lean_object* v_c_3299_){
_start:
{
lean_object* v___x_3300_; 
v___x_3300_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3296_, v_c_3299_, v_f_3297_, v_s_3298_);
return v___x_3300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3301_, lean_object* v_00_u03b1_3302_, lean_object* v_00_u03c3_3303_, lean_object* v_inst_3304_, lean_object* v_t_3305_, lean_object* v_f_3306_, lean_object* v_init_3307_){
_start:
{
lean_object* v___x_3308_; 
v___x_3308_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3304_, v_t_3305_, v_f_3306_, v_init_3307_);
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3309_, lean_object* v_n_3310_, lean_object* v_f_3311_){
_start:
{
lean_object* v_tree_3312_; lean_object* v___x_3314_; uint8_t v_isShared_3315_; uint8_t v_isSharedCheck_3321_; 
v_tree_3312_ = lean_ctor_get(v_t_3309_, 1);
v_isSharedCheck_3321_ = !lean_is_exclusive(v_t_3309_);
if (v_isSharedCheck_3321_ == 0)
{
lean_object* v_unused_3322_; 
v_unused_3322_ = lean_ctor_get(v_t_3309_, 0);
lean_dec(v_unused_3322_);
v___x_3314_ = v_t_3309_;
v_isShared_3315_ = v_isSharedCheck_3321_;
goto v_resetjp_3313_;
}
else
{
lean_inc(v_tree_3312_);
lean_dec(v_t_3309_);
v___x_3314_ = lean_box(0);
v_isShared_3315_ = v_isSharedCheck_3321_;
goto v_resetjp_3313_;
}
v_resetjp_3313_:
{
lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3319_; 
v___x_3316_ = lean_box(0);
v___x_3317_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3312_, v_n_3310_, v_f_3311_);
if (v_isShared_3315_ == 0)
{
lean_ctor_set(v___x_3314_, 1, v___x_3317_);
lean_ctor_set(v___x_3314_, 0, v___x_3316_);
v___x_3319_ = v___x_3314_;
goto v_reusejp_3318_;
}
else
{
lean_object* v_reuseFailAlloc_3320_; 
v_reuseFailAlloc_3320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3320_, 0, v___x_3316_);
lean_ctor_set(v_reuseFailAlloc_3320_, 1, v___x_3317_);
v___x_3319_ = v_reuseFailAlloc_3320_;
goto v_reusejp_3318_;
}
v_reusejp_3318_:
{
return v___x_3319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3323_, lean_object* v_t_3324_, lean_object* v_n_3325_, lean_object* v_f_3326_){
_start:
{
lean_object* v___x_3327_; 
v___x_3327_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3324_, v_n_3325_, v_f_3326_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3328_, lean_object* v_t_3329_, lean_object* v_f_3330_, lean_object* v_init_3331_){
_start:
{
lean_object* v_tree_3332_; lean_object* v___x_3333_; 
v_tree_3332_ = lean_ctor_get(v_t_3329_, 1);
lean_inc_ref(v_tree_3332_);
lean_dec_ref(v_t_3329_);
v___x_3333_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3328_, v_tree_3332_, v_f_3330_, v_init_3331_);
return v___x_3333_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3334_, lean_object* v_00_u03b1_3335_, lean_object* v_00_u03c3_3336_, lean_object* v_inst_3337_, lean_object* v_t_3338_, lean_object* v_f_3339_, lean_object* v_init_3340_){
_start:
{
lean_object* v___x_3341_; 
v___x_3341_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3337_, v_t_3338_, v_f_3339_, v_init_3340_);
return v___x_3341_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3342_, lean_object* v_f_3343_, lean_object* v_init_3344_){
_start:
{
switch(lean_obj_tag(v_t_3342_))
{
case 0:
{
lean_object* v_key_3345_; lean_object* v_val_3346_; lean_object* v___x_3347_; 
v_key_3345_ = lean_ctor_get(v_t_3342_, 0);
lean_inc(v_key_3345_);
v_val_3346_ = lean_ctor_get(v_t_3342_, 1);
lean_inc(v_val_3346_);
lean_dec_ref_known(v_t_3342_, 2);
v___x_3347_ = lean_apply_3(v_f_3343_, v_init_3344_, v_key_3345_, v_val_3346_);
return v___x_3347_;
}
case 1:
{
lean_object* v_children_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; uint8_t v___x_3351_; 
v_children_3348_ = lean_ctor_get(v_t_3342_, 1);
lean_inc_ref(v_children_3348_);
lean_dec_ref_known(v_t_3342_, 2);
v___x_3349_ = lean_unsigned_to_nat(0u);
v___x_3350_ = lean_array_get_size(v_children_3348_);
v___x_3351_ = lean_nat_dec_lt(v___x_3349_, v___x_3350_);
if (v___x_3351_ == 0)
{
lean_dec_ref(v_children_3348_);
lean_dec(v_f_3343_);
return v_init_3344_;
}
else
{
size_t v___x_3352_; size_t v___x_3353_; lean_object* v___x_3354_; 
v___x_3352_ = ((size_t)0ULL);
v___x_3353_ = lean_usize_of_nat(v___x_3350_);
v___x_3354_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3343_, v_children_3348_, v___x_3352_, v___x_3353_, v_init_3344_);
lean_dec_ref(v_children_3348_);
return v___x_3354_;
}
}
default: 
{
lean_object* v_key_3355_; lean_object* v_val_3356_; lean_object* v_children_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; uint8_t v___x_3361_; 
v_key_3355_ = lean_ctor_get(v_t_3342_, 0);
lean_inc(v_key_3355_);
v_val_3356_ = lean_ctor_get(v_t_3342_, 1);
lean_inc(v_val_3356_);
v_children_3357_ = lean_ctor_get(v_t_3342_, 2);
lean_inc_ref(v_children_3357_);
lean_dec_ref_known(v_t_3342_, 3);
lean_inc(v_f_3343_);
v___x_3358_ = lean_apply_3(v_f_3343_, v_init_3344_, v_key_3355_, v_val_3356_);
v___x_3359_ = lean_unsigned_to_nat(0u);
v___x_3360_ = lean_array_get_size(v_children_3357_);
v___x_3361_ = lean_nat_dec_lt(v___x_3359_, v___x_3360_);
if (v___x_3361_ == 0)
{
lean_dec_ref(v_children_3357_);
lean_dec(v_f_3343_);
return v___x_3358_;
}
else
{
size_t v___x_3362_; size_t v___x_3363_; lean_object* v___x_3364_; 
v___x_3362_ = ((size_t)0ULL);
v___x_3363_ = lean_usize_of_nat(v___x_3360_);
v___x_3364_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3343_, v_children_3357_, v___x_3362_, v___x_3363_, v___x_3358_);
lean_dec_ref(v_children_3357_);
return v___x_3364_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3365_, lean_object* v_as_3366_, size_t v_i_3367_, size_t v_stop_3368_, lean_object* v_b_3369_){
_start:
{
uint8_t v___x_3370_; 
v___x_3370_ = lean_usize_dec_eq(v_i_3367_, v_stop_3368_);
if (v___x_3370_ == 0)
{
lean_object* v___x_3371_; lean_object* v___x_3372_; size_t v___x_3373_; size_t v___x_3374_; 
v___x_3371_ = lean_array_uget_borrowed(v_as_3366_, v_i_3367_);
lean_inc(v_f_3365_);
lean_inc(v___x_3371_);
v___x_3372_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3371_, v_f_3365_, v_b_3369_);
v___x_3373_ = ((size_t)1ULL);
v___x_3374_ = lean_usize_add(v_i_3367_, v___x_3373_);
v_i_3367_ = v___x_3374_;
v_b_3369_ = v___x_3372_;
goto _start;
}
else
{
lean_dec(v_f_3365_);
return v_b_3369_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3376_, lean_object* v_as_3377_, lean_object* v_i_3378_, lean_object* v_stop_3379_, lean_object* v_b_3380_){
_start:
{
size_t v_i_boxed_3381_; size_t v_stop_boxed_3382_; lean_object* v_res_3383_; 
v_i_boxed_3381_ = lean_unbox_usize(v_i_3378_);
lean_dec(v_i_3378_);
v_stop_boxed_3382_ = lean_unbox_usize(v_stop_3379_);
lean_dec(v_stop_3379_);
v_res_3383_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3376_, v_as_3377_, v_i_boxed_3381_, v_stop_boxed_3382_, v_b_3380_);
lean_dec_ref(v_as_3377_);
return v_res_3383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3384_, lean_object* v_f_3385_, lean_object* v_init_3386_){
_start:
{
switch(lean_obj_tag(v_t_3384_))
{
case 0:
{
lean_object* v_tree_3387_; lean_object* v___x_3388_; 
v_tree_3387_ = lean_ctor_get(v_t_3384_, 1);
lean_inc_ref(v_tree_3387_);
lean_dec_ref_known(v_t_3384_, 2);
v___x_3388_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3387_, v_f_3385_, v_init_3386_);
return v___x_3388_;
}
case 1:
{
lean_object* v_key_3389_; lean_object* v_entry_x3f_3390_; lean_object* v_children_3391_; lean_object* v_s_3393_; 
v_key_3389_ = lean_ctor_get(v_t_3384_, 0);
lean_inc(v_key_3389_);
v_entry_x3f_3390_ = lean_ctor_get(v_t_3384_, 1);
lean_inc(v_entry_x3f_3390_);
v_children_3391_ = lean_ctor_get(v_t_3384_, 2);
lean_inc_ref(v_children_3391_);
lean_dec_ref_known(v_t_3384_, 3);
if (lean_obj_tag(v_entry_x3f_3390_) == 1)
{
lean_object* v_val_3400_; lean_object* v_fst_3401_; lean_object* v___x_3402_; 
v_val_3400_ = lean_ctor_get(v_entry_x3f_3390_, 0);
lean_inc(v_val_3400_);
lean_dec_ref_known(v_entry_x3f_3390_, 1);
v_fst_3401_ = lean_ctor_get(v_val_3400_, 0);
lean_inc(v_fst_3401_);
lean_dec(v_val_3400_);
lean_inc(v_f_3385_);
v___x_3402_ = lean_apply_3(v_f_3385_, v_init_3386_, v_key_3389_, v_fst_3401_);
v_s_3393_ = v___x_3402_;
goto v___jp_3392_;
}
else
{
lean_dec(v_entry_x3f_3390_);
lean_dec(v_key_3389_);
v_s_3393_ = v_init_3386_;
goto v___jp_3392_;
}
v___jp_3392_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; uint8_t v___x_3396_; 
v___x_3394_ = lean_unsigned_to_nat(0u);
v___x_3395_ = lean_array_get_size(v_children_3391_);
v___x_3396_ = lean_nat_dec_lt(v___x_3394_, v___x_3395_);
if (v___x_3396_ == 0)
{
lean_dec_ref(v_children_3391_);
lean_dec(v_f_3385_);
return v_s_3393_;
}
else
{
size_t v___x_3397_; size_t v___x_3398_; lean_object* v___x_3399_; 
v___x_3397_ = ((size_t)0ULL);
v___x_3398_ = lean_usize_of_nat(v___x_3395_);
v___x_3399_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3385_, v_children_3391_, v___x_3397_, v___x_3398_, v_s_3393_);
lean_dec_ref(v_children_3391_);
return v___x_3399_;
}
}
}
default: 
{
lean_object* v_key_3403_; lean_object* v_entry_x3f_3404_; lean_object* v_children_3405_; lean_object* v_s_3407_; 
v_key_3403_ = lean_ctor_get(v_t_3384_, 0);
lean_inc(v_key_3403_);
v_entry_x3f_3404_ = lean_ctor_get(v_t_3384_, 1);
lean_inc(v_entry_x3f_3404_);
v_children_3405_ = lean_ctor_get(v_t_3384_, 2);
lean_inc_ref(v_children_3405_);
lean_dec_ref_known(v_t_3384_, 3);
if (lean_obj_tag(v_entry_x3f_3404_) == 1)
{
lean_object* v_val_3415_; lean_object* v_fst_3416_; lean_object* v___x_3417_; 
v_val_3415_ = lean_ctor_get(v_entry_x3f_3404_, 0);
lean_inc(v_val_3415_);
lean_dec_ref_known(v_entry_x3f_3404_, 1);
v_fst_3416_ = lean_ctor_get(v_val_3415_, 0);
lean_inc(v_fst_3416_);
lean_dec(v_val_3415_);
lean_inc(v_f_3385_);
v___x_3417_ = lean_apply_3(v_f_3385_, v_init_3386_, v_key_3403_, v_fst_3416_);
v_s_3407_ = v___x_3417_;
goto v___jp_3406_;
}
else
{
lean_dec(v_entry_x3f_3404_);
lean_dec(v_key_3403_);
v_s_3407_ = v_init_3386_;
goto v___jp_3406_;
}
v___jp_3406_:
{
lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; uint8_t v___x_3411_; 
v___x_3408_ = lean_thunk_get_own(v_children_3405_);
lean_dec_ref(v_children_3405_);
v___x_3409_ = lean_unsigned_to_nat(0u);
v___x_3410_ = lean_array_get_size(v___x_3408_);
v___x_3411_ = lean_nat_dec_lt(v___x_3409_, v___x_3410_);
if (v___x_3411_ == 0)
{
lean_dec(v___x_3408_);
lean_dec(v_f_3385_);
return v_s_3407_;
}
else
{
size_t v___x_3412_; size_t v___x_3413_; lean_object* v___x_3414_; 
v___x_3412_ = ((size_t)0ULL);
v___x_3413_ = lean_usize_of_nat(v___x_3410_);
v___x_3414_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3385_, v___x_3408_, v___x_3412_, v___x_3413_, v_s_3407_);
lean_dec(v___x_3408_);
return v___x_3414_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3418_, lean_object* v_as_3419_, size_t v_i_3420_, size_t v_stop_3421_, lean_object* v_b_3422_){
_start:
{
uint8_t v___x_3423_; 
v___x_3423_ = lean_usize_dec_eq(v_i_3420_, v_stop_3421_);
if (v___x_3423_ == 0)
{
lean_object* v___x_3424_; lean_object* v___x_3425_; size_t v___x_3426_; size_t v___x_3427_; 
v___x_3424_ = lean_array_uget_borrowed(v_as_3419_, v_i_3420_);
lean_inc(v_f_3418_);
lean_inc(v___x_3424_);
v___x_3425_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3424_, v_f_3418_, v_b_3422_);
v___x_3426_ = ((size_t)1ULL);
v___x_3427_ = lean_usize_add(v_i_3420_, v___x_3426_);
v_i_3420_ = v___x_3427_;
v_b_3422_ = v___x_3425_;
goto _start;
}
else
{
lean_dec(v_f_3418_);
return v_b_3422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3429_, lean_object* v_as_3430_, lean_object* v_i_3431_, lean_object* v_stop_3432_, lean_object* v_b_3433_){
_start:
{
size_t v_i_boxed_3434_; size_t v_stop_boxed_3435_; lean_object* v_res_3436_; 
v_i_boxed_3434_ = lean_unbox_usize(v_i_3431_);
lean_dec(v_i_3431_);
v_stop_boxed_3435_ = lean_unbox_usize(v_stop_3432_);
lean_dec(v_stop_3432_);
v_res_3436_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3429_, v_as_3430_, v_i_boxed_3434_, v_stop_boxed_3435_, v_b_3433_);
lean_dec_ref(v_as_3430_);
return v_res_3436_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3437_, lean_object* v_f_3438_, lean_object* v_init_3439_){
_start:
{
lean_object* v_tree_3440_; lean_object* v___x_3441_; 
v_tree_3440_ = lean_ctor_get(v_t_3437_, 1);
lean_inc_ref(v_tree_3440_);
lean_dec_ref(v_t_3437_);
v___x_3441_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3440_, v_f_3438_, v_init_3439_);
return v___x_3441_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3442_, lean_object* v_f_3443_, lean_object* v_init_3444_){
_start:
{
lean_object* v___x_3445_; 
v___x_3445_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3442_, v_f_3443_, v_init_3444_);
return v___x_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3446_, lean_object* v_00_u03c3_3447_, lean_object* v_t_3448_, lean_object* v_f_3449_, lean_object* v_init_3450_){
_start:
{
lean_object* v___x_3451_; 
v___x_3451_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3448_, v_f_3449_, v_init_3450_);
return v___x_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3452_, lean_object* v_00_u03c3_3453_, lean_object* v_t_3454_, lean_object* v_f_3455_, lean_object* v_init_3456_){
_start:
{
lean_object* v___x_3457_; 
v___x_3457_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3454_, v_f_3455_, v_init_3456_);
return v___x_3457_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3458_, lean_object* v_00_u03c3_3459_, lean_object* v_t_3460_, lean_object* v_f_3461_, lean_object* v_init_3462_){
_start:
{
lean_object* v___x_3463_; 
v___x_3463_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3460_, v_f_3461_, v_init_3462_);
return v___x_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3464_, lean_object* v_00_u03c3_3465_, lean_object* v_t_3466_, lean_object* v_f_3467_, lean_object* v_init_3468_){
_start:
{
lean_object* v___x_3469_; 
v___x_3469_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3466_, v_f_3467_, v_init_3468_);
return v___x_3469_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3470_, lean_object* v_00_u03c3_3471_, lean_object* v_f_3472_, lean_object* v_as_3473_, size_t v_i_3474_, size_t v_stop_3475_, lean_object* v_b_3476_){
_start:
{
lean_object* v___x_3477_; 
v___x_3477_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3472_, v_as_3473_, v_i_3474_, v_stop_3475_, v_b_3476_);
return v___x_3477_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3478_, lean_object* v_00_u03c3_3479_, lean_object* v_f_3480_, lean_object* v_as_3481_, lean_object* v_i_3482_, lean_object* v_stop_3483_, lean_object* v_b_3484_){
_start:
{
size_t v_i_boxed_3485_; size_t v_stop_boxed_3486_; lean_object* v_res_3487_; 
v_i_boxed_3485_ = lean_unbox_usize(v_i_3482_);
lean_dec(v_i_3482_);
v_stop_boxed_3486_ = lean_unbox_usize(v_stop_3483_);
lean_dec(v_stop_3483_);
v_res_3487_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3478_, v_00_u03c3_3479_, v_f_3480_, v_as_3481_, v_i_boxed_3485_, v_stop_boxed_3486_, v_b_3484_);
lean_dec_ref(v_as_3481_);
return v_res_3487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3488_, lean_object* v_00_u03c3_3489_, lean_object* v_f_3490_, lean_object* v_as_3491_, size_t v_i_3492_, size_t v_stop_3493_, lean_object* v_b_3494_){
_start:
{
lean_object* v___x_3495_; 
v___x_3495_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3490_, v_as_3491_, v_i_3492_, v_stop_3493_, v_b_3494_);
return v___x_3495_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3496_, lean_object* v_00_u03c3_3497_, lean_object* v_f_3498_, lean_object* v_as_3499_, lean_object* v_i_3500_, lean_object* v_stop_3501_, lean_object* v_b_3502_){
_start:
{
size_t v_i_boxed_3503_; size_t v_stop_boxed_3504_; lean_object* v_res_3505_; 
v_i_boxed_3503_ = lean_unbox_usize(v_i_3500_);
lean_dec(v_i_3500_);
v_stop_boxed_3504_ = lean_unbox_usize(v_stop_3501_);
lean_dec(v_stop_3501_);
v_res_3505_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3496_, v_00_u03c3_3497_, v_f_3498_, v_as_3499_, v_i_boxed_3503_, v_stop_boxed_3504_, v_b_3502_);
lean_dec_ref(v_as_3499_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3506_, lean_object* v_t_3507_, lean_object* v_f_3508_, lean_object* v_init_3509_){
_start:
{
lean_object* v_tree_3510_; lean_object* v___x_3511_; 
v_tree_3510_ = lean_ctor_get(v_t_3507_, 1);
lean_inc_ref(v_tree_3510_);
lean_dec_ref(v_t_3507_);
v___x_3511_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3506_, v_tree_3510_, v_f_3508_, v_init_3509_);
return v___x_3511_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3512_, lean_object* v_00_u03b1_3513_, lean_object* v_00_u03c3_3514_, lean_object* v_inst_3515_, lean_object* v_t_3516_, lean_object* v_f_3517_, lean_object* v_init_3518_){
_start:
{
lean_object* v___x_3519_; 
v___x_3519_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3515_, v_t_3516_, v_f_3517_, v_init_3518_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3520_, lean_object* v_x_3521_, lean_object* v_n_3522_, lean_object* v_v_3523_){
_start:
{
lean_object* v___x_3524_; 
v___x_3524_ = lean_apply_2(v_f_3520_, v_n_3522_, v_v_3523_);
return v___x_3524_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3525_, lean_object* v_t_3526_, lean_object* v_f_3527_){
_start:
{
lean_object* v___f_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___f_3528_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3528_, 0, v_f_3527_);
v___x_3529_ = lean_box(0);
v___x_3530_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3525_, v_t_3526_, v___f_3528_, v___x_3529_);
return v___x_3530_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3531_, lean_object* v_00_u03b1_3532_, lean_object* v_inst_3533_, lean_object* v_t_3534_, lean_object* v_f_3535_){
_start:
{
lean_object* v___x_3536_; 
v___x_3536_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3533_, v_t_3534_, v_f_3535_);
return v___x_3536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3537_, lean_object* v_x_3538_, lean_object* v_x_3539_){
_start:
{
lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3540_ = lean_unsigned_to_nat(1u);
v___x_3541_ = lean_nat_add(v_n_3537_, v___x_3540_);
return v___x_3541_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3542_, lean_object* v_x_3543_, lean_object* v_x_3544_){
_start:
{
lean_object* v_res_3545_; 
v_res_3545_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3542_, v_x_3543_, v_x_3544_);
lean_dec(v_x_3544_);
lean_dec(v_x_3543_);
lean_dec(v_n_3542_);
return v_res_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3546_, lean_object* v_x_3547_, lean_object* v_x_3548_){
_start:
{
lean_object* v___x_3549_; lean_object* v___x_3550_; 
v___x_3549_ = lean_unsigned_to_nat(1u);
v___x_3550_ = lean_nat_add(v_n_3546_, v___x_3549_);
return v___x_3550_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3551_, lean_object* v_x_3552_, lean_object* v_x_3553_){
_start:
{
lean_object* v_res_3554_; 
v_res_3554_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3551_, v_x_3552_, v_x_3553_);
lean_dec(v_x_3553_);
lean_dec(v_x_3552_);
lean_dec(v_n_3551_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3555_, lean_object* v_init_3556_){
_start:
{
switch(lean_obj_tag(v_t_3555_))
{
case 0:
{
lean_object* v_key_3557_; lean_object* v_val_3558_; lean_object* v___x_3559_; 
v_key_3557_ = lean_ctor_get(v_t_3555_, 0);
v_val_3558_ = lean_ctor_get(v_t_3555_, 1);
v___x_3559_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3556_, v_key_3557_, v_val_3558_);
lean_dec(v_init_3556_);
return v___x_3559_;
}
case 1:
{
lean_object* v_children_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; uint8_t v___x_3563_; 
v_children_3560_ = lean_ctor_get(v_t_3555_, 1);
v___x_3561_ = lean_unsigned_to_nat(0u);
v___x_3562_ = lean_array_get_size(v_children_3560_);
v___x_3563_ = lean_nat_dec_lt(v___x_3561_, v___x_3562_);
if (v___x_3563_ == 0)
{
return v_init_3556_;
}
else
{
size_t v___x_3564_; size_t v___x_3565_; lean_object* v___x_3566_; 
v___x_3564_ = ((size_t)0ULL);
v___x_3565_ = lean_usize_of_nat(v___x_3562_);
v___x_3566_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3560_, v___x_3564_, v___x_3565_, v_init_3556_);
return v___x_3566_;
}
}
default: 
{
lean_object* v_key_3567_; lean_object* v_val_3568_; lean_object* v_children_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; uint8_t v___x_3573_; 
v_key_3567_ = lean_ctor_get(v_t_3555_, 0);
v_val_3568_ = lean_ctor_get(v_t_3555_, 1);
v_children_3569_ = lean_ctor_get(v_t_3555_, 2);
v___x_3570_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3556_, v_key_3567_, v_val_3568_);
lean_dec(v_init_3556_);
v___x_3571_ = lean_unsigned_to_nat(0u);
v___x_3572_ = lean_array_get_size(v_children_3569_);
v___x_3573_ = lean_nat_dec_lt(v___x_3571_, v___x_3572_);
if (v___x_3573_ == 0)
{
return v___x_3570_;
}
else
{
size_t v___x_3574_; size_t v___x_3575_; lean_object* v___x_3576_; 
v___x_3574_ = ((size_t)0ULL);
v___x_3575_ = lean_usize_of_nat(v___x_3572_);
v___x_3576_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3569_, v___x_3574_, v___x_3575_, v___x_3570_);
return v___x_3576_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3577_, size_t v_i_3578_, size_t v_stop_3579_, lean_object* v_b_3580_){
_start:
{
uint8_t v___x_3581_; 
v___x_3581_ = lean_usize_dec_eq(v_i_3578_, v_stop_3579_);
if (v___x_3581_ == 0)
{
lean_object* v___x_3582_; lean_object* v___x_3583_; size_t v___x_3584_; size_t v___x_3585_; 
v___x_3582_ = lean_array_uget_borrowed(v_as_3577_, v_i_3578_);
v___x_3583_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3582_, v_b_3580_);
v___x_3584_ = ((size_t)1ULL);
v___x_3585_ = lean_usize_add(v_i_3578_, v___x_3584_);
v_i_3578_ = v___x_3585_;
v_b_3580_ = v___x_3583_;
goto _start;
}
else
{
return v_b_3580_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3587_, lean_object* v_i_3588_, lean_object* v_stop_3589_, lean_object* v_b_3590_){
_start:
{
size_t v_i_boxed_3591_; size_t v_stop_boxed_3592_; lean_object* v_res_3593_; 
v_i_boxed_3591_ = lean_unbox_usize(v_i_3588_);
lean_dec(v_i_3588_);
v_stop_boxed_3592_ = lean_unbox_usize(v_stop_3589_);
lean_dec(v_stop_3589_);
v_res_3593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3587_, v_i_boxed_3591_, v_stop_boxed_3592_, v_b_3590_);
lean_dec_ref(v_as_3587_);
return v_res_3593_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3594_, lean_object* v_init_3595_){
_start:
{
lean_object* v_res_3596_; 
v_res_3596_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3594_, v_init_3595_);
lean_dec_ref(v_t_3594_);
return v_res_3596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3597_, lean_object* v_init_3598_){
_start:
{
switch(lean_obj_tag(v_t_3597_))
{
case 0:
{
lean_object* v_tree_3599_; lean_object* v___x_3600_; 
v_tree_3599_ = lean_ctor_get(v_t_3597_, 1);
v___x_3600_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3599_, v_init_3598_);
return v___x_3600_;
}
case 1:
{
lean_object* v_key_3601_; lean_object* v_entry_x3f_3602_; lean_object* v_children_3603_; lean_object* v_s_3605_; 
v_key_3601_ = lean_ctor_get(v_t_3597_, 0);
v_entry_x3f_3602_ = lean_ctor_get(v_t_3597_, 1);
v_children_3603_ = lean_ctor_get(v_t_3597_, 2);
if (lean_obj_tag(v_entry_x3f_3602_) == 1)
{
lean_object* v_val_3612_; lean_object* v_fst_3613_; lean_object* v___x_3614_; 
v_val_3612_ = lean_ctor_get(v_entry_x3f_3602_, 0);
v_fst_3613_ = lean_ctor_get(v_val_3612_, 0);
v___x_3614_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3598_, v_key_3601_, v_fst_3613_);
lean_dec(v_init_3598_);
v_s_3605_ = v___x_3614_;
goto v___jp_3604_;
}
else
{
v_s_3605_ = v_init_3598_;
goto v___jp_3604_;
}
v___jp_3604_:
{
lean_object* v___x_3606_; lean_object* v___x_3607_; uint8_t v___x_3608_; 
v___x_3606_ = lean_unsigned_to_nat(0u);
v___x_3607_ = lean_array_get_size(v_children_3603_);
v___x_3608_ = lean_nat_dec_lt(v___x_3606_, v___x_3607_);
if (v___x_3608_ == 0)
{
return v_s_3605_;
}
else
{
size_t v___x_3609_; size_t v___x_3610_; lean_object* v___x_3611_; 
v___x_3609_ = ((size_t)0ULL);
v___x_3610_ = lean_usize_of_nat(v___x_3607_);
v___x_3611_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3603_, v___x_3609_, v___x_3610_, v_s_3605_);
return v___x_3611_;
}
}
}
default: 
{
lean_object* v_key_3615_; lean_object* v_entry_x3f_3616_; lean_object* v_children_3617_; lean_object* v_s_3619_; 
v_key_3615_ = lean_ctor_get(v_t_3597_, 0);
v_entry_x3f_3616_ = lean_ctor_get(v_t_3597_, 1);
v_children_3617_ = lean_ctor_get(v_t_3597_, 2);
if (lean_obj_tag(v_entry_x3f_3616_) == 1)
{
lean_object* v_val_3627_; lean_object* v_fst_3628_; lean_object* v___x_3629_; 
v_val_3627_ = lean_ctor_get(v_entry_x3f_3616_, 0);
v_fst_3628_ = lean_ctor_get(v_val_3627_, 0);
v___x_3629_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3598_, v_key_3615_, v_fst_3628_);
lean_dec(v_init_3598_);
v_s_3619_ = v___x_3629_;
goto v___jp_3618_;
}
else
{
v_s_3619_ = v_init_3598_;
goto v___jp_3618_;
}
v___jp_3618_:
{
lean_object* v___x_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; uint8_t v___x_3623_; 
v___x_3620_ = lean_thunk_get_own(v_children_3617_);
v___x_3621_ = lean_unsigned_to_nat(0u);
v___x_3622_ = lean_array_get_size(v___x_3620_);
v___x_3623_ = lean_nat_dec_lt(v___x_3621_, v___x_3622_);
if (v___x_3623_ == 0)
{
lean_dec(v___x_3620_);
return v_s_3619_;
}
else
{
size_t v___x_3624_; size_t v___x_3625_; lean_object* v___x_3626_; 
v___x_3624_ = ((size_t)0ULL);
v___x_3625_ = lean_usize_of_nat(v___x_3622_);
v___x_3626_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3620_, v___x_3624_, v___x_3625_, v_s_3619_);
lean_dec(v___x_3620_);
return v___x_3626_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3630_, size_t v_i_3631_, size_t v_stop_3632_, lean_object* v_b_3633_){
_start:
{
uint8_t v___x_3634_; 
v___x_3634_ = lean_usize_dec_eq(v_i_3631_, v_stop_3632_);
if (v___x_3634_ == 0)
{
lean_object* v___x_3635_; lean_object* v___x_3636_; size_t v___x_3637_; size_t v___x_3638_; 
v___x_3635_ = lean_array_uget_borrowed(v_as_3630_, v_i_3631_);
v___x_3636_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3635_, v_b_3633_);
v___x_3637_ = ((size_t)1ULL);
v___x_3638_ = lean_usize_add(v_i_3631_, v___x_3637_);
v_i_3631_ = v___x_3638_;
v_b_3633_ = v___x_3636_;
goto _start;
}
else
{
return v_b_3633_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3640_, lean_object* v_i_3641_, lean_object* v_stop_3642_, lean_object* v_b_3643_){
_start:
{
size_t v_i_boxed_3644_; size_t v_stop_boxed_3645_; lean_object* v_res_3646_; 
v_i_boxed_3644_ = lean_unbox_usize(v_i_3641_);
lean_dec(v_i_3641_);
v_stop_boxed_3645_ = lean_unbox_usize(v_stop_3642_);
lean_dec(v_stop_3642_);
v_res_3646_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3640_, v_i_boxed_3644_, v_stop_boxed_3645_, v_b_3643_);
lean_dec_ref(v_as_3640_);
return v_res_3646_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3647_, lean_object* v_init_3648_){
_start:
{
lean_object* v_res_3649_; 
v_res_3649_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3647_, v_init_3648_);
lean_dec_ref(v_t_3647_);
return v_res_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3650_, lean_object* v_init_3651_){
_start:
{
lean_object* v_tree_3652_; lean_object* v___x_3653_; 
v_tree_3652_ = lean_ctor_get(v_t_3650_, 1);
v___x_3653_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3652_, v_init_3651_);
return v___x_3653_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3654_, lean_object* v_init_3655_){
_start:
{
lean_object* v_res_3656_; 
v_res_3656_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3654_, v_init_3655_);
lean_dec_ref(v_t_3654_);
return v_res_3656_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3657_){
_start:
{
lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3658_ = lean_unsigned_to_nat(0u);
v___x_3659_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3657_, v___x_3658_);
return v___x_3659_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3660_){
_start:
{
lean_object* v_res_3661_; 
v_res_3661_ = l_Lean_ImportedConsts_size___redArg(v_t_3660_);
lean_dec_ref(v_t_3660_);
return v_res_3661_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3662_, lean_object* v_t_3663_){
_start:
{
lean_object* v___x_3664_; 
v___x_3664_ = l_Lean_ImportedConsts_size___redArg(v_t_3663_);
return v___x_3664_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3665_, lean_object* v_t_3666_){
_start:
{
lean_object* v_res_3667_; 
v_res_3667_ = l_Lean_ImportedConsts_size(v_00_u03b1_3665_, v_t_3666_);
lean_dec_ref(v_t_3666_);
return v_res_3667_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3668_, lean_object* v_t_3669_, lean_object* v_init_3670_){
_start:
{
lean_object* v___x_3671_; 
v___x_3671_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3669_, v_init_3670_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3672_, lean_object* v_t_3673_, lean_object* v_init_3674_){
_start:
{
lean_object* v_res_3675_; 
v_res_3675_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3672_, v_t_3673_, v_init_3674_);
lean_dec_ref(v_t_3673_);
return v_res_3675_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3676_, lean_object* v_t_3677_, lean_object* v_init_3678_){
_start:
{
lean_object* v___x_3679_; 
v___x_3679_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3677_, v_init_3678_);
return v___x_3679_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3680_, lean_object* v_t_3681_, lean_object* v_init_3682_){
_start:
{
lean_object* v_res_3683_; 
v_res_3683_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3680_, v_t_3681_, v_init_3682_);
lean_dec_ref(v_t_3681_);
return v_res_3683_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3684_, lean_object* v_t_3685_, lean_object* v_init_3686_){
_start:
{
lean_object* v___x_3687_; 
v___x_3687_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3685_, v_init_3686_);
return v___x_3687_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3688_, lean_object* v_t_3689_, lean_object* v_init_3690_){
_start:
{
lean_object* v_res_3691_; 
v_res_3691_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3688_, v_t_3689_, v_init_3690_);
lean_dec_ref(v_t_3689_);
return v_res_3691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3692_, lean_object* v_as_3693_, size_t v_i_3694_, size_t v_stop_3695_, lean_object* v_b_3696_){
_start:
{
lean_object* v___x_3697_; 
v___x_3697_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3693_, v_i_3694_, v_stop_3695_, v_b_3696_);
return v___x_3697_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3698_, lean_object* v_as_3699_, lean_object* v_i_3700_, lean_object* v_stop_3701_, lean_object* v_b_3702_){
_start:
{
size_t v_i_boxed_3703_; size_t v_stop_boxed_3704_; lean_object* v_res_3705_; 
v_i_boxed_3703_ = lean_unbox_usize(v_i_3700_);
lean_dec(v_i_3700_);
v_stop_boxed_3704_ = lean_unbox_usize(v_stop_3701_);
lean_dec(v_stop_3701_);
v_res_3705_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3698_, v_as_3699_, v_i_boxed_3703_, v_stop_boxed_3704_, v_b_3702_);
lean_dec_ref(v_as_3699_);
return v_res_3705_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3706_, lean_object* v_as_3707_, size_t v_i_3708_, size_t v_stop_3709_, lean_object* v_b_3710_){
_start:
{
lean_object* v___x_3711_; 
v___x_3711_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3707_, v_i_3708_, v_stop_3709_, v_b_3710_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3712_, lean_object* v_as_3713_, lean_object* v_i_3714_, lean_object* v_stop_3715_, lean_object* v_b_3716_){
_start:
{
size_t v_i_boxed_3717_; size_t v_stop_boxed_3718_; lean_object* v_res_3719_; 
v_i_boxed_3717_ = lean_unbox_usize(v_i_3714_);
lean_dec(v_i_3714_);
v_stop_boxed_3718_ = lean_unbox_usize(v_stop_3715_);
lean_dec(v_stop_3715_);
v_res_3719_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3712_, v_as_3713_, v_i_boxed_3717_, v_stop_boxed_3718_, v_b_3716_);
lean_dec_ref(v_as_3713_);
return v_res_3719_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_3720_, lean_object* v_f_3721_, lean_object* v_init_3722_){
_start:
{
lean_object* v___x_3723_; 
v___x_3723_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3720_, v_f_3721_, v_init_3722_);
return v___x_3723_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_3724_, lean_object* v_00_u03c3_3725_, lean_object* v_t_3726_, lean_object* v_f_3727_, lean_object* v_init_3728_){
_start:
{
lean_object* v___x_3729_; 
v___x_3729_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3726_, v_f_3727_, v_init_3728_);
return v___x_3729_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_3730_, lean_object* v_t_3731_, lean_object* v_f_3732_, lean_object* v_init_3733_){
_start:
{
lean_object* v___x_3734_; 
v___x_3734_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3730_, v_t_3731_, v_f_3732_, v_init_3733_);
return v___x_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_3735_, lean_object* v_00_u03b1_3736_, lean_object* v_00_u03c3_3737_, lean_object* v_inst_3738_, lean_object* v_t_3739_, lean_object* v_f_3740_, lean_object* v_init_3741_){
_start:
{
lean_object* v___x_3742_; 
v___x_3742_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3738_, v_t_3739_, v_f_3740_, v_init_3741_);
return v___x_3742_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_3743_, lean_object* v_n_3744_, lean_object* v_v_3745_){
_start:
{
lean_object* v___x_3746_; lean_object* v___x_3747_; 
v___x_3746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3746_, 0, v_n_3744_);
lean_ctor_set(v___x_3746_, 1, v_v_3745_);
v___x_3747_ = lean_array_push(v_l_3743_, v___x_3746_);
return v___x_3747_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_3748_, lean_object* v_n_3749_, lean_object* v_v_3750_){
_start:
{
lean_object* v___x_3751_; lean_object* v___x_3752_; 
v___x_3751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3751_, 0, v_n_3749_);
lean_ctor_set(v___x_3751_, 1, v_v_3750_);
v___x_3752_ = lean_array_push(v_l_3748_, v___x_3751_);
return v___x_3752_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3753_, lean_object* v_init_3754_){
_start:
{
switch(lean_obj_tag(v_t_3753_))
{
case 0:
{
lean_object* v_key_3755_; lean_object* v_val_3756_; lean_object* v___x_3757_; 
v_key_3755_ = lean_ctor_get(v_t_3753_, 0);
lean_inc(v_key_3755_);
v_val_3756_ = lean_ctor_get(v_t_3753_, 1);
lean_inc(v_val_3756_);
lean_dec_ref_known(v_t_3753_, 2);
v___x_3757_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3754_, v_key_3755_, v_val_3756_);
return v___x_3757_;
}
case 1:
{
lean_object* v_children_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; uint8_t v___x_3761_; 
v_children_3758_ = lean_ctor_get(v_t_3753_, 1);
lean_inc_ref(v_children_3758_);
lean_dec_ref_known(v_t_3753_, 2);
v___x_3759_ = lean_unsigned_to_nat(0u);
v___x_3760_ = lean_array_get_size(v_children_3758_);
v___x_3761_ = lean_nat_dec_lt(v___x_3759_, v___x_3760_);
if (v___x_3761_ == 0)
{
lean_dec_ref(v_children_3758_);
return v_init_3754_;
}
else
{
size_t v___x_3762_; size_t v___x_3763_; lean_object* v___x_3764_; 
v___x_3762_ = ((size_t)0ULL);
v___x_3763_ = lean_usize_of_nat(v___x_3760_);
v___x_3764_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3758_, v___x_3762_, v___x_3763_, v_init_3754_);
lean_dec_ref(v_children_3758_);
return v___x_3764_;
}
}
default: 
{
lean_object* v_key_3765_; lean_object* v_val_3766_; lean_object* v_children_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; uint8_t v___x_3771_; 
v_key_3765_ = lean_ctor_get(v_t_3753_, 0);
lean_inc(v_key_3765_);
v_val_3766_ = lean_ctor_get(v_t_3753_, 1);
lean_inc(v_val_3766_);
v_children_3767_ = lean_ctor_get(v_t_3753_, 2);
lean_inc_ref(v_children_3767_);
lean_dec_ref_known(v_t_3753_, 3);
v___x_3768_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3754_, v_key_3765_, v_val_3766_);
v___x_3769_ = lean_unsigned_to_nat(0u);
v___x_3770_ = lean_array_get_size(v_children_3767_);
v___x_3771_ = lean_nat_dec_lt(v___x_3769_, v___x_3770_);
if (v___x_3771_ == 0)
{
lean_dec_ref(v_children_3767_);
return v___x_3768_;
}
else
{
size_t v___x_3772_; size_t v___x_3773_; lean_object* v___x_3774_; 
v___x_3772_ = ((size_t)0ULL);
v___x_3773_ = lean_usize_of_nat(v___x_3770_);
v___x_3774_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3767_, v___x_3772_, v___x_3773_, v___x_3768_);
lean_dec_ref(v_children_3767_);
return v___x_3774_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3775_, size_t v_i_3776_, size_t v_stop_3777_, lean_object* v_b_3778_){
_start:
{
uint8_t v___x_3779_; 
v___x_3779_ = lean_usize_dec_eq(v_i_3776_, v_stop_3777_);
if (v___x_3779_ == 0)
{
lean_object* v___x_3780_; lean_object* v___x_3781_; size_t v___x_3782_; size_t v___x_3783_; 
v___x_3780_ = lean_array_uget_borrowed(v_as_3775_, v_i_3776_);
lean_inc(v___x_3780_);
v___x_3781_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_3780_, v_b_3778_);
v___x_3782_ = ((size_t)1ULL);
v___x_3783_ = lean_usize_add(v_i_3776_, v___x_3782_);
v_i_3776_ = v___x_3783_;
v_b_3778_ = v___x_3781_;
goto _start;
}
else
{
return v_b_3778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3785_, lean_object* v_i_3786_, lean_object* v_stop_3787_, lean_object* v_b_3788_){
_start:
{
size_t v_i_boxed_3789_; size_t v_stop_boxed_3790_; lean_object* v_res_3791_; 
v_i_boxed_3789_ = lean_unbox_usize(v_i_3786_);
lean_dec(v_i_3786_);
v_stop_boxed_3790_ = lean_unbox_usize(v_stop_3787_);
lean_dec(v_stop_3787_);
v_res_3791_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3785_, v_i_boxed_3789_, v_stop_boxed_3790_, v_b_3788_);
lean_dec_ref(v_as_3785_);
return v_res_3791_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_3792_, lean_object* v_init_3793_){
_start:
{
switch(lean_obj_tag(v_t_3792_))
{
case 0:
{
lean_object* v_tree_3794_; lean_object* v___x_3795_; 
v_tree_3794_ = lean_ctor_get(v_t_3792_, 1);
lean_inc_ref(v_tree_3794_);
lean_dec_ref_known(v_t_3792_, 2);
v___x_3795_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_3794_, v_init_3793_);
return v___x_3795_;
}
case 1:
{
lean_object* v_key_3796_; lean_object* v_entry_x3f_3797_; lean_object* v_children_3798_; lean_object* v_s_3800_; 
v_key_3796_ = lean_ctor_get(v_t_3792_, 0);
lean_inc(v_key_3796_);
v_entry_x3f_3797_ = lean_ctor_get(v_t_3792_, 1);
lean_inc(v_entry_x3f_3797_);
v_children_3798_ = lean_ctor_get(v_t_3792_, 2);
lean_inc_ref(v_children_3798_);
lean_dec_ref_known(v_t_3792_, 3);
if (lean_obj_tag(v_entry_x3f_3797_) == 1)
{
lean_object* v_val_3807_; lean_object* v_fst_3808_; lean_object* v___x_3809_; 
v_val_3807_ = lean_ctor_get(v_entry_x3f_3797_, 0);
lean_inc(v_val_3807_);
lean_dec_ref_known(v_entry_x3f_3797_, 1);
v_fst_3808_ = lean_ctor_get(v_val_3807_, 0);
lean_inc(v_fst_3808_);
lean_dec(v_val_3807_);
v___x_3809_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3793_, v_key_3796_, v_fst_3808_);
v_s_3800_ = v___x_3809_;
goto v___jp_3799_;
}
else
{
lean_dec(v_entry_x3f_3797_);
lean_dec(v_key_3796_);
v_s_3800_ = v_init_3793_;
goto v___jp_3799_;
}
v___jp_3799_:
{
lean_object* v___x_3801_; lean_object* v___x_3802_; uint8_t v___x_3803_; 
v___x_3801_ = lean_unsigned_to_nat(0u);
v___x_3802_ = lean_array_get_size(v_children_3798_);
v___x_3803_ = lean_nat_dec_lt(v___x_3801_, v___x_3802_);
if (v___x_3803_ == 0)
{
lean_dec_ref(v_children_3798_);
return v_s_3800_;
}
else
{
size_t v___x_3804_; size_t v___x_3805_; lean_object* v___x_3806_; 
v___x_3804_ = ((size_t)0ULL);
v___x_3805_ = lean_usize_of_nat(v___x_3802_);
v___x_3806_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_3798_, v___x_3804_, v___x_3805_, v_s_3800_);
lean_dec_ref(v_children_3798_);
return v___x_3806_;
}
}
}
default: 
{
lean_object* v_key_3810_; lean_object* v_entry_x3f_3811_; lean_object* v_children_3812_; lean_object* v_s_3814_; 
v_key_3810_ = lean_ctor_get(v_t_3792_, 0);
lean_inc(v_key_3810_);
v_entry_x3f_3811_ = lean_ctor_get(v_t_3792_, 1);
lean_inc(v_entry_x3f_3811_);
v_children_3812_ = lean_ctor_get(v_t_3792_, 2);
lean_inc_ref(v_children_3812_);
lean_dec_ref_known(v_t_3792_, 3);
if (lean_obj_tag(v_entry_x3f_3811_) == 1)
{
lean_object* v_val_3822_; lean_object* v_fst_3823_; lean_object* v___x_3824_; 
v_val_3822_ = lean_ctor_get(v_entry_x3f_3811_, 0);
lean_inc(v_val_3822_);
lean_dec_ref_known(v_entry_x3f_3811_, 1);
v_fst_3823_ = lean_ctor_get(v_val_3822_, 0);
lean_inc(v_fst_3823_);
lean_dec(v_val_3822_);
v___x_3824_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3793_, v_key_3810_, v_fst_3823_);
v_s_3814_ = v___x_3824_;
goto v___jp_3813_;
}
else
{
lean_dec(v_entry_x3f_3811_);
lean_dec(v_key_3810_);
v_s_3814_ = v_init_3793_;
goto v___jp_3813_;
}
v___jp_3813_:
{
lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; uint8_t v___x_3818_; 
v___x_3815_ = lean_thunk_get_own(v_children_3812_);
lean_dec_ref(v_children_3812_);
v___x_3816_ = lean_unsigned_to_nat(0u);
v___x_3817_ = lean_array_get_size(v___x_3815_);
v___x_3818_ = lean_nat_dec_lt(v___x_3816_, v___x_3817_);
if (v___x_3818_ == 0)
{
lean_dec(v___x_3815_);
return v_s_3814_;
}
else
{
size_t v___x_3819_; size_t v___x_3820_; lean_object* v___x_3821_; 
v___x_3819_ = ((size_t)0ULL);
v___x_3820_ = lean_usize_of_nat(v___x_3817_);
v___x_3821_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_3815_, v___x_3819_, v___x_3820_, v_s_3814_);
lean_dec(v___x_3815_);
return v___x_3821_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3825_, size_t v_i_3826_, size_t v_stop_3827_, lean_object* v_b_3828_){
_start:
{
uint8_t v___x_3829_; 
v___x_3829_ = lean_usize_dec_eq(v_i_3826_, v_stop_3827_);
if (v___x_3829_ == 0)
{
lean_object* v___x_3830_; lean_object* v___x_3831_; size_t v___x_3832_; size_t v___x_3833_; 
v___x_3830_ = lean_array_uget_borrowed(v_as_3825_, v_i_3826_);
lean_inc(v___x_3830_);
v___x_3831_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_3830_, v_b_3828_);
v___x_3832_ = ((size_t)1ULL);
v___x_3833_ = lean_usize_add(v_i_3826_, v___x_3832_);
v_i_3826_ = v___x_3833_;
v_b_3828_ = v___x_3831_;
goto _start;
}
else
{
return v_b_3828_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3835_, lean_object* v_i_3836_, lean_object* v_stop_3837_, lean_object* v_b_3838_){
_start:
{
size_t v_i_boxed_3839_; size_t v_stop_boxed_3840_; lean_object* v_res_3841_; 
v_i_boxed_3839_ = lean_unbox_usize(v_i_3836_);
lean_dec(v_i_3836_);
v_stop_boxed_3840_ = lean_unbox_usize(v_stop_3837_);
lean_dec(v_stop_3837_);
v_res_3841_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3835_, v_i_boxed_3839_, v_stop_boxed_3840_, v_b_3838_);
lean_dec_ref(v_as_3835_);
return v_res_3841_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_3842_, lean_object* v_init_3843_){
_start:
{
lean_object* v_tree_3844_; lean_object* v___x_3845_; 
v_tree_3844_ = lean_ctor_get(v_t_3842_, 1);
lean_inc_ref(v_tree_3844_);
lean_dec_ref(v_t_3842_);
v___x_3845_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_3844_, v_init_3843_);
return v___x_3845_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_3848_){
_start:
{
lean_object* v___x_3849_; lean_object* v___x_3850_; 
v___x_3849_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_3850_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3848_, v___x_3849_);
return v___x_3850_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_3851_, lean_object* v_t_3852_){
_start:
{
lean_object* v___x_3853_; 
v___x_3853_ = l_Lean_ImportedConsts_toArray___redArg(v_t_3852_);
return v___x_3853_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_3854_, lean_object* v_t_3855_, lean_object* v_init_3856_){
_start:
{
lean_object* v___x_3857_; 
v___x_3857_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3855_, v_init_3856_);
return v___x_3857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_3858_, lean_object* v_t_3859_, lean_object* v_init_3860_){
_start:
{
lean_object* v___x_3861_; 
v___x_3861_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_3859_, v_init_3860_);
return v___x_3861_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3862_, lean_object* v_t_3863_, lean_object* v_init_3864_){
_start:
{
lean_object* v___x_3865_; 
v___x_3865_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_3863_, v_init_3864_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3866_, lean_object* v_as_3867_, size_t v_i_3868_, size_t v_stop_3869_, lean_object* v_b_3870_){
_start:
{
lean_object* v___x_3871_; 
v___x_3871_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3867_, v_i_3868_, v_stop_3869_, v_b_3870_);
return v___x_3871_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3872_, lean_object* v_as_3873_, lean_object* v_i_3874_, lean_object* v_stop_3875_, lean_object* v_b_3876_){
_start:
{
size_t v_i_boxed_3877_; size_t v_stop_boxed_3878_; lean_object* v_res_3879_; 
v_i_boxed_3877_ = lean_unbox_usize(v_i_3874_);
lean_dec(v_i_3874_);
v_stop_boxed_3878_ = lean_unbox_usize(v_stop_3875_);
lean_dec(v_stop_3875_);
v_res_3879_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_3872_, v_as_3873_, v_i_boxed_3877_, v_stop_boxed_3878_, v_b_3876_);
lean_dec_ref(v_as_3873_);
return v_res_3879_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3880_, lean_object* v_as_3881_, size_t v_i_3882_, size_t v_stop_3883_, lean_object* v_b_3884_){
_start:
{
lean_object* v___x_3885_; 
v___x_3885_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3881_, v_i_3882_, v_stop_3883_, v_b_3884_);
return v___x_3885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3886_, lean_object* v_as_3887_, lean_object* v_i_3888_, lean_object* v_stop_3889_, lean_object* v_b_3890_){
_start:
{
size_t v_i_boxed_3891_; size_t v_stop_boxed_3892_; lean_object* v_res_3893_; 
v_i_boxed_3891_ = lean_unbox_usize(v_i_3888_);
lean_dec(v_i_3888_);
v_stop_boxed_3892_ = lean_unbox_usize(v_stop_3889_);
lean_dec(v_stop_3889_);
v_res_3893_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3886_, v_as_3887_, v_i_boxed_3891_, v_stop_boxed_3892_, v_b_3890_);
lean_dec_ref(v_as_3887_);
return v_res_3893_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3894_, lean_object* v_init_3895_){
_start:
{
switch(lean_obj_tag(v_t_3894_))
{
case 0:
{
lean_object* v_val_3896_; lean_object* v___x_3898_; uint8_t v_isShared_3899_; uint8_t v_isSharedCheck_3903_; 
v_val_3896_ = lean_ctor_get(v_t_3894_, 1);
v_isSharedCheck_3903_ = !lean_is_exclusive(v_t_3894_);
if (v_isSharedCheck_3903_ == 0)
{
lean_object* v_unused_3904_; 
v_unused_3904_ = lean_ctor_get(v_t_3894_, 0);
lean_dec(v_unused_3904_);
v___x_3898_ = v_t_3894_;
v_isShared_3899_ = v_isSharedCheck_3903_;
goto v_resetjp_3897_;
}
else
{
lean_inc(v_val_3896_);
lean_dec(v_t_3894_);
v___x_3898_ = lean_box(0);
v_isShared_3899_ = v_isSharedCheck_3903_;
goto v_resetjp_3897_;
}
v_resetjp_3897_:
{
lean_object* v___x_3901_; 
if (v_isShared_3899_ == 0)
{
lean_ctor_set_tag(v___x_3898_, 1);
lean_ctor_set(v___x_3898_, 1, v_init_3895_);
lean_ctor_set(v___x_3898_, 0, v_val_3896_);
v___x_3901_ = v___x_3898_;
goto v_reusejp_3900_;
}
else
{
lean_object* v_reuseFailAlloc_3902_; 
v_reuseFailAlloc_3902_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3902_, 0, v_val_3896_);
lean_ctor_set(v_reuseFailAlloc_3902_, 1, v_init_3895_);
v___x_3901_ = v_reuseFailAlloc_3902_;
goto v_reusejp_3900_;
}
v_reusejp_3900_:
{
return v___x_3901_;
}
}
}
case 1:
{
lean_object* v_children_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; uint8_t v___x_3908_; 
v_children_3905_ = lean_ctor_get(v_t_3894_, 1);
lean_inc_ref(v_children_3905_);
lean_dec_ref_known(v_t_3894_, 2);
v___x_3906_ = lean_unsigned_to_nat(0u);
v___x_3907_ = lean_array_get_size(v_children_3905_);
v___x_3908_ = lean_nat_dec_lt(v___x_3906_, v___x_3907_);
if (v___x_3908_ == 0)
{
lean_dec_ref(v_children_3905_);
return v_init_3895_;
}
else
{
size_t v___x_3909_; size_t v___x_3910_; lean_object* v___x_3911_; 
v___x_3909_ = ((size_t)0ULL);
v___x_3910_ = lean_usize_of_nat(v___x_3907_);
v___x_3911_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3905_, v___x_3909_, v___x_3910_, v_init_3895_);
lean_dec_ref(v_children_3905_);
return v___x_3911_;
}
}
default: 
{
lean_object* v_val_3912_; lean_object* v_children_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; uint8_t v___x_3917_; 
v_val_3912_ = lean_ctor_get(v_t_3894_, 1);
lean_inc(v_val_3912_);
v_children_3913_ = lean_ctor_get(v_t_3894_, 2);
lean_inc_ref(v_children_3913_);
lean_dec_ref_known(v_t_3894_, 3);
v___x_3914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3914_, 0, v_val_3912_);
lean_ctor_set(v___x_3914_, 1, v_init_3895_);
v___x_3915_ = lean_unsigned_to_nat(0u);
v___x_3916_ = lean_array_get_size(v_children_3913_);
v___x_3917_ = lean_nat_dec_lt(v___x_3915_, v___x_3916_);
if (v___x_3917_ == 0)
{
lean_dec_ref(v_children_3913_);
return v___x_3914_;
}
else
{
size_t v___x_3918_; size_t v___x_3919_; lean_object* v___x_3920_; 
v___x_3918_ = ((size_t)0ULL);
v___x_3919_ = lean_usize_of_nat(v___x_3916_);
v___x_3920_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3913_, v___x_3918_, v___x_3919_, v___x_3914_);
lean_dec_ref(v_children_3913_);
return v___x_3920_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3921_, size_t v_i_3922_, size_t v_stop_3923_, lean_object* v_b_3924_){
_start:
{
uint8_t v___x_3925_; 
v___x_3925_ = lean_usize_dec_eq(v_i_3922_, v_stop_3923_);
if (v___x_3925_ == 0)
{
lean_object* v___x_3926_; lean_object* v___x_3927_; size_t v___x_3928_; size_t v___x_3929_; 
v___x_3926_ = lean_array_uget_borrowed(v_as_3921_, v_i_3922_);
lean_inc(v___x_3926_);
v___x_3927_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_3926_, v_b_3924_);
v___x_3928_ = ((size_t)1ULL);
v___x_3929_ = lean_usize_add(v_i_3922_, v___x_3928_);
v_i_3922_ = v___x_3929_;
v_b_3924_ = v___x_3927_;
goto _start;
}
else
{
return v_b_3924_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3931_, lean_object* v_i_3932_, lean_object* v_stop_3933_, lean_object* v_b_3934_){
_start:
{
size_t v_i_boxed_3935_; size_t v_stop_boxed_3936_; lean_object* v_res_3937_; 
v_i_boxed_3935_ = lean_unbox_usize(v_i_3932_);
lean_dec(v_i_3932_);
v_stop_boxed_3936_ = lean_unbox_usize(v_stop_3933_);
lean_dec(v_stop_3933_);
v_res_3937_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3931_, v_i_boxed_3935_, v_stop_boxed_3936_, v_b_3934_);
lean_dec_ref(v_as_3931_);
return v_res_3937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_3938_, lean_object* v_init_3939_){
_start:
{
switch(lean_obj_tag(v_t_3938_))
{
case 0:
{
lean_object* v_tree_3940_; lean_object* v___x_3941_; 
v_tree_3940_ = lean_ctor_get(v_t_3938_, 1);
lean_inc_ref(v_tree_3940_);
lean_dec_ref_known(v_t_3938_, 2);
v___x_3941_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_3940_, v_init_3939_);
return v___x_3941_;
}
case 1:
{
lean_object* v_entry_x3f_3942_; lean_object* v_children_3943_; lean_object* v_s_3945_; 
v_entry_x3f_3942_ = lean_ctor_get(v_t_3938_, 1);
lean_inc(v_entry_x3f_3942_);
v_children_3943_ = lean_ctor_get(v_t_3938_, 2);
lean_inc_ref(v_children_3943_);
lean_dec_ref_known(v_t_3938_, 3);
if (lean_obj_tag(v_entry_x3f_3942_) == 1)
{
lean_object* v_val_3952_; lean_object* v_fst_3953_; lean_object* v___x_3955_; uint8_t v_isShared_3956_; uint8_t v_isSharedCheck_3960_; 
v_val_3952_ = lean_ctor_get(v_entry_x3f_3942_, 0);
lean_inc(v_val_3952_);
lean_dec_ref_known(v_entry_x3f_3942_, 1);
v_fst_3953_ = lean_ctor_get(v_val_3952_, 0);
v_isSharedCheck_3960_ = !lean_is_exclusive(v_val_3952_);
if (v_isSharedCheck_3960_ == 0)
{
lean_object* v_unused_3961_; 
v_unused_3961_ = lean_ctor_get(v_val_3952_, 1);
lean_dec(v_unused_3961_);
v___x_3955_ = v_val_3952_;
v_isShared_3956_ = v_isSharedCheck_3960_;
goto v_resetjp_3954_;
}
else
{
lean_inc(v_fst_3953_);
lean_dec(v_val_3952_);
v___x_3955_ = lean_box(0);
v_isShared_3956_ = v_isSharedCheck_3960_;
goto v_resetjp_3954_;
}
v_resetjp_3954_:
{
lean_object* v___x_3958_; 
if (v_isShared_3956_ == 0)
{
lean_ctor_set_tag(v___x_3955_, 1);
lean_ctor_set(v___x_3955_, 1, v_init_3939_);
v___x_3958_ = v___x_3955_;
goto v_reusejp_3957_;
}
else
{
lean_object* v_reuseFailAlloc_3959_; 
v_reuseFailAlloc_3959_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3959_, 0, v_fst_3953_);
lean_ctor_set(v_reuseFailAlloc_3959_, 1, v_init_3939_);
v___x_3958_ = v_reuseFailAlloc_3959_;
goto v_reusejp_3957_;
}
v_reusejp_3957_:
{
v_s_3945_ = v___x_3958_;
goto v___jp_3944_;
}
}
}
else
{
lean_dec(v_entry_x3f_3942_);
v_s_3945_ = v_init_3939_;
goto v___jp_3944_;
}
v___jp_3944_:
{
lean_object* v___x_3946_; lean_object* v___x_3947_; uint8_t v___x_3948_; 
v___x_3946_ = lean_unsigned_to_nat(0u);
v___x_3947_ = lean_array_get_size(v_children_3943_);
v___x_3948_ = lean_nat_dec_lt(v___x_3946_, v___x_3947_);
if (v___x_3948_ == 0)
{
lean_dec_ref(v_children_3943_);
return v_s_3945_;
}
else
{
size_t v___x_3949_; size_t v___x_3950_; lean_object* v___x_3951_; 
v___x_3949_ = ((size_t)0ULL);
v___x_3950_ = lean_usize_of_nat(v___x_3947_);
v___x_3951_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_3943_, v___x_3949_, v___x_3950_, v_s_3945_);
lean_dec_ref(v_children_3943_);
return v___x_3951_;
}
}
}
default: 
{
lean_object* v_entry_x3f_3962_; lean_object* v_children_3963_; lean_object* v_s_3965_; 
v_entry_x3f_3962_ = lean_ctor_get(v_t_3938_, 1);
lean_inc(v_entry_x3f_3962_);
v_children_3963_ = lean_ctor_get(v_t_3938_, 2);
lean_inc_ref(v_children_3963_);
lean_dec_ref_known(v_t_3938_, 3);
if (lean_obj_tag(v_entry_x3f_3962_) == 1)
{
lean_object* v_val_3973_; lean_object* v_fst_3974_; lean_object* v___x_3976_; uint8_t v_isShared_3977_; uint8_t v_isSharedCheck_3981_; 
v_val_3973_ = lean_ctor_get(v_entry_x3f_3962_, 0);
lean_inc(v_val_3973_);
lean_dec_ref_known(v_entry_x3f_3962_, 1);
v_fst_3974_ = lean_ctor_get(v_val_3973_, 0);
v_isSharedCheck_3981_ = !lean_is_exclusive(v_val_3973_);
if (v_isSharedCheck_3981_ == 0)
{
lean_object* v_unused_3982_; 
v_unused_3982_ = lean_ctor_get(v_val_3973_, 1);
lean_dec(v_unused_3982_);
v___x_3976_ = v_val_3973_;
v_isShared_3977_ = v_isSharedCheck_3981_;
goto v_resetjp_3975_;
}
else
{
lean_inc(v_fst_3974_);
lean_dec(v_val_3973_);
v___x_3976_ = lean_box(0);
v_isShared_3977_ = v_isSharedCheck_3981_;
goto v_resetjp_3975_;
}
v_resetjp_3975_:
{
lean_object* v___x_3979_; 
if (v_isShared_3977_ == 0)
{
lean_ctor_set_tag(v___x_3976_, 1);
lean_ctor_set(v___x_3976_, 1, v_init_3939_);
v___x_3979_ = v___x_3976_;
goto v_reusejp_3978_;
}
else
{
lean_object* v_reuseFailAlloc_3980_; 
v_reuseFailAlloc_3980_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3980_, 0, v_fst_3974_);
lean_ctor_set(v_reuseFailAlloc_3980_, 1, v_init_3939_);
v___x_3979_ = v_reuseFailAlloc_3980_;
goto v_reusejp_3978_;
}
v_reusejp_3978_:
{
v_s_3965_ = v___x_3979_;
goto v___jp_3964_;
}
}
}
else
{
lean_dec(v_entry_x3f_3962_);
v_s_3965_ = v_init_3939_;
goto v___jp_3964_;
}
v___jp_3964_:
{
lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; uint8_t v___x_3969_; 
v___x_3966_ = lean_thunk_get_own(v_children_3963_);
lean_dec_ref(v_children_3963_);
v___x_3967_ = lean_unsigned_to_nat(0u);
v___x_3968_ = lean_array_get_size(v___x_3966_);
v___x_3969_ = lean_nat_dec_lt(v___x_3967_, v___x_3968_);
if (v___x_3969_ == 0)
{
lean_dec(v___x_3966_);
return v_s_3965_;
}
else
{
size_t v___x_3970_; size_t v___x_3971_; lean_object* v___x_3972_; 
v___x_3970_ = ((size_t)0ULL);
v___x_3971_ = lean_usize_of_nat(v___x_3968_);
v___x_3972_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_3966_, v___x_3970_, v___x_3971_, v_s_3965_);
lean_dec(v___x_3966_);
return v___x_3972_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3983_, size_t v_i_3984_, size_t v_stop_3985_, lean_object* v_b_3986_){
_start:
{
uint8_t v___x_3987_; 
v___x_3987_ = lean_usize_dec_eq(v_i_3984_, v_stop_3985_);
if (v___x_3987_ == 0)
{
lean_object* v___x_3988_; lean_object* v___x_3989_; size_t v___x_3990_; size_t v___x_3991_; 
v___x_3988_ = lean_array_uget_borrowed(v_as_3983_, v_i_3984_);
lean_inc(v___x_3988_);
v___x_3989_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_3988_, v_b_3986_);
v___x_3990_ = ((size_t)1ULL);
v___x_3991_ = lean_usize_add(v_i_3984_, v___x_3990_);
v_i_3984_ = v___x_3991_;
v_b_3986_ = v___x_3989_;
goto _start;
}
else
{
return v_b_3986_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3993_, lean_object* v_i_3994_, lean_object* v_stop_3995_, lean_object* v_b_3996_){
_start:
{
size_t v_i_boxed_3997_; size_t v_stop_boxed_3998_; lean_object* v_res_3999_; 
v_i_boxed_3997_ = lean_unbox_usize(v_i_3994_);
lean_dec(v_i_3994_);
v_stop_boxed_3998_ = lean_unbox_usize(v_stop_3995_);
lean_dec(v_stop_3995_);
v_res_3999_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_3993_, v_i_boxed_3997_, v_stop_boxed_3998_, v_b_3996_);
lean_dec_ref(v_as_3993_);
return v_res_3999_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_4000_, lean_object* v_init_4001_){
_start:
{
lean_object* v_tree_4002_; lean_object* v___x_4003_; 
v_tree_4002_ = lean_ctor_get(v_t_4000_, 1);
lean_inc_ref(v_tree_4002_);
lean_dec_ref(v_t_4000_);
v___x_4003_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_4002_, v_init_4001_);
return v___x_4003_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_4004_){
_start:
{
lean_object* v___x_4005_; lean_object* v___x_4006_; 
v___x_4005_ = lean_box(0);
v___x_4006_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4004_, v___x_4005_);
return v___x_4006_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_4007_, lean_object* v_t_4008_){
_start:
{
lean_object* v___x_4009_; 
v___x_4009_ = l_Lean_ImportedConsts_values___redArg(v_t_4008_);
return v___x_4009_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_4010_, lean_object* v_t_4011_, lean_object* v_init_4012_){
_start:
{
lean_object* v___x_4013_; 
v___x_4013_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4011_, v_init_4012_);
return v___x_4013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_4014_, lean_object* v_t_4015_, lean_object* v_init_4016_){
_start:
{
lean_object* v___x_4017_; 
v___x_4017_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_4015_, v_init_4016_);
return v___x_4017_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4018_, lean_object* v_t_4019_, lean_object* v_init_4020_){
_start:
{
lean_object* v___x_4021_; 
v___x_4021_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_4019_, v_init_4020_);
return v___x_4021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4022_, lean_object* v_as_4023_, size_t v_i_4024_, size_t v_stop_4025_, lean_object* v_b_4026_){
_start:
{
lean_object* v___x_4027_; 
v___x_4027_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4023_, v_i_4024_, v_stop_4025_, v_b_4026_);
return v___x_4027_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4028_, lean_object* v_as_4029_, lean_object* v_i_4030_, lean_object* v_stop_4031_, lean_object* v_b_4032_){
_start:
{
size_t v_i_boxed_4033_; size_t v_stop_boxed_4034_; lean_object* v_res_4035_; 
v_i_boxed_4033_ = lean_unbox_usize(v_i_4030_);
lean_dec(v_i_4030_);
v_stop_boxed_4034_ = lean_unbox_usize(v_stop_4031_);
lean_dec(v_stop_4031_);
v_res_4035_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_4028_, v_as_4029_, v_i_boxed_4033_, v_stop_boxed_4034_, v_b_4032_);
lean_dec_ref(v_as_4029_);
return v_res_4035_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4036_, lean_object* v_as_4037_, size_t v_i_4038_, size_t v_stop_4039_, lean_object* v_b_4040_){
_start:
{
lean_object* v___x_4041_; 
v___x_4041_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4037_, v_i_4038_, v_stop_4039_, v_b_4040_);
return v___x_4041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4042_, lean_object* v_as_4043_, lean_object* v_i_4044_, lean_object* v_stop_4045_, lean_object* v_b_4046_){
_start:
{
size_t v_i_boxed_4047_; size_t v_stop_boxed_4048_; lean_object* v_res_4049_; 
v_i_boxed_4047_ = lean_unbox_usize(v_i_4044_);
lean_dec(v_i_4044_);
v_stop_boxed_4048_ = lean_unbox_usize(v_stop_4045_);
lean_dec(v_stop_4045_);
v_res_4049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4042_, v_as_4043_, v_i_boxed_4047_, v_stop_boxed_4048_, v_b_4046_);
lean_dec_ref(v_as_4043_);
return v_res_4049_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; lean_object* v___x_4058_; 
v___x_4053_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_4054_ = lean_unsigned_to_nat(14u);
v___x_4055_ = lean_unsigned_to_nat(22u);
v___x_4056_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_4057_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_4058_ = l_mkPanicMessageWithDecl(v___x_4057_, v___x_4056_, v___x_4055_, v___x_4054_, v___x_4053_);
return v___x_4058_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_4059_, lean_object* v_t_4060_, lean_object* v_n_4061_, lean_object* v_x_4062_){
_start:
{
lean_object* v___x_4063_; 
v___x_4063_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_4060_, v_n_4061_);
if (lean_obj_tag(v___x_4063_) == 0)
{
lean_object* v___x_4064_; lean_object* v___x_4065_; 
v___x_4064_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_4065_ = l_panic___redArg(v_inst_4059_, v___x_4064_);
return v___x_4065_;
}
else
{
lean_object* v_val_4066_; 
v_val_4066_ = lean_ctor_get(v___x_4063_, 0);
lean_inc(v_val_4066_);
lean_dec_ref_known(v___x_4063_, 1);
return v_val_4066_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_4067_, lean_object* v_t_4068_, lean_object* v_n_4069_, lean_object* v_x_4070_){
_start:
{
lean_object* v_res_4071_; 
v_res_4071_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_4067_, v_t_4068_, v_n_4069_, v_x_4070_);
lean_dec(v_inst_4067_);
return v_res_4071_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_4072_, lean_object* v_xs_4073_, lean_object* v_i_4074_){
_start:
{
lean_object* v___x_4075_; 
v___x_4075_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_4073_, v_i_4074_);
if (lean_obj_tag(v___x_4075_) == 0)
{
lean_object* v___x_4076_; 
v___x_4076_ = l_outOfBounds___redArg(v_inst_4072_);
return v___x_4076_;
}
else
{
lean_object* v_val_4077_; 
v_val_4077_ = lean_ctor_get(v___x_4075_, 0);
lean_inc(v_val_4077_);
lean_dec_ref_known(v___x_4075_, 1);
return v_val_4077_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_4078_, lean_object* v_xs_4079_, lean_object* v_i_4080_){
_start:
{
lean_object* v_res_4081_; 
v_res_4081_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_4078_, v_xs_4079_, v_i_4080_);
lean_dec(v_inst_4078_);
return v_res_4081_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_4084_){
_start:
{
lean_object* v___f_4085_; lean_object* v___f_4086_; lean_object* v___f_4087_; lean_object* v___x_4088_; 
v___f_4085_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4085_, 0, v_inst_4084_);
v___f_4086_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_4087_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_4088_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4088_, 0, v___f_4085_);
lean_ctor_set(v___x_4088_, 1, v___f_4086_);
lean_ctor_set(v___x_4088_, 2, v___f_4087_);
return v___x_4088_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_4089_, lean_object* v_inst_4090_){
_start:
{
lean_object* v___x_4091_; 
v___x_4091_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_4090_);
return v___x_4091_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_4092_, lean_object* v_n_4093_, lean_object* v_v_4094_){
_start:
{
lean_object* v___x_4095_; lean_object* v___x_4096_; 
v___x_4095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4095_, 0, v_n_4093_);
lean_ctor_set(v___x_4095_, 1, v_v_4094_);
v___x_4096_ = lean_apply_1(v_f_4092_, v___x_4095_);
return v___x_4096_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_4097_, lean_object* v_t_4098_, lean_object* v_f_4099_){
_start:
{
lean_object* v___f_4100_; lean_object* v___x_4101_; 
v___f_4100_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4100_, 0, v_f_4099_);
v___x_4101_ = l_Lean_ImportedConsts_forM___redArg(v_inst_4097_, v_t_4098_, v___f_4100_);
return v___x_4101_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_4102_){
_start:
{
lean_object* v___f_4103_; 
v___f_4103_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4103_, 0, v_inst_4102_);
return v___f_4103_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_4104_, lean_object* v_00_u03b1_4105_, lean_object* v_inst_4106_){
_start:
{
lean_object* v___f_4107_; 
v___f_4107_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4107_, 0, v_inst_4106_);
return v___f_4107_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_4108_, lean_object* v_____do__lift_4109_){
_start:
{
if (lean_obj_tag(v_____do__lift_4109_) == 0)
{
lean_object* v_a_4110_; lean_object* v___x_4111_; 
v_a_4110_ = lean_ctor_get(v_____do__lift_4109_, 0);
lean_inc(v_a_4110_);
lean_dec_ref_known(v_____do__lift_4109_, 1);
v___x_4111_ = lean_apply_2(v_toPure_4108_, lean_box(0), v_a_4110_);
return v___x_4111_;
}
else
{
lean_object* v_a_4112_; lean_object* v_snd_4113_; lean_object* v___x_4114_; 
v_a_4112_ = lean_ctor_get(v_____do__lift_4109_, 0);
lean_inc(v_a_4112_);
lean_dec_ref_known(v_____do__lift_4109_, 1);
v_snd_4113_ = lean_ctor_get(v_a_4112_, 1);
lean_inc(v_snd_4113_);
lean_dec(v_a_4112_);
v___x_4114_ = lean_apply_2(v_toPure_4108_, lean_box(0), v_snd_4113_);
return v___x_4114_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_4115_, lean_object* v_____do__lift_4116_){
_start:
{
if (lean_obj_tag(v_____do__lift_4116_) == 0)
{
lean_object* v_a_4117_; lean_object* v___x_4119_; uint8_t v_isShared_4120_; uint8_t v_isSharedCheck_4125_; 
v_a_4117_ = lean_ctor_get(v_____do__lift_4116_, 0);
v_isSharedCheck_4125_ = !lean_is_exclusive(v_____do__lift_4116_);
if (v_isSharedCheck_4125_ == 0)
{
v___x_4119_ = v_____do__lift_4116_;
v_isShared_4120_ = v_isSharedCheck_4125_;
goto v_resetjp_4118_;
}
else
{
lean_inc(v_a_4117_);
lean_dec(v_____do__lift_4116_);
v___x_4119_ = lean_box(0);
v_isShared_4120_ = v_isSharedCheck_4125_;
goto v_resetjp_4118_;
}
v_resetjp_4118_:
{
lean_object* v___x_4122_; 
if (v_isShared_4120_ == 0)
{
v___x_4122_ = v___x_4119_;
goto v_reusejp_4121_;
}
else
{
lean_object* v_reuseFailAlloc_4124_; 
v_reuseFailAlloc_4124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4124_, 0, v_a_4117_);
v___x_4122_ = v_reuseFailAlloc_4124_;
goto v_reusejp_4121_;
}
v_reusejp_4121_:
{
lean_object* v___x_4123_; 
v___x_4123_ = lean_apply_2(v_toPure_4115_, lean_box(0), v___x_4122_);
return v___x_4123_;
}
}
}
else
{
lean_object* v_a_4126_; lean_object* v___x_4128_; uint8_t v_isShared_4129_; uint8_t v_isSharedCheck_4136_; 
v_a_4126_ = lean_ctor_get(v_____do__lift_4116_, 0);
v_isSharedCheck_4136_ = !lean_is_exclusive(v_____do__lift_4116_);
if (v_isSharedCheck_4136_ == 0)
{
v___x_4128_ = v_____do__lift_4116_;
v_isShared_4129_ = v_isSharedCheck_4136_;
goto v_resetjp_4127_;
}
else
{
lean_inc(v_a_4126_);
lean_dec(v_____do__lift_4116_);
v___x_4128_ = lean_box(0);
v_isShared_4129_ = v_isSharedCheck_4136_;
goto v_resetjp_4127_;
}
v_resetjp_4127_:
{
lean_object* v___x_4130_; lean_object* v___x_4131_; lean_object* v___x_4133_; 
v___x_4130_ = lean_box(0);
v___x_4131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4131_, 0, v___x_4130_);
lean_ctor_set(v___x_4131_, 1, v_a_4126_);
if (v_isShared_4129_ == 0)
{
lean_ctor_set(v___x_4128_, 0, v___x_4131_);
v___x_4133_ = v___x_4128_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4135_; 
v_reuseFailAlloc_4135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4135_, 0, v___x_4131_);
v___x_4133_ = v_reuseFailAlloc_4135_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
lean_object* v___x_4134_; 
v___x_4134_ = lean_apply_2(v_toPure_4115_, lean_box(0), v___x_4133_);
return v___x_4134_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_4137_, lean_object* v_toBind_4138_, lean_object* v___f_4139_, lean_object* v_n_4140_, lean_object* v_v_4141_, lean_object* v___y_4142_){
_start:
{
lean_object* v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; 
v___x_4143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4143_, 0, v_n_4140_);
lean_ctor_set(v___x_4143_, 1, v_v_4141_);
v___x_4144_ = lean_apply_2(v___y_4137_, v___x_4143_, v___y_4142_);
v___x_4145_ = lean_apply_4(v_toBind_4138_, lean_box(0), lean_box(0), v___x_4144_, v___f_4139_);
return v___x_4145_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_4146_, lean_object* v_00_u03b2_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_){
_start:
{
lean_object* v___f_4151_; lean_object* v___f_4152_; lean_object* v___f_4153_; lean_object* v___f_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___f_4161_; lean_object* v___f_4162_; lean_object* v___f_4163_; lean_object* v___f_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v_toApplicative_4171_; lean_object* v_toBind_4172_; lean_object* v_toPure_4173_; lean_object* v___f_4174_; lean_object* v___f_4175_; lean_object* v___f_4176_; lean_object* v___x_138__overap_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; 
lean_inc_ref_n(v_inst_4146_, 7);
v___f_4151_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_4151_, 0, v_inst_4146_);
v___f_4152_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_4152_, 0, v_inst_4146_);
v___f_4153_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_4153_, 0, v_inst_4146_);
v___f_4154_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_4154_, 0, v_inst_4146_);
v___x_4155_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_4155_, 0, lean_box(0));
lean_closure_set(v___x_4155_, 1, lean_box(0));
lean_closure_set(v___x_4155_, 2, v_inst_4146_);
v___x_4156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4156_, 0, v___x_4155_);
lean_ctor_set(v___x_4156_, 1, v___f_4151_);
v___x_4157_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_4157_, 0, lean_box(0));
lean_closure_set(v___x_4157_, 1, lean_box(0));
lean_closure_set(v___x_4157_, 2, v_inst_4146_);
v___x_4158_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4158_, 0, v___x_4156_);
lean_ctor_set(v___x_4158_, 1, v___x_4157_);
lean_ctor_set(v___x_4158_, 2, v___f_4152_);
lean_ctor_set(v___x_4158_, 3, v___f_4153_);
lean_ctor_set(v___x_4158_, 4, v___f_4154_);
v___x_4159_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_4159_, 0, lean_box(0));
lean_closure_set(v___x_4159_, 1, lean_box(0));
lean_closure_set(v___x_4159_, 2, v_inst_4146_);
v___x_4160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4160_, 0, v___x_4158_);
lean_ctor_set(v___x_4160_, 1, v___x_4159_);
lean_inc_ref_n(v___x_4160_, 6);
v___f_4161_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4161_, 0, v___x_4160_);
v___f_4162_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4162_, 0, v___x_4160_);
v___f_4163_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4163_, 0, v___x_4160_);
v___f_4164_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4164_, 0, v___x_4160_);
v___x_4165_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4165_, 0, lean_box(0));
lean_closure_set(v___x_4165_, 1, lean_box(0));
lean_closure_set(v___x_4165_, 2, v___x_4160_);
v___x_4166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4166_, 0, v___x_4165_);
lean_ctor_set(v___x_4166_, 1, v___f_4161_);
v___x_4167_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4167_, 0, lean_box(0));
lean_closure_set(v___x_4167_, 1, lean_box(0));
lean_closure_set(v___x_4167_, 2, v___x_4160_);
v___x_4168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4168_, 0, v___x_4166_);
lean_ctor_set(v___x_4168_, 1, v___x_4167_);
lean_ctor_set(v___x_4168_, 2, v___f_4162_);
lean_ctor_set(v___x_4168_, 3, v___f_4163_);
lean_ctor_set(v___x_4168_, 4, v___f_4164_);
v___x_4169_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4169_, 0, lean_box(0));
lean_closure_set(v___x_4169_, 1, lean_box(0));
lean_closure_set(v___x_4169_, 2, v___x_4160_);
v___x_4170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4170_, 0, v___x_4168_);
lean_ctor_set(v___x_4170_, 1, v___x_4169_);
v_toApplicative_4171_ = lean_ctor_get(v_inst_4146_, 0);
lean_inc_ref(v_toApplicative_4171_);
v_toBind_4172_ = lean_ctor_get(v_inst_4146_, 1);
lean_inc_n(v_toBind_4172_, 2);
lean_dec_ref(v_inst_4146_);
v_toPure_4173_ = lean_ctor_get(v_toApplicative_4171_, 1);
lean_inc_n(v_toPure_4173_, 2);
lean_dec_ref(v_toApplicative_4171_);
v___f_4174_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4174_, 0, v_toPure_4173_);
v___f_4175_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4175_, 0, v_toPure_4173_);
v___f_4176_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4176_, 0, v___y_4150_);
lean_closure_set(v___f_4176_, 1, v_toBind_4172_);
lean_closure_set(v___f_4176_, 2, v___f_4175_);
v___x_138__overap_4177_ = l_Lean_ImportedConsts_forM___redArg(v___x_4170_, v___y_4148_, v___f_4176_);
v___x_4178_ = lean_apply_1(v___x_138__overap_4177_, v___y_4149_);
v___x_4179_ = lean_apply_4(v_toBind_4172_, lean_box(0), lean_box(0), v___x_4178_, v___f_4174_);
return v___x_4179_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4180_){
_start:
{
lean_object* v___f_4181_; 
v___f_4181_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4181_, 0, v_inst_4180_);
return v___f_4181_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4182_, lean_object* v_00_u03b1_4183_, lean_object* v_inst_4184_){
_start:
{
lean_object* v___f_4185_; 
v___f_4185_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4185_, 0, v_inst_4184_);
return v___f_4185_;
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
