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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(lean_object* v_path_511_, lean_object* v_as_512_, size_t v_sz_513_, size_t v_i_514_, lean_object* v_b_515_){
_start:
{
uint8_t v___x_516_; 
v___x_516_ = lean_usize_dec_lt(v_i_514_, v_sz_513_);
if (v___x_516_ == 0)
{
lean_inc_ref(v_b_515_);
return v_b_515_;
}
else
{
lean_object* v_a_517_; lean_object* v_snd_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_533_; 
v_a_517_ = lean_array_uget(v_as_512_, v_i_514_);
v_snd_518_ = lean_ctor_get(v_a_517_, 1);
v_isSharedCheck_533_ = !lean_is_exclusive(v_a_517_);
if (v_isSharedCheck_533_ == 0)
{
lean_object* v_unused_534_; 
v_unused_534_ = lean_ctor_get(v_a_517_, 0);
lean_dec(v_unused_534_);
v___x_520_ = v_a_517_;
v_isShared_521_ = v_isSharedCheck_533_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_snd_518_);
lean_dec(v_a_517_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_533_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_522_ = lean_box(0);
v___x_523_ = lean_array_get_size(v_path_511_);
v___x_524_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_snd_518_, v_path_511_, v___x_523_);
lean_dec(v_snd_518_);
if (lean_obj_tag(v___x_524_) == 0)
{
lean_object* v___x_525_; size_t v___x_526_; size_t v___x_527_; 
lean_del_object(v___x_520_);
v___x_525_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___closed__0));
v___x_526_ = ((size_t)1ULL);
v___x_527_ = lean_usize_add(v_i_514_, v___x_526_);
v_i_514_ = v___x_527_;
v_b_515_ = v___x_525_;
goto _start;
}
else
{
lean_object* v___x_529_; lean_object* v___x_531_; 
v___x_529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_529_, 0, v___x_524_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 1, v___x_522_);
lean_ctor_set(v___x_520_, 0, v___x_529_);
v___x_531_ = v___x_520_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___x_529_);
lean_ctor_set(v_reuseFailAlloc_532_, 1, v___x_522_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___boxed(lean_object* v_path_535_, lean_object* v_as_536_, lean_object* v_sz_537_, lean_object* v_i_538_, lean_object* v_b_539_){
_start:
{
size_t v_sz_boxed_540_; size_t v_i_boxed_541_; lean_object* v_res_542_; 
v_sz_boxed_540_ = lean_unbox_usize(v_sz_537_);
lean_dec(v_sz_537_);
v_i_boxed_541_ = lean_unbox_usize(v_i_538_);
lean_dec(v_i_538_);
v_res_542_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(v_path_535_, v_as_536_, v_sz_boxed_540_, v_i_boxed_541_, v_b_539_);
lean_dec_ref(v_b_539_);
lean_dec_ref(v_as_536_);
lean_dec_ref(v_path_535_);
return v_res_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___redArg(lean_object* v_trees_543_, lean_object* v_n_544_){
_start:
{
lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v_path_547_; lean_object* v___x_548_; lean_object* v___x_549_; size_t v_sz_550_; size_t v___x_551_; lean_object* v___x_552_; lean_object* v_fst_553_; 
v___x_545_ = lean_unsigned_to_nat(8u);
v___x_546_ = lean_mk_empty_array_with_capacity(v___x_545_);
v_path_547_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_544_, v___x_546_);
v___x_548_ = lean_box(0);
v___x_549_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg___closed__0));
v_sz_550_ = lean_array_size(v_trees_543_);
v___x_551_ = ((size_t)0ULL);
v___x_552_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(v_path_547_, v_trees_543_, v_sz_550_, v___x_551_, v___x_549_);
lean_dec_ref(v_path_547_);
v_fst_553_ = lean_ctor_get(v___x_552_, 0);
lean_inc(v_fst_553_);
lean_dec_ref(v___x_552_);
if (lean_obj_tag(v_fst_553_) == 0)
{
return v___x_548_;
}
else
{
lean_object* v_val_554_; 
v_val_554_ = lean_ctor_get(v_fst_553_, 0);
lean_inc(v_val_554_);
lean_dec_ref_known(v_fst_553_, 1);
return v_val_554_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___redArg___boxed(lean_object* v_trees_555_, lean_object* v_n_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l_Lean_ConstTrie_findFirst_x3f___redArg(v_trees_555_, v_n_556_);
lean_dec_ref(v_trees_555_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f(lean_object* v_00_u03b1_558_, lean_object* v_trees_559_, lean_object* v_n_560_){
_start:
{
lean_object* v___x_561_; 
v___x_561_ = l_Lean_ConstTrie_findFirst_x3f___redArg(v_trees_559_, v_n_560_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_findFirst_x3f___boxed(lean_object* v_00_u03b1_562_, lean_object* v_trees_563_, lean_object* v_n_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l_Lean_ConstTrie_findFirst_x3f(v_00_u03b1_562_, v_trees_563_, v_n_564_);
lean_dec_ref(v_trees_563_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0(lean_object* v_00_u03b1_566_, lean_object* v_path_567_, lean_object* v_as_568_, size_t v_sz_569_, size_t v_i_570_, lean_object* v_b_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___redArg(v_path_567_, v_as_568_, v_sz_569_, v_i_570_, v_b_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0___boxed(lean_object* v_00_u03b1_573_, lean_object* v_path_574_, lean_object* v_as_575_, lean_object* v_sz_576_, lean_object* v_i_577_, lean_object* v_b_578_){
_start:
{
size_t v_sz_boxed_579_; size_t v_i_boxed_580_; lean_object* v_res_581_; 
v_sz_boxed_579_ = lean_unbox_usize(v_sz_576_);
lean_dec(v_sz_576_);
v_i_boxed_580_ = lean_unbox_usize(v_i_577_);
lean_dec(v_i_577_);
v_res_581_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_findFirst_x3f_spec__0(v_00_u03b1_573_, v_path_574_, v_as_575_, v_sz_boxed_579_, v_i_boxed_580_, v_b_578_);
lean_dec_ref(v_b_578_);
lean_dec_ref(v_as_575_);
lean_dec_ref(v_path_574_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__2(lean_object* v_toApplicative_582_, lean_object* v_children_583_, lean_object* v_inst_584_, lean_object* v___f_585_, lean_object* v_____do__lift_586_){
_start:
{
lean_object* v_toPure_587_; lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v_toPure_587_ = lean_ctor_get(v_toApplicative_582_, 1);
lean_inc(v_toPure_587_);
lean_dec_ref(v_toApplicative_582_);
v___x_588_ = lean_unsigned_to_nat(0u);
v___x_589_ = lean_array_get_size(v_children_583_);
v___x_590_ = lean_nat_dec_lt(v___x_588_, v___x_589_);
if (v___x_590_ == 0)
{
lean_object* v___x_591_; 
lean_dec(v___f_585_);
lean_dec_ref(v_inst_584_);
lean_dec_ref(v_children_583_);
v___x_591_ = lean_apply_2(v_toPure_587_, lean_box(0), v_____do__lift_586_);
return v___x_591_;
}
else
{
size_t v___x_592_; size_t v___x_593_; lean_object* v___x_594_; 
lean_dec(v_toPure_587_);
v___x_592_ = ((size_t)0ULL);
v___x_593_ = lean_usize_of_nat(v___x_589_);
v___x_594_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_584_, v___f_585_, v_children_583_, v___x_592_, v___x_593_, v_____do__lift_586_);
return v___x_594_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg(lean_object* v_inst_595_, lean_object* v_t_596_, lean_object* v_f_597_, lean_object* v_init_598_){
_start:
{
switch(lean_obj_tag(v_t_596_))
{
case 0:
{
lean_object* v_key_599_; lean_object* v_val_600_; lean_object* v___x_601_; 
lean_dec_ref(v_inst_595_);
v_key_599_ = lean_ctor_get(v_t_596_, 0);
lean_inc(v_key_599_);
v_val_600_ = lean_ctor_get(v_t_596_, 1);
lean_inc(v_val_600_);
lean_dec_ref_known(v_t_596_, 2);
v___x_601_ = lean_apply_3(v_f_597_, v_init_598_, v_key_599_, v_val_600_);
return v___x_601_;
}
case 1:
{
lean_object* v_toApplicative_602_; lean_object* v_children_603_; lean_object* v_toPure_604_; lean_object* v___x_605_; lean_object* v___x_606_; uint8_t v___x_607_; 
v_toApplicative_602_ = lean_ctor_get(v_inst_595_, 0);
v_children_603_ = lean_ctor_get(v_t_596_, 1);
lean_inc_ref(v_children_603_);
lean_dec_ref_known(v_t_596_, 2);
v_toPure_604_ = lean_ctor_get(v_toApplicative_602_, 1);
v___x_605_ = lean_unsigned_to_nat(0u);
v___x_606_ = lean_array_get_size(v_children_603_);
v___x_607_ = lean_nat_dec_lt(v___x_605_, v___x_606_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; 
lean_inc(v_toPure_604_);
lean_dec_ref(v_children_603_);
lean_dec(v_f_597_);
lean_dec_ref(v_inst_595_);
v___x_608_ = lean_apply_2(v_toPure_604_, lean_box(0), v_init_598_);
return v___x_608_;
}
else
{
lean_object* v___f_609_; size_t v___x_610_; size_t v___x_611_; lean_object* v___x_612_; 
lean_inc_ref(v_inst_595_);
v___f_609_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_609_, 0, v_inst_595_);
lean_closure_set(v___f_609_, 1, v_f_597_);
v___x_610_ = ((size_t)0ULL);
v___x_611_ = lean_usize_of_nat(v___x_606_);
v___x_612_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_595_, v___f_609_, v_children_603_, v___x_610_, v___x_611_, v_init_598_);
return v___x_612_;
}
}
default: 
{
lean_object* v_toApplicative_613_; lean_object* v_toBind_614_; lean_object* v_key_615_; lean_object* v_val_616_; lean_object* v_children_617_; lean_object* v___f_618_; lean_object* v___f_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_toApplicative_613_ = lean_ctor_get(v_inst_595_, 0);
lean_inc_ref(v_toApplicative_613_);
v_toBind_614_ = lean_ctor_get(v_inst_595_, 1);
lean_inc(v_toBind_614_);
v_key_615_ = lean_ctor_get(v_t_596_, 0);
lean_inc(v_key_615_);
v_val_616_ = lean_ctor_get(v_t_596_, 1);
lean_inc(v_val_616_);
v_children_617_ = lean_ctor_get(v_t_596_, 2);
lean_inc_ref(v_children_617_);
lean_dec_ref_known(v_t_596_, 3);
lean_inc(v_f_597_);
lean_inc_ref(v_inst_595_);
v___f_618_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_618_, 0, v_inst_595_);
lean_closure_set(v___f_618_, 1, v_f_597_);
v___f_619_ = lean_alloc_closure((void*)(l_Lean_ConstTrie_foldlM___redArg___lam__2), 5, 4);
lean_closure_set(v___f_619_, 0, v_toApplicative_613_);
lean_closure_set(v___f_619_, 1, v_children_617_);
lean_closure_set(v___f_619_, 2, v_inst_595_);
lean_closure_set(v___f_619_, 3, v___f_618_);
v___x_620_ = lean_apply_3(v_f_597_, v_init_598_, v_key_615_, v_val_616_);
v___x_621_ = lean_apply_4(v_toBind_614_, lean_box(0), lean_box(0), v___x_620_, v___f_619_);
return v___x_621_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___redArg___lam__0(lean_object* v_inst_622_, lean_object* v_f_623_, lean_object* v_s_624_, lean_object* v_c_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_622_, v_c_625_, v_f_623_, v_s_624_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM(lean_object* v_m_627_, lean_object* v_00_u03b1_628_, lean_object* v_00_u03c3_629_, lean_object* v_inst_630_, lean_object* v_t_631_, lean_object* v_f_632_, lean_object* v_init_633_){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_630_, v_t_631_, v_f_632_, v_init_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_foldlM__unattach_match__1_splitter___redArg(lean_object* v_x_635_, lean_object* v_h__1_636_){
_start:
{
lean_object* v___x_637_; 
v___x_637_ = lean_apply_2(v_h__1_636_, v_x_635_, lean_box(0));
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_foldlM__unattach_match__1_splitter(lean_object* v_00_u03b1_638_, lean_object* v_P_639_, lean_object* v_motive_640_, lean_object* v_x_641_, lean_object* v_h__1_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = lean_apply_2(v_h__1_642_, v_x_641_, lean_box(0));
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(lean_object* v_x_644_){
_start:
{
if (lean_obj_tag(v_x_644_) == 0)
{
return v_x_644_;
}
else
{
lean_object* v_pre_645_; 
v_pre_645_ = lean_ctor_get(v_x_644_, 0);
lean_inc(v_pre_645_);
return v_pre_645_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf___boxed(lean_object* v_x_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_parentOf(v_x_646_);
lean_dec(v_x_646_);
return v_res_647_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(lean_object* v_a_648_, lean_object* v_x_649_){
_start:
{
if (lean_obj_tag(v_x_649_) == 0)
{
uint8_t v___x_650_; 
v___x_650_ = 0;
return v___x_650_;
}
else
{
lean_object* v_key_651_; lean_object* v_tail_652_; uint8_t v___x_653_; 
v_key_651_ = lean_ctor_get(v_x_649_, 0);
v_tail_652_ = lean_ctor_get(v_x_649_, 2);
v___x_653_ = lean_name_eq(v_key_651_, v_a_648_);
if (v___x_653_ == 0)
{
v_x_649_ = v_tail_652_;
goto _start;
}
else
{
return v___x_653_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg___boxed(lean_object* v_a_655_, lean_object* v_x_656_){
_start:
{
uint8_t v_res_657_; lean_object* v_r_658_; 
v_res_657_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_655_, v_x_656_);
lean_dec(v_x_656_);
lean_dec(v_a_655_);
v_r_658_ = lean_box(v_res_657_);
return v_r_658_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(lean_object* v_m_659_, lean_object* v_a_660_){
_start:
{
lean_object* v_buckets_661_; lean_object* v___x_662_; uint64_t v___y_664_; 
v_buckets_661_ = lean_ctor_get(v_m_659_, 1);
v___x_662_ = lean_array_get_size(v_buckets_661_);
if (lean_obj_tag(v_a_660_) == 0)
{
uint64_t v___x_678_; 
v___x_678_ = 1723ULL;
v___y_664_ = v___x_678_;
goto v___jp_663_;
}
else
{
uint64_t v_hash_679_; 
v_hash_679_ = lean_ctor_get_uint64(v_a_660_, sizeof(void*)*2);
v___y_664_ = v_hash_679_;
goto v___jp_663_;
}
v___jp_663_:
{
uint64_t v___x_665_; uint64_t v___x_666_; uint64_t v_fold_667_; uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v___x_670_; size_t v___x_671_; size_t v___x_672_; size_t v___x_673_; size_t v___x_674_; size_t v___x_675_; lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_665_ = 32ULL;
v___x_666_ = lean_uint64_shift_right(v___y_664_, v___x_665_);
v_fold_667_ = lean_uint64_xor(v___y_664_, v___x_666_);
v___x_668_ = 16ULL;
v___x_669_ = lean_uint64_shift_right(v_fold_667_, v___x_668_);
v___x_670_ = lean_uint64_xor(v_fold_667_, v___x_669_);
v___x_671_ = lean_uint64_to_usize(v___x_670_);
v___x_672_ = lean_usize_of_nat(v___x_662_);
v___x_673_ = ((size_t)1ULL);
v___x_674_ = lean_usize_sub(v___x_672_, v___x_673_);
v___x_675_ = lean_usize_land(v___x_671_, v___x_674_);
v___x_676_ = lean_array_uget_borrowed(v_buckets_661_, v___x_675_);
v___x_677_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_660_, v___x_676_);
return v___x_677_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg___boxed(lean_object* v_m_680_, lean_object* v_a_681_){
_start:
{
uint8_t v_res_682_; lean_object* v_r_683_; 
v_res_682_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_680_, v_a_681_);
lean_dec(v_a_681_);
lean_dec_ref(v_m_680_);
v_r_683_ = lean_box(v_res_682_);
return v_r_683_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_684_, lean_object* v_x_685_){
_start:
{
if (lean_obj_tag(v_x_685_) == 0)
{
return v_x_684_;
}
else
{
lean_object* v_key_686_; lean_object* v_value_687_; lean_object* v_tail_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_714_; 
v_key_686_ = lean_ctor_get(v_x_685_, 0);
v_value_687_ = lean_ctor_get(v_x_685_, 1);
v_tail_688_ = lean_ctor_get(v_x_685_, 2);
v_isSharedCheck_714_ = !lean_is_exclusive(v_x_685_);
if (v_isSharedCheck_714_ == 0)
{
v___x_690_ = v_x_685_;
v_isShared_691_ = v_isSharedCheck_714_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_tail_688_);
lean_inc(v_value_687_);
lean_inc(v_key_686_);
lean_dec(v_x_685_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_714_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; uint64_t v___y_694_; 
v___x_692_ = lean_array_get_size(v_x_684_);
if (lean_obj_tag(v_key_686_) == 0)
{
uint64_t v___x_712_; 
v___x_712_ = 1723ULL;
v___y_694_ = v___x_712_;
goto v___jp_693_;
}
else
{
uint64_t v_hash_713_; 
v_hash_713_ = lean_ctor_get_uint64(v_key_686_, sizeof(void*)*2);
v___y_694_ = v_hash_713_;
goto v___jp_693_;
}
v___jp_693_:
{
uint64_t v___x_695_; uint64_t v___x_696_; uint64_t v_fold_697_; uint64_t v___x_698_; uint64_t v___x_699_; uint64_t v___x_700_; size_t v___x_701_; size_t v___x_702_; size_t v___x_703_; size_t v___x_704_; size_t v___x_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
v___x_695_ = 32ULL;
v___x_696_ = lean_uint64_shift_right(v___y_694_, v___x_695_);
v_fold_697_ = lean_uint64_xor(v___y_694_, v___x_696_);
v___x_698_ = 16ULL;
v___x_699_ = lean_uint64_shift_right(v_fold_697_, v___x_698_);
v___x_700_ = lean_uint64_xor(v_fold_697_, v___x_699_);
v___x_701_ = lean_uint64_to_usize(v___x_700_);
v___x_702_ = lean_usize_of_nat(v___x_692_);
v___x_703_ = ((size_t)1ULL);
v___x_704_ = lean_usize_sub(v___x_702_, v___x_703_);
v___x_705_ = lean_usize_land(v___x_701_, v___x_704_);
v___x_706_ = lean_array_uget_borrowed(v_x_684_, v___x_705_);
lean_inc(v___x_706_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 2, v___x_706_);
v___x_708_ = v___x_690_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_key_686_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v_value_687_);
lean_ctor_set(v_reuseFailAlloc_711_, 2, v___x_706_);
v___x_708_ = v_reuseFailAlloc_711_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
lean_object* v___x_709_; 
v___x_709_ = lean_array_uset(v_x_684_, v___x_705_, v___x_708_);
v_x_684_ = v___x_709_;
v_x_685_ = v_tail_688_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(lean_object* v_i_715_, lean_object* v_source_716_, lean_object* v_target_717_){
_start:
{
lean_object* v___x_718_; uint8_t v___x_719_; 
v___x_718_ = lean_array_get_size(v_source_716_);
v___x_719_ = lean_nat_dec_lt(v_i_715_, v___x_718_);
if (v___x_719_ == 0)
{
lean_dec_ref(v_source_716_);
lean_dec(v_i_715_);
return v_target_717_;
}
else
{
lean_object* v_es_720_; lean_object* v___x_721_; lean_object* v_source_722_; lean_object* v_target_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v_es_720_ = lean_array_fget(v_source_716_, v_i_715_);
v___x_721_ = lean_box(0);
v_source_722_ = lean_array_fset(v_source_716_, v_i_715_, v___x_721_);
v_target_723_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_target_717_, v_es_720_);
v___x_724_ = lean_unsigned_to_nat(1u);
v___x_725_ = lean_nat_add(v_i_715_, v___x_724_);
lean_dec(v_i_715_);
v_i_715_ = v___x_725_;
v_source_716_ = v_source_722_;
v_target_717_ = v_target_723_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(lean_object* v_data_727_){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v_nbuckets_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_728_ = lean_array_get_size(v_data_727_);
v___x_729_ = lean_unsigned_to_nat(2u);
v_nbuckets_730_ = lean_nat_mul(v___x_728_, v___x_729_);
v___x_731_ = lean_unsigned_to_nat(0u);
v___x_732_ = lean_box(0);
v___x_733_ = lean_mk_array(v_nbuckets_730_, v___x_732_);
v___x_734_ = lean_array_propagate_mark(v_data_727_, v___x_733_);
v___x_735_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v___x_731_, v_data_727_, v___x_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(lean_object* v_m_736_, lean_object* v_a_737_, lean_object* v_b_738_){
_start:
{
lean_object* v_size_739_; lean_object* v_buckets_740_; lean_object* v___x_741_; uint64_t v___y_743_; 
v_size_739_ = lean_ctor_get(v_m_736_, 0);
v_buckets_740_ = lean_ctor_get(v_m_736_, 1);
v___x_741_ = lean_array_get_size(v_buckets_740_);
if (lean_obj_tag(v_a_737_) == 0)
{
uint64_t v___x_780_; 
v___x_780_ = 1723ULL;
v___y_743_ = v___x_780_;
goto v___jp_742_;
}
else
{
uint64_t v_hash_781_; 
v_hash_781_ = lean_ctor_get_uint64(v_a_737_, sizeof(void*)*2);
v___y_743_ = v_hash_781_;
goto v___jp_742_;
}
v___jp_742_:
{
uint64_t v___x_744_; uint64_t v___x_745_; uint64_t v_fold_746_; uint64_t v___x_747_; uint64_t v___x_748_; uint64_t v___x_749_; size_t v___x_750_; size_t v___x_751_; size_t v___x_752_; size_t v___x_753_; size_t v___x_754_; lean_object* v_bkt_755_; uint8_t v___x_756_; 
v___x_744_ = 32ULL;
v___x_745_ = lean_uint64_shift_right(v___y_743_, v___x_744_);
v_fold_746_ = lean_uint64_xor(v___y_743_, v___x_745_);
v___x_747_ = 16ULL;
v___x_748_ = lean_uint64_shift_right(v_fold_746_, v___x_747_);
v___x_749_ = lean_uint64_xor(v_fold_746_, v___x_748_);
v___x_750_ = lean_uint64_to_usize(v___x_749_);
v___x_751_ = lean_usize_of_nat(v___x_741_);
v___x_752_ = ((size_t)1ULL);
v___x_753_ = lean_usize_sub(v___x_751_, v___x_752_);
v___x_754_ = lean_usize_land(v___x_750_, v___x_753_);
v_bkt_755_ = lean_array_uget_borrowed(v_buckets_740_, v___x_754_);
v___x_756_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_737_, v_bkt_755_);
if (v___x_756_ == 0)
{
lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_777_; 
lean_inc_ref(v_buckets_740_);
lean_inc(v_size_739_);
v_isSharedCheck_777_ = !lean_is_exclusive(v_m_736_);
if (v_isSharedCheck_777_ == 0)
{
lean_object* v_unused_778_; lean_object* v_unused_779_; 
v_unused_778_ = lean_ctor_get(v_m_736_, 1);
lean_dec(v_unused_778_);
v_unused_779_ = lean_ctor_get(v_m_736_, 0);
lean_dec(v_unused_779_);
v___x_758_ = v_m_736_;
v_isShared_759_ = v_isSharedCheck_777_;
goto v_resetjp_757_;
}
else
{
lean_dec(v_m_736_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_777_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_760_; lean_object* v_size_x27_761_; lean_object* v___x_762_; lean_object* v_buckets_x27_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_760_ = lean_unsigned_to_nat(1u);
v_size_x27_761_ = lean_nat_add(v_size_739_, v___x_760_);
lean_dec(v_size_739_);
lean_inc(v_bkt_755_);
v___x_762_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_762_, 0, v_a_737_);
lean_ctor_set(v___x_762_, 1, v_b_738_);
lean_ctor_set(v___x_762_, 2, v_bkt_755_);
v_buckets_x27_763_ = lean_array_uset(v_buckets_740_, v___x_754_, v___x_762_);
v___x_764_ = lean_unsigned_to_nat(4u);
v___x_765_ = lean_nat_mul(v_size_x27_761_, v___x_764_);
v___x_766_ = lean_unsigned_to_nat(3u);
v___x_767_ = lean_nat_div(v___x_765_, v___x_766_);
lean_dec(v___x_765_);
v___x_768_ = lean_array_get_size(v_buckets_x27_763_);
v___x_769_ = lean_nat_dec_le(v___x_767_, v___x_768_);
lean_dec(v___x_767_);
if (v___x_769_ == 0)
{
lean_object* v_val_770_; lean_object* v___x_772_; 
v_val_770_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_763_);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 1, v_val_770_);
lean_ctor_set(v___x_758_, 0, v_size_x27_761_);
v___x_772_ = v___x_758_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_size_x27_761_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_val_770_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
else
{
lean_object* v___x_775_; 
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 1, v_buckets_x27_763_);
lean_ctor_set(v___x_758_, 0, v_size_x27_761_);
v___x_775_ = v___x_758_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_size_x27_761_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_buckets_x27_763_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
else
{
lean_dec(v_b_738_);
lean_dec(v_a_737_);
return v_m_736_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(lean_object* v_cur_784_, lean_object* v_cs_x3f_785_){
_start:
{
lean_object* v___y_787_; 
if (lean_obj_tag(v_cs_x3f_785_) == 0)
{
lean_object* v___x_790_; 
v___x_790_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_787_ = v___x_790_;
goto v___jp_786_;
}
else
{
lean_object* v_val_791_; 
v_val_791_ = lean_ctor_get(v_cs_x3f_785_, 0);
lean_inc(v_val_791_);
lean_dec_ref_known(v_cs_x3f_785_, 1);
v___y_787_ = v_val_791_;
goto v___jp_786_;
}
v___jp_786_:
{
lean_object* v___x_788_; lean_object* v___x_789_; 
v___x_788_ = lean_array_push(v___y_787_, v_cur_784_);
v___x_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
return v___x_789_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(lean_object* v_cur_792_, lean_object* v_a_793_, lean_object* v_x_794_){
_start:
{
if (lean_obj_tag(v_x_794_) == 0)
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v_val_797_; lean_object* v___x_798_; 
v___x_795_ = lean_box(0);
v___x_796_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_792_, v___x_795_);
v_val_797_ = lean_ctor_get(v___x_796_, 0);
lean_inc(v_val_797_);
lean_dec(v___x_796_);
v___x_798_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_798_, 0, v_a_793_);
lean_ctor_set(v___x_798_, 1, v_val_797_);
lean_ctor_set(v___x_798_, 2, v_x_794_);
return v___x_798_;
}
else
{
lean_object* v_key_799_; lean_object* v_value_800_; lean_object* v_tail_801_; lean_object* v___x_803_; uint8_t v_isShared_804_; uint8_t v_isSharedCheck_816_; 
v_key_799_ = lean_ctor_get(v_x_794_, 0);
v_value_800_ = lean_ctor_get(v_x_794_, 1);
v_tail_801_ = lean_ctor_get(v_x_794_, 2);
v_isSharedCheck_816_ = !lean_is_exclusive(v_x_794_);
if (v_isSharedCheck_816_ == 0)
{
v___x_803_ = v_x_794_;
v_isShared_804_ = v_isSharedCheck_816_;
goto v_resetjp_802_;
}
else
{
lean_inc(v_tail_801_);
lean_inc(v_value_800_);
lean_inc(v_key_799_);
lean_dec(v_x_794_);
v___x_803_ = lean_box(0);
v_isShared_804_ = v_isSharedCheck_816_;
goto v_resetjp_802_;
}
v_resetjp_802_:
{
uint8_t v___x_805_; 
v___x_805_ = lean_name_eq(v_key_799_, v_a_793_);
if (v___x_805_ == 0)
{
lean_object* v_tail_806_; lean_object* v___x_808_; 
v_tail_806_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_792_, v_a_793_, v_tail_801_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 2, v_tail_806_);
v___x_808_ = v___x_803_;
goto v_reusejp_807_;
}
else
{
lean_object* v_reuseFailAlloc_809_; 
v_reuseFailAlloc_809_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_809_, 0, v_key_799_);
lean_ctor_set(v_reuseFailAlloc_809_, 1, v_value_800_);
lean_ctor_set(v_reuseFailAlloc_809_, 2, v_tail_806_);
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
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v_val_812_; lean_object* v___x_814_; 
lean_dec(v_key_799_);
v___x_810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_810_, 0, v_value_800_);
v___x_811_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0(v_cur_792_, v___x_810_);
v_val_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_val_812_);
lean_dec(v___x_811_);
if (v_isShared_804_ == 0)
{
lean_ctor_set(v___x_803_, 1, v_val_812_);
lean_ctor_set(v___x_803_, 0, v_a_793_);
v___x_814_ = v___x_803_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_a_793_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v_val_812_);
lean_ctor_set(v_reuseFailAlloc_815_, 2, v_tail_801_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(lean_object* v_cur_817_, lean_object* v_m_818_, lean_object* v_a_819_){
_start:
{
lean_object* v___y_821_; lean_object* v___y_822_; size_t v___y_823_; lean_object* v___y_824_; lean_object* v_size_827_; lean_object* v_buckets_828_; lean_object* v___x_830_; uint8_t v_isShared_831_; uint8_t v_isSharedCheck_875_; 
v_size_827_ = lean_ctor_get(v_m_818_, 0);
v_buckets_828_ = lean_ctor_get(v_m_818_, 1);
v_isSharedCheck_875_ = !lean_is_exclusive(v_m_818_);
if (v_isSharedCheck_875_ == 0)
{
v___x_830_ = v_m_818_;
v_isShared_831_ = v_isSharedCheck_875_;
goto v_resetjp_829_;
}
else
{
lean_inc(v_buckets_828_);
lean_inc(v_size_827_);
lean_dec(v_m_818_);
v___x_830_ = lean_box(0);
v_isShared_831_ = v_isSharedCheck_875_;
goto v_resetjp_829_;
}
v___jp_820_:
{
lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_825_ = lean_array_uset(v___y_822_, v___y_823_, v___y_821_);
v___x_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_826_, 0, v___y_824_);
lean_ctor_set(v___x_826_, 1, v___x_825_);
return v___x_826_;
}
v_resetjp_829_:
{
lean_object* v___x_832_; uint64_t v___y_834_; 
v___x_832_ = lean_array_get_size(v_buckets_828_);
if (lean_obj_tag(v_a_819_) == 0)
{
uint64_t v___x_873_; 
v___x_873_ = 1723ULL;
v___y_834_ = v___x_873_;
goto v___jp_833_;
}
else
{
uint64_t v_hash_874_; 
v_hash_874_ = lean_ctor_get_uint64(v_a_819_, sizeof(void*)*2);
v___y_834_ = v_hash_874_;
goto v___jp_833_;
}
v___jp_833_:
{
uint64_t v___x_835_; uint64_t v___x_836_; uint64_t v_fold_837_; uint64_t v___x_838_; uint64_t v___x_839_; uint64_t v___x_840_; size_t v___x_841_; size_t v___x_842_; size_t v___x_843_; size_t v___x_844_; size_t v___x_845_; lean_object* v_bkt_846_; uint8_t v___x_847_; 
v___x_835_ = 32ULL;
v___x_836_ = lean_uint64_shift_right(v___y_834_, v___x_835_);
v_fold_837_ = lean_uint64_xor(v___y_834_, v___x_836_);
v___x_838_ = 16ULL;
v___x_839_ = lean_uint64_shift_right(v_fold_837_, v___x_838_);
v___x_840_ = lean_uint64_xor(v_fold_837_, v___x_839_);
v___x_841_ = lean_uint64_to_usize(v___x_840_);
v___x_842_ = lean_usize_of_nat(v___x_832_);
v___x_843_ = ((size_t)1ULL);
v___x_844_ = lean_usize_sub(v___x_842_, v___x_843_);
v___x_845_ = lean_usize_land(v___x_841_, v___x_844_);
v_bkt_846_ = lean_array_uget_borrowed(v_buckets_828_, v___x_845_);
v___x_847_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_819_, v_bkt_846_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v_size_x27_851_; lean_object* v___x_852_; lean_object* v_buckets_x27_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_848_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___x_849_ = lean_array_push(v___x_848_, v_cur_817_);
v___x_850_ = lean_unsigned_to_nat(1u);
v_size_x27_851_ = lean_nat_add(v_size_827_, v___x_850_);
lean_dec(v_size_827_);
lean_inc(v_bkt_846_);
v___x_852_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_852_, 0, v_a_819_);
lean_ctor_set(v___x_852_, 1, v___x_849_);
lean_ctor_set(v___x_852_, 2, v_bkt_846_);
v_buckets_x27_853_ = lean_array_uset(v_buckets_828_, v___x_845_, v___x_852_);
v___x_854_ = lean_unsigned_to_nat(4u);
v___x_855_ = lean_nat_mul(v_size_x27_851_, v___x_854_);
v___x_856_ = lean_unsigned_to_nat(3u);
v___x_857_ = lean_nat_div(v___x_855_, v___x_856_);
lean_dec(v___x_855_);
v___x_858_ = lean_array_get_size(v_buckets_x27_853_);
v___x_859_ = lean_nat_dec_le(v___x_857_, v___x_858_);
lean_dec(v___x_857_);
if (v___x_859_ == 0)
{
lean_object* v_val_860_; lean_object* v___x_862_; 
v_val_860_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_853_);
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 1, v_val_860_);
lean_ctor_set(v___x_830_, 0, v_size_x27_851_);
v___x_862_ = v___x_830_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_size_x27_851_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v_val_860_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
else
{
lean_object* v___x_865_; 
if (v_isShared_831_ == 0)
{
lean_ctor_set(v___x_830_, 1, v_buckets_x27_853_);
lean_ctor_set(v___x_830_, 0, v_size_x27_851_);
v___x_865_ = v___x_830_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_size_x27_851_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v_buckets_x27_853_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
}
}
}
else
{
lean_object* v___x_867_; lean_object* v_buckets_x27_868_; lean_object* v_bkt_x27_869_; uint8_t v___x_870_; 
lean_inc(v_bkt_846_);
lean_del_object(v___x_830_);
v___x_867_ = lean_box(0);
v_buckets_x27_868_ = lean_array_uset(v_buckets_828_, v___x_845_, v___x_867_);
lean_inc(v_a_819_);
v_bkt_x27_869_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4(v_cur_817_, v_a_819_, v_bkt_846_);
v___x_870_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_819_, v_bkt_x27_869_);
lean_dec(v_a_819_);
if (v___x_870_ == 0)
{
lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_871_ = lean_unsigned_to_nat(1u);
v___x_872_ = lean_nat_sub(v_size_827_, v___x_871_);
lean_dec(v_size_827_);
v___y_821_ = v_bkt_x27_869_;
v___y_822_ = v_buckets_x27_868_;
v___y_823_ = v___x_845_;
v___y_824_ = v___x_872_;
goto v___jp_820_;
}
else
{
v___y_821_ = v_bkt_x27_869_;
v___y_822_ = v_buckets_x27_868_;
v___y_823_ = v___x_845_;
v___y_824_ = v_size_827_;
goto v___jp_820_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(lean_object* v_b_876_, lean_object* v_cur_877_){
_start:
{
lean_object* v___x_878_; uint8_t v___x_879_; 
v___x_878_ = lean_box(0);
v___x_879_ = lean_name_eq(v_cur_877_, v___x_878_);
if (v___x_879_ == 0)
{
lean_object* v_values_880_; lean_object* v_seen_881_; lean_object* v_children_882_; uint8_t v___x_883_; 
v_values_880_ = lean_ctor_get(v_b_876_, 0);
v_seen_881_ = lean_ctor_get(v_b_876_, 1);
v_children_882_ = lean_ctor_get(v_b_876_, 2);
v___x_883_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_seen_881_, v_cur_877_);
if (v___x_883_ == 0)
{
lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_897_; 
lean_inc_ref(v_children_882_);
lean_inc_ref(v_seen_881_);
lean_inc_ref(v_values_880_);
v_isSharedCheck_897_ = !lean_is_exclusive(v_b_876_);
if (v_isSharedCheck_897_ == 0)
{
lean_object* v_unused_898_; lean_object* v_unused_899_; lean_object* v_unused_900_; 
v_unused_898_ = lean_ctor_get(v_b_876_, 2);
lean_dec(v_unused_898_);
v_unused_899_ = lean_ctor_get(v_b_876_, 1);
lean_dec(v_unused_899_);
v_unused_900_ = lean_ctor_get(v_b_876_, 0);
lean_dec(v_unused_900_);
v___x_885_ = v_b_876_;
v_isShared_886_ = v_isSharedCheck_897_;
goto v_resetjp_884_;
}
else
{
lean_dec(v_b_876_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_897_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___y_890_; 
v___x_887_ = lean_box(0);
lean_inc(v_cur_877_);
v___x_888_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_seen_881_, v_cur_877_, v___x_887_);
if (lean_obj_tag(v_cur_877_) == 0)
{
v___y_890_ = v_cur_877_;
goto v___jp_889_;
}
else
{
lean_object* v_pre_896_; 
v_pre_896_ = lean_ctor_get(v_cur_877_, 0);
lean_inc(v_pre_896_);
v___y_890_ = v_pre_896_;
goto v___jp_889_;
}
v___jp_889_:
{
lean_object* v___x_891_; lean_object* v___x_893_; 
lean_inc(v___y_890_);
v___x_891_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2(v_cur_877_, v_children_882_, v___y_890_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 2, v___x_891_);
lean_ctor_set(v___x_885_, 1, v___x_888_);
v___x_893_ = v___x_885_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_values_880_);
lean_ctor_set(v_reuseFailAlloc_895_, 1, v___x_888_);
lean_ctor_set(v_reuseFailAlloc_895_, 2, v___x_891_);
v___x_893_ = v_reuseFailAlloc_895_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
v_b_876_ = v___x_893_;
v_cur_877_ = v___y_890_;
goto _start;
}
}
}
}
else
{
lean_dec(v_cur_877_);
return v_b_876_;
}
}
else
{
lean_dec(v_cur_877_);
return v_b_876_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName(lean_object* v_00_u03b1_901_, lean_object* v_b_902_, lean_object* v_cur_903_){
_start:
{
lean_object* v___x_904_; 
v___x_904_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_902_, v_cur_903_);
return v___x_904_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(lean_object* v_00_u03b2_905_, lean_object* v_m_906_, lean_object* v_a_907_){
_start:
{
uint8_t v___x_908_; 
v___x_908_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___redArg(v_m_906_, v_a_907_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0___boxed(lean_object* v_00_u03b2_909_, lean_object* v_m_910_, lean_object* v_a_911_){
_start:
{
uint8_t v_res_912_; lean_object* v_r_913_; 
v_res_912_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0(v_00_u03b2_909_, v_m_910_, v_a_911_);
lean_dec(v_a_911_);
lean_dec_ref(v_m_910_);
v_r_913_ = lean_box(v_res_912_);
return v_r_913_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1(lean_object* v_00_u03b2_914_, lean_object* v_m_915_, lean_object* v_a_916_, lean_object* v_b_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1___redArg(v_m_915_, v_a_916_, v_b_917_);
return v___x_918_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(lean_object* v_00_u03b2_919_, lean_object* v_a_920_, lean_object* v_x_921_){
_start:
{
uint8_t v___x_922_; 
v___x_922_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_920_, v_x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_923_, lean_object* v_a_924_, lean_object* v_x_925_){
_start:
{
uint8_t v_res_926_; lean_object* v_r_927_; 
v_res_926_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0(v_00_u03b2_923_, v_a_924_, v_x_925_);
lean_dec(v_x_925_);
lean_dec(v_a_924_);
v_r_927_ = lean_box(v_res_926_);
return v_r_927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2(lean_object* v_00_u03b2_928_, lean_object* v_data_929_){
_start:
{
lean_object* v___x_930_; 
v___x_930_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_data_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_931_, lean_object* v_i_932_, lean_object* v_source_933_, lean_object* v_target_934_){
_start:
{
lean_object* v___x_935_; 
v___x_935_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3___redArg(v_i_932_, v_source_933_, v_target_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_936_, lean_object* v_x_937_, lean_object* v_x_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2_spec__3_spec__5___redArg(v_x_937_, v_x_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(lean_object* v_a_940_, lean_object* v_x_941_){
_start:
{
if (lean_obj_tag(v_x_941_) == 0)
{
lean_object* v___x_942_; 
v___x_942_ = lean_box(0);
return v___x_942_;
}
else
{
lean_object* v_key_943_; lean_object* v_value_944_; lean_object* v_tail_945_; uint8_t v___x_946_; 
v_key_943_ = lean_ctor_get(v_x_941_, 0);
v_value_944_ = lean_ctor_get(v_x_941_, 1);
v_tail_945_ = lean_ctor_get(v_x_941_, 2);
v___x_946_ = lean_name_eq(v_key_943_, v_a_940_);
if (v___x_946_ == 0)
{
v_x_941_ = v_tail_945_;
goto _start;
}
else
{
lean_object* v___x_948_; 
lean_inc(v_value_944_);
v___x_948_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_948_, 0, v_value_944_);
return v___x_948_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg___boxed(lean_object* v_a_949_, lean_object* v_x_950_){
_start:
{
lean_object* v_res_951_; 
v_res_951_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_949_, v_x_950_);
lean_dec(v_x_950_);
lean_dec(v_a_949_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(lean_object* v_m_952_, lean_object* v_a_953_){
_start:
{
lean_object* v_buckets_954_; lean_object* v___x_955_; uint64_t v___y_957_; 
v_buckets_954_ = lean_ctor_get(v_m_952_, 1);
v___x_955_ = lean_array_get_size(v_buckets_954_);
if (lean_obj_tag(v_a_953_) == 0)
{
uint64_t v___x_971_; 
v___x_971_ = 1723ULL;
v___y_957_ = v___x_971_;
goto v___jp_956_;
}
else
{
uint64_t v_hash_972_; 
v_hash_972_ = lean_ctor_get_uint64(v_a_953_, sizeof(void*)*2);
v___y_957_ = v_hash_972_;
goto v___jp_956_;
}
v___jp_956_:
{
uint64_t v___x_958_; uint64_t v___x_959_; uint64_t v_fold_960_; uint64_t v___x_961_; uint64_t v___x_962_; uint64_t v___x_963_; size_t v___x_964_; size_t v___x_965_; size_t v___x_966_; size_t v___x_967_; size_t v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_958_ = 32ULL;
v___x_959_ = lean_uint64_shift_right(v___y_957_, v___x_958_);
v_fold_960_ = lean_uint64_xor(v___y_957_, v___x_959_);
v___x_961_ = 16ULL;
v___x_962_ = lean_uint64_shift_right(v_fold_960_, v___x_961_);
v___x_963_ = lean_uint64_xor(v_fold_960_, v___x_962_);
v___x_964_ = lean_uint64_to_usize(v___x_963_);
v___x_965_ = lean_usize_of_nat(v___x_955_);
v___x_966_ = ((size_t)1ULL);
v___x_967_ = lean_usize_sub(v___x_965_, v___x_966_);
v___x_968_ = lean_usize_land(v___x_964_, v___x_967_);
v___x_969_ = lean_array_uget_borrowed(v_buckets_954_, v___x_968_);
v___x_970_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_953_, v___x_969_);
return v___x_970_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg___boxed(lean_object* v_m_973_, lean_object* v_a_974_){
_start:
{
lean_object* v_res_975_; 
v_res_975_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_973_, v_a_974_);
lean_dec(v_a_974_);
lean_dec_ref(v_m_973_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(lean_object* v_hi_976_, lean_object* v_pivot_977_, lean_object* v_as_978_, lean_object* v_i_979_, lean_object* v_k_980_){
_start:
{
uint64_t v___y_982_; uint64_t v___y_983_; uint64_t v___y_994_; lean_object* v___y_995_; uint64_t v___y_999_; lean_object* v___y_1002_; uint8_t v___x_1005_; 
v___x_1005_ = lean_nat_dec_lt(v_k_980_, v_hi_976_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
lean_dec(v_k_980_);
v___x_1006_ = lean_array_fswap(v_as_978_, v_i_979_, v_hi_976_);
v___x_1007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1007_, 0, v_i_979_);
lean_ctor_set(v___x_1007_, 1, v___x_1006_);
return v___x_1007_;
}
else
{
lean_object* v___x_1008_; lean_object* v_key_1009_; 
v___x_1008_ = lean_array_fget_borrowed(v_as_978_, v_k_980_);
v_key_1009_ = lean_ctor_get(v___x_1008_, 0);
lean_inc(v_key_1009_);
v___y_1002_ = v_key_1009_;
goto v___jp_1001_;
}
v___jp_981_:
{
uint8_t v___x_984_; 
v___x_984_ = lean_uint64_dec_lt(v___y_982_, v___y_983_);
if (v___x_984_ == 0)
{
lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_985_ = lean_unsigned_to_nat(1u);
v___x_986_ = lean_nat_add(v_k_980_, v___x_985_);
lean_dec(v_k_980_);
v_k_980_ = v___x_986_;
goto _start;
}
else
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_988_ = lean_array_fswap(v_as_978_, v_i_979_, v_k_980_);
v___x_989_ = lean_unsigned_to_nat(1u);
v___x_990_ = lean_nat_add(v_i_979_, v___x_989_);
lean_dec(v_i_979_);
v___x_991_ = lean_nat_add(v_k_980_, v___x_989_);
lean_dec(v_k_980_);
v_as_978_ = v___x_988_;
v_i_979_ = v___x_990_;
v_k_980_ = v___x_991_;
goto _start;
}
}
v___jp_993_:
{
if (lean_obj_tag(v___y_995_) == 0)
{
uint64_t v___x_996_; 
v___x_996_ = 1723ULL;
v___y_982_ = v___y_994_;
v___y_983_ = v___x_996_;
goto v___jp_981_;
}
else
{
uint64_t v_hash_997_; 
v_hash_997_ = lean_ctor_get_uint64(v___y_995_, sizeof(void*)*2);
v___y_982_ = v___y_994_;
v___y_983_ = v_hash_997_;
goto v___jp_981_;
}
}
v___jp_998_:
{
lean_object* v_key_1000_; 
v_key_1000_ = lean_ctor_get(v_pivot_977_, 0);
v___y_994_ = v___y_999_;
v___y_995_ = v_key_1000_;
goto v___jp_993_;
}
v___jp_1001_:
{
if (lean_obj_tag(v___y_1002_) == 0)
{
uint64_t v___x_1003_; 
v___x_1003_ = 1723ULL;
v___y_999_ = v___x_1003_;
goto v___jp_998_;
}
else
{
uint64_t v_hash_1004_; 
v_hash_1004_ = lean_ctor_get_uint64(v___y_1002_, sizeof(void*)*2);
lean_dec(v___y_1002_);
v___y_999_ = v_hash_1004_;
goto v___jp_998_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg___boxed(lean_object* v_hi_1010_, lean_object* v_pivot_1011_, lean_object* v_as_1012_, lean_object* v_i_1013_, lean_object* v_k_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1010_, v_pivot_1011_, v_as_1012_, v_i_1013_, v_k_1014_);
lean_dec_ref(v_pivot_1011_);
lean_dec(v_hi_1010_);
return v_res_1015_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(lean_object* v_c_u2081_1016_, lean_object* v_c_u2082_1017_){
_start:
{
uint64_t v___y_1019_; lean_object* v___y_1020_; uint64_t v___y_1026_; lean_object* v___y_1029_; lean_object* v_key_1032_; 
v_key_1032_ = lean_ctor_get(v_c_u2081_1016_, 0);
v___y_1029_ = v_key_1032_;
goto v___jp_1028_;
v___jp_1018_:
{
if (lean_obj_tag(v___y_1020_) == 0)
{
uint64_t v___x_1021_; uint8_t v___x_1022_; 
v___x_1021_ = 1723ULL;
v___x_1022_ = lean_uint64_dec_lt(v___y_1019_, v___x_1021_);
return v___x_1022_;
}
else
{
uint64_t v_hash_1023_; uint8_t v___x_1024_; 
v_hash_1023_ = lean_ctor_get_uint64(v___y_1020_, sizeof(void*)*2);
v___x_1024_ = lean_uint64_dec_lt(v___y_1019_, v_hash_1023_);
return v___x_1024_;
}
}
v___jp_1025_:
{
lean_object* v_key_1027_; 
v_key_1027_ = lean_ctor_get(v_c_u2082_1017_, 0);
v___y_1019_ = v___y_1026_;
v___y_1020_ = v_key_1027_;
goto v___jp_1018_;
}
v___jp_1028_:
{
if (lean_obj_tag(v___y_1029_) == 0)
{
uint64_t v___x_1030_; 
v___x_1030_ = 1723ULL;
v___y_1026_ = v___x_1030_;
goto v___jp_1025_;
}
else
{
uint64_t v_hash_1031_; 
v_hash_1031_ = lean_ctor_get_uint64(v___y_1029_, sizeof(void*)*2);
v___y_1026_ = v_hash_1031_;
goto v___jp_1025_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0___boxed(lean_object* v_c_u2081_1033_, lean_object* v_c_u2082_1034_){
_start:
{
uint8_t v_res_1035_; lean_object* v_r_1036_; 
v_res_1035_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v_c_u2081_1033_, v_c_u2082_1034_);
lean_dec_ref(v_c_u2082_1034_);
lean_dec_ref(v_c_u2081_1033_);
v_r_1036_ = lean_box(v_res_1035_);
return v_r_1036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(lean_object* v_n_1037_, lean_object* v_as_1038_, lean_object* v_lo_1039_, lean_object* v_hi_1040_){
_start:
{
lean_object* v___y_1042_; uint8_t v___x_1052_; 
v___x_1052_ = lean_nat_dec_lt(v_lo_1039_, v_hi_1040_);
if (v___x_1052_ == 0)
{
lean_dec(v_lo_1039_);
return v_as_1038_;
}
else
{
lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v_mid_1055_; lean_object* v___y_1057_; lean_object* v___y_1063_; lean_object* v___x_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; 
v___x_1053_ = lean_nat_add(v_lo_1039_, v_hi_1040_);
v___x_1054_ = lean_unsigned_to_nat(1u);
v_mid_1055_ = lean_nat_shiftr(v___x_1053_, v___x_1054_);
lean_dec(v___x_1053_);
v___x_1068_ = lean_array_fget_borrowed(v_as_1038_, v_mid_1055_);
v___x_1069_ = lean_array_fget_borrowed(v_as_1038_, v_lo_1039_);
v___x_1070_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1068_, v___x_1069_);
if (v___x_1070_ == 0)
{
v___y_1063_ = v_as_1038_;
goto v___jp_1062_;
}
else
{
lean_object* v___x_1071_; 
v___x_1071_ = lean_array_fswap(v_as_1038_, v_lo_1039_, v_mid_1055_);
v___y_1063_ = v___x_1071_;
goto v___jp_1062_;
}
v___jp_1056_:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1058_ = lean_array_fget_borrowed(v___y_1057_, v_mid_1055_);
v___x_1059_ = lean_array_fget_borrowed(v___y_1057_, v_hi_1040_);
v___x_1060_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1058_, v___x_1059_);
if (v___x_1060_ == 0)
{
lean_dec(v_mid_1055_);
v___y_1042_ = v___y_1057_;
goto v___jp_1041_;
}
else
{
lean_object* v___x_1061_; 
v___x_1061_ = lean_array_fswap(v___y_1057_, v_mid_1055_, v_hi_1040_);
lean_dec(v_mid_1055_);
v___y_1042_ = v___x_1061_;
goto v___jp_1041_;
}
}
v___jp_1062_:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
v___x_1064_ = lean_array_fget_borrowed(v___y_1063_, v_hi_1040_);
v___x_1065_ = lean_array_fget_borrowed(v___y_1063_, v_lo_1039_);
v___x_1066_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___lam__0(v___x_1064_, v___x_1065_);
if (v___x_1066_ == 0)
{
v___y_1057_ = v___y_1063_;
goto v___jp_1056_;
}
else
{
lean_object* v___x_1067_; 
v___x_1067_ = lean_array_fswap(v___y_1063_, v_lo_1039_, v_hi_1040_);
v___y_1057_ = v___x_1067_;
goto v___jp_1056_;
}
}
}
v___jp_1041_:
{
lean_object* v_pivot_1043_; lean_object* v___x_1044_; lean_object* v_fst_1045_; lean_object* v_snd_1046_; uint8_t v___x_1047_; 
v_pivot_1043_ = lean_array_fget(v___y_1042_, v_hi_1040_);
lean_inc_n(v_lo_1039_, 2);
v___x_1044_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1040_, v_pivot_1043_, v___y_1042_, v_lo_1039_, v_lo_1039_);
lean_dec(v_pivot_1043_);
v_fst_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc(v_fst_1045_);
v_snd_1046_ = lean_ctor_get(v___x_1044_, 1);
lean_inc(v_snd_1046_);
lean_dec_ref(v___x_1044_);
v___x_1047_ = lean_nat_dec_le(v_hi_1040_, v_fst_1045_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1048_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1037_, v_snd_1046_, v_lo_1039_, v_fst_1045_);
v___x_1049_ = lean_unsigned_to_nat(1u);
v___x_1050_ = lean_nat_add(v_fst_1045_, v___x_1049_);
lean_dec(v_fst_1045_);
v_as_1038_ = v___x_1048_;
v_lo_1039_ = v___x_1050_;
goto _start;
}
else
{
lean_dec(v_fst_1045_);
lean_dec(v_lo_1039_);
return v_snd_1046_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg___boxed(lean_object* v_n_1072_, lean_object* v_as_1073_, lean_object* v_lo_1074_, lean_object* v_hi_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1072_, v_as_1073_, v_lo_1074_, v_hi_1075_);
lean_dec(v_hi_1075_);
lean_dec(v_n_1072_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(lean_object* v_b_1077_, lean_object* v_key_1078_, lean_object* v_x_1079_){
_start:
{
lean_object* v_zero_1080_; uint8_t v_isZero_1081_; 
v_zero_1080_ = lean_unsigned_to_nat(0u);
v_isZero_1081_ = lean_nat_dec_eq(v_x_1079_, v_zero_1080_);
if (v_isZero_1081_ == 1)
{
lean_object* v_values_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; 
v_values_1082_ = lean_ctor_get(v_b_1077_, 0);
v___x_1083_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1082_, v_key_1078_);
v___x_1084_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___x_1085_ = l_Lean_ConstTrie_mk___redArg(v_key_1078_, v___x_1083_, v___x_1084_);
lean_dec(v___x_1083_);
return v___x_1085_;
}
else
{
lean_object* v_values_1086_; lean_object* v_children_1087_; lean_object* v___y_1089_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; lean_object* v___y_1096_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; lean_object* v_one_1104_; lean_object* v_n_1105_; lean_object* v___y_1107_; lean_object* v___x_1115_; 
v_values_1086_ = lean_ctor_get(v_b_1077_, 0);
v_children_1087_ = lean_ctor_get(v_b_1077_, 2);
v_one_1104_ = lean_unsigned_to_nat(1u);
v_n_1105_ = lean_nat_sub(v_x_1079_, v_one_1104_);
v___x_1115_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_children_1087_, v_key_1078_);
if (lean_obj_tag(v___x_1115_) == 0)
{
lean_object* v___x_1116_; 
v___x_1116_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__2_spec__4___lam__0___closed__0));
v___y_1107_ = v___x_1116_;
goto v___jp_1106_;
}
else
{
lean_object* v_val_1117_; 
v_val_1117_ = lean_ctor_get(v___x_1115_, 0);
lean_inc(v_val_1117_);
lean_dec_ref_known(v___x_1115_, 1);
v___y_1107_ = v_val_1117_;
goto v___jp_1106_;
}
v___jp_1088_:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_values_1086_, v_key_1078_);
v___x_1091_ = l_Lean_ConstTrie_mk___redArg(v_key_1078_, v___x_1090_, v___y_1089_);
lean_dec(v___x_1090_);
return v___x_1091_;
}
v___jp_1092_:
{
lean_object* v___x_1097_; 
v___x_1097_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_);
lean_dec(v___y_1096_);
lean_dec(v___y_1093_);
v___y_1089_ = v___x_1097_;
goto v___jp_1088_;
}
v___jp_1098_:
{
uint8_t v___x_1103_; 
v___x_1103_ = lean_nat_dec_le(v___y_1102_, v___y_1099_);
if (v___x_1103_ == 0)
{
lean_dec(v___y_1099_);
lean_inc(v___y_1102_);
v___y_1093_ = v___y_1100_;
v___y_1094_ = v___y_1101_;
v___y_1095_ = v___y_1102_;
v___y_1096_ = v___y_1102_;
goto v___jp_1092_;
}
else
{
v___y_1093_ = v___y_1100_;
v___y_1094_ = v___y_1101_;
v___y_1095_ = v___y_1102_;
v___y_1096_ = v___y_1099_;
goto v___jp_1092_;
}
}
v___jp_1106_:
{
size_t v_sz_1108_; size_t v___x_1109_; lean_object* v_children_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v_sz_1108_ = lean_array_size(v___y_1107_);
v___x_1109_ = ((size_t)0ULL);
v_children_1110_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1077_, v_n_1105_, v_sz_1108_, v___x_1109_, v___y_1107_);
lean_dec(v_n_1105_);
v___x_1111_ = lean_array_get_size(v_children_1110_);
v___x_1112_ = lean_nat_dec_eq(v___x_1111_, v_zero_1080_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1113_ = lean_nat_sub(v___x_1111_, v_one_1104_);
v___x_1114_ = lean_nat_dec_le(v_zero_1080_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_inc(v___x_1113_);
v___y_1099_ = v___x_1113_;
v___y_1100_ = v___x_1111_;
v___y_1101_ = v_children_1110_;
v___y_1102_ = v___x_1113_;
goto v___jp_1098_;
}
else
{
v___y_1099_ = v___x_1113_;
v___y_1100_ = v___x_1111_;
v___y_1101_ = v_children_1110_;
v___y_1102_ = v_zero_1080_;
goto v___jp_1098_;
}
}
else
{
v___y_1089_ = v_children_1110_;
goto v___jp_1088_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(lean_object* v_b_1118_, lean_object* v_n_1119_, size_t v_sz_1120_, size_t v_i_1121_, lean_object* v_bs_1122_){
_start:
{
uint8_t v___x_1123_; 
v___x_1123_ = lean_usize_dec_lt(v_i_1121_, v_sz_1120_);
if (v___x_1123_ == 0)
{
return v_bs_1122_;
}
else
{
lean_object* v_v_1124_; lean_object* v___x_1125_; lean_object* v_bs_x27_1126_; lean_object* v___x_1127_; size_t v___x_1128_; size_t v___x_1129_; lean_object* v___x_1130_; 
v_v_1124_ = lean_array_uget(v_bs_1122_, v_i_1121_);
v___x_1125_ = lean_unsigned_to_nat(0u);
v_bs_x27_1126_ = lean_array_uset(v_bs_1122_, v_i_1121_, v___x_1125_);
v___x_1127_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1118_, v_v_1124_, v_n_1119_);
v___x_1128_ = ((size_t)1ULL);
v___x_1129_ = lean_usize_add(v_i_1121_, v___x_1128_);
v___x_1130_ = lean_array_uset(v_bs_x27_1126_, v_i_1121_, v___x_1127_);
v_i_1121_ = v___x_1129_;
v_bs_1122_ = v___x_1130_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg___boxed(lean_object* v_b_1132_, lean_object* v_n_1133_, lean_object* v_sz_1134_, lean_object* v_i_1135_, lean_object* v_bs_1136_){
_start:
{
size_t v_sz_boxed_1137_; size_t v_i_boxed_1138_; lean_object* v_res_1139_; 
v_sz_boxed_1137_ = lean_unbox_usize(v_sz_1134_);
lean_dec(v_sz_1134_);
v_i_boxed_1138_ = lean_unbox_usize(v_i_1135_);
lean_dec(v_i_1135_);
v_res_1139_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1132_, v_n_1133_, v_sz_boxed_1137_, v_i_boxed_1138_, v_bs_1136_);
lean_dec(v_n_1133_);
lean_dec_ref(v_b_1132_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg___boxed(lean_object* v_b_1140_, lean_object* v_key_1141_, lean_object* v_x_1142_){
_start:
{
lean_object* v_res_1143_; 
v_res_1143_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1140_, v_key_1141_, v_x_1142_);
lean_dec(v_x_1142_);
lean_dec_ref(v_b_1140_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(lean_object* v_00_u03b1_1144_, lean_object* v_b_1145_, lean_object* v_key_1146_, lean_object* v_x_1147_){
_start:
{
lean_object* v___x_1148_; 
v___x_1148_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v_b_1145_, v_key_1146_, v_x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___boxed(lean_object* v_00_u03b1_1149_, lean_object* v_b_1150_, lean_object* v_key_1151_, lean_object* v_x_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie(v_00_u03b1_1149_, v_b_1150_, v_key_1151_, v_x_1152_);
lean_dec(v_x_1152_);
lean_dec_ref(v_b_1150_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(lean_object* v_00_u03b2_1154_, lean_object* v_m_1155_, lean_object* v_a_1156_){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___redArg(v_m_1155_, v_a_1156_);
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0___boxed(lean_object* v_00_u03b2_1158_, lean_object* v_m_1159_, lean_object* v_a_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0(v_00_u03b2_1158_, v_m_1159_, v_a_1160_);
lean_dec(v_a_1160_);
lean_dec_ref(v_m_1159_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(lean_object* v_00_u03b1_1162_, lean_object* v_b_1163_, lean_object* v_n_1164_, size_t v_sz_1165_, size_t v_i_1166_, lean_object* v_bs_1167_){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___redArg(v_b_1163_, v_n_1164_, v_sz_1165_, v_i_1166_, v_bs_1167_);
return v___x_1168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1___boxed(lean_object* v_00_u03b1_1169_, lean_object* v_b_1170_, lean_object* v_n_1171_, lean_object* v_sz_1172_, lean_object* v_i_1173_, lean_object* v_bs_1174_){
_start:
{
size_t v_sz_boxed_1175_; size_t v_i_boxed_1176_; lean_object* v_res_1177_; 
v_sz_boxed_1175_ = lean_unbox_usize(v_sz_1172_);
lean_dec(v_sz_1172_);
v_i_boxed_1176_ = lean_unbox_usize(v_i_1173_);
lean_dec(v_i_1173_);
v_res_1177_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__1(v_00_u03b1_1169_, v_b_1170_, v_n_1171_, v_sz_boxed_1175_, v_i_boxed_1176_, v_bs_1174_);
lean_dec(v_n_1171_);
lean_dec_ref(v_b_1170_);
return v_res_1177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(lean_object* v_00_u03b1_1178_, lean_object* v_n_1179_, lean_object* v_as_1180_, lean_object* v_lo_1181_, lean_object* v_hi_1182_, lean_object* v_w_1183_, lean_object* v_hlo_1184_, lean_object* v_hhi_1185_){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___redArg(v_n_1179_, v_as_1180_, v_lo_1181_, v_hi_1182_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2___boxed(lean_object* v_00_u03b1_1187_, lean_object* v_n_1188_, lean_object* v_as_1189_, lean_object* v_lo_1190_, lean_object* v_hi_1191_, lean_object* v_w_1192_, lean_object* v_hlo_1193_, lean_object* v_hhi_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2(v_00_u03b1_1187_, v_n_1188_, v_as_1189_, v_lo_1190_, v_hi_1191_, v_w_1192_, v_hlo_1193_, v_hhi_1194_);
lean_dec(v_hi_1191_);
lean_dec(v_n_1188_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(lean_object* v_00_u03b2_1196_, lean_object* v_a_1197_, lean_object* v_x_1198_){
_start:
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___redArg(v_a_1197_, v_x_1198_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1200_, lean_object* v_a_1201_, lean_object* v_x_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__0_spec__0(v_00_u03b2_1200_, v_a_1201_, v_x_1202_);
lean_dec(v_x_1202_);
lean_dec(v_a_1201_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(lean_object* v_00_u03b1_1204_, lean_object* v_n_1205_, lean_object* v_lo_1206_, lean_object* v_hi_1207_, lean_object* v_hhi_1208_, lean_object* v_pivot_1209_, lean_object* v_as_1210_, lean_object* v_i_1211_, lean_object* v_k_1212_, lean_object* v_ilo_1213_, lean_object* v_ik_1214_, lean_object* v_w_1215_){
_start:
{
lean_object* v___x_1216_; 
v___x_1216_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___redArg(v_hi_1207_, v_pivot_1209_, v_as_1210_, v_i_1211_, v_k_1212_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1217_, lean_object* v_n_1218_, lean_object* v_lo_1219_, lean_object* v_hi_1220_, lean_object* v_hhi_1221_, lean_object* v_pivot_1222_, lean_object* v_as_1223_, lean_object* v_i_1224_, lean_object* v_k_1225_, lean_object* v_ilo_1226_, lean_object* v_ik_1227_, lean_object* v_w_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie_spec__2_spec__3(v_00_u03b1_1217_, v_n_1218_, v_lo_1219_, v_hi_1220_, v_hhi_1221_, v_pivot_1222_, v_as_1223_, v_i_1224_, v_k_1225_, v_ilo_1226_, v_ik_1227_, v_w_1228_);
lean_dec_ref(v_pivot_1222_);
lean_dec(v_hi_1220_);
lean_dec(v_lo_1219_);
lean_dec(v_n_1218_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(lean_object* v_as_1230_, size_t v_i_1231_, size_t v_stop_1232_, lean_object* v_b_1233_){
_start:
{
lean_object* v___y_1235_; uint8_t v___x_1239_; 
v___x_1239_ = lean_usize_dec_eq(v_i_1231_, v_stop_1232_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; uint8_t v___x_1242_; 
v___x_1240_ = lean_array_uget_borrowed(v_as_1230_, v_i_1231_);
v___x_1241_ = l_Lean_Name_getNumParts(v___x_1240_);
v___x_1242_ = lean_nat_dec_le(v_b_1233_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_dec(v___x_1241_);
v___y_1235_ = v_b_1233_;
goto v___jp_1234_;
}
else
{
lean_dec(v_b_1233_);
v___y_1235_ = v___x_1241_;
goto v___jp_1234_;
}
}
else
{
return v_b_1233_;
}
v___jp_1234_:
{
size_t v___x_1236_; size_t v___x_1237_; 
v___x_1236_ = ((size_t)1ULL);
v___x_1237_ = lean_usize_add(v_i_1231_, v___x_1236_);
v_i_1231_ = v___x_1237_;
v_b_1233_ = v___y_1235_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0___boxed(lean_object* v_as_1243_, lean_object* v_i_1244_, lean_object* v_stop_1245_, lean_object* v_b_1246_){
_start:
{
size_t v_i_boxed_1247_; size_t v_stop_boxed_1248_; lean_object* v_res_1249_; 
v_i_boxed_1247_ = lean_unbox_usize(v_i_1244_);
lean_dec(v_i_1244_);
v_stop_boxed_1248_ = lean_unbox_usize(v_stop_1245_);
lean_dec(v_stop_1245_);
v_res_1249_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_as_1243_, v_i_boxed_1247_, v_stop_boxed_1248_, v_b_1246_);
lean_dec_ref(v_as_1243_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(lean_object* v_names_1250_){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; uint8_t v___x_1253_; 
v___x_1251_ = lean_unsigned_to_nat(0u);
v___x_1252_ = lean_array_get_size(v_names_1250_);
v___x_1253_ = lean_nat_dec_lt(v___x_1251_, v___x_1252_);
if (v___x_1253_ == 0)
{
return v___x_1251_;
}
else
{
size_t v___x_1254_; size_t v___x_1255_; lean_object* v___x_1256_; 
v___x_1254_ = ((size_t)0ULL);
v___x_1255_ = lean_usize_of_nat(v___x_1252_);
v___x_1256_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound_spec__0(v_names_1250_, v___x_1254_, v___x_1255_, v___x_1251_);
return v___x_1256_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound___boxed(lean_object* v_names_1257_){
_start:
{
lean_object* v_res_1258_; 
v_res_1258_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1257_);
lean_dec_ref(v_names_1257_);
return v_res_1258_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(lean_object* v_a_1259_, lean_object* v_b_1260_, lean_object* v_x_1261_){
_start:
{
if (lean_obj_tag(v_x_1261_) == 0)
{
lean_dec(v_b_1260_);
lean_dec(v_a_1259_);
return v_x_1261_;
}
else
{
lean_object* v_key_1262_; lean_object* v_value_1263_; lean_object* v_tail_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1276_; 
v_key_1262_ = lean_ctor_get(v_x_1261_, 0);
v_value_1263_ = lean_ctor_get(v_x_1261_, 1);
v_tail_1264_ = lean_ctor_get(v_x_1261_, 2);
v_isSharedCheck_1276_ = !lean_is_exclusive(v_x_1261_);
if (v_isSharedCheck_1276_ == 0)
{
v___x_1266_ = v_x_1261_;
v_isShared_1267_ = v_isSharedCheck_1276_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_tail_1264_);
lean_inc(v_value_1263_);
lean_inc(v_key_1262_);
lean_dec(v_x_1261_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1276_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
uint8_t v___x_1268_; 
v___x_1268_ = lean_name_eq(v_key_1262_, v_a_1259_);
if (v___x_1268_ == 0)
{
lean_object* v___x_1269_; lean_object* v___x_1271_; 
v___x_1269_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1259_, v_b_1260_, v_tail_1264_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 2, v___x_1269_);
v___x_1271_ = v___x_1266_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v_key_1262_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v_value_1263_);
lean_ctor_set(v_reuseFailAlloc_1272_, 2, v___x_1269_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
else
{
lean_object* v___x_1274_; 
lean_dec(v_value_1263_);
lean_dec(v_key_1262_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 1, v_b_1260_);
lean_ctor_set(v___x_1266_, 0, v_a_1259_);
v___x_1274_ = v___x_1266_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v_a_1259_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v_b_1260_);
lean_ctor_set(v_reuseFailAlloc_1275_, 2, v_tail_1264_);
v___x_1274_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
return v___x_1274_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(lean_object* v_m_1277_, lean_object* v_a_1278_, lean_object* v_b_1279_){
_start:
{
lean_object* v_size_1280_; lean_object* v_buckets_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1327_; 
v_size_1280_ = lean_ctor_get(v_m_1277_, 0);
v_buckets_1281_ = lean_ctor_get(v_m_1277_, 1);
v_isSharedCheck_1327_ = !lean_is_exclusive(v_m_1277_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1283_ = v_m_1277_;
v_isShared_1284_ = v_isSharedCheck_1327_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_buckets_1281_);
lean_inc(v_size_1280_);
lean_dec(v_m_1277_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1327_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v___x_1285_; uint64_t v___y_1287_; 
v___x_1285_ = lean_array_get_size(v_buckets_1281_);
if (lean_obj_tag(v_a_1278_) == 0)
{
uint64_t v___x_1325_; 
v___x_1325_ = 1723ULL;
v___y_1287_ = v___x_1325_;
goto v___jp_1286_;
}
else
{
uint64_t v_hash_1326_; 
v_hash_1326_ = lean_ctor_get_uint64(v_a_1278_, sizeof(void*)*2);
v___y_1287_ = v_hash_1326_;
goto v___jp_1286_;
}
v___jp_1286_:
{
uint64_t v___x_1288_; uint64_t v___x_1289_; uint64_t v_fold_1290_; uint64_t v___x_1291_; uint64_t v___x_1292_; uint64_t v___x_1293_; size_t v___x_1294_; size_t v___x_1295_; size_t v___x_1296_; size_t v___x_1297_; size_t v___x_1298_; lean_object* v_bkt_1299_; uint8_t v___x_1300_; 
v___x_1288_ = 32ULL;
v___x_1289_ = lean_uint64_shift_right(v___y_1287_, v___x_1288_);
v_fold_1290_ = lean_uint64_xor(v___y_1287_, v___x_1289_);
v___x_1291_ = 16ULL;
v___x_1292_ = lean_uint64_shift_right(v_fold_1290_, v___x_1291_);
v___x_1293_ = lean_uint64_xor(v_fold_1290_, v___x_1292_);
v___x_1294_ = lean_uint64_to_usize(v___x_1293_);
v___x_1295_ = lean_usize_of_nat(v___x_1285_);
v___x_1296_ = ((size_t)1ULL);
v___x_1297_ = lean_usize_sub(v___x_1295_, v___x_1296_);
v___x_1298_ = lean_usize_land(v___x_1294_, v___x_1297_);
v_bkt_1299_ = lean_array_uget_borrowed(v_buckets_1281_, v___x_1298_);
v___x_1300_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__0_spec__0___redArg(v_a_1278_, v_bkt_1299_);
if (v___x_1300_ == 0)
{
lean_object* v___x_1301_; lean_object* v_size_x27_1302_; lean_object* v___x_1303_; lean_object* v_buckets_x27_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; uint8_t v___x_1310_; 
v___x_1301_ = lean_unsigned_to_nat(1u);
v_size_x27_1302_ = lean_nat_add(v_size_1280_, v___x_1301_);
lean_dec(v_size_1280_);
lean_inc(v_bkt_1299_);
v___x_1303_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1303_, 0, v_a_1278_);
lean_ctor_set(v___x_1303_, 1, v_b_1279_);
lean_ctor_set(v___x_1303_, 2, v_bkt_1299_);
v_buckets_x27_1304_ = lean_array_uset(v_buckets_1281_, v___x_1298_, v___x_1303_);
v___x_1305_ = lean_unsigned_to_nat(4u);
v___x_1306_ = lean_nat_mul(v_size_x27_1302_, v___x_1305_);
v___x_1307_ = lean_unsigned_to_nat(3u);
v___x_1308_ = lean_nat_div(v___x_1306_, v___x_1307_);
lean_dec(v___x_1306_);
v___x_1309_ = lean_array_get_size(v_buckets_x27_1304_);
v___x_1310_ = lean_nat_dec_le(v___x_1308_, v___x_1309_);
lean_dec(v___x_1308_);
if (v___x_1310_ == 0)
{
lean_object* v_val_1311_; lean_object* v___x_1313_; 
v_val_1311_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName_spec__1_spec__2___redArg(v_buckets_x27_1304_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v_val_1311_);
lean_ctor_set(v___x_1283_, 0, v_size_x27_1302_);
v___x_1313_ = v___x_1283_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_size_x27_1302_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_val_1311_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
else
{
lean_object* v___x_1316_; 
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v_buckets_x27_1304_);
lean_ctor_set(v___x_1283_, 0, v_size_x27_1302_);
v___x_1316_ = v___x_1283_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v_size_x27_1302_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_buckets_x27_1304_);
v___x_1316_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
return v___x_1316_;
}
}
}
else
{
lean_object* v___x_1318_; lean_object* v_buckets_x27_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1323_; 
lean_inc(v_bkt_1299_);
v___x_1318_ = lean_box(0);
v_buckets_x27_1319_ = lean_array_uset(v_buckets_1281_, v___x_1298_, v___x_1318_);
v___x_1320_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1278_, v_b_1279_, v_bkt_1299_);
v___x_1321_ = lean_array_uset(v_buckets_x27_1319_, v___x_1298_, v___x_1320_);
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v___x_1321_);
v___x_1323_ = v___x_1283_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_size_1280_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v___x_1321_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
return v___x_1323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(lean_object* v_names_1328_, lean_object* v_vals_1329_, lean_object* v_i_1330_, lean_object* v_b_1331_){
_start:
{
lean_object* v___x_1332_; uint8_t v___x_1333_; 
v___x_1332_ = lean_array_get_size(v_names_1328_);
v___x_1333_ = lean_nat_dec_lt(v_i_1330_, v___x_1332_);
if (v___x_1333_ == 0)
{
lean_dec(v_i_1330_);
return v_b_1331_;
}
else
{
lean_object* v___x_1334_; uint8_t v___x_1335_; 
v___x_1334_ = lean_array_get_size(v_vals_1329_);
v___x_1335_ = lean_nat_dec_lt(v_i_1330_, v___x_1334_);
if (v___x_1335_ == 0)
{
lean_dec(v_i_1330_);
return v_b_1331_;
}
else
{
lean_object* v_values_1336_; lean_object* v_seen_1337_; lean_object* v_children_1338_; lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1352_; 
v_values_1336_ = lean_ctor_get(v_b_1331_, 0);
v_seen_1337_ = lean_ctor_get(v_b_1331_, 1);
v_children_1338_ = lean_ctor_get(v_b_1331_, 2);
v_isSharedCheck_1352_ = !lean_is_exclusive(v_b_1331_);
if (v_isSharedCheck_1352_ == 0)
{
v___x_1340_ = v_b_1331_;
v_isShared_1341_ = v_isSharedCheck_1352_;
goto v_resetjp_1339_;
}
else
{
lean_inc(v_children_1338_);
lean_inc(v_seen_1337_);
lean_inc(v_values_1336_);
lean_dec(v_b_1331_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1352_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v_b_1346_; 
v___x_1342_ = lean_array_fget_borrowed(v_names_1328_, v_i_1330_);
v___x_1343_ = lean_array_fget_borrowed(v_vals_1329_, v_i_1330_);
lean_inc(v___x_1343_);
lean_inc(v___x_1342_);
v___x_1344_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1336_, v___x_1342_, v___x_1343_);
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 0, v___x_1344_);
v_b_1346_ = v___x_1340_;
goto v_reusejp_1345_;
}
else
{
lean_object* v_reuseFailAlloc_1351_; 
v_reuseFailAlloc_1351_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1351_, 0, v___x_1344_);
lean_ctor_set(v_reuseFailAlloc_1351_, 1, v_seen_1337_);
lean_ctor_set(v_reuseFailAlloc_1351_, 2, v_children_1338_);
v_b_1346_ = v_reuseFailAlloc_1351_;
goto v_reusejp_1345_;
}
v_reusejp_1345_:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
v___x_1347_ = lean_unsigned_to_nat(1u);
v___x_1348_ = lean_nat_add(v_i_1330_, v___x_1347_);
lean_dec(v_i_1330_);
lean_inc(v___x_1342_);
v___x_1349_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v_b_1346_, v___x_1342_);
v_i_1330_ = v___x_1348_;
v_b_1331_ = v___x_1349_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg___boxed(lean_object* v_names_1353_, lean_object* v_vals_1354_, lean_object* v_i_1355_, lean_object* v_b_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1353_, v_vals_1354_, v_i_1355_, v_b_1356_);
lean_dec_ref(v_vals_1354_);
lean_dec_ref(v_names_1353_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(lean_object* v_00_u03b1_1358_, lean_object* v_names_1359_, lean_object* v_vals_1360_, lean_object* v_i_1361_, lean_object* v_b_1362_){
_start:
{
lean_object* v___x_1363_; 
v___x_1363_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1359_, v_vals_1360_, v_i_1361_, v_b_1362_);
return v___x_1363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___boxed(lean_object* v_00_u03b1_1364_, lean_object* v_names_1365_, lean_object* v_vals_1366_, lean_object* v_i_1367_, lean_object* v_b_1368_){
_start:
{
lean_object* v_res_1369_; 
v_res_1369_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go(v_00_u03b1_1364_, v_names_1365_, v_vals_1366_, v_i_1367_, v_b_1368_);
lean_dec_ref(v_vals_1366_);
lean_dec_ref(v_names_1365_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0(lean_object* v_00_u03b2_1370_, lean_object* v_m_1371_, lean_object* v_a_1372_, lean_object* v_b_1373_){
_start:
{
lean_object* v___x_1374_; 
v___x_1374_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_m_1371_, v_a_1372_, v_b_1373_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0(lean_object* v_00_u03b2_1375_, lean_object* v_a_1376_, lean_object* v_b_1377_, lean_object* v_x_1378_){
_start:
{
lean_object* v___x_1379_; 
v___x_1379_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0_spec__0___redArg(v_a_1376_, v_b_1377_, v_x_1378_);
return v___x_1379_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0(void){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v___x_1380_ = lean_box(0);
v___x_1381_ = lean_unsigned_to_nat(16u);
v___x_1382_ = lean_mk_array(v___x_1381_, v___x_1380_);
return v___x_1382_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1(void){
_start:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; 
v___x_1383_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__0, &l_Lean_ConstTrie_ofArrays___redArg___closed__0_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__0);
v___x_1384_ = lean_unsigned_to_nat(0u);
v___x_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1385_, 0, v___x_1384_);
lean_ctor_set(v___x_1385_, 1, v___x_1383_);
return v___x_1385_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2(void){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1386_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v___x_1387_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1387_, 0, v___x_1386_);
lean_ctor_set(v___x_1387_, 1, v___x_1386_);
lean_ctor_set(v___x_1387_, 2, v___x_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg(lean_object* v_names_1388_, lean_object* v_vals_1389_){
_start:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1390_ = lean_unsigned_to_nat(0u);
v___x_1391_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__2, &l_Lean_ConstTrie_ofArrays___redArg___closed__2_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__2);
v___x_1392_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go___redArg(v_names_1388_, v_vals_1389_, v___x_1390_, v___x_1391_);
v___x_1393_ = lean_box(0);
v___x_1394_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1388_);
v___x_1395_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1392_, v___x_1393_, v___x_1394_);
lean_dec(v___x_1394_);
lean_dec_ref(v___x_1392_);
return v___x_1395_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___redArg___boxed(lean_object* v_names_1396_, lean_object* v_vals_1397_){
_start:
{
lean_object* v_res_1398_; 
v_res_1398_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1396_, v_vals_1397_);
lean_dec_ref(v_vals_1397_);
lean_dec_ref(v_names_1396_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays(lean_object* v_00_u03b1_1399_, lean_object* v_names_1400_, lean_object* v_vals_1401_){
_start:
{
lean_object* v___x_1402_; 
v___x_1402_ = l_Lean_ConstTrie_ofArrays___redArg(v_names_1400_, v_vals_1401_);
return v___x_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofArrays___boxed(lean_object* v_00_u03b1_1403_, lean_object* v_names_1404_, lean_object* v_vals_1405_){
_start:
{
lean_object* v_res_1406_; 
v_res_1406_ = l_Lean_ConstTrie_ofArrays(v_00_u03b1_1403_, v_names_1404_, v_vals_1405_);
lean_dec_ref(v_vals_1405_);
lean_dec_ref(v_names_1404_);
return v_res_1406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(lean_object* v_as_1407_, size_t v_sz_1408_, size_t v_i_1409_, lean_object* v_b_1410_){
_start:
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_usize_dec_lt(v_i_1409_, v_sz_1408_);
if (v___x_1411_ == 0)
{
return v_b_1410_;
}
else
{
lean_object* v_values_1412_; lean_object* v_seen_1413_; lean_object* v_children_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1428_; 
v_values_1412_ = lean_ctor_get(v_b_1410_, 0);
v_seen_1413_ = lean_ctor_get(v_b_1410_, 1);
v_children_1414_ = lean_ctor_get(v_b_1410_, 2);
v_isSharedCheck_1428_ = !lean_is_exclusive(v_b_1410_);
if (v_isSharedCheck_1428_ == 0)
{
v___x_1416_ = v_b_1410_;
v_isShared_1417_ = v_isSharedCheck_1428_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_children_1414_);
lean_inc(v_seen_1413_);
lean_inc(v_values_1412_);
lean_dec(v_b_1410_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1428_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v_a_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1422_; 
v_a_1418_ = lean_array_uget_borrowed(v_as_1407_, v_i_1409_);
v___x_1419_ = lean_box(0);
lean_inc(v_a_1418_);
v___x_1420_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_ConstTrie_0__Lean_ConstTrie_ofArrays_go_spec__0___redArg(v_values_1412_, v_a_1418_, v___x_1419_);
if (v_isShared_1417_ == 0)
{
lean_ctor_set(v___x_1416_, 0, v___x_1420_);
v___x_1422_ = v___x_1416_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1420_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v_seen_1413_);
lean_ctor_set(v_reuseFailAlloc_1427_, 2, v_children_1414_);
v___x_1422_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
lean_object* v___x_1423_; size_t v___x_1424_; size_t v___x_1425_; 
lean_inc(v_a_1418_);
v___x_1423_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_addName___redArg(v___x_1422_, v_a_1418_);
v___x_1424_ = ((size_t)1ULL);
v___x_1425_ = lean_usize_add(v_i_1409_, v___x_1424_);
v_i_1409_ = v___x_1425_;
v_b_1410_ = v___x_1423_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0___boxed(lean_object* v_as_1429_, lean_object* v_sz_1430_, lean_object* v_i_1431_, lean_object* v_b_1432_){
_start:
{
size_t v_sz_boxed_1433_; size_t v_i_boxed_1434_; lean_object* v_res_1435_; 
v_sz_boxed_1433_ = lean_unbox_usize(v_sz_1430_);
lean_dec(v_sz_1430_);
v_i_boxed_1434_ = lean_unbox_usize(v_i_1431_);
lean_dec(v_i_1431_);
v_res_1435_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_as_1429_, v_sz_boxed_1433_, v_i_boxed_1434_, v_b_1432_);
lean_dec_ref(v_as_1429_);
return v_res_1435_;
}
}
static lean_object* _init_l_Lean_ConstTrie_ofNames___closed__0(void){
_start:
{
lean_object* v___x_1436_; lean_object* v_b_1437_; 
v___x_1436_ = lean_obj_once(&l_Lean_ConstTrie_ofArrays___redArg___closed__1, &l_Lean_ConstTrie_ofArrays___redArg___closed__1_once, _init_l_Lean_ConstTrie_ofArrays___redArg___closed__1);
v_b_1437_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_b_1437_, 0, v___x_1436_);
lean_ctor_set(v_b_1437_, 1, v___x_1436_);
lean_ctor_set(v_b_1437_, 2, v___x_1436_);
return v_b_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames(lean_object* v_names_1438_){
_start:
{
lean_object* v_b_1439_; size_t v_sz_1440_; size_t v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; 
v_b_1439_ = lean_obj_once(&l_Lean_ConstTrie_ofNames___closed__0, &l_Lean_ConstTrie_ofNames___closed__0_once, _init_l_Lean_ConstTrie_ofNames___closed__0);
v_sz_1440_ = lean_array_size(v_names_1438_);
v___x_1441_ = ((size_t)0ULL);
v___x_1442_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_ConstTrie_ofNames_spec__0(v_names_1438_, v_sz_1440_, v___x_1441_, v_b_1439_);
v___x_1443_ = lean_box(0);
v___x_1444_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_depthBound(v_names_1438_);
v___x_1445_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_Builder_toTrie___redArg(v___x_1442_, v___x_1443_, v___x_1444_);
lean_dec(v___x_1444_);
lean_dec_ref(v___x_1442_);
return v___x_1445_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_ofNames___boxed(lean_object* v_names_1446_){
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l_Lean_ConstTrie_ofNames(v_names_1446_);
lean_dec_ref(v_names_1446_);
return v_res_1447_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_LookupCacheImpl(void){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = lean_box(0);
return v___x_1448_;
}
}
LEAN_EXPORT lean_object* l_Lean_LookupCache_new___boxed(lean_object* v_a_00___x40___internal___hyg_1450_){
_start:
{
lean_object* v_res_1451_; 
v_res_1451_ = lean_imported_consts_cache_new();
return v_res_1451_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg(lean_object* v_x_1452_){
_start:
{
lean_object* v___x_1453_; 
v___x_1453_ = lean_obj_tag_nat(v_x_1452_);
return v___x_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___redArg___boxed(lean_object* v_x_1454_){
_start:
{
lean_object* v_res_1455_; 
v_res_1455_ = l_Lean_ImportedTree_ctorIdx___impl___redArg(v_x_1454_);
lean_dec_ref(v_x_1454_);
return v_res_1455_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl(lean_object* v_00_u03b1_1456_, lean_object* v_x_1457_){
_start:
{
lean_object* v___x_1458_; 
v___x_1458_ = lean_obj_tag_nat(v_x_1457_);
return v___x_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorIdx___impl___boxed(lean_object* v_00_u03b1_1459_, lean_object* v_x_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_Lean_ImportedTree_ctorIdx___impl(v_00_u03b1_1459_, v_x_1460_);
lean_dec_ref(v_x_1460_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___redArg(lean_object* v_t_1462_, lean_object* v_k_1463_){
_start:
{
if (lean_obj_tag(v_t_1462_) == 0)
{
lean_object* v_modIdx_1464_; lean_object* v_tree_1465_; lean_object* v___x_1466_; 
v_modIdx_1464_ = lean_ctor_get(v_t_1462_, 0);
lean_inc(v_modIdx_1464_);
v_tree_1465_ = lean_ctor_get(v_t_1462_, 1);
lean_inc_ref(v_tree_1465_);
lean_dec_ref_known(v_t_1462_, 2);
v___x_1466_ = lean_apply_2(v_k_1463_, v_modIdx_1464_, v_tree_1465_);
return v___x_1466_;
}
else
{
lean_object* v_key_1467_; lean_object* v_entry_x3f_1468_; lean_object* v_children_1469_; lean_object* v___x_1470_; 
v_key_1467_ = lean_ctor_get(v_t_1462_, 0);
lean_inc(v_key_1467_);
v_entry_x3f_1468_ = lean_ctor_get(v_t_1462_, 1);
lean_inc(v_entry_x3f_1468_);
v_children_1469_ = lean_ctor_get(v_t_1462_, 2);
lean_inc_ref(v_children_1469_);
lean_dec_ref(v_t_1462_);
v___x_1470_ = lean_apply_3(v_k_1463_, v_key_1467_, v_entry_x3f_1468_, v_children_1469_);
return v___x_1470_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim(lean_object* v_00_u03b1_1471_, lean_object* v_motive__1_1472_, lean_object* v_ctorIdx_1473_, lean_object* v_t_1474_, lean_object* v_h_1475_, lean_object* v_k_1476_){
_start:
{
lean_object* v___x_1477_; 
v___x_1477_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1474_, v_k_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_ctorElim___boxed(lean_object* v_00_u03b1_1478_, lean_object* v_motive__1_1479_, lean_object* v_ctorIdx_1480_, lean_object* v_t_1481_, lean_object* v_h_1482_, lean_object* v_k_1483_){
_start:
{
lean_object* v_res_1484_; 
v_res_1484_ = l_Lean_ImportedTree_ctorElim(v_00_u03b1_1478_, v_motive__1_1479_, v_ctorIdx_1480_, v_t_1481_, v_h_1482_, v_k_1483_);
lean_dec(v_ctorIdx_1480_);
return v_res_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim___redArg(lean_object* v_t_1485_, lean_object* v_mod_1486_){
_start:
{
lean_object* v___x_1487_; 
v___x_1487_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1485_, v_mod_1486_);
return v___x_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_mod_elim(lean_object* v_00_u03b1_1488_, lean_object* v_motive__1_1489_, lean_object* v_t_1490_, lean_object* v_h_1491_, lean_object* v_mod_1492_){
_start:
{
lean_object* v___x_1493_; 
v___x_1493_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1490_, v_mod_1492_);
return v___x_1493_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim___redArg(lean_object* v_t_1494_, lean_object* v_merged_1495_){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1494_, v_merged_1495_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_merged_elim(lean_object* v_00_u03b1_1497_, lean_object* v_motive__1_1498_, lean_object* v_t_1499_, lean_object* v_h_1500_, lean_object* v_merged_1501_){
_start:
{
lean_object* v___x_1502_; 
v___x_1502_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1499_, v_merged_1501_);
return v___x_1502_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim___redArg(lean_object* v_t_1503_, lean_object* v_lazy_1504_){
_start:
{
lean_object* v___x_1505_; 
v___x_1505_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1503_, v_lazy_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedTree_lazy_elim(lean_object* v_00_u03b1_1506_, lean_object* v_motive__1_1507_, lean_object* v_t_1508_, lean_object* v_h_1509_, lean_object* v_lazy_1510_){
_start:
{
lean_object* v___x_1511_; 
v___x_1511_ = l_Lean_ImportedTree_ctorElim___redArg(v_t_1508_, v_lazy_1510_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg(){
_start:
{
lean_object* v___x_1519_; 
v___x_1519_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__1));
return v___x_1519_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree___redArg___boxed(lean_object* v___dummy_1520_){
_start:
{
lean_object* v_res_1521_; 
v_res_1521_ = l_Lean_instInhabitedImportedTree___redArg();
return v_res_1521_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedTree___closed__0(void){
_start:
{
lean_object* v___x_1522_; 
v___x_1522_ = l_Lean_instInhabitedImportedTree___redArg();
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedTree(lean_object* v_00_u03b1_1523_){
_start:
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
return v___x_1524_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg(){
_start:
{
lean_object* v___x_1533_; 
v___x_1533_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts___redArg___boxed(lean_object* v___dummy_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l_Lean_instInhabitedImportedConsts___redArg();
return v_res_1535_;
}
}
static lean_object* _init_l_Lean_instInhabitedImportedConsts___closed__0(void){
_start:
{
lean_object* v___x_1536_; 
v___x_1536_ = l_Lean_instInhabitedImportedConsts___redArg();
return v___x_1536_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedImportedConsts(lean_object* v_00_u03b1_1537_){
_start:
{
lean_object* v___x_1538_; 
v___x_1538_ = lean_obj_once(&l_Lean_instInhabitedImportedConsts___closed__0, &l_Lean_instInhabitedImportedConsts___closed__0_once, _init_l_Lean_instInhabitedImportedConsts___closed__0);
return v___x_1538_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(lean_object* v_x_1539_){
_start:
{
if (lean_obj_tag(v_x_1539_) == 0)
{
lean_object* v_tree_1540_; lean_object* v_key_1541_; 
v_tree_1540_ = lean_ctor_get(v_x_1539_, 1);
v_key_1541_ = lean_ctor_get(v_tree_1540_, 0);
lean_inc(v_key_1541_);
return v_key_1541_;
}
else
{
lean_object* v_key_1542_; 
v_key_1542_ = lean_ctor_get(v_x_1539_, 0);
lean_inc(v_key_1542_);
return v_key_1542_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg___boxed(lean_object* v_x_1543_){
_start:
{
lean_object* v_res_1544_; 
v_res_1544_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1543_);
lean_dec_ref(v_x_1543_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(lean_object* v_00_u03b1_1545_, lean_object* v_x_1546_){
_start:
{
lean_object* v___x_1547_; 
v___x_1547_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v_x_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___boxed(lean_object* v_00_u03b1_1548_, lean_object* v_x_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key(v_00_u03b1_1548_, v_x_1549_);
lean_dec_ref(v_x_1549_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(lean_object* v_cs_1551_, uint64_t v_h_1552_, lean_object* v_lo_1553_, lean_object* v_hi_1554_){
_start:
{
uint8_t v___x_1555_; 
v___x_1555_ = lean_nat_dec_lt(v_lo_1553_, v_hi_1554_);
if (v___x_1555_ == 0)
{
lean_dec(v_hi_1554_);
return v_lo_1553_;
}
else
{
lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v_mid_1559_; uint64_t v___y_1561_; lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1556_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1557_ = lean_nat_add(v_lo_1553_, v_hi_1554_);
v___x_1558_ = lean_unsigned_to_nat(1u);
v_mid_1559_ = lean_nat_shiftr(v___x_1557_, v___x_1558_);
lean_dec(v___x_1557_);
v___x_1566_ = lean_array_get_borrowed(v___x_1556_, v_cs_1551_, v_mid_1559_);
v___x_1567_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1566_);
if (lean_obj_tag(v___x_1567_) == 0)
{
uint64_t v___x_1568_; 
v___x_1568_ = 1723ULL;
v___y_1561_ = v___x_1568_;
goto v___jp_1560_;
}
else
{
uint64_t v_hash_1569_; 
v_hash_1569_ = lean_ctor_get_uint64(v___x_1567_, sizeof(void*)*2);
lean_dec(v___x_1567_);
v___y_1561_ = v_hash_1569_;
goto v___jp_1560_;
}
v___jp_1560_:
{
uint8_t v___x_1562_; 
v___x_1562_ = lean_uint64_dec_lt(v___y_1561_, v_h_1552_);
if (v___x_1562_ == 0)
{
lean_dec(v_hi_1554_);
v_hi_1554_ = v_mid_1559_;
goto _start;
}
else
{
lean_object* v___x_1564_; 
lean_dec(v_lo_1553_);
v___x_1564_ = lean_nat_add(v_mid_1559_, v___x_1558_);
lean_dec(v_mid_1559_);
v_lo_1553_ = v___x_1564_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg___boxed(lean_object* v_cs_1570_, lean_object* v_h_1571_, lean_object* v_lo_1572_, lean_object* v_hi_1573_){
_start:
{
uint64_t v_h_boxed_1574_; lean_object* v_res_1575_; 
v_h_boxed_1574_ = lean_unbox_uint64(v_h_1571_);
lean_dec_ref(v_h_1571_);
v_res_1575_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1570_, v_h_boxed_1574_, v_lo_1572_, v_hi_1573_);
lean_dec_ref(v_cs_1570_);
return v_res_1575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(lean_object* v_cs_1576_, lean_object* v_k_1577_, uint64_t v_h_1578_, lean_object* v_j_1579_){
_start:
{
uint8_t v___y_1585_; lean_object* v___x_1587_; uint8_t v___x_1588_; 
v___x_1587_ = lean_array_get_size(v_cs_1576_);
v___x_1588_ = lean_nat_dec_lt(v_j_1579_, v___x_1587_);
if (v___x_1588_ == 0)
{
lean_object* v___x_1589_; 
lean_dec(v_j_1579_);
v___x_1589_ = lean_box(0);
return v___x_1589_;
}
else
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v_c_1592_; uint64_t v___y_1594_; 
v___x_1590_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_1591_ = lean_array_get_borrowed(v___x_1590_, v_cs_1576_, v_j_1579_);
v_c_1592_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_key___redArg(v___x_1591_);
if (lean_obj_tag(v_c_1592_) == 0)
{
uint64_t v___x_1604_; 
v___x_1604_ = 1723ULL;
v___y_1594_ = v___x_1604_;
goto v___jp_1593_;
}
else
{
uint64_t v_hash_1605_; 
v_hash_1605_ = lean_ctor_get_uint64(v_c_1592_, sizeof(void*)*2);
v___y_1594_ = v_hash_1605_;
goto v___jp_1593_;
}
v___jp_1593_:
{
uint8_t v___x_1595_; 
v___x_1595_ = lean_uint64_dec_eq(v___y_1594_, v_h_1578_);
if (v___x_1595_ == 0)
{
lean_object* v___x_1596_; 
lean_dec(v_c_1592_);
lean_dec(v_j_1579_);
v___x_1596_ = lean_box(0);
return v___x_1596_;
}
else
{
switch(lean_obj_tag(v_c_1592_))
{
case 0:
{
if (lean_obj_tag(v_k_1577_) == 0)
{
lean_object* v___x_1597_; 
v___x_1597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1597_, 0, v_j_1579_);
return v___x_1597_;
}
else
{
goto v___jp_1580_;
}
}
case 1:
{
if (lean_obj_tag(v_k_1577_) == 1)
{
lean_object* v_str_1598_; lean_object* v_str_1599_; uint8_t v___x_1600_; 
v_str_1598_ = lean_ctor_get(v_c_1592_, 1);
lean_inc_ref(v_str_1598_);
lean_dec_ref_known(v_c_1592_, 2);
v_str_1599_ = lean_ctor_get(v_k_1577_, 1);
v___x_1600_ = lean_string_dec_eq(v_str_1598_, v_str_1599_);
lean_dec_ref(v_str_1598_);
v___y_1585_ = v___x_1600_;
goto v___jp_1584_;
}
else
{
lean_dec_ref_known(v_c_1592_, 2);
goto v___jp_1580_;
}
}
default: 
{
if (lean_obj_tag(v_k_1577_) == 2)
{
lean_object* v_i_1601_; lean_object* v_i_1602_; uint8_t v___x_1603_; 
v_i_1601_ = lean_ctor_get(v_c_1592_, 1);
lean_inc(v_i_1601_);
lean_dec_ref_known(v_c_1592_, 2);
v_i_1602_ = lean_ctor_get(v_k_1577_, 1);
v___x_1603_ = lean_nat_dec_eq(v_i_1601_, v_i_1602_);
lean_dec(v_i_1601_);
v___y_1585_ = v___x_1603_;
goto v___jp_1584_;
}
else
{
lean_dec_ref_known(v_c_1592_, 2);
goto v___jp_1580_;
}
}
}
}
}
}
v___jp_1580_:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1581_ = lean_unsigned_to_nat(1u);
v___x_1582_ = lean_nat_add(v_j_1579_, v___x_1581_);
lean_dec(v_j_1579_);
v_j_1579_ = v___x_1582_;
goto _start;
}
v___jp_1584_:
{
if (v___y_1585_ == 0)
{
goto v___jp_1580_;
}
else
{
lean_object* v___x_1586_; 
v___x_1586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1586_, 0, v_j_1579_);
return v___x_1586_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg___boxed(lean_object* v_cs_1606_, lean_object* v_k_1607_, lean_object* v_h_1608_, lean_object* v_j_1609_){
_start:
{
uint64_t v_h_boxed_1610_; lean_object* v_res_1611_; 
v_h_boxed_1610_ = lean_unbox_uint64(v_h_1608_);
lean_dec_ref(v_h_1608_);
v_res_1611_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1606_, v_k_1607_, v_h_boxed_1610_, v_j_1609_);
lean_dec(v_k_1607_);
lean_dec_ref(v_cs_1606_);
return v_res_1611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(lean_object* v_cs_1612_, lean_object* v_k_1613_){
_start:
{
uint64_t v___y_1615_; 
if (lean_obj_tag(v_k_1613_) == 0)
{
uint64_t v___x_1620_; 
v___x_1620_ = 1723ULL;
v___y_1615_ = v___x_1620_;
goto v___jp_1614_;
}
else
{
uint64_t v_hash_1621_; 
v_hash_1621_ = lean_ctor_get_uint64(v_k_1613_, sizeof(void*)*2);
v___y_1615_ = v_hash_1621_;
goto v___jp_1614_;
}
v___jp_1614_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1616_ = lean_unsigned_to_nat(0u);
v___x_1617_ = lean_array_get_size(v_cs_1612_);
v___x_1618_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1612_, v___y_1615_, v___x_1616_, v___x_1617_);
v___x_1619_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1612_, v_k_1613_, v___y_1615_, v___x_1618_);
return v___x_1619_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg___boxed(lean_object* v_cs_1622_, lean_object* v_k_1623_){
_start:
{
lean_object* v_res_1624_; 
v_res_1624_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1622_, v_k_1623_);
lean_dec(v_k_1623_);
lean_dec_ref(v_cs_1622_);
return v_res_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(lean_object* v_x_1625_, lean_object* v_x_1626_, lean_object* v_x_1627_){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = lean_box(0);
v___x_1629_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1625_))
{
case 0:
{
lean_object* v_tree_1630_; lean_object* v___x_1631_; 
v_tree_1630_ = lean_ctor_get(v_x_1625_, 1);
lean_inc_ref(v_tree_1630_);
lean_dec_ref_known(v_x_1625_, 2);
v___x_1631_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1630_, v_x_1626_, v_x_1627_);
lean_dec_ref(v_tree_1630_);
return v___x_1631_;
}
case 1:
{
lean_object* v_entry_x3f_1632_; lean_object* v_children_1633_; lean_object* v___x_1634_; uint8_t v___x_1635_; 
v_entry_x3f_1632_ = lean_ctor_get(v_x_1625_, 1);
lean_inc(v_entry_x3f_1632_);
v_children_1633_ = lean_ctor_get(v_x_1625_, 2);
lean_inc_ref(v_children_1633_);
lean_dec_ref_known(v_x_1625_, 3);
v___x_1634_ = lean_unsigned_to_nat(0u);
v___x_1635_ = lean_nat_dec_eq(v_x_1627_, v___x_1634_);
if (v___x_1635_ == 0)
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; 
lean_dec(v_entry_x3f_1632_);
v___x_1636_ = lean_unsigned_to_nat(1u);
v___x_1637_ = lean_nat_sub(v_x_1627_, v___x_1636_);
lean_dec(v_x_1627_);
v___x_1638_ = lean_array_get_borrowed(v___x_1628_, v_x_1626_, v___x_1637_);
v___x_1639_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1633_, v___x_1638_);
if (lean_obj_tag(v___x_1639_) == 0)
{
lean_object* v___x_1640_; 
lean_dec(v___x_1637_);
lean_dec_ref(v_children_1633_);
v___x_1640_ = lean_box(0);
return v___x_1640_;
}
else
{
lean_object* v_val_1641_; lean_object* v___x_1642_; 
v_val_1641_ = lean_ctor_get(v___x_1639_, 0);
lean_inc(v_val_1641_);
lean_dec_ref_known(v___x_1639_, 1);
v___x_1642_ = lean_array_get(v___x_1629_, v_children_1633_, v_val_1641_);
lean_dec(v_val_1641_);
lean_dec_ref(v_children_1633_);
v_x_1625_ = v___x_1642_;
v_x_1627_ = v___x_1637_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1633_);
lean_dec(v_x_1627_);
if (lean_obj_tag(v_entry_x3f_1632_) == 0)
{
lean_object* v___x_1644_; 
v___x_1644_ = lean_box(0);
return v___x_1644_;
}
else
{
lean_object* v_val_1645_; lean_object* v___x_1647_; uint8_t v_isShared_1648_; uint8_t v_isSharedCheck_1653_; 
v_val_1645_ = lean_ctor_get(v_entry_x3f_1632_, 0);
v_isSharedCheck_1653_ = !lean_is_exclusive(v_entry_x3f_1632_);
if (v_isSharedCheck_1653_ == 0)
{
v___x_1647_ = v_entry_x3f_1632_;
v_isShared_1648_ = v_isSharedCheck_1653_;
goto v_resetjp_1646_;
}
else
{
lean_inc(v_val_1645_);
lean_dec(v_entry_x3f_1632_);
v___x_1647_ = lean_box(0);
v_isShared_1648_ = v_isSharedCheck_1653_;
goto v_resetjp_1646_;
}
v_resetjp_1646_:
{
lean_object* v_fst_1649_; lean_object* v___x_1651_; 
v_fst_1649_ = lean_ctor_get(v_val_1645_, 0);
lean_inc(v_fst_1649_);
lean_dec(v_val_1645_);
if (v_isShared_1648_ == 0)
{
lean_ctor_set(v___x_1647_, 0, v_fst_1649_);
v___x_1651_ = v___x_1647_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v_fst_1649_);
v___x_1651_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
return v___x_1651_;
}
}
}
}
}
default: 
{
lean_object* v_entry_x3f_1654_; lean_object* v_children_1655_; lean_object* v___x_1656_; uint8_t v___x_1657_; 
v_entry_x3f_1654_ = lean_ctor_get(v_x_1625_, 1);
lean_inc(v_entry_x3f_1654_);
v_children_1655_ = lean_ctor_get(v_x_1625_, 2);
lean_inc_ref(v_children_1655_);
lean_dec_ref_known(v_x_1625_, 3);
v___x_1656_ = lean_unsigned_to_nat(0u);
v___x_1657_ = lean_nat_dec_eq(v_x_1627_, v___x_1656_);
if (v___x_1657_ == 0)
{
lean_object* v_cs_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
lean_dec(v_entry_x3f_1654_);
v_cs_1658_ = lean_thunk_get_own(v_children_1655_);
lean_dec_ref(v_children_1655_);
v___x_1659_ = lean_unsigned_to_nat(1u);
v___x_1660_ = lean_nat_sub(v_x_1627_, v___x_1659_);
lean_dec(v_x_1627_);
v___x_1661_ = lean_array_get_borrowed(v___x_1628_, v_x_1626_, v___x_1660_);
v___x_1662_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1658_, v___x_1661_);
if (lean_obj_tag(v___x_1662_) == 0)
{
lean_object* v___x_1663_; 
lean_dec(v___x_1660_);
lean_dec(v_cs_1658_);
v___x_1663_ = lean_box(0);
return v___x_1663_;
}
else
{
lean_object* v_val_1664_; lean_object* v___x_1665_; 
v_val_1664_ = lean_ctor_get(v___x_1662_, 0);
lean_inc(v_val_1664_);
lean_dec_ref_known(v___x_1662_, 1);
v___x_1665_ = lean_array_get(v___x_1629_, v_cs_1658_, v_val_1664_);
lean_dec(v_val_1664_);
lean_dec(v_cs_1658_);
v_x_1625_ = v___x_1665_;
v_x_1627_ = v___x_1660_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1655_);
lean_dec(v_x_1627_);
if (lean_obj_tag(v_entry_x3f_1654_) == 0)
{
lean_object* v___x_1667_; 
v___x_1667_ = lean_box(0);
return v___x_1667_;
}
else
{
lean_object* v_val_1668_; lean_object* v___x_1670_; uint8_t v_isShared_1671_; uint8_t v_isSharedCheck_1676_; 
v_val_1668_ = lean_ctor_get(v_entry_x3f_1654_, 0);
v_isSharedCheck_1676_ = !lean_is_exclusive(v_entry_x3f_1654_);
if (v_isSharedCheck_1676_ == 0)
{
v___x_1670_ = v_entry_x3f_1654_;
v_isShared_1671_ = v_isSharedCheck_1676_;
goto v_resetjp_1669_;
}
else
{
lean_inc(v_val_1668_);
lean_dec(v_entry_x3f_1654_);
v___x_1670_ = lean_box(0);
v_isShared_1671_ = v_isSharedCheck_1676_;
goto v_resetjp_1669_;
}
v_resetjp_1669_:
{
lean_object* v_fst_1672_; lean_object* v___x_1674_; 
v_fst_1672_ = lean_ctor_get(v_val_1668_, 0);
lean_inc(v_fst_1672_);
lean_dec(v_val_1668_);
if (v_isShared_1671_ == 0)
{
lean_ctor_set(v___x_1670_, 0, v_fst_1672_);
v___x_1674_ = v___x_1670_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v_fst_1672_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
return v___x_1674_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg___boxed(lean_object* v_x_1677_, lean_object* v_x_1678_, lean_object* v_x_1679_){
_start:
{
lean_object* v_res_1680_; 
v_res_1680_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1677_, v_x_1678_, v_x_1679_);
lean_dec_ref(v_x_1678_);
return v_res_1680_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(lean_object* v_00_u03b1_1681_, lean_object* v_x_1682_, lean_object* v_x_1683_, lean_object* v_x_1684_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_x_1682_, v_x_1683_, v_x_1684_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___boxed(lean_object* v_00_u03b1_1686_, lean_object* v_x_1687_, lean_object* v_x_1688_, lean_object* v_x_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux(v_00_u03b1_1686_, v_x_1687_, v_x_1688_, v_x_1689_);
lean_dec_ref(v_x_1688_);
return v_res_1690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(lean_object* v_00_u03b1_1691_, lean_object* v_cs_1692_, lean_object* v_k_1693_){
_start:
{
lean_object* v___x_1694_; 
v___x_1694_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1692_, v_k_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___boxed(lean_object* v_00_u03b1_1695_, lean_object* v_cs_1696_, lean_object* v_k_1697_){
_start:
{
lean_object* v_res_1698_; 
v_res_1698_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0(v_00_u03b1_1695_, v_cs_1696_, v_k_1697_);
lean_dec(v_k_1697_);
lean_dec_ref(v_cs_1696_);
return v_res_1698_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(lean_object* v_00_u03b1_1699_, lean_object* v_cs_1700_, uint64_t v_h_1701_, lean_object* v_lo_1702_, lean_object* v_hi_1703_){
_start:
{
lean_object* v___x_1704_; 
v___x_1704_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___redArg(v_cs_1700_, v_h_1701_, v_lo_1702_, v_hi_1703_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1705_, lean_object* v_cs_1706_, lean_object* v_h_1707_, lean_object* v_lo_1708_, lean_object* v_hi_1709_){
_start:
{
uint64_t v_h_boxed_1710_; lean_object* v_res_1711_; 
v_h_boxed_1710_ = lean_unbox_uint64(v_h_1707_);
lean_dec_ref(v_h_1707_);
v_res_1711_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_lowerBound___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__0(v_00_u03b1_1705_, v_cs_1706_, v_h_boxed_1710_, v_lo_1708_, v_hi_1709_);
lean_dec_ref(v_cs_1706_);
return v_res_1711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(lean_object* v_00_u03b1_1712_, lean_object* v_cs_1713_, lean_object* v_k_1714_, uint64_t v_h_1715_, lean_object* v_j_1716_){
_start:
{
lean_object* v___x_1717_; 
v___x_1717_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___redArg(v_cs_1713_, v_k_1714_, v_h_1715_, v_j_1716_);
return v___x_1717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1718_, lean_object* v_cs_1719_, lean_object* v_k_1720_, lean_object* v_h_1721_, lean_object* v_j_1722_){
_start:
{
uint64_t v_h_boxed_1723_; lean_object* v_res_1724_; 
v_h_boxed_1723_ = lean_unbox_uint64(v_h_1721_);
lean_dec_ref(v_h_1721_);
v_res_1724_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f_scanRun___at___00__private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0_spec__1(v_00_u03b1_1718_, v_cs_1719_, v_k_1720_, v_h_boxed_1723_, v_j_1722_);
lean_dec(v_k_1720_);
lean_dec_ref(v_cs_1719_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter___redArg(lean_object* v_x_1725_, lean_object* v_x_1726_, lean_object* v_x_1727_, lean_object* v_h__1_1728_, lean_object* v_h__2_1729_, lean_object* v_h__3_1730_){
_start:
{
switch(lean_obj_tag(v_x_1725_))
{
case 0:
{
lean_object* v_modIdx_1731_; lean_object* v_tree_1732_; lean_object* v___x_1733_; 
lean_dec(v_h__3_1730_);
lean_dec(v_h__2_1729_);
v_modIdx_1731_ = lean_ctor_get(v_x_1725_, 0);
lean_inc(v_modIdx_1731_);
v_tree_1732_ = lean_ctor_get(v_x_1725_, 1);
lean_inc_ref(v_tree_1732_);
lean_dec_ref_known(v_x_1725_, 2);
v___x_1733_ = lean_apply_4(v_h__1_1728_, v_modIdx_1731_, v_tree_1732_, v_x_1726_, v_x_1727_);
return v___x_1733_;
}
case 1:
{
lean_object* v_key_1734_; lean_object* v_entry_x3f_1735_; lean_object* v_children_1736_; lean_object* v___x_1737_; 
lean_dec(v_h__2_1729_);
lean_dec(v_h__1_1728_);
v_key_1734_ = lean_ctor_get(v_x_1725_, 0);
lean_inc(v_key_1734_);
v_entry_x3f_1735_ = lean_ctor_get(v_x_1725_, 1);
lean_inc(v_entry_x3f_1735_);
v_children_1736_ = lean_ctor_get(v_x_1725_, 2);
lean_inc_ref(v_children_1736_);
lean_dec_ref_known(v_x_1725_, 3);
v___x_1737_ = lean_apply_5(v_h__3_1730_, v_key_1734_, v_entry_x3f_1735_, v_children_1736_, v_x_1726_, v_x_1727_);
return v___x_1737_;
}
default: 
{
lean_object* v_key_1738_; lean_object* v_entry_x3f_1739_; lean_object* v_children_1740_; lean_object* v___x_1741_; 
lean_dec(v_h__3_1730_);
lean_dec(v_h__1_1728_);
v_key_1738_ = lean_ctor_get(v_x_1725_, 0);
lean_inc(v_key_1738_);
v_entry_x3f_1739_ = lean_ctor_get(v_x_1725_, 1);
lean_inc(v_entry_x3f_1739_);
v_children_1740_ = lean_ctor_get(v_x_1725_, 2);
lean_inc_ref(v_children_1740_);
lean_dec_ref_known(v_x_1725_, 3);
v___x_1741_ = lean_apply_5(v_h__2_1729_, v_key_1738_, v_entry_x3f_1739_, v_children_1740_, v_x_1726_, v_x_1727_);
return v___x_1741_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_match__1_splitter(lean_object* v_00_u03b1_1742_, lean_object* v_motive_1743_, lean_object* v_x_1744_, lean_object* v_x_1745_, lean_object* v_x_1746_, lean_object* v_h__1_1747_, lean_object* v_h__2_1748_, lean_object* v_h__3_1749_){
_start:
{
switch(lean_obj_tag(v_x_1744_))
{
case 0:
{
lean_object* v_modIdx_1750_; lean_object* v_tree_1751_; lean_object* v___x_1752_; 
lean_dec(v_h__3_1749_);
lean_dec(v_h__2_1748_);
v_modIdx_1750_ = lean_ctor_get(v_x_1744_, 0);
lean_inc(v_modIdx_1750_);
v_tree_1751_ = lean_ctor_get(v_x_1744_, 1);
lean_inc_ref(v_tree_1751_);
lean_dec_ref_known(v_x_1744_, 2);
v___x_1752_ = lean_apply_4(v_h__1_1747_, v_modIdx_1750_, v_tree_1751_, v_x_1745_, v_x_1746_);
return v___x_1752_;
}
case 1:
{
lean_object* v_key_1753_; lean_object* v_entry_x3f_1754_; lean_object* v_children_1755_; lean_object* v___x_1756_; 
lean_dec(v_h__2_1748_);
lean_dec(v_h__1_1747_);
v_key_1753_ = lean_ctor_get(v_x_1744_, 0);
lean_inc(v_key_1753_);
v_entry_x3f_1754_ = lean_ctor_get(v_x_1744_, 1);
lean_inc(v_entry_x3f_1754_);
v_children_1755_ = lean_ctor_get(v_x_1744_, 2);
lean_inc_ref(v_children_1755_);
lean_dec_ref_known(v_x_1744_, 3);
v___x_1756_ = lean_apply_5(v_h__3_1749_, v_key_1753_, v_entry_x3f_1754_, v_children_1755_, v_x_1745_, v_x_1746_);
return v___x_1756_;
}
default: 
{
lean_object* v_key_1757_; lean_object* v_entry_x3f_1758_; lean_object* v_children_1759_; lean_object* v___x_1760_; 
lean_dec(v_h__3_1749_);
lean_dec(v_h__1_1747_);
v_key_1757_ = lean_ctor_get(v_x_1744_, 0);
lean_inc(v_key_1757_);
v_entry_x3f_1758_ = lean_ctor_get(v_x_1744_, 1);
lean_inc(v_entry_x3f_1758_);
v_children_1759_ = lean_ctor_get(v_x_1744_, 2);
lean_inc_ref(v_children_1759_);
lean_dec_ref_known(v_x_1744_, 3);
v___x_1760_ = lean_apply_5(v_h__2_1748_, v_key_1757_, v_entry_x3f_1758_, v_children_1759_, v_x_1745_, v_x_1746_);
return v___x_1760_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(lean_object* v_x_1761_, lean_object* v_x_1762_, lean_object* v_x_1763_){
_start:
{
lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1764_ = lean_box(0);
v___x_1765_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
switch(lean_obj_tag(v_x_1761_))
{
case 0:
{
lean_object* v_modIdx_1766_; lean_object* v_tree_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1784_; 
v_modIdx_1766_ = lean_ctor_get(v_x_1761_, 0);
v_tree_1767_ = lean_ctor_get(v_x_1761_, 1);
v_isSharedCheck_1784_ = !lean_is_exclusive(v_x_1761_);
if (v_isSharedCheck_1784_ == 0)
{
v___x_1769_ = v_x_1761_;
v_isShared_1770_ = v_isSharedCheck_1784_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_tree_1767_);
lean_inc(v_modIdx_1766_);
lean_dec(v_x_1761_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1784_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1771_; 
v___x_1771_ = l___private_Lean_ConstTrie_0__Lean_ConstTrie_findAux___redArg(v_tree_1767_, v_x_1762_, v_x_1763_);
lean_dec_ref(v_tree_1767_);
if (lean_obj_tag(v___x_1771_) == 0)
{
lean_object* v___x_1772_; 
lean_del_object(v___x_1769_);
lean_dec(v_modIdx_1766_);
v___x_1772_ = lean_box(0);
return v___x_1772_;
}
else
{
lean_object* v_val_1773_; lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1783_; 
v_val_1773_ = lean_ctor_get(v___x_1771_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v___x_1771_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1775_ = v___x_1771_;
v_isShared_1776_ = v_isSharedCheck_1783_;
goto v_resetjp_1774_;
}
else
{
lean_inc(v_val_1773_);
lean_dec(v___x_1771_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1783_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
lean_object* v___x_1778_; 
if (v_isShared_1770_ == 0)
{
lean_ctor_set(v___x_1769_, 1, v_modIdx_1766_);
lean_ctor_set(v___x_1769_, 0, v_val_1773_);
v___x_1778_ = v___x_1769_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v_val_1773_);
lean_ctor_set(v_reuseFailAlloc_1782_, 1, v_modIdx_1766_);
v___x_1778_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
lean_object* v___x_1780_; 
if (v_isShared_1776_ == 0)
{
lean_ctor_set(v___x_1775_, 0, v___x_1778_);
v___x_1780_ = v___x_1775_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
}
}
}
}
case 1:
{
lean_object* v_entry_x3f_1785_; lean_object* v_children_1786_; lean_object* v___x_1787_; uint8_t v___x_1788_; 
v_entry_x3f_1785_ = lean_ctor_get(v_x_1761_, 1);
lean_inc(v_entry_x3f_1785_);
v_children_1786_ = lean_ctor_get(v_x_1761_, 2);
lean_inc_ref(v_children_1786_);
lean_dec_ref_known(v_x_1761_, 3);
v___x_1787_ = lean_unsigned_to_nat(0u);
v___x_1788_ = lean_nat_dec_eq(v_x_1763_, v___x_1787_);
if (v___x_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
lean_dec(v_entry_x3f_1785_);
v___x_1789_ = lean_unsigned_to_nat(1u);
v___x_1790_ = lean_nat_sub(v_x_1763_, v___x_1789_);
lean_dec(v_x_1763_);
v___x_1791_ = lean_array_get_borrowed(v___x_1764_, v_x_1762_, v___x_1790_);
v___x_1792_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_children_1786_, v___x_1791_);
if (lean_obj_tag(v___x_1792_) == 0)
{
lean_object* v___x_1793_; 
lean_dec(v___x_1790_);
lean_dec_ref(v_children_1786_);
v___x_1793_ = lean_box(0);
return v___x_1793_;
}
else
{
lean_object* v_val_1794_; lean_object* v___x_1795_; 
v_val_1794_ = lean_ctor_get(v___x_1792_, 0);
lean_inc(v_val_1794_);
lean_dec_ref_known(v___x_1792_, 1);
v___x_1795_ = lean_array_get(v___x_1765_, v_children_1786_, v_val_1794_);
lean_dec(v_val_1794_);
lean_dec_ref(v_children_1786_);
v_x_1761_ = v___x_1795_;
v_x_1763_ = v___x_1790_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1786_);
lean_dec(v_x_1763_);
return v_entry_x3f_1785_;
}
}
default: 
{
lean_object* v_entry_x3f_1797_; lean_object* v_children_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v_entry_x3f_1797_ = lean_ctor_get(v_x_1761_, 1);
lean_inc(v_entry_x3f_1797_);
v_children_1798_ = lean_ctor_get(v_x_1761_, 2);
lean_inc_ref(v_children_1798_);
lean_dec_ref_known(v_x_1761_, 3);
v___x_1799_ = lean_unsigned_to_nat(0u);
v___x_1800_ = lean_nat_dec_eq(v_x_1763_, v___x_1799_);
if (v___x_1800_ == 0)
{
lean_object* v_cs_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; 
lean_dec(v_entry_x3f_1797_);
v_cs_1801_ = lean_thunk_get_own(v_children_1798_);
lean_dec_ref(v_children_1798_);
v___x_1802_ = lean_unsigned_to_nat(1u);
v___x_1803_ = lean_nat_sub(v_x_1763_, v___x_1802_);
lean_dec(v_x_1763_);
v___x_1804_ = lean_array_get_borrowed(v___x_1764_, v_x_1762_, v___x_1803_);
v___x_1805_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux_spec__0___redArg(v_cs_1801_, v___x_1804_);
if (lean_obj_tag(v___x_1805_) == 0)
{
lean_object* v___x_1806_; 
lean_dec(v___x_1803_);
lean_dec(v_cs_1801_);
v___x_1806_ = lean_box(0);
return v___x_1806_;
}
else
{
lean_object* v_val_1807_; lean_object* v___x_1808_; 
v_val_1807_ = lean_ctor_get(v___x_1805_, 0);
lean_inc(v_val_1807_);
lean_dec_ref_known(v___x_1805_, 1);
v___x_1808_ = lean_array_get(v___x_1765_, v_cs_1801_, v_val_1807_);
lean_dec(v_val_1807_);
lean_dec(v_cs_1801_);
v_x_1761_ = v___x_1808_;
v_x_1763_ = v___x_1803_;
goto _start;
}
}
else
{
lean_dec_ref(v_children_1798_);
lean_dec(v_x_1763_);
return v_entry_x3f_1797_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg___boxed(lean_object* v_x_1810_, lean_object* v_x_1811_, lean_object* v_x_1812_){
_start:
{
lean_object* v_res_1813_; 
v_res_1813_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1810_, v_x_1811_, v_x_1812_);
lean_dec_ref(v_x_1811_);
return v_res_1813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(lean_object* v_00_u03b1_1814_, lean_object* v_x_1815_, lean_object* v_x_1816_, lean_object* v_x_1817_){
_start:
{
lean_object* v___x_1818_; 
v___x_1818_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_x_1815_, v_x_1816_, v_x_1817_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___boxed(lean_object* v_00_u03b1_1819_, lean_object* v_x_1820_, lean_object* v_x_1821_, lean_object* v_x_1822_){
_start:
{
lean_object* v_res_1823_; 
v_res_1823_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux(v_00_u03b1_1819_, v_x_1820_, v_x_1821_, v_x_1822_);
lean_dec_ref(v_x_1821_);
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg(){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = ((lean_object*)(l_Lean_instInhabitedImportedConsts___redArg___closed__1));
return v___x_1825_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty___redArg___boxed(lean_object* v___dummy_1826_){
_start:
{
lean_object* v_res_1827_; 
v_res_1827_ = l_Lean_ImportedConsts_empty___redArg();
return v_res_1827_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_empty___closed__0(void){
_start:
{
lean_object* v___x_1828_; 
v___x_1828_ = l_Lean_ImportedConsts_empty___redArg();
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_empty(lean_object* v_00_u03b1_1829_){
_start:
{
lean_object* v___x_1830_; 
v___x_1830_ = lean_obj_once(&l_Lean_ImportedConsts_empty___closed__0, &l_Lean_ImportedConsts_empty___closed__0_once, _init_l_Lean_ImportedConsts_empty___closed__0);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg(lean_object* v_t_1831_){
_start:
{
lean_object* v___x_1833_; lean_object* v_tree_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1842_; 
v___x_1833_ = lean_imported_consts_cache_new();
v_tree_1834_ = lean_ctor_get(v_t_1831_, 1);
v_isSharedCheck_1842_ = !lean_is_exclusive(v_t_1831_);
if (v_isSharedCheck_1842_ == 0)
{
lean_object* v_unused_1843_; 
v_unused_1843_ = lean_ctor_get(v_t_1831_, 0);
lean_dec(v_unused_1843_);
v___x_1836_ = v_t_1831_;
v_isShared_1837_ = v_isSharedCheck_1842_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_tree_1834_);
lean_dec(v_t_1831_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1842_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; lean_object* v___x_1840_; 
v___x_1838_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1838_, 0, v___x_1833_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 0, v___x_1838_);
v___x_1840_ = v___x_1836_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1838_);
lean_ctor_set(v_reuseFailAlloc_1841_, 1, v_tree_1834_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___redArg___boxed(lean_object* v_t_1844_, lean_object* v_a_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1844_);
return v_res_1846_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache(lean_object* v_00_u03b1_1847_, lean_object* v_t_1848_){
_start:
{
lean_object* v___x_1850_; 
v___x_1850_ = l_Lean_ImportedConsts_withCache___redArg(v_t_1848_);
return v___x_1850_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_withCache___boxed(lean_object* v_00_u03b1_1851_, lean_object* v_t_1852_, lean_object* v_a_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l_Lean_ImportedConsts_withCache(v_00_u03b1_1851_, v_t_1852_);
return v_res_1854_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f___redArg(lean_object* v_t_1855_, lean_object* v_n_1856_){
_start:
{
lean_object* v_tree_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v_path_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v_tree_1857_ = lean_ctor_get(v_t_1855_, 1);
lean_inc_ref(v_tree_1857_);
lean_dec_ref(v_t_1855_);
v___x_1858_ = lean_unsigned_to_nat(8u);
v___x_1859_ = lean_mk_empty_array_with_capacity(v___x_1858_);
v_path_1860_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1856_, v___x_1859_);
v___x_1861_ = lean_array_get_size(v_path_1860_);
v___x_1862_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findEntryAux___redArg(v_tree_1857_, v_path_1860_, v___x_1861_);
lean_dec_ref(v_path_1860_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findEntry_x3f(lean_object* v_00_u03b1_1863_, lean_object* v_t_1864_, lean_object* v_n_1865_){
_start:
{
lean_object* v___x_1866_; 
v___x_1866_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1864_, v_n_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* lean_imported_extra_consts_find_entry_core(lean_object* v_t_1867_, lean_object* v_n_1868_){
_start:
{
lean_object* v___x_1869_; 
v___x_1869_ = l_Lean_ImportedConsts_findEntry_x3f___redArg(v_t_1867_, v_n_1868_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraEntryCachedImpl___boxed(lean_object* v_cache_x3f_1873_, lean_object* v_t_1874_, lean_object* v_n_1875_){
_start:
{
lean_object* v_res_1876_; 
v_res_1876_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1873_, v_t_1874_, v_n_1875_);
lean_dec(v_n_1875_);
lean_dec_ref(v_t_1874_);
lean_dec(v_cache_x3f_1873_);
return v_res_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f(lean_object* v_t_1877_, lean_object* v_n_1878_){
_start:
{
lean_object* v_cache_x3f_1879_; lean_object* v___x_1880_; 
v_cache_x3f_1879_ = lean_ctor_get(v_t_1877_, 0);
v___x_1880_ = lean_imported_extra_consts_find_entry_cached(v_cache_x3f_1879_, v_t_1877_, v_n_1878_);
return v___x_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraEntryCached_x3f___boxed(lean_object* v_t_1881_, lean_object* v_n_1882_){
_start:
{
lean_object* v_res_1883_; 
v_res_1883_ = l_Lean_ImportedConsts_findExtraEntryCached_x3f(v_t_1881_, v_n_1882_);
lean_dec(v_n_1882_);
lean_dec_ref(v_t_1881_);
return v_res_1883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_findExtraModIdxCachedImpl___boxed(lean_object* v_cache_x3f_1887_, lean_object* v_t_1888_, lean_object* v_n_1889_){
_start:
{
lean_object* v_res_1890_; 
v_res_1890_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1887_, v_t_1888_, v_n_1889_);
lean_dec(v_n_1889_);
lean_dec_ref(v_t_1888_);
lean_dec(v_cache_x3f_1887_);
return v_res_1890_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f(lean_object* v_t_1891_, lean_object* v_n_1892_){
_start:
{
lean_object* v_cache_x3f_1893_; lean_object* v___x_1894_; lean_object* v_zero_1895_; uint8_t v_isZero_1896_; 
v_cache_x3f_1893_ = lean_ctor_get(v_t_1891_, 0);
v___x_1894_ = lean_imported_extra_consts_find_mod_idx_cached(v_cache_x3f_1893_, v_t_1891_, v_n_1892_);
v_zero_1895_ = lean_unsigned_to_nat(0u);
v_isZero_1896_ = lean_nat_dec_eq(v___x_1894_, v_zero_1895_);
if (v_isZero_1896_ == 1)
{
lean_object* v___x_1897_; 
lean_dec(v___x_1894_);
v___x_1897_ = lean_box(0);
return v___x_1897_;
}
else
{
lean_object* v_one_1898_; lean_object* v_n_1899_; lean_object* v___x_1900_; 
v_one_1898_ = lean_unsigned_to_nat(1u);
v_n_1899_ = lean_nat_sub(v___x_1894_, v_one_1898_);
lean_dec(v___x_1894_);
v___x_1900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1900_, 0, v_n_1899_);
return v___x_1900_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_findExtraModIdxCached_x3f___boxed(lean_object* v_t_1901_, lean_object* v_n_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l_Lean_ImportedConsts_findExtraModIdxCached_x3f(v_t_1901_, v_n_1902_);
lean_dec(v_n_1902_);
lean_dec_ref(v_t_1901_);
return v_res_1903_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f___redArg(lean_object* v_t_1904_, lean_object* v_n_1905_){
_start:
{
lean_object* v_tree_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v_path_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
v_tree_1906_ = lean_ctor_get(v_t_1904_, 1);
lean_inc_ref(v_tree_1906_);
lean_dec_ref(v_t_1904_);
v___x_1907_ = lean_unsigned_to_nat(8u);
v___x_1908_ = lean_mk_empty_array_with_capacity(v___x_1907_);
v_path_1909_ = l___private_Lean_ConstTrie_0__Lean_prefixesOf(v_n_1905_, v___x_1908_);
v___x_1910_ = lean_array_get_size(v_path_1909_);
v___x_1911_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_findValAux___redArg(v_tree_1906_, v_path_1909_, v___x_1910_);
lean_dec_ref(v_path_1909_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_find_x3f(lean_object* v_00_u03b1_1912_, lean_object* v_t_1913_, lean_object* v_n_1914_){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_1913_, v_n_1914_);
return v___x_1915_;
}
}
static lean_object* _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0(void){
_start:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; 
v___x_1916_ = lean_obj_once(&l_Lean_instInhabitedConstTrie___closed__0, &l_Lean_instInhabitedConstTrie___closed__0_once, _init_l_Lean_instInhabitedConstTrie___closed__0);
v___x_1917_ = lean_unsigned_to_nat(0u);
v___x_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1917_);
lean_ctor_set(v___x_1918_, 1, v___x_1916_);
return v___x_1918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(lean_object* v_single_1919_, lean_object* v_multi_1920_, lean_object* v_groups_1921_, lean_object* v_k_1922_, lean_object* v_s_1923_){
_start:
{
lean_object* v___x_1924_; uint8_t v___x_1925_; 
v___x_1924_ = lean_array_get_size(v_groups_1921_);
v___x_1925_ = lean_nat_dec_lt(v_k_1922_, v___x_1924_);
if (v___x_1925_ == 0)
{
lean_dec(v_k_1922_);
lean_dec(v_multi_1920_);
lean_dec(v_single_1919_);
return v_s_1923_;
}
else
{
lean_object* v_g_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; uint8_t v___x_1930_; 
v_g_1926_ = lean_array_fget_borrowed(v_groups_1921_, v_k_1922_);
v___x_1927_ = lean_unsigned_to_nat(1u);
v___x_1928_ = lean_nat_add(v_k_1922_, v___x_1927_);
lean_dec(v_k_1922_);
v___x_1929_ = lean_array_get_size(v_g_1926_);
v___x_1930_ = lean_nat_dec_eq(v___x_1929_, v___x_1927_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; 
lean_inc(v_multi_1920_);
lean_inc(v_g_1926_);
v___x_1931_ = lean_apply_4(v_multi_1920_, v_s_1923_, v_g_1926_, lean_box(0), lean_box(0));
v_k_1922_ = v___x_1928_;
v_s_1923_ = v___x_1931_;
goto _start;
}
else
{
lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v_fst_1936_; lean_object* v_snd_1937_; lean_object* v___x_1938_; 
v___x_1933_ = lean_unsigned_to_nat(0u);
v___x_1934_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1935_ = lean_array_get_borrowed(v___x_1934_, v_g_1926_, v___x_1933_);
v_fst_1936_ = lean_ctor_get(v___x_1935_, 0);
v_snd_1937_ = lean_ctor_get(v___x_1935_, 1);
lean_inc(v_single_1919_);
lean_inc(v_snd_1937_);
lean_inc(v_fst_1936_);
v___x_1938_ = lean_apply_3(v_single_1919_, v_s_1923_, v_fst_1936_, v_snd_1937_);
v_k_1922_ = v___x_1928_;
v_s_1923_ = v___x_1938_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___boxed(lean_object* v_single_1940_, lean_object* v_multi_1941_, lean_object* v_groups_1942_, lean_object* v_k_1943_, lean_object* v_s_1944_){
_start:
{
lean_object* v_res_1945_; 
v_res_1945_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1940_, v_multi_1941_, v_groups_1942_, v_k_1943_, v_s_1944_);
lean_dec_ref(v_groups_1942_);
return v_res_1945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(lean_object* v_00_u03b1_1946_, lean_object* v_00_u03c3_1947_, lean_object* v_cands_1948_, lean_object* v_single_1949_, lean_object* v_multi_1950_, lean_object* v_groups_1951_, lean_object* v_hgroups_1952_, lean_object* v_k_1953_, lean_object* v_s_1954_){
_start:
{
lean_object* v___x_1955_; 
v___x_1955_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_1949_, v_multi_1950_, v_groups_1951_, v_k_1953_, v_s_1954_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___boxed(lean_object* v_00_u03b1_1956_, lean_object* v_00_u03c3_1957_, lean_object* v_cands_1958_, lean_object* v_single_1959_, lean_object* v_multi_1960_, lean_object* v_groups_1961_, lean_object* v_hgroups_1962_, lean_object* v_k_1963_, lean_object* v_s_1964_){
_start:
{
lean_object* v_res_1965_; 
v_res_1965_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush(v_00_u03b1_1956_, v_00_u03c3_1957_, v_cands_1958_, v_single_1959_, v_multi_1960_, v_groups_1961_, v_hgroups_1962_, v_k_1963_, v_s_1964_);
lean_dec_ref(v_groups_1961_);
lean_dec_ref(v_cands_1958_);
return v_res_1965_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(uint64_t v___x_1966_, uint64_t v_hash_u2080_1967_, lean_object* v_c_1968_, lean_object* v_as_1969_, lean_object* v_j_1970_){
_start:
{
uint8_t v___y_1976_; lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1978_ = lean_array_get_size(v_as_1969_);
v___x_1979_ = lean_nat_dec_lt(v_j_1970_, v___x_1978_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; 
lean_dec(v_j_1970_);
v___x_1980_ = lean_box(0);
return v___x_1980_;
}
else
{
lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v_snd_1985_; uint8_t v___x_1986_; lean_object* v___y_1988_; lean_object* v___y_1989_; lean_object* v___y_1997_; lean_object* v_key_1999_; 
v___x_1981_ = lean_unsigned_to_nat(0u);
v___x_1982_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_1983_ = lean_array_fget_borrowed(v_as_1969_, v_j_1970_);
v___x_1984_ = lean_array_get_borrowed(v___x_1982_, v___x_1983_, v___x_1981_);
v_snd_1985_ = lean_ctor_get(v___x_1984_, 1);
v___x_1986_ = lean_uint64_dec_eq(v___x_1966_, v_hash_u2080_1967_);
v_key_1999_ = lean_ctor_get(v_snd_1985_, 0);
v___y_1997_ = v_key_1999_;
goto v___jp_1996_;
v___jp_1987_:
{
switch(lean_obj_tag(v___y_1988_))
{
case 0:
{
if (lean_obj_tag(v___y_1989_) == 0)
{
v___y_1976_ = v___x_1986_;
goto v___jp_1975_;
}
else
{
goto v___jp_1971_;
}
}
case 1:
{
if (lean_obj_tag(v___y_1989_) == 1)
{
lean_object* v_str_1990_; lean_object* v_str_1991_; uint8_t v___x_1992_; 
v_str_1990_ = lean_ctor_get(v___y_1988_, 1);
v_str_1991_ = lean_ctor_get(v___y_1989_, 1);
v___x_1992_ = lean_string_dec_eq(v_str_1990_, v_str_1991_);
v___y_1976_ = v___x_1992_;
goto v___jp_1975_;
}
else
{
goto v___jp_1971_;
}
}
default: 
{
if (lean_obj_tag(v___y_1989_) == 2)
{
lean_object* v_i_1993_; lean_object* v_i_1994_; uint8_t v___x_1995_; 
v_i_1993_ = lean_ctor_get(v___y_1988_, 1);
v_i_1994_ = lean_ctor_get(v___y_1989_, 1);
v___x_1995_ = lean_nat_dec_eq(v_i_1993_, v_i_1994_);
v___y_1976_ = v___x_1995_;
goto v___jp_1975_;
}
else
{
goto v___jp_1971_;
}
}
}
}
v___jp_1996_:
{
lean_object* v_key_1998_; 
v_key_1998_ = lean_ctor_get(v_c_1968_, 0);
v___y_1988_ = v___y_1997_;
v___y_1989_ = v_key_1998_;
goto v___jp_1987_;
}
}
v___jp_1971_:
{
lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1972_ = lean_unsigned_to_nat(1u);
v___x_1973_ = lean_nat_add(v_j_1970_, v___x_1972_);
lean_dec(v_j_1970_);
v_j_1970_ = v___x_1973_;
goto _start;
}
v___jp_1975_:
{
if (v___y_1976_ == 0)
{
goto v___jp_1971_;
}
else
{
lean_object* v___x_1977_; 
v___x_1977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1977_, 0, v_j_1970_);
return v___x_1977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg___boxed(lean_object* v___x_2000_, lean_object* v_hash_u2080_2001_, lean_object* v_c_2002_, lean_object* v_as_2003_, lean_object* v_j_2004_){
_start:
{
uint64_t v___x_486__boxed_2005_; uint64_t v_hash_u2080_boxed_2006_; lean_object* v_res_2007_; 
v___x_486__boxed_2005_ = lean_unbox_uint64(v___x_2000_);
lean_dec_ref(v___x_2000_);
v_hash_u2080_boxed_2006_ = lean_unbox_uint64(v_hash_u2080_2001_);
lean_dec_ref(v_hash_u2080_2001_);
v_res_2007_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_486__boxed_2005_, v_hash_u2080_boxed_2006_, v_c_2002_, v_as_2003_, v_j_2004_);
lean_dec_ref(v_as_2003_);
lean_dec_ref(v_c_2002_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(lean_object* v_sorted_2008_, uint64_t v_hash_u2080_2009_, lean_object* v_idx_2010_, lean_object* v_groups_2011_){
_start:
{
lean_object* v_val_2013_; lean_object* v___x_2017_; uint8_t v___x_2018_; 
v___x_2017_ = lean_array_get_size(v_sorted_2008_);
v___x_2018_ = lean_nat_dec_lt(v_idx_2010_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2019_; 
v___x_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2019_, 0, v_groups_2011_);
lean_ctor_set(v___x_2019_, 1, v_idx_2010_);
return v___x_2019_;
}
else
{
lean_object* v___x_2020_; uint64_t v_hash_2021_; lean_object* v_idx_2022_; lean_object* v_c_2023_; uint8_t v___x_2024_; 
v___x_2020_ = lean_array_fget_borrowed(v_sorted_2008_, v_idx_2010_);
v_hash_2021_ = lean_ctor_get_uint64(v___x_2020_, sizeof(void*)*2);
v_idx_2022_ = lean_ctor_get(v___x_2020_, 0);
v_c_2023_ = lean_ctor_get(v___x_2020_, 1);
v___x_2024_ = lean_uint64_dec_eq(v_hash_2021_, v_hash_u2080_2009_);
if (v___x_2024_ == 0)
{
lean_object* v___x_2025_; 
v___x_2025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2025_, 0, v_groups_2011_);
lean_ctor_set(v___x_2025_, 1, v_idx_2010_);
return v___x_2025_;
}
else
{
lean_object* v___x_2026_; lean_object* v___x_2027_; 
v___x_2026_ = lean_unsigned_to_nat(0u);
v___x_2027_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v_hash_2021_, v_hash_u2080_2009_, v_c_2023_, v_groups_2011_, v___x_2026_);
if (lean_obj_tag(v___x_2027_) == 0)
{
lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
lean_inc_ref(v_c_2023_);
lean_inc(v_idx_2022_);
v___x_2028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2028_, 0, v_idx_2022_);
lean_ctor_set(v___x_2028_, 1, v_c_2023_);
v___x_2029_ = lean_unsigned_to_nat(1u);
v___x_2030_ = lean_mk_empty_array_with_capacity(v___x_2029_);
v___x_2031_ = lean_array_push(v___x_2030_, v___x_2028_);
v___x_2032_ = lean_array_push(v_groups_2011_, v___x_2031_);
v_val_2013_ = v___x_2032_;
goto v___jp_2012_;
}
else
{
lean_object* v_val_2033_; lean_object* v___x_2034_; uint8_t v___x_2035_; 
v_val_2033_ = lean_ctor_get(v___x_2027_, 0);
lean_inc(v_val_2033_);
lean_dec_ref_known(v___x_2027_, 1);
v___x_2034_ = lean_array_get_size(v_groups_2011_);
v___x_2035_ = lean_nat_dec_lt(v_val_2033_, v___x_2034_);
if (v___x_2035_ == 0)
{
lean_dec(v_val_2033_);
v_val_2013_ = v_groups_2011_;
goto v___jp_2012_;
}
else
{
lean_object* v_v_2036_; lean_object* v___x_2037_; lean_object* v_xs_x27_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; 
v_v_2036_ = lean_array_fget(v_groups_2011_, v_val_2033_);
v___x_2037_ = lean_box(0);
v_xs_x27_2038_ = lean_array_fset(v_groups_2011_, v_val_2033_, v___x_2037_);
lean_inc_ref(v_c_2023_);
lean_inc(v_idx_2022_);
v___x_2039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2039_, 0, v_idx_2022_);
lean_ctor_set(v___x_2039_, 1, v_c_2023_);
v___x_2040_ = lean_array_push(v_v_2036_, v___x_2039_);
v___x_2041_ = lean_array_fset(v_xs_x27_2038_, v_val_2033_, v___x_2040_);
lean_dec(v_val_2033_);
v_val_2013_ = v___x_2041_;
goto v___jp_2012_;
}
}
}
}
v___jp_2012_:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2014_ = lean_unsigned_to_nat(1u);
v___x_2015_ = lean_nat_add(v_idx_2010_, v___x_2014_);
lean_dec(v_idx_2010_);
v_idx_2010_ = v___x_2015_;
v_groups_2011_ = v_val_2013_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg___boxed(lean_object* v_sorted_2042_, lean_object* v_hash_u2080_2043_, lean_object* v_idx_2044_, lean_object* v_groups_2045_){
_start:
{
uint64_t v_hash_u2080_boxed_2046_; lean_object* v_res_2047_; 
v_hash_u2080_boxed_2046_ = lean_unbox_uint64(v_hash_u2080_2043_);
lean_dec_ref(v_hash_u2080_2043_);
v_res_2047_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2042_, v_hash_u2080_boxed_2046_, v_idx_2044_, v_groups_2045_);
lean_dec_ref(v_sorted_2042_);
return v_res_2047_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(lean_object* v_00_u03b1_2048_, lean_object* v_cands_2049_, lean_object* v_sorted_2050_, uint64_t v_hash_u2080_2051_, lean_object* v_idx_2052_, lean_object* v_groups_2053_, lean_object* v_hgroups_2054_){
_start:
{
lean_object* v___x_2055_; 
v___x_2055_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2050_, v_hash_u2080_2051_, v_idx_2052_, v_groups_2053_);
return v___x_2055_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___boxed(lean_object* v_00_u03b1_2056_, lean_object* v_cands_2057_, lean_object* v_sorted_2058_, lean_object* v_hash_u2080_2059_, lean_object* v_idx_2060_, lean_object* v_groups_2061_, lean_object* v_hgroups_2062_){
_start:
{
uint64_t v_hash_u2080_boxed_2063_; lean_object* v_res_2064_; 
v_hash_u2080_boxed_2063_ = lean_unbox_uint64(v_hash_u2080_2059_);
lean_dec_ref(v_hash_u2080_2059_);
v_res_2064_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather(v_00_u03b1_2056_, v_cands_2057_, v_sorted_2058_, v_hash_u2080_boxed_2063_, v_idx_2060_, v_groups_2061_, v_hgroups_2062_);
lean_dec_ref(v_sorted_2058_);
lean_dec_ref(v_cands_2057_);
return v_res_2064_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(lean_object* v_00_u03b1_2065_, uint64_t v___x_2066_, uint64_t v_hash_u2080_2067_, lean_object* v_c_2068_, lean_object* v_as_2069_, lean_object* v_j_2070_){
_start:
{
lean_object* v___x_2071_; 
v___x_2071_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___redArg(v___x_2066_, v_hash_u2080_2067_, v_c_2068_, v_as_2069_, v_j_2070_);
return v___x_2071_;
}
}
LEAN_EXPORT lean_object* l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0___boxed(lean_object* v_00_u03b1_2072_, lean_object* v___x_2073_, lean_object* v_hash_u2080_2074_, lean_object* v_c_2075_, lean_object* v_as_2076_, lean_object* v_j_2077_){
_start:
{
uint64_t v___x_615__boxed_2078_; uint64_t v_hash_u2080_boxed_2079_; lean_object* v_res_2080_; 
v___x_615__boxed_2078_ = lean_unbox_uint64(v___x_2073_);
lean_dec_ref(v___x_2073_);
v_hash_u2080_boxed_2079_ = lean_unbox_uint64(v_hash_u2080_2074_);
lean_dec_ref(v_hash_u2080_2074_);
v_res_2080_ = l_Array_findIdx_x3f_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_spec__0(v_00_u03b1_2072_, v___x_615__boxed_2078_, v_hash_u2080_boxed_2079_, v_c_2075_, v_as_2076_, v_j_2077_);
lean_dec_ref(v_as_2076_);
lean_dec_ref(v_c_2075_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter___redArg(lean_object* v_x_2081_, lean_object* v_h__1_2082_){
_start:
{
uint64_t v_hash_2083_; lean_object* v_idx_2084_; lean_object* v_c_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
v_hash_2083_ = lean_ctor_get_uint64(v_x_2081_, sizeof(void*)*2);
v_idx_2084_ = lean_ctor_get(v_x_2081_, 0);
lean_inc(v_idx_2084_);
v_c_2085_ = lean_ctor_get(v_x_2081_, 1);
lean_inc_ref(v_c_2085_);
lean_dec_ref(v_x_2081_);
v___x_2086_ = lean_box_uint64(v_hash_2083_);
v___x_2087_ = lean_apply_3(v_h__1_2082_, v___x_2086_, v_idx_2084_, v_c_2085_);
return v___x_2087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter(lean_object* v_00_u03b1_2088_, lean_object* v_cands_2089_, lean_object* v_motive_2090_, lean_object* v_x_2091_, lean_object* v_h__1_2092_){
_start:
{
uint64_t v_hash_2093_; lean_object* v_idx_2094_; lean_object* v_c_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
v_hash_2093_ = lean_ctor_get_uint64(v_x_2091_, sizeof(void*)*2);
v_idx_2094_ = lean_ctor_get(v_x_2091_, 0);
lean_inc(v_idx_2094_);
v_c_2095_ = lean_ctor_get(v_x_2091_, 1);
lean_inc_ref(v_c_2095_);
lean_dec_ref(v_x_2091_);
v___x_2096_ = lean_box_uint64(v_hash_2093_);
v___x_2097_ = lean_apply_3(v_h__1_2092_, v___x_2096_, v_idx_2094_, v_c_2095_);
return v___x_2097_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter___boxed(lean_object* v_00_u03b1_2098_, lean_object* v_cands_2099_, lean_object* v_motive_2100_, lean_object* v_x_2101_, lean_object* v_h__1_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__3_splitter(v_00_u03b1_2098_, v_cands_2099_, v_motive_2100_, v_x_2101_, v_h__1_2102_);
lean_dec_ref(v_cands_2099_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter___redArg(lean_object* v_x_2104_, lean_object* v_h__1_2105_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = lean_apply_2(v_h__1_2105_, v_x_2104_, lean_box(0));
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter(lean_object* v_00_u03b1_2107_, lean_object* v_cands_2108_, lean_object* v_motive_2109_, lean_object* v_x_2110_, lean_object* v_h__1_2111_){
_start:
{
lean_object* v___x_2112_; 
v___x_2112_ = lean_apply_2(v_h__1_2111_, v_x_2110_, lean_box(0));
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter___boxed(lean_object* v_00_u03b1_2113_, lean_object* v_cands_2114_, lean_object* v_motive_2115_, lean_object* v_x_2116_, lean_object* v_h__1_2117_){
_start:
{
lean_object* v_res_2118_; 
v_res_2118_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__3_splitter(v_00_u03b1_2113_, v_cands_2114_, v_motive_2115_, v_x_2116_, v_h__1_2117_);
lean_dec_ref(v_cands_2114_);
return v_res_2118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter___redArg(lean_object* v_x_2119_, lean_object* v_h__1_2120_){
_start:
{
lean_object* v___x_2121_; 
v___x_2121_ = lean_apply_3(v_h__1_2120_, v_x_2119_, lean_box(0), lean_box(0));
return v___x_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter(lean_object* v_00_u03b1_2122_, lean_object* v_cands_2123_, lean_object* v_idx_2124_, lean_object* v_motive_2125_, lean_object* v_x_2126_, lean_object* v_h__1_2127_){
_start:
{
lean_object* v___x_2128_; 
v___x_2128_ = lean_apply_3(v_h__1_2127_, v_x_2126_, lean_box(0), lean_box(0));
return v___x_2128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter___boxed(lean_object* v_00_u03b1_2129_, lean_object* v_cands_2130_, lean_object* v_idx_2131_, lean_object* v_motive_2132_, lean_object* v_x_2133_, lean_object* v_h__1_2134_){
_start:
{
lean_object* v_res_2135_; 
v_res_2135_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather_match__1_splitter(v_00_u03b1_2129_, v_cands_2130_, v_idx_2131_, v_motive_2132_, v_x_2133_, v_h__1_2134_);
lean_dec(v_idx_2131_);
lean_dec_ref(v_cands_2130_);
return v_res_2135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(lean_object* v_single_2136_, lean_object* v_multi_2137_, lean_object* v_sorted_2138_, lean_object* v_idx_2139_, lean_object* v_s_2140_){
_start:
{
lean_object* v___x_2141_; uint8_t v___x_2142_; 
v___x_2141_ = lean_array_get_size(v_sorted_2138_);
v___x_2142_ = lean_nat_dec_lt(v_idx_2139_, v___x_2141_);
if (v___x_2142_ == 0)
{
lean_dec(v_idx_2139_);
lean_dec(v_multi_2137_);
lean_dec(v_single_2136_);
return v_s_2140_;
}
else
{
lean_object* v___x_2143_; uint64_t v_hash_2144_; lean_object* v_idx_2145_; lean_object* v_c_2146_; lean_object* v___x_2147_; lean_object* v_idx_2148_; uint8_t v___x_2149_; 
v___x_2143_ = lean_array_fget_borrowed(v_sorted_2138_, v_idx_2139_);
v_hash_2144_ = lean_ctor_get_uint64(v___x_2143_, sizeof(void*)*2);
v_idx_2145_ = lean_ctor_get(v___x_2143_, 0);
v_c_2146_ = lean_ctor_get(v___x_2143_, 1);
v___x_2147_ = lean_unsigned_to_nat(1u);
v_idx_2148_ = lean_nat_add(v_idx_2139_, v___x_2147_);
lean_dec(v_idx_2139_);
v___x_2149_ = lean_nat_dec_lt(v_idx_2148_, v___x_2141_);
if (v___x_2149_ == 0)
{
lean_object* v___x_2150_; 
lean_inc(v_single_2136_);
lean_inc_ref(v_c_2146_);
lean_inc(v_idx_2145_);
v___x_2150_ = lean_apply_3(v_single_2136_, v_s_2140_, v_idx_2145_, v_c_2146_);
v_idx_2139_ = v_idx_2148_;
v_s_2140_ = v___x_2150_;
goto _start;
}
else
{
lean_object* v___x_2152_; uint64_t v_hash_2153_; uint8_t v___x_2154_; 
v___x_2152_ = lean_array_fget_borrowed(v_sorted_2138_, v_idx_2148_);
v_hash_2153_ = lean_ctor_get_uint64(v___x_2152_, sizeof(void*)*2);
v___x_2154_ = lean_uint64_dec_eq(v_hash_2153_, v_hash_2144_);
if (v___x_2154_ == 0)
{
lean_object* v___x_2155_; 
lean_inc(v_single_2136_);
lean_inc_ref(v_c_2146_);
lean_inc(v_idx_2145_);
v___x_2155_ = lean_apply_3(v_single_2136_, v_s_2140_, v_idx_2145_, v_c_2146_);
v_idx_2139_ = v_idx_2148_;
v_s_2140_ = v___x_2155_;
goto _start;
}
else
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v_val_2161_; lean_object* v_fst_2162_; lean_object* v_snd_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; 
lean_inc_ref(v_c_2146_);
lean_inc(v_idx_2145_);
v___x_2157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2157_, 0, v_idx_2145_);
lean_ctor_set(v___x_2157_, 1, v_c_2146_);
v___x_2158_ = lean_mk_empty_array_with_capacity(v___x_2147_);
lean_inc_ref(v___x_2158_);
v___x_2159_ = lean_array_push(v___x_2158_, v___x_2157_);
v___x_2160_ = lean_array_push(v___x_2158_, v___x_2159_);
v_val_2161_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2138_, v_hash_2144_, v_idx_2148_, v___x_2160_);
v_fst_2162_ = lean_ctor_get(v_val_2161_, 0);
lean_inc(v_fst_2162_);
v_snd_2163_ = lean_ctor_get(v_val_2161_, 1);
lean_inc(v_snd_2163_);
lean_dec_ref(v_val_2161_);
v___x_2164_ = lean_unsigned_to_nat(0u);
lean_inc(v_multi_2137_);
lean_inc(v_single_2136_);
v___x_2165_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg(v_single_2136_, v_multi_2137_, v_fst_2162_, v___x_2164_, v_s_2140_);
lean_dec(v_fst_2162_);
v_idx_2139_ = v_snd_2163_;
v_s_2140_ = v___x_2165_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg___boxed(lean_object* v_single_2167_, lean_object* v_multi_2168_, lean_object* v_sorted_2169_, lean_object* v_idx_2170_, lean_object* v_s_2171_){
_start:
{
lean_object* v_res_2172_; 
v_res_2172_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2167_, v_multi_2168_, v_sorted_2169_, v_idx_2170_, v_s_2171_);
lean_dec_ref(v_sorted_2169_);
return v_res_2172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(lean_object* v_00_u03b1_2173_, lean_object* v_00_u03c3_2174_, lean_object* v_cands_2175_, lean_object* v_single_2176_, lean_object* v_multi_2177_, lean_object* v_sorted_2178_, lean_object* v_idx_2179_, lean_object* v_s_2180_){
_start:
{
lean_object* v___x_2181_; 
v___x_2181_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2176_, v_multi_2177_, v_sorted_2178_, v_idx_2179_, v_s_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___boxed(lean_object* v_00_u03b1_2182_, lean_object* v_00_u03c3_2183_, lean_object* v_cands_2184_, lean_object* v_single_2185_, lean_object* v_multi_2186_, lean_object* v_sorted_2187_, lean_object* v_idx_2188_, lean_object* v_s_2189_){
_start:
{
lean_object* v_res_2190_; 
v_res_2190_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go(v_00_u03b1_2182_, v_00_u03c3_2183_, v_cands_2184_, v_single_2185_, v_multi_2186_, v_sorted_2187_, v_idx_2188_, v_s_2189_);
lean_dec_ref(v_sorted_2187_);
lean_dec_ref(v_cands_2184_);
return v_res_2190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter___redArg(lean_object* v_x_2191_, lean_object* v_h__1_2192_){
_start:
{
lean_object* v_fst_2193_; lean_object* v_snd_2194_; lean_object* v___x_2195_; 
v_fst_2193_ = lean_ctor_get(v_x_2191_, 0);
lean_inc(v_fst_2193_);
v_snd_2194_ = lean_ctor_get(v_x_2191_, 1);
lean_inc(v_snd_2194_);
lean_dec_ref(v_x_2191_);
v___x_2195_ = lean_apply_4(v_h__1_2192_, v_fst_2193_, v_snd_2194_, lean_box(0), lean_box(0));
return v___x_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter(lean_object* v_00_u03b1_2196_, lean_object* v_cands_2197_, lean_object* v_idx_2198_, lean_object* v_motive_2199_, lean_object* v_x_2200_, lean_object* v_h__1_2201_){
_start:
{
lean_object* v_fst_2202_; lean_object* v_snd_2203_; lean_object* v___x_2204_; 
v_fst_2202_ = lean_ctor_get(v_x_2200_, 0);
lean_inc(v_fst_2202_);
v_snd_2203_ = lean_ctor_get(v_x_2200_, 1);
lean_inc(v_snd_2203_);
lean_dec_ref(v_x_2200_);
v___x_2204_ = lean_apply_4(v_h__1_2201_, v_fst_2202_, v_snd_2203_, lean_box(0), lean_box(0));
return v___x_2204_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter___boxed(lean_object* v_00_u03b1_2205_, lean_object* v_cands_2206_, lean_object* v_idx_2207_, lean_object* v_motive_2208_, lean_object* v_x_2209_, lean_object* v_h__1_2210_){
_start:
{
lean_object* v_res_2211_; 
v_res_2211_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go_match__1_splitter(v_00_u03b1_2205_, v_cands_2206_, v_idx_2207_, v_motive_2208_, v_x_2209_, v_h__1_2210_);
lean_dec(v_idx_2207_);
lean_dec_ref(v_cands_2206_);
return v_res_2211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(lean_object* v_a_2212_, lean_object* v_x_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v___y_2216_; lean_object* v_snd_2220_; 
v_snd_2220_ = lean_ctor_get(v_a_2212_, 1);
switch(lean_obj_tag(v_snd_2220_))
{
case 0:
{
lean_object* v___x_2221_; 
v___x_2221_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2216_ = v___x_2221_;
goto v___jp_2215_;
}
case 1:
{
lean_object* v_children_2222_; 
v_children_2222_ = lean_ctor_get(v_snd_2220_, 1);
v___y_2216_ = v_children_2222_;
goto v___jp_2215_;
}
default: 
{
lean_object* v_children_2223_; 
v_children_2223_ = lean_ctor_get(v_snd_2220_, 2);
v___y_2216_ = v_children_2223_;
goto v___jp_2215_;
}
}
v___jp_2215_:
{
lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2217_ = lean_array_get_size(v___y_2216_);
v___x_2218_ = lean_nat_add(v___y_2214_, v___x_2217_);
v___x_2219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
return v___x_2219_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0___boxed(lean_object* v_a_2224_, lean_object* v_x_2225_, lean_object* v___y_2226_){
_start:
{
lean_object* v_res_2227_; 
v_res_2227_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__0(v_a_2224_, v_x_2225_, v___y_2226_);
lean_dec(v___y_2226_);
lean_dec_ref(v_a_2224_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1(lean_object* v_fst_2228_, lean_object* v_c_2229_, lean_object* v_h_x27_2230_, lean_object* v_____s_2231_){
_start:
{
uint64_t v___y_2233_; lean_object* v___y_2238_; lean_object* v_key_2241_; 
v_key_2241_ = lean_ctor_get(v_c_2229_, 0);
lean_inc(v_key_2241_);
v___y_2238_ = v_key_2241_;
goto v___jp_2237_;
v___jp_2232_:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2234_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2234_, 0, v_fst_2228_);
lean_ctor_set(v___x_2234_, 1, v_c_2229_);
lean_ctor_set_uint64(v___x_2234_, sizeof(void*)*2, v___y_2233_);
v___x_2235_ = lean_array_push(v_____s_2231_, v___x_2234_);
v___x_2236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
return v___x_2236_;
}
v___jp_2237_:
{
if (lean_obj_tag(v___y_2238_) == 0)
{
uint64_t v___x_2239_; 
v___x_2239_ = 1723ULL;
v___y_2233_ = v___x_2239_;
goto v___jp_2232_;
}
else
{
uint64_t v_hash_2240_; 
v_hash_2240_ = lean_ctor_get_uint64(v___y_2238_, sizeof(void*)*2);
lean_dec(v___y_2238_);
v___y_2233_ = v_hash_2240_;
goto v___jp_2232_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__2(lean_object* v___x_2242_, lean_object* v_p_2243_, lean_object* v_h_2244_, lean_object* v_____s_2245_){
_start:
{
lean_object* v_fst_2246_; lean_object* v_snd_2247_; lean_object* v___f_2248_; lean_object* v___y_2250_; 
v_fst_2246_ = lean_ctor_get(v_p_2243_, 0);
lean_inc(v_fst_2246_);
v_snd_2247_ = lean_ctor_get(v_p_2243_, 1);
lean_inc(v_snd_2247_);
lean_dec_ref(v_p_2243_);
v___f_2248_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__1), 4, 1);
lean_closure_set(v___f_2248_, 0, v_fst_2246_);
switch(lean_obj_tag(v_snd_2247_))
{
case 0:
{
lean_object* v___x_2255_; 
lean_dec_ref_known(v_snd_2247_, 2);
v___x_2255_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2250_ = v___x_2255_;
goto v___jp_2249_;
}
case 1:
{
lean_object* v_children_2256_; 
v_children_2256_ = lean_ctor_get(v_snd_2247_, 1);
lean_inc_ref(v_children_2256_);
lean_dec_ref_known(v_snd_2247_, 2);
v___y_2250_ = v_children_2256_;
goto v___jp_2249_;
}
default: 
{
lean_object* v_children_2257_; 
v_children_2257_ = lean_ctor_get(v_snd_2247_, 2);
lean_inc_ref(v_children_2257_);
lean_dec_ref_known(v_snd_2247_, 3);
v___y_2250_ = v_children_2257_;
goto v___jp_2249_;
}
}
v___jp_2249_:
{
size_t v_sz_2251_; size_t v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
v_sz_2251_ = lean_array_size(v___y_2250_);
v___x_2252_ = ((size_t)0ULL);
v___x_2253_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2242_, v___y_2250_, v___f_2248_, v_sz_2251_, v___x_2252_, v_____s_2245_);
v___x_2254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2253_);
return v___x_2254_;
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(lean_object* v_a_2258_, lean_object* v_b_2259_){
_start:
{
uint64_t v_hash_2260_; lean_object* v_idx_2261_; uint64_t v_hash_2262_; lean_object* v_idx_2263_; uint8_t v___x_2264_; 
v_hash_2260_ = lean_ctor_get_uint64(v_a_2258_, sizeof(void*)*2);
v_idx_2261_ = lean_ctor_get(v_a_2258_, 0);
v_hash_2262_ = lean_ctor_get_uint64(v_b_2259_, sizeof(void*)*2);
v_idx_2263_ = lean_ctor_get(v_b_2259_, 0);
v___x_2264_ = lean_uint64_dec_lt(v_hash_2260_, v_hash_2262_);
if (v___x_2264_ == 0)
{
uint8_t v___x_2265_; 
v___x_2265_ = lean_uint64_dec_eq(v_hash_2260_, v_hash_2262_);
if (v___x_2265_ == 0)
{
return v___x_2265_;
}
else
{
uint8_t v___x_2266_; 
v___x_2266_ = lean_nat_dec_lt(v_idx_2261_, v_idx_2263_);
return v___x_2266_;
}
}
else
{
return v___x_2264_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3___boxed(lean_object* v_a_2267_, lean_object* v_b_2268_){
_start:
{
uint8_t v_res_2269_; lean_object* v_r_2270_; 
v_res_2269_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v_a_2267_, v_b_2268_);
lean_dec_ref(v_b_2268_);
lean_dec_ref(v_a_2267_);
v_r_2270_ = lean_box(v_res_2269_);
return v_r_2270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg(lean_object* v_cands_2294_, lean_object* v_init_2295_, lean_object* v_single_2296_, lean_object* v_multi_2297_){
_start:
{
lean_object* v___f_2298_; lean_object* v___x_2299_; lean_object* v___f_2300_; lean_object* v_total_2301_; size_t v_sz_2302_; size_t v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; uint8_t v___x_2308_; 
v___f_2298_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2299_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2300_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2301_ = lean_unsigned_to_nat(0u);
v_sz_2302_ = lean_array_size(v_cands_2294_);
v___x_2303_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2294_);
v___x_2304_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2299_, v_cands_2294_, v___f_2298_, v_sz_2302_, v___x_2303_, v_total_2301_);
v___x_2305_ = lean_mk_empty_array_with_capacity(v___x_2304_);
lean_dec(v___x_2304_);
v___x_2306_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2299_, v_cands_2294_, v___f_2300_, v_sz_2302_, v___x_2303_, v___x_2305_);
v___x_2307_ = lean_array_get_size(v___x_2306_);
v___x_2308_ = lean_nat_dec_eq(v___x_2307_, v_total_2301_);
if (v___x_2308_ == 0)
{
lean_object* v___f_2309_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___y_2318_; uint8_t v___x_2320_; 
v___f_2309_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2315_ = lean_unsigned_to_nat(1u);
v___x_2316_ = lean_nat_sub(v___x_2307_, v___x_2315_);
v___x_2320_ = lean_nat_dec_le(v_total_2301_, v___x_2316_);
if (v___x_2320_ == 0)
{
lean_inc(v___x_2316_);
v___y_2318_ = v___x_2316_;
goto v___jp_2317_;
}
else
{
v___y_2318_ = v_total_2301_;
goto v___jp_2317_;
}
v___jp_2310_:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2309_, v___x_2307_, v___x_2306_, v___y_2311_, v___y_2312_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2312_);
v___x_2314_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2296_, v_multi_2297_, v___x_2313_, v_total_2301_, v_init_2295_);
lean_dec_ref(v___x_2313_);
return v___x_2314_;
}
v___jp_2317_:
{
uint8_t v___x_2319_; 
v___x_2319_ = lean_nat_dec_le(v___y_2318_, v___x_2316_);
if (v___x_2319_ == 0)
{
lean_dec(v___x_2316_);
lean_inc(v___y_2318_);
v___y_2311_ = v___y_2318_;
v___y_2312_ = v___y_2318_;
goto v___jp_2310_;
}
else
{
v___y_2311_ = v___y_2318_;
v___y_2312_ = v___x_2316_;
goto v___jp_2310_;
}
}
}
else
{
lean_object* v___x_2321_; 
v___x_2321_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2296_, v_multi_2297_, v___x_2306_, v_total_2301_, v_init_2295_);
lean_dec(v___x_2306_);
return v___x_2321_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups(lean_object* v_00_u03b1_2322_, lean_object* v_00_u03c3_2323_, lean_object* v_cands_2324_, lean_object* v_init_2325_, lean_object* v_single_2326_, lean_object* v_multi_2327_){
_start:
{
lean_object* v___f_2328_; lean_object* v___x_2329_; lean_object* v___f_2330_; lean_object* v_total_2331_; size_t v_sz_2332_; size_t v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; uint8_t v___x_2338_; 
v___f_2328_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__0));
v___x_2329_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__10));
v___f_2330_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__11));
v_total_2331_ = lean_unsigned_to_nat(0u);
v_sz_2332_ = lean_array_size(v_cands_2324_);
v___x_2333_ = ((size_t)0ULL);
lean_inc_ref(v_cands_2324_);
v___x_2334_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2329_, v_cands_2324_, v___f_2328_, v_sz_2332_, v___x_2333_, v_total_2331_);
v___x_2335_ = lean_mk_empty_array_with_capacity(v___x_2334_);
lean_dec(v___x_2334_);
v___x_2336_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v___x_2329_, v_cands_2324_, v___f_2330_, v_sz_2332_, v___x_2333_, v___x_2335_);
v___x_2337_ = lean_array_get_size(v___x_2336_);
v___x_2338_ = lean_nat_dec_eq(v___x_2337_, v_total_2331_);
if (v___x_2338_ == 0)
{
lean_object* v___f_2339_; lean_object* v___y_2341_; lean_object* v___y_2342_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___y_2348_; uint8_t v___x_2350_; 
v___f_2339_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___closed__12));
v___x_2345_ = lean_unsigned_to_nat(1u);
v___x_2346_ = lean_nat_sub(v___x_2337_, v___x_2345_);
v___x_2350_ = lean_nat_dec_le(v_total_2331_, v___x_2346_);
if (v___x_2350_ == 0)
{
lean_inc(v___x_2346_);
v___y_2348_ = v___x_2346_;
goto v___jp_2347_;
}
else
{
v___y_2348_ = v_total_2331_;
goto v___jp_2347_;
}
v___jp_2340_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; 
v___x_2343_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2339_, v___x_2337_, v___x_2336_, v___y_2341_, v___y_2342_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2342_);
v___x_2344_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2326_, v_multi_2327_, v___x_2343_, v_total_2331_, v_init_2325_);
lean_dec_ref(v___x_2343_);
return v___x_2344_;
}
v___jp_2347_:
{
uint8_t v___x_2349_; 
v___x_2349_ = lean_nat_dec_le(v___y_2348_, v___x_2346_);
if (v___x_2349_ == 0)
{
lean_dec(v___x_2346_);
lean_inc(v___y_2348_);
v___y_2341_ = v___y_2348_;
v___y_2342_ = v___y_2348_;
goto v___jp_2340_;
}
else
{
v___y_2341_ = v___y_2348_;
v___y_2342_ = v___x_2346_;
goto v___jp_2340_;
}
}
}
else
{
lean_object* v___x_2351_; 
v___x_2351_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___redArg(v_single_2326_, v_multi_2327_, v___x_2336_, v_total_2331_, v_init_2325_);
lean_dec(v___x_2336_);
return v___x_2351_;
}
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(lean_object* v_covered_2354_, lean_object* v_as_2355_, size_t v_sz_2356_, size_t v_i_2357_, uint64_t v_b_2358_){
_start:
{
uint8_t v___x_2359_; 
v___x_2359_ = lean_usize_dec_lt(v_i_2357_, v_sz_2356_);
if (v___x_2359_ == 0)
{
return v_b_2358_;
}
else
{
lean_object* v_a_2360_; lean_object* v_fst_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; uint64_t v___x_2364_; uint64_t v___x_2365_; size_t v___x_2366_; size_t v___x_2367_; 
v_a_2360_ = lean_array_uget_borrowed(v_as_2355_, v_i_2357_);
v_fst_2361_ = lean_ctor_get(v_a_2360_, 0);
v___x_2362_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed__const__1));
v___x_2363_ = lean_array_get_borrowed(v___x_2362_, v_covered_2354_, v_fst_2361_);
v___x_2364_ = lean_unbox_uint64(v___x_2363_);
v___x_2365_ = lean_uint64_land(v_b_2358_, v___x_2364_);
v___x_2366_ = ((size_t)1ULL);
v___x_2367_ = lean_usize_add(v_i_2357_, v___x_2366_);
v_i_2357_ = v___x_2367_;
v_b_2358_ = v___x_2365_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg___boxed(lean_object* v_covered_2369_, lean_object* v_as_2370_, lean_object* v_sz_2371_, lean_object* v_i_2372_, lean_object* v_b_2373_){
_start:
{
size_t v_sz_boxed_2374_; size_t v_i_boxed_2375_; uint64_t v_b_boxed_2376_; uint64_t v_res_2377_; lean_object* v_r_2378_; 
v_sz_boxed_2374_ = lean_unbox_usize(v_sz_2371_);
lean_dec(v_sz_2371_);
v_i_boxed_2375_ = lean_unbox_usize(v_i_2372_);
lean_dec(v_i_2372_);
v_b_boxed_2376_ = lean_unbox_uint64(v_b_2373_);
lean_dec_ref(v_b_2373_);
v_res_2377_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2369_, v_as_2370_, v_sz_boxed_2374_, v_i_boxed_2375_, v_b_boxed_2376_);
lean_dec_ref(v_as_2370_);
lean_dec_ref(v_covered_2369_);
v_r_2378_ = lean_box_uint64(v_res_2377_);
return v_r_2378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(lean_object* v_p_2379_, lean_object* v_as_2380_, size_t v_sz_2381_, size_t v_i_2382_, lean_object* v_b_2383_){
_start:
{
uint8_t v___x_2384_; 
v___x_2384_ = lean_usize_dec_lt(v_i_2382_, v_sz_2381_);
if (v___x_2384_ == 0)
{
return v_b_2383_;
}
else
{
lean_object* v_a_2385_; uint64_t v___y_2387_; lean_object* v___y_2395_; lean_object* v_key_2398_; 
v_a_2385_ = lean_array_uget_borrowed(v_as_2380_, v_i_2382_);
v_key_2398_ = lean_ctor_get(v_a_2385_, 0);
v___y_2395_ = v_key_2398_;
goto v___jp_2394_;
v___jp_2386_:
{
lean_object* v_fst_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; size_t v___x_2391_; size_t v___x_2392_; 
v_fst_2388_ = lean_ctor_get(v_p_2379_, 0);
lean_inc(v_a_2385_);
lean_inc(v_fst_2388_);
v___x_2389_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2389_, 0, v_fst_2388_);
lean_ctor_set(v___x_2389_, 1, v_a_2385_);
lean_ctor_set_uint64(v___x_2389_, sizeof(void*)*2, v___y_2387_);
v___x_2390_ = lean_array_push(v_b_2383_, v___x_2389_);
v___x_2391_ = ((size_t)1ULL);
v___x_2392_ = lean_usize_add(v_i_2382_, v___x_2391_);
v_i_2382_ = v___x_2392_;
v_b_2383_ = v___x_2390_;
goto _start;
}
v___jp_2394_:
{
if (lean_obj_tag(v___y_2395_) == 0)
{
uint64_t v___x_2396_; 
v___x_2396_ = 1723ULL;
v___y_2387_ = v___x_2396_;
goto v___jp_2386_;
}
else
{
uint64_t v_hash_2397_; 
v_hash_2397_ = lean_ctor_get_uint64(v___y_2395_, sizeof(void*)*2);
v___y_2387_ = v_hash_2397_;
goto v___jp_2386_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg___boxed(lean_object* v_p_2399_, lean_object* v_as_2400_, lean_object* v_sz_2401_, lean_object* v_i_2402_, lean_object* v_b_2403_){
_start:
{
size_t v_sz_boxed_2404_; size_t v_i_boxed_2405_; lean_object* v_res_2406_; 
v_sz_boxed_2404_ = lean_unbox_usize(v_sz_2401_);
lean_dec(v_sz_2401_);
v_i_boxed_2405_ = lean_unbox_usize(v_i_2402_);
lean_dec(v_i_2402_);
v_res_2406_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2399_, v_as_2400_, v_sz_boxed_2404_, v_i_boxed_2405_, v_b_2403_);
lean_dec_ref(v_as_2400_);
lean_dec_ref(v_p_2399_);
return v_res_2406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(lean_object* v_cands_2407_, lean_object* v_as_2408_, size_t v_sz_2409_, size_t v_i_2410_, lean_object* v_b_2411_){
_start:
{
uint8_t v___x_2412_; 
v___x_2412_ = lean_usize_dec_lt(v_i_2410_, v_sz_2409_);
if (v___x_2412_ == 0)
{
return v_b_2411_;
}
else
{
lean_object* v_a_2413_; lean_object* v___y_2415_; lean_object* v_snd_2422_; 
v_a_2413_ = lean_array_uget_borrowed(v_as_2408_, v_i_2410_);
v_snd_2422_ = lean_ctor_get(v_a_2413_, 1);
switch(lean_obj_tag(v_snd_2422_))
{
case 0:
{
lean_object* v___x_2423_; 
v___x_2423_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2415_ = v___x_2423_;
goto v___jp_2414_;
}
case 1:
{
lean_object* v_children_2424_; 
v_children_2424_ = lean_ctor_get(v_snd_2422_, 1);
v___y_2415_ = v_children_2424_;
goto v___jp_2414_;
}
default: 
{
lean_object* v_children_2425_; 
v_children_2425_ = lean_ctor_get(v_snd_2422_, 2);
v___y_2415_ = v_children_2425_;
goto v___jp_2414_;
}
}
v___jp_2414_:
{
size_t v_sz_2416_; size_t v___x_2417_; lean_object* v___x_2418_; size_t v___x_2419_; size_t v___x_2420_; 
v_sz_2416_ = lean_array_size(v___y_2415_);
v___x_2417_ = ((size_t)0ULL);
v___x_2418_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_a_2413_, v___y_2415_, v_sz_2416_, v___x_2417_, v_b_2411_);
v___x_2419_ = ((size_t)1ULL);
v___x_2420_ = lean_usize_add(v_i_2410_, v___x_2419_);
v_i_2410_ = v___x_2420_;
v_b_2411_ = v___x_2418_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg___boxed(lean_object* v_cands_2426_, lean_object* v_as_2427_, lean_object* v_sz_2428_, lean_object* v_i_2429_, lean_object* v_b_2430_){
_start:
{
size_t v_sz_boxed_2431_; size_t v_i_boxed_2432_; lean_object* v_res_2433_; 
v_sz_boxed_2431_ = lean_unbox_usize(v_sz_2428_);
lean_dec(v_sz_2428_);
v_i_boxed_2432_ = lean_unbox_usize(v_i_2429_);
lean_dec(v_i_2429_);
v_res_2433_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2426_, v_as_2427_, v_sz_boxed_2431_, v_i_boxed_2432_, v_b_2430_);
lean_dec_ref(v_as_2427_);
lean_dec_ref(v_cands_2426_);
return v_res_2433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(lean_object* v_as_2434_, size_t v_i_2435_, size_t v_stop_2436_, lean_object* v_b_2437_){
_start:
{
lean_object* v___y_2439_; uint8_t v___x_2443_; 
v___x_2443_ = lean_usize_dec_eq(v_i_2435_, v_stop_2436_);
if (v___x_2443_ == 0)
{
lean_object* v___x_2444_; lean_object* v_fst_2445_; lean_object* v_snd_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2457_; 
v___x_2444_ = lean_array_uget(v_as_2434_, v_i_2435_);
v_fst_2445_ = lean_ctor_get(v___x_2444_, 0);
v_snd_2446_ = lean_ctor_get(v___x_2444_, 1);
v_isSharedCheck_2457_ = !lean_is_exclusive(v___x_2444_);
if (v_isSharedCheck_2457_ == 0)
{
v___x_2448_ = v___x_2444_;
v_isShared_2449_ = v_isSharedCheck_2457_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_snd_2446_);
lean_inc(v_fst_2445_);
lean_dec(v___x_2444_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2457_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v_val_2451_; 
if (lean_obj_tag(v_snd_2446_) == 1)
{
lean_dec_ref_known(v_snd_2446_, 2);
lean_del_object(v___x_2448_);
lean_dec(v_fst_2445_);
v___y_2439_ = v_b_2437_;
goto v___jp_2438_;
}
else
{
lean_object* v_val_2456_; 
v_val_2456_ = lean_ctor_get(v_snd_2446_, 1);
lean_inc(v_val_2456_);
lean_dec(v_snd_2446_);
v_val_2451_ = v_val_2456_;
goto v___jp_2450_;
}
v___jp_2450_:
{
lean_object* v___x_2453_; 
if (v_isShared_2449_ == 0)
{
lean_ctor_set(v___x_2448_, 1, v_fst_2445_);
lean_ctor_set(v___x_2448_, 0, v_val_2451_);
v___x_2453_ = v___x_2448_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2455_; 
v_reuseFailAlloc_2455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2455_, 0, v_val_2451_);
lean_ctor_set(v_reuseFailAlloc_2455_, 1, v_fst_2445_);
v___x_2453_ = v_reuseFailAlloc_2455_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
lean_object* v___x_2454_; 
v___x_2454_ = lean_array_push(v_b_2437_, v___x_2453_);
v___y_2439_ = v___x_2454_;
goto v___jp_2438_;
}
}
}
}
else
{
return v_b_2437_;
}
v___jp_2438_:
{
size_t v___x_2440_; size_t v___x_2441_; 
v___x_2440_ = ((size_t)1ULL);
v___x_2441_ = lean_usize_add(v_i_2435_, v___x_2440_);
v_i_2435_ = v___x_2441_;
v_b_2437_ = v___y_2439_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg___boxed(lean_object* v_as_2458_, lean_object* v_i_2459_, lean_object* v_stop_2460_, lean_object* v_b_2461_){
_start:
{
size_t v_i_boxed_2462_; size_t v_stop_boxed_2463_; lean_object* v_res_2464_; 
v_i_boxed_2462_ = lean_unbox_usize(v_i_2459_);
lean_dec(v_i_2459_);
v_stop_boxed_2463_ = lean_unbox_usize(v_stop_2460_);
lean_dec(v_stop_2460_);
v_res_2464_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2458_, v_i_boxed_2462_, v_stop_boxed_2463_, v_b_2461_);
lean_dec_ref(v_as_2458_);
return v_res_2464_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(lean_object* v_as_2467_, lean_object* v_start_2468_, lean_object* v_stop_2469_){
_start:
{
lean_object* v___x_2470_; uint8_t v___x_2471_; 
v___x_2470_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___closed__0));
v___x_2471_ = lean_nat_dec_lt(v_start_2468_, v_stop_2469_);
if (v___x_2471_ == 0)
{
return v___x_2470_;
}
else
{
lean_object* v___x_2472_; uint8_t v___x_2473_; 
v___x_2472_ = lean_array_get_size(v_as_2467_);
v___x_2473_ = lean_nat_dec_le(v_stop_2469_, v___x_2472_);
if (v___x_2473_ == 0)
{
uint8_t v___x_2474_; 
v___x_2474_ = lean_nat_dec_lt(v_start_2468_, v___x_2472_);
if (v___x_2474_ == 0)
{
return v___x_2470_;
}
else
{
size_t v___x_2475_; size_t v___x_2476_; lean_object* v___x_2477_; 
v___x_2475_ = lean_usize_of_nat(v_start_2468_);
v___x_2476_ = lean_usize_of_nat(v___x_2472_);
v___x_2477_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2467_, v___x_2475_, v___x_2476_, v___x_2470_);
return v___x_2477_;
}
}
else
{
size_t v___x_2478_; size_t v___x_2479_; lean_object* v___x_2480_; 
v___x_2478_ = lean_usize_of_nat(v_start_2468_);
v___x_2479_ = lean_usize_of_nat(v_stop_2469_);
v___x_2480_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2467_, v___x_2478_, v___x_2479_, v___x_2470_);
return v___x_2480_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg___boxed(lean_object* v_as_2481_, lean_object* v_start_2482_, lean_object* v_stop_2483_){
_start:
{
lean_object* v_res_2484_; 
v_res_2484_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2481_, v_start_2482_, v_stop_2483_);
lean_dec(v_stop_2483_);
lean_dec(v_start_2482_);
lean_dec_ref(v_as_2481_);
return v_res_2484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(lean_object* v_hi_2485_, lean_object* v_pivot_2486_, lean_object* v_as_2487_, lean_object* v_i_2488_, lean_object* v_k_2489_){
_start:
{
uint8_t v___x_2500_; 
v___x_2500_ = lean_nat_dec_lt(v_k_2489_, v_hi_2485_);
if (v___x_2500_ == 0)
{
lean_object* v___x_2501_; lean_object* v___x_2502_; 
lean_dec(v_k_2489_);
v___x_2501_ = lean_array_fswap(v_as_2487_, v_i_2488_, v_hi_2485_);
v___x_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2502_, 0, v_i_2488_);
lean_ctor_set(v___x_2502_, 1, v___x_2501_);
return v___x_2502_;
}
else
{
lean_object* v___x_2503_; uint64_t v_hash_2504_; lean_object* v_idx_2505_; uint64_t v_hash_2506_; lean_object* v_idx_2507_; uint8_t v___x_2508_; 
v___x_2503_ = lean_array_fget_borrowed(v_as_2487_, v_k_2489_);
v_hash_2504_ = lean_ctor_get_uint64(v___x_2503_, sizeof(void*)*2);
v_idx_2505_ = lean_ctor_get(v___x_2503_, 0);
v_hash_2506_ = lean_ctor_get_uint64(v_pivot_2486_, sizeof(void*)*2);
v_idx_2507_ = lean_ctor_get(v_pivot_2486_, 0);
v___x_2508_ = lean_uint64_dec_lt(v_hash_2504_, v_hash_2506_);
if (v___x_2508_ == 0)
{
uint8_t v___x_2509_; 
v___x_2509_ = lean_uint64_dec_eq(v_hash_2504_, v_hash_2506_);
if (v___x_2509_ == 0)
{
goto v___jp_2496_;
}
else
{
uint8_t v___x_2510_; 
v___x_2510_ = lean_nat_dec_lt(v_idx_2505_, v_idx_2507_);
if (v___x_2510_ == 0)
{
goto v___jp_2496_;
}
else
{
goto v___jp_2490_;
}
}
}
else
{
goto v___jp_2490_;
}
}
v___jp_2490_:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; 
v___x_2491_ = lean_array_fswap(v_as_2487_, v_i_2488_, v_k_2489_);
v___x_2492_ = lean_unsigned_to_nat(1u);
v___x_2493_ = lean_nat_add(v_i_2488_, v___x_2492_);
lean_dec(v_i_2488_);
v___x_2494_ = lean_nat_add(v_k_2489_, v___x_2492_);
lean_dec(v_k_2489_);
v_as_2487_ = v___x_2491_;
v_i_2488_ = v___x_2493_;
v_k_2489_ = v___x_2494_;
goto _start;
}
v___jp_2496_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2497_ = lean_unsigned_to_nat(1u);
v___x_2498_ = lean_nat_add(v_k_2489_, v___x_2497_);
lean_dec(v_k_2489_);
v_k_2489_ = v___x_2498_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg___boxed(lean_object* v_hi_2511_, lean_object* v_pivot_2512_, lean_object* v_as_2513_, lean_object* v_i_2514_, lean_object* v_k_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2511_, v_pivot_2512_, v_as_2513_, v_i_2514_, v_k_2515_);
lean_dec_ref(v_pivot_2512_);
lean_dec(v_hi_2511_);
return v_res_2516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(lean_object* v_n_2517_, lean_object* v_as_2518_, lean_object* v_lo_2519_, lean_object* v_hi_2520_){
_start:
{
lean_object* v___y_2522_; uint8_t v___x_2532_; 
v___x_2532_ = lean_nat_dec_lt(v_lo_2519_, v_hi_2520_);
if (v___x_2532_ == 0)
{
lean_dec(v_lo_2519_);
return v_as_2518_;
}
else
{
lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v_mid_2535_; lean_object* v___y_2537_; lean_object* v___y_2543_; lean_object* v___x_2548_; lean_object* v___x_2549_; uint8_t v___x_2550_; 
v___x_2533_ = lean_nat_add(v_lo_2519_, v_hi_2520_);
v___x_2534_ = lean_unsigned_to_nat(1u);
v_mid_2535_ = lean_nat_shiftr(v___x_2533_, v___x_2534_);
lean_dec(v___x_2533_);
v___x_2548_ = lean_array_fget_borrowed(v_as_2518_, v_mid_2535_);
v___x_2549_ = lean_array_fget_borrowed(v_as_2518_, v_lo_2519_);
v___x_2550_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2548_, v___x_2549_);
if (v___x_2550_ == 0)
{
v___y_2543_ = v_as_2518_;
goto v___jp_2542_;
}
else
{
lean_object* v___x_2551_; 
v___x_2551_ = lean_array_fswap(v_as_2518_, v_lo_2519_, v_mid_2535_);
v___y_2543_ = v___x_2551_;
goto v___jp_2542_;
}
v___jp_2536_:
{
lean_object* v___x_2538_; lean_object* v___x_2539_; uint8_t v___x_2540_; 
v___x_2538_ = lean_array_fget_borrowed(v___y_2537_, v_mid_2535_);
v___x_2539_ = lean_array_fget_borrowed(v___y_2537_, v_hi_2520_);
v___x_2540_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2538_, v___x_2539_);
if (v___x_2540_ == 0)
{
lean_dec(v_mid_2535_);
v___y_2522_ = v___y_2537_;
goto v___jp_2521_;
}
else
{
lean_object* v___x_2541_; 
v___x_2541_ = lean_array_fswap(v___y_2537_, v_mid_2535_, v_hi_2520_);
lean_dec(v_mid_2535_);
v___y_2522_ = v___x_2541_;
goto v___jp_2521_;
}
}
v___jp_2542_:
{
lean_object* v___x_2544_; lean_object* v___x_2545_; uint8_t v___x_2546_; 
v___x_2544_ = lean_array_fget_borrowed(v___y_2543_, v_hi_2520_);
v___x_2545_ = lean_array_fget_borrowed(v___y_2543_, v_lo_2519_);
v___x_2546_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups___redArg___lam__3(v___x_2544_, v___x_2545_);
if (v___x_2546_ == 0)
{
v___y_2537_ = v___y_2543_;
goto v___jp_2536_;
}
else
{
lean_object* v___x_2547_; 
v___x_2547_ = lean_array_fswap(v___y_2543_, v_lo_2519_, v_hi_2520_);
v___y_2537_ = v___x_2547_;
goto v___jp_2536_;
}
}
}
v___jp_2521_:
{
lean_object* v_pivot_2523_; lean_object* v___x_2524_; lean_object* v_fst_2525_; lean_object* v_snd_2526_; uint8_t v___x_2527_; 
v_pivot_2523_ = lean_array_fget(v___y_2522_, v_hi_2520_);
lean_inc_n(v_lo_2519_, 2);
v___x_2524_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2520_, v_pivot_2523_, v___y_2522_, v_lo_2519_, v_lo_2519_);
lean_dec(v_pivot_2523_);
v_fst_2525_ = lean_ctor_get(v___x_2524_, 0);
lean_inc(v_fst_2525_);
v_snd_2526_ = lean_ctor_get(v___x_2524_, 1);
lean_inc(v_snd_2526_);
lean_dec_ref(v___x_2524_);
v___x_2527_ = lean_nat_dec_le(v_hi_2520_, v_fst_2525_);
if (v___x_2527_ == 0)
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; 
v___x_2528_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2517_, v_snd_2526_, v_lo_2519_, v_fst_2525_);
v___x_2529_ = lean_unsigned_to_nat(1u);
v___x_2530_ = lean_nat_add(v_fst_2525_, v___x_2529_);
lean_dec(v_fst_2525_);
v_as_2518_ = v___x_2528_;
v_lo_2519_ = v___x_2530_;
goto _start;
}
else
{
lean_dec(v_fst_2525_);
lean_dec(v_lo_2519_);
return v_snd_2526_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg___boxed(lean_object* v_n_2552_, lean_object* v_as_2553_, lean_object* v_lo_2554_, lean_object* v_hi_2555_){
_start:
{
lean_object* v_res_2556_; 
v_res_2556_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2552_, v_as_2553_, v_lo_2554_, v_hi_2555_);
lean_dec(v_hi_2555_);
lean_dec(v_n_2552_);
return v_res_2556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(lean_object* v_as_2557_, size_t v_sz_2558_, size_t v_i_2559_, lean_object* v_b_2560_){
_start:
{
lean_object* v___y_2562_; uint8_t v___x_2568_; 
v___x_2568_ = lean_usize_dec_lt(v_i_2559_, v_sz_2558_);
if (v___x_2568_ == 0)
{
return v_b_2560_;
}
else
{
lean_object* v_a_2569_; lean_object* v_snd_2570_; 
v_a_2569_ = lean_array_uget_borrowed(v_as_2557_, v_i_2559_);
v_snd_2570_ = lean_ctor_get(v_a_2569_, 1);
switch(lean_obj_tag(v_snd_2570_))
{
case 0:
{
lean_object* v___x_2571_; 
v___x_2571_ = ((lean_object*)(l_Lean_instInhabitedConstTrie___redArg___closed__0));
v___y_2562_ = v___x_2571_;
goto v___jp_2561_;
}
case 1:
{
lean_object* v_children_2572_; 
v_children_2572_ = lean_ctor_get(v_snd_2570_, 1);
v___y_2562_ = v_children_2572_;
goto v___jp_2561_;
}
default: 
{
lean_object* v_children_2573_; 
v_children_2573_ = lean_ctor_get(v_snd_2570_, 2);
v___y_2562_ = v_children_2573_;
goto v___jp_2561_;
}
}
}
v___jp_2561_:
{
lean_object* v___x_2563_; lean_object* v___x_2564_; size_t v___x_2565_; size_t v___x_2566_; 
v___x_2563_ = lean_array_get_size(v___y_2562_);
v___x_2564_ = lean_nat_add(v_b_2560_, v___x_2563_);
lean_dec(v_b_2560_);
v___x_2565_ = ((size_t)1ULL);
v___x_2566_ = lean_usize_add(v_i_2559_, v___x_2565_);
v_i_2559_ = v___x_2566_;
v_b_2560_ = v___x_2564_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg___boxed(lean_object* v_as_2574_, lean_object* v_sz_2575_, lean_object* v_i_2576_, lean_object* v_b_2577_){
_start:
{
size_t v_sz_boxed_2578_; size_t v_i_boxed_2579_; lean_object* v_res_2580_; 
v_sz_boxed_2578_ = lean_unbox_usize(v_sz_2575_);
lean_dec(v_sz_2575_);
v_i_boxed_2579_ = lean_unbox_usize(v_i_2576_);
lean_dec(v_i_2576_);
v_res_2580_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2574_, v_sz_boxed_2578_, v_i_boxed_2579_, v_b_2577_);
lean_dec_ref(v_as_2574_);
return v_res_2580_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(lean_object* v_covered_2581_, lean_object* v_cands_2582_, lean_object* v_sorted_2583_, lean_object* v_idx_2584_, lean_object* v_s_2585_){
_start:
{
lean_object* v___x_2586_; uint8_t v___x_2587_; 
v___x_2586_ = lean_array_get_size(v_sorted_2583_);
v___x_2587_ = lean_nat_dec_lt(v_idx_2584_, v___x_2586_);
if (v___x_2587_ == 0)
{
lean_dec(v_idx_2584_);
return v_s_2585_;
}
else
{
lean_object* v___x_2588_; uint64_t v_hash_2589_; lean_object* v_idx_2590_; lean_object* v_c_2591_; lean_object* v___x_2592_; lean_object* v_idx_2593_; uint8_t v___x_2594_; 
v___x_2588_ = lean_array_fget_borrowed(v_sorted_2583_, v_idx_2584_);
v_hash_2589_ = lean_ctor_get_uint64(v___x_2588_, sizeof(void*)*2);
v_idx_2590_ = lean_ctor_get(v___x_2588_, 0);
v_c_2591_ = lean_ctor_get(v___x_2588_, 1);
v___x_2592_ = lean_unsigned_to_nat(1u);
v_idx_2593_ = lean_nat_add(v_idx_2584_, v___x_2592_);
lean_dec(v_idx_2584_);
v___x_2594_ = lean_nat_dec_lt(v_idx_2593_, v___x_2586_);
if (v___x_2594_ == 0)
{
v_idx_2584_ = v_idx_2593_;
goto _start;
}
else
{
lean_object* v___x_2596_; uint64_t v_hash_2597_; uint8_t v___x_2598_; 
v___x_2596_ = lean_array_fget_borrowed(v_sorted_2583_, v_idx_2593_);
v_hash_2597_ = lean_ctor_get_uint64(v___x_2596_, sizeof(void*)*2);
v___x_2598_ = lean_uint64_dec_eq(v_hash_2597_, v_hash_2589_);
if (v___x_2598_ == 0)
{
v_idx_2584_ = v_idx_2593_;
goto _start;
}
else
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v_val_2604_; lean_object* v_fst_2605_; lean_object* v_snd_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; 
lean_inc_ref(v_c_2591_);
lean_inc(v_idx_2590_);
v___x_2600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2600_, 0, v_idx_2590_);
lean_ctor_set(v___x_2600_, 1, v_c_2591_);
v___x_2601_ = lean_mk_empty_array_with_capacity(v___x_2592_);
lean_inc_ref(v___x_2601_);
v___x_2602_ = lean_array_push(v___x_2601_, v___x_2600_);
v___x_2603_ = lean_array_push(v___x_2601_, v___x_2602_);
v_val_2604_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2583_, v_hash_2589_, v_idx_2593_, v___x_2603_);
v_fst_2605_ = lean_ctor_get(v_val_2604_, 0);
lean_inc(v_fst_2605_);
v_snd_2606_ = lean_ctor_get(v_val_2604_, 1);
lean_inc(v_snd_2606_);
lean_dec_ref(v_val_2604_);
v___x_2607_ = lean_unsigned_to_nat(0u);
v___x_2608_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2581_, v_fst_2605_, v___x_2607_, v_s_2585_);
lean_dec(v_fst_2605_);
v_idx_2584_ = v_snd_2606_;
v_s_2585_ = v___x_2608_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(lean_object* v_covered_2610_, lean_object* v_key_2611_, lean_object* v_cands_2612_, lean_object* v_acc_2613_){
_start:
{
lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2624_; lean_object* v___y_2625_; lean_object* v___y_2626_; lean_object* v___y_2627_; lean_object* v___y_2628_; lean_object* v___y_2629_; lean_object* v___y_2632_; lean_object* v_acc_2633_; lean_object* v___x_2654_; lean_object* v___x_2655_; uint8_t v___x_2656_; 
v___x_2654_ = lean_array_get_size(v_covered_2610_);
v___x_2655_ = lean_unsigned_to_nat(0u);
v___x_2656_ = lean_nat_dec_eq(v___x_2654_, v___x_2655_);
if (v___x_2656_ == 0)
{
uint64_t v_common_2657_; size_t v_sz_2658_; size_t v___x_2659_; uint64_t v___x_2660_; uint64_t v___x_2661_; uint8_t v___x_2662_; 
v_common_2657_ = 18446744073709551615ULL;
v_sz_2658_ = lean_array_size(v_cands_2612_);
v___x_2659_ = ((size_t)0ULL);
v___x_2660_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2610_, v_cands_2612_, v_sz_2658_, v___x_2659_, v_common_2657_);
v___x_2661_ = 0ULL;
v___x_2662_ = lean_uint64_dec_eq(v___x_2660_, v___x_2661_);
if (v___x_2662_ == 0)
{
lean_dec(v_key_2611_);
return v_acc_2613_;
}
else
{
goto v___jp_2645_;
}
}
else
{
goto v___jp_2645_;
}
v___jp_2614_:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2621_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___y_2618_, v___y_2617_, v___y_2619_, v___y_2620_);
lean_dec(v___y_2620_);
lean_dec(v___y_2618_);
v___x_2622_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2610_, v_cands_2612_, v___x_2621_, v___y_2616_, v___y_2615_);
lean_dec_ref(v___x_2621_);
return v___x_2622_;
}
v___jp_2623_:
{
uint8_t v___x_2630_; 
v___x_2630_ = lean_nat_dec_le(v___y_2629_, v___y_2628_);
if (v___x_2630_ == 0)
{
lean_dec(v___y_2628_);
lean_inc(v___y_2629_);
v___y_2615_ = v___y_2625_;
v___y_2616_ = v___y_2624_;
v___y_2617_ = v___y_2626_;
v___y_2618_ = v___y_2627_;
v___y_2619_ = v___y_2629_;
v___y_2620_ = v___y_2629_;
goto v___jp_2614_;
}
else
{
v___y_2615_ = v___y_2625_;
v___y_2616_ = v___y_2624_;
v___y_2617_ = v___y_2626_;
v___y_2618_ = v___y_2627_;
v___y_2619_ = v___y_2629_;
v___y_2620_ = v___y_2628_;
goto v___jp_2614_;
}
}
v___jp_2631_:
{
size_t v_sz_2634_; size_t v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; uint8_t v___x_2640_; 
v_sz_2634_ = lean_array_size(v_cands_2612_);
v___x_2635_ = ((size_t)0ULL);
lean_inc(v___y_2632_);
v___x_2636_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_2612_, v_sz_2634_, v___x_2635_, v___y_2632_);
v___x_2637_ = lean_mk_empty_array_with_capacity(v___x_2636_);
lean_dec(v___x_2636_);
v___x_2638_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2612_, v_cands_2612_, v_sz_2634_, v___x_2635_, v___x_2637_);
v___x_2639_ = lean_array_get_size(v___x_2638_);
v___x_2640_ = lean_nat_dec_eq(v___x_2639_, v___y_2632_);
if (v___x_2640_ == 0)
{
lean_object* v___x_2641_; lean_object* v___x_2642_; uint8_t v___x_2643_; 
v___x_2641_ = lean_unsigned_to_nat(1u);
v___x_2642_ = lean_nat_sub(v___x_2639_, v___x_2641_);
v___x_2643_ = lean_nat_dec_le(v___y_2632_, v___x_2642_);
if (v___x_2643_ == 0)
{
lean_inc(v___x_2642_);
v___y_2624_ = v___y_2632_;
v___y_2625_ = v_acc_2633_;
v___y_2626_ = v___x_2638_;
v___y_2627_ = v___x_2639_;
v___y_2628_ = v___x_2642_;
v___y_2629_ = v___x_2642_;
goto v___jp_2623_;
}
else
{
lean_inc(v___y_2632_);
v___y_2624_ = v___y_2632_;
v___y_2625_ = v_acc_2633_;
v___y_2626_ = v___x_2638_;
v___y_2627_ = v___x_2639_;
v___y_2628_ = v___x_2642_;
v___y_2629_ = v___y_2632_;
goto v___jp_2623_;
}
}
else
{
lean_object* v___x_2644_; 
v___x_2644_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2610_, v_cands_2612_, v___x_2638_, v___y_2632_, v_acc_2633_);
lean_dec_ref(v___x_2638_);
return v___x_2644_;
}
}
v___jp_2645_:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v_entries_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2646_ = lean_unsigned_to_nat(0u);
v___x_2647_ = lean_array_get_size(v_cands_2612_);
v_entries_2648_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2612_, v___x_2646_, v___x_2647_);
v___x_2649_ = lean_unsigned_to_nat(1u);
v___x_2650_ = lean_array_get_size(v_entries_2648_);
v___x_2651_ = lean_nat_dec_lt(v___x_2649_, v___x_2650_);
if (v___x_2651_ == 0)
{
lean_dec_ref(v_entries_2648_);
lean_dec(v_key_2611_);
v___y_2632_ = v___x_2646_;
v_acc_2633_ = v_acc_2613_;
goto v___jp_2631_;
}
else
{
lean_object* v___x_2652_; lean_object* v_acc_2653_; 
v___x_2652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2652_, 0, v_key_2611_);
lean_ctor_set(v___x_2652_, 1, v_entries_2648_);
v_acc_2653_ = lean_array_push(v_acc_2613_, v___x_2652_);
v___y_2632_ = v___x_2646_;
v_acc_2633_ = v_acc_2653_;
goto v___jp_2631_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(lean_object* v_covered_2663_, lean_object* v_groups_2664_, lean_object* v_k_2665_, lean_object* v_s_2666_){
_start:
{
lean_object* v___x_2667_; uint8_t v___x_2668_; 
v___x_2667_ = lean_array_get_size(v_groups_2664_);
v___x_2668_ = lean_nat_dec_lt(v_k_2665_, v___x_2667_);
if (v___x_2668_ == 0)
{
lean_dec(v_k_2665_);
return v_s_2666_;
}
else
{
lean_object* v_g_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; uint8_t v___x_2673_; 
v_g_2669_ = lean_array_fget_borrowed(v_groups_2664_, v_k_2665_);
v___x_2670_ = lean_unsigned_to_nat(1u);
v___x_2671_ = lean_nat_add(v_k_2665_, v___x_2670_);
lean_dec(v_k_2665_);
v___x_2672_ = lean_array_get_size(v_g_2669_);
v___x_2673_ = lean_nat_dec_eq(v___x_2672_, v___x_2670_);
if (v___x_2673_ == 0)
{
lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v_snd_2677_; lean_object* v_key_2678_; lean_object* v___x_2679_; 
v___x_2674_ = lean_unsigned_to_nat(0u);
v___x_2675_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2676_ = lean_array_get_borrowed(v___x_2675_, v_g_2669_, v___x_2674_);
v_snd_2677_ = lean_ctor_get(v___x_2676_, 1);
v_key_2678_ = lean_ctor_get(v_snd_2677_, 0);
lean_inc(v_key_2678_);
v___x_2679_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2663_, v_key_2678_, v_g_2669_, v_s_2666_);
v_k_2665_ = v___x_2671_;
v_s_2666_ = v___x_2679_;
goto _start;
}
else
{
v_k_2665_ = v___x_2671_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg___boxed(lean_object* v_covered_2682_, lean_object* v_groups_2683_, lean_object* v_k_2684_, lean_object* v_s_2685_){
_start:
{
lean_object* v_res_2686_; 
v_res_2686_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2682_, v_groups_2683_, v_k_2684_, v_s_2685_);
lean_dec_ref(v_groups_2683_);
lean_dec_ref(v_covered_2682_);
return v_res_2686_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg___boxed(lean_object* v_covered_2687_, lean_object* v_cands_2688_, lean_object* v_sorted_2689_, lean_object* v_idx_2690_, lean_object* v_s_2691_){
_start:
{
lean_object* v_res_2692_; 
v_res_2692_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2687_, v_cands_2688_, v_sorted_2689_, v_idx_2690_, v_s_2691_);
lean_dec_ref(v_sorted_2689_);
lean_dec_ref(v_cands_2688_);
lean_dec_ref(v_covered_2687_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg___boxed(lean_object* v_covered_2693_, lean_object* v_key_2694_, lean_object* v_cands_2695_, lean_object* v_acc_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2693_, v_key_2694_, v_cands_2695_, v_acc_2696_);
lean_dec_ref(v_cands_2695_);
lean_dec_ref(v_covered_2693_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(lean_object* v_00_u03b1_2698_, lean_object* v_covered_2699_, lean_object* v_key_2700_, lean_object* v_cands_2701_, lean_object* v_acc_2702_){
_start:
{
lean_object* v___x_2703_; 
v___x_2703_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2699_, v_key_2700_, v_cands_2701_, v_acc_2702_);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___boxed(lean_object* v_00_u03b1_2704_, lean_object* v_covered_2705_, lean_object* v_key_2706_, lean_object* v_cands_2707_, lean_object* v_acc_2708_){
_start:
{
lean_object* v_res_2709_; 
v_res_2709_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux(v_00_u03b1_2704_, v_covered_2705_, v_key_2706_, v_cands_2707_, v_acc_2708_);
lean_dec_ref(v_cands_2707_);
lean_dec_ref(v_covered_2705_);
return v_res_2709_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(lean_object* v_00_u03b1_2710_, lean_object* v_p_2711_, lean_object* v_cands_2712_, lean_object* v_as_2713_, size_t v_sz_2714_, size_t v_i_2715_, lean_object* v_b_2716_){
_start:
{
lean_object* v___x_2717_; 
v___x_2717_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___redArg(v_p_2711_, v_as_2713_, v_sz_2714_, v_i_2715_, v_b_2716_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0___boxed(lean_object* v_00_u03b1_2718_, lean_object* v_p_2719_, lean_object* v_cands_2720_, lean_object* v_as_2721_, lean_object* v_sz_2722_, lean_object* v_i_2723_, lean_object* v_b_2724_){
_start:
{
size_t v_sz_boxed_2725_; size_t v_i_boxed_2726_; lean_object* v_res_2727_; 
v_sz_boxed_2725_ = lean_unbox_usize(v_sz_2722_);
lean_dec(v_sz_2722_);
v_i_boxed_2726_ = lean_unbox_usize(v_i_2723_);
lean_dec(v_i_2723_);
v_res_2727_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__0(v_00_u03b1_2718_, v_p_2719_, v_cands_2720_, v_as_2721_, v_sz_boxed_2725_, v_i_boxed_2726_, v_b_2724_);
lean_dec_ref(v_as_2721_);
lean_dec_ref(v_cands_2720_);
lean_dec_ref(v_p_2719_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(lean_object* v_00_u03b1_2728_, lean_object* v_as_2729_, size_t v_sz_2730_, size_t v_i_2731_, lean_object* v_b_2732_){
_start:
{
lean_object* v___x_2733_; 
v___x_2733_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_as_2729_, v_sz_2730_, v_i_2731_, v_b_2732_);
return v___x_2733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___boxed(lean_object* v_00_u03b1_2734_, lean_object* v_as_2735_, lean_object* v_sz_2736_, lean_object* v_i_2737_, lean_object* v_b_2738_){
_start:
{
size_t v_sz_boxed_2739_; size_t v_i_boxed_2740_; lean_object* v_res_2741_; 
v_sz_boxed_2739_ = lean_unbox_usize(v_sz_2736_);
lean_dec(v_sz_2736_);
v_i_boxed_2740_ = lean_unbox_usize(v_i_2737_);
lean_dec(v_i_2737_);
v_res_2741_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1(v_00_u03b1_2734_, v_as_2735_, v_sz_boxed_2739_, v_i_boxed_2740_, v_b_2738_);
lean_dec_ref(v_as_2735_);
return v_res_2741_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(lean_object* v_00_u03b1_2742_, lean_object* v_cands_2743_, lean_object* v_as_2744_, size_t v_sz_2745_, size_t v_i_2746_, lean_object* v_b_2747_){
_start:
{
lean_object* v___x_2748_; 
v___x_2748_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_2743_, v_as_2744_, v_sz_2745_, v_i_2746_, v_b_2747_);
return v___x_2748_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___boxed(lean_object* v_00_u03b1_2749_, lean_object* v_cands_2750_, lean_object* v_as_2751_, lean_object* v_sz_2752_, lean_object* v_i_2753_, lean_object* v_b_2754_){
_start:
{
size_t v_sz_boxed_2755_; size_t v_i_boxed_2756_; lean_object* v_res_2757_; 
v_sz_boxed_2755_ = lean_unbox_usize(v_sz_2752_);
lean_dec(v_sz_2752_);
v_i_boxed_2756_ = lean_unbox_usize(v_i_2753_);
lean_dec(v_i_2753_);
v_res_2757_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2(v_00_u03b1_2749_, v_cands_2750_, v_as_2751_, v_sz_boxed_2755_, v_i_boxed_2756_, v_b_2754_);
lean_dec_ref(v_as_2751_);
lean_dec_ref(v_cands_2750_);
return v_res_2757_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(lean_object* v_00_u03b1_2758_, lean_object* v_n_2759_, lean_object* v_as_2760_, lean_object* v_lo_2761_, lean_object* v_hi_2762_, lean_object* v_w_2763_, lean_object* v_hlo_2764_, lean_object* v_hhi_2765_){
_start:
{
lean_object* v___x_2766_; 
v___x_2766_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v_n_2759_, v_as_2760_, v_lo_2761_, v_hi_2762_);
return v___x_2766_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___boxed(lean_object* v_00_u03b1_2767_, lean_object* v_n_2768_, lean_object* v_as_2769_, lean_object* v_lo_2770_, lean_object* v_hi_2771_, lean_object* v_w_2772_, lean_object* v_hlo_2773_, lean_object* v_hhi_2774_){
_start:
{
lean_object* v_res_2775_; 
v_res_2775_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3(v_00_u03b1_2767_, v_n_2768_, v_as_2769_, v_lo_2770_, v_hi_2771_, v_w_2772_, v_hlo_2773_, v_hhi_2774_);
lean_dec(v_hi_2771_);
lean_dec(v_n_2768_);
return v_res_2775_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(lean_object* v_00_u03b1_2776_, lean_object* v_covered_2777_, lean_object* v_cands_2778_, lean_object* v_sorted_2779_, lean_object* v_idx_2780_, lean_object* v_s_2781_){
_start:
{
lean_object* v___x_2782_; 
v___x_2782_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___redArg(v_covered_2777_, v_cands_2778_, v_sorted_2779_, v_idx_2780_, v_s_2781_);
return v___x_2782_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4___boxed(lean_object* v_00_u03b1_2783_, lean_object* v_covered_2784_, lean_object* v_cands_2785_, lean_object* v_sorted_2786_, lean_object* v_idx_2787_, lean_object* v_s_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4(v_00_u03b1_2783_, v_covered_2784_, v_cands_2785_, v_sorted_2786_, v_idx_2787_, v_s_2788_);
lean_dec_ref(v_sorted_2786_);
lean_dec_ref(v_cands_2785_);
lean_dec_ref(v_covered_2784_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(lean_object* v_00_u03b1_2790_, lean_object* v_as_2791_, lean_object* v_start_2792_, lean_object* v_stop_2793_){
_start:
{
lean_object* v___x_2794_; 
v___x_2794_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_as_2791_, v_start_2792_, v_stop_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___boxed(lean_object* v_00_u03b1_2795_, lean_object* v_as_2796_, lean_object* v_start_2797_, lean_object* v_stop_2798_){
_start:
{
lean_object* v_res_2799_; 
v_res_2799_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5(v_00_u03b1_2795_, v_as_2796_, v_start_2797_, v_stop_2798_);
lean_dec(v_stop_2798_);
lean_dec(v_start_2797_);
lean_dec_ref(v_as_2796_);
return v_res_2799_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(lean_object* v_00_u03b1_2800_, lean_object* v_covered_2801_, lean_object* v_as_2802_, size_t v_sz_2803_, size_t v_i_2804_, uint64_t v_b_2805_){
_start:
{
uint64_t v___x_2806_; 
v___x_2806_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___redArg(v_covered_2801_, v_as_2802_, v_sz_2803_, v_i_2804_, v_b_2805_);
return v___x_2806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6___boxed(lean_object* v_00_u03b1_2807_, lean_object* v_covered_2808_, lean_object* v_as_2809_, lean_object* v_sz_2810_, lean_object* v_i_2811_, lean_object* v_b_2812_){
_start:
{
size_t v_sz_boxed_2813_; size_t v_i_boxed_2814_; uint64_t v_b_boxed_2815_; uint64_t v_res_2816_; lean_object* v_r_2817_; 
v_sz_boxed_2813_ = lean_unbox_usize(v_sz_2810_);
lean_dec(v_sz_2810_);
v_i_boxed_2814_ = lean_unbox_usize(v_i_2811_);
lean_dec(v_i_2811_);
v_b_boxed_2815_ = lean_unbox_uint64(v_b_2812_);
lean_dec_ref(v_b_2812_);
v_res_2816_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__6(v_00_u03b1_2807_, v_covered_2808_, v_as_2809_, v_sz_boxed_2813_, v_i_boxed_2814_, v_b_boxed_2815_);
lean_dec_ref(v_as_2809_);
lean_dec_ref(v_covered_2808_);
v_r_2817_ = lean_box_uint64(v_res_2816_);
return v_r_2817_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(lean_object* v_00_u03b1_2818_, lean_object* v_n_2819_, lean_object* v_lo_2820_, lean_object* v_hi_2821_, lean_object* v_hhi_2822_, lean_object* v_pivot_2823_, lean_object* v_as_2824_, lean_object* v_i_2825_, lean_object* v_k_2826_, lean_object* v_ilo_2827_, lean_object* v_ik_2828_, lean_object* v_w_2829_){
_start:
{
lean_object* v___x_2830_; 
v___x_2830_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___redArg(v_hi_2821_, v_pivot_2823_, v_as_2824_, v_i_2825_, v_k_2826_);
return v___x_2830_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3___boxed(lean_object* v_00_u03b1_2831_, lean_object* v_n_2832_, lean_object* v_lo_2833_, lean_object* v_hi_2834_, lean_object* v_hhi_2835_, lean_object* v_pivot_2836_, lean_object* v_as_2837_, lean_object* v_i_2838_, lean_object* v_k_2839_, lean_object* v_ilo_2840_, lean_object* v_ik_2841_, lean_object* v_w_2842_){
_start:
{
lean_object* v_res_2843_; 
v_res_2843_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3_spec__3(v_00_u03b1_2831_, v_n_2832_, v_lo_2833_, v_hi_2834_, v_hhi_2835_, v_pivot_2836_, v_as_2837_, v_i_2838_, v_k_2839_, v_ilo_2840_, v_ik_2841_, v_w_2842_);
lean_dec_ref(v_pivot_2836_);
lean_dec(v_hi_2834_);
lean_dec(v_lo_2833_);
lean_dec(v_n_2832_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(lean_object* v_00_u03b1_2844_, lean_object* v_covered_2845_, lean_object* v_cands_2846_, lean_object* v_groups_2847_, lean_object* v_hgroups_2848_, lean_object* v_k_2849_, lean_object* v_s_2850_){
_start:
{
lean_object* v___x_2851_; 
v___x_2851_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___redArg(v_covered_2845_, v_groups_2847_, v_k_2849_, v_s_2850_);
return v___x_2851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2852_, lean_object* v_covered_2853_, lean_object* v_cands_2854_, lean_object* v_groups_2855_, lean_object* v_hgroups_2856_, lean_object* v_k_2857_, lean_object* v_s_2858_){
_start:
{
lean_object* v_res_2859_; 
v_res_2859_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__4_spec__5(v_00_u03b1_2852_, v_covered_2853_, v_cands_2854_, v_groups_2855_, v_hgroups_2856_, v_k_2857_, v_s_2858_);
lean_dec_ref(v_groups_2855_);
lean_dec_ref(v_cands_2854_);
lean_dec_ref(v_covered_2853_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(lean_object* v_00_u03b1_2860_, lean_object* v_as_2861_, size_t v_i_2862_, size_t v_stop_2863_, lean_object* v_b_2864_){
_start:
{
lean_object* v___x_2865_; 
v___x_2865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___redArg(v_as_2861_, v_i_2862_, v_stop_2863_, v_b_2864_);
return v___x_2865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2866_, lean_object* v_as_2867_, lean_object* v_i_2868_, lean_object* v_stop_2869_, lean_object* v_b_2870_){
_start:
{
size_t v_i_boxed_2871_; size_t v_stop_boxed_2872_; lean_object* v_res_2873_; 
v_i_boxed_2871_ = lean_unbox_usize(v_i_2868_);
lean_dec(v_i_2868_);
v_stop_boxed_2872_ = lean_unbox_usize(v_stop_2869_);
lean_dec(v_stop_2869_);
v_res_2873_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5_spec__7(v_00_u03b1_2866_, v_as_2867_, v_i_boxed_2871_, v_stop_boxed_2872_, v_b_2870_);
lean_dec_ref(v_as_2867_);
return v_res_2873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_map__unattach_match__1_splitter___redArg(lean_object* v_x_2874_, lean_object* v_h__1_2875_){
_start:
{
lean_object* v___x_2876_; 
v___x_2876_ = lean_apply_2(v_h__1_2875_, v_x_2874_, lean_box(0));
return v___x_2876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Array_map__unattach_match__1_splitter(lean_object* v_00_u03b1_2877_, lean_object* v_P_2878_, lean_object* v_motive_2879_, lean_object* v_x_2880_, lean_object* v_h__1_2881_){
_start:
{
lean_object* v___x_2882_; 
v___x_2882_ = lean_apply_2(v_h__1_2881_, v_x_2880_, lean_box(0));
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findFirst_x3f_match__1_splitter___redArg(lean_object* v_x_2883_, lean_object* v_h__1_2884_){
_start:
{
lean_object* v_fst_2885_; lean_object* v_snd_2886_; lean_object* v___x_2887_; 
v_fst_2885_ = lean_ctor_get(v_x_2883_, 0);
lean_inc(v_fst_2885_);
v_snd_2886_ = lean_ctor_get(v_x_2883_, 1);
lean_inc(v_snd_2886_);
lean_dec_ref(v_x_2883_);
v___x_2887_ = lean_apply_2(v_h__1_2884_, v_fst_2885_, v_snd_2886_);
return v___x_2887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ConstTrie_findFirst_x3f_match__1_splitter(lean_object* v_00_u03b1_2888_, lean_object* v_motive_2889_, lean_object* v_x_2890_, lean_object* v_h__1_2891_){
_start:
{
lean_object* v_fst_2892_; lean_object* v_snd_2893_; lean_object* v___x_2894_; 
v_fst_2892_ = lean_ctor_get(v_x_2890_, 0);
lean_inc(v_fst_2892_);
v_snd_2893_ = lean_ctor_get(v_x_2890_, 1);
lean_inc(v_snd_2893_);
lean_dec_ref(v_x_2890_);
v___x_2894_ = lean_apply_2(v_h__1_2891_, v_fst_2892_, v_snd_2893_);
return v___x_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg(lean_object* v_trees_2897_, lean_object* v_covered_2898_){
_start:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; uint8_t v___x_2901_; 
v___x_2899_ = lean_array_get_size(v_trees_2897_);
v___x_2900_ = lean_unsigned_to_nat(2u);
v___x_2901_ = lean_nat_dec_lt(v___x_2899_, v___x_2900_);
if (v___x_2901_ == 0)
{
lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2902_ = lean_box(0);
v___x_2903_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
v___x_2904_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux___redArg(v_covered_2898_, v___x_2902_, v_trees_2897_, v___x_2903_);
return v___x_2904_;
}
else
{
lean_object* v___x_2905_; 
v___x_2905_ = ((lean_object*)(l_Lean_ImportedConsts_collectDuplicates___redArg___closed__0));
return v___x_2905_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___redArg___boxed(lean_object* v_trees_2906_, lean_object* v_covered_2907_){
_start:
{
lean_object* v_res_2908_; 
v_res_2908_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2906_, v_covered_2907_);
lean_dec_ref(v_covered_2907_);
lean_dec_ref(v_trees_2906_);
return v_res_2908_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates(lean_object* v_00_u03b1_2909_, lean_object* v_trees_2910_, lean_object* v_covered_2911_){
_start:
{
lean_object* v___x_2912_; 
v___x_2912_ = l_Lean_ImportedConsts_collectDuplicates___redArg(v_trees_2910_, v_covered_2911_);
return v___x_2912_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_collectDuplicates___boxed(lean_object* v_00_u03b1_2913_, lean_object* v_trees_2914_, lean_object* v_covered_2915_){
_start:
{
lean_object* v_res_2916_; 
v_res_2916_ = l_Lean_ImportedConsts_collectDuplicates(v_00_u03b1_2913_, v_trees_2914_, v_covered_2915_);
lean_dec_ref(v_covered_2915_);
lean_dec_ref(v_trees_2914_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(lean_object* v_cs_2917_, lean_object* v_i_2918_, lean_object* v_c_2919_){
_start:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2920_, 0, v_i_2918_);
lean_ctor_set(v___x_2920_, 1, v_c_2919_);
v___x_2921_ = lean_array_push(v_cs_2917_, v___x_2920_);
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed(lean_object* v_resolve_2922_, lean_object* v_cands_2923_, lean_object* v_x_2924_){
_start:
{
lean_object* v_res_2925_; 
v_res_2925_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(v_resolve_2922_, v_cands_2923_, v_x_2924_);
lean_dec_ref(v_cands_2923_);
return v_res_2925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(lean_object* v_resolve_2926_, lean_object* v_key_2927_, lean_object* v_cands_2928_){
_start:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; uint8_t v___x_2931_; 
v___x_2929_ = lean_array_get_size(v_cands_2928_);
v___x_2930_ = lean_unsigned_to_nat(1u);
v___x_2931_ = lean_nat_dec_eq(v___x_2929_, v___x_2930_);
if (v___x_2931_ == 0)
{
lean_object* v___f_2932_; lean_object* v___y_2934_; lean_object* v___x_2937_; lean_object* v_entries_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; uint8_t v___x_2941_; 
lean_inc_ref(v_cands_2928_);
lean_inc_ref(v_resolve_2926_);
v___f_2932_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2932_, 0, v_resolve_2926_);
lean_closure_set(v___f_2932_, 1, v_cands_2928_);
v___x_2937_ = lean_unsigned_to_nat(0u);
v_entries_2938_ = l_Array_filterMapM___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__5___redArg(v_cands_2928_, v___x_2937_, v___x_2929_);
lean_dec_ref(v_cands_2928_);
v___x_2939_ = lean_array_get_size(v_entries_2938_);
v___x_2940_ = lean_unsigned_to_nat(2u);
v___x_2941_ = lean_nat_dec_lt(v___x_2939_, v___x_2940_);
if (v___x_2941_ == 0)
{
lean_object* v___x_2942_; 
v___x_2942_ = lean_apply_1(v_resolve_2926_, v_entries_2938_);
v___y_2934_ = v___x_2942_;
goto v___jp_2933_;
}
else
{
uint8_t v___x_2943_; 
lean_dec_ref(v_resolve_2926_);
v___x_2943_ = lean_nat_dec_lt(v___x_2937_, v___x_2939_);
if (v___x_2943_ == 0)
{
lean_object* v___x_2944_; 
lean_dec_ref(v_entries_2938_);
v___x_2944_ = lean_box(0);
v___y_2934_ = v___x_2944_;
goto v___jp_2933_;
}
else
{
lean_object* v___x_2945_; lean_object* v___x_2946_; 
v___x_2945_ = lean_array_fget(v_entries_2938_, v___x_2937_);
lean_dec_ref(v_entries_2938_);
v___x_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2945_);
v___y_2934_ = v___x_2946_;
goto v___jp_2933_;
}
}
v___jp_2933_:
{
lean_object* v___x_2935_; lean_object* v___x_2936_; 
v___x_2935_ = lean_mk_thunk(v___f_2932_);
v___x_2936_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_2936_, 0, v_key_2927_);
lean_ctor_set(v___x_2936_, 1, v___y_2934_);
lean_ctor_set(v___x_2936_, 2, v___x_2935_);
return v___x_2936_;
}
}
else
{
lean_object* v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v_fst_2950_; lean_object* v_snd_2951_; lean_object* v___x_2953_; uint8_t v_isShared_2954_; uint8_t v_isSharedCheck_2958_; 
lean_dec(v_key_2927_);
lean_dec_ref(v_resolve_2926_);
v___x_2947_ = lean_unsigned_to_nat(0u);
v___x_2948_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v___x_2949_ = lean_array_get(v___x_2948_, v_cands_2928_, v___x_2947_);
lean_dec_ref(v_cands_2928_);
v_fst_2950_ = lean_ctor_get(v___x_2949_, 0);
v_snd_2951_ = lean_ctor_get(v___x_2949_, 1);
v_isSharedCheck_2958_ = !lean_is_exclusive(v___x_2949_);
if (v_isSharedCheck_2958_ == 0)
{
v___x_2953_ = v___x_2949_;
v_isShared_2954_ = v_isSharedCheck_2958_;
goto v_resetjp_2952_;
}
else
{
lean_inc(v_snd_2951_);
lean_inc(v_fst_2950_);
lean_dec(v___x_2949_);
v___x_2953_ = lean_box(0);
v_isShared_2954_ = v_isSharedCheck_2958_;
goto v_resetjp_2952_;
}
v_resetjp_2952_:
{
lean_object* v___x_2956_; 
if (v_isShared_2954_ == 0)
{
v___x_2956_ = v___x_2953_;
goto v_reusejp_2955_;
}
else
{
lean_object* v_reuseFailAlloc_2957_; 
v_reuseFailAlloc_2957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2957_, 0, v_fst_2950_);
lean_ctor_set(v_reuseFailAlloc_2957_, 1, v_snd_2951_);
v___x_2956_ = v_reuseFailAlloc_2957_;
goto v_reusejp_2955_;
}
v_reusejp_2955_:
{
return v___x_2956_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(lean_object* v_resolve_2959_, lean_object* v_groups_2960_, lean_object* v_k_2961_, lean_object* v_s_2962_){
_start:
{
lean_object* v___x_2963_; uint8_t v___x_2964_; 
v___x_2963_ = lean_array_get_size(v_groups_2960_);
v___x_2964_ = lean_nat_dec_lt(v_k_2961_, v___x_2963_);
if (v___x_2964_ == 0)
{
lean_dec(v_k_2961_);
lean_dec_ref(v_resolve_2959_);
return v_s_2962_;
}
else
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v_g_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___y_2971_; lean_object* v___x_2975_; uint8_t v___x_2976_; 
v___x_2965_ = lean_unsigned_to_nat(0u);
v___x_2966_ = lean_obj_once(&l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0, &l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0_once, _init_l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___redArg___closed__0);
v_g_2967_ = lean_array_fget_borrowed(v_groups_2960_, v_k_2961_);
v___x_2968_ = lean_unsigned_to_nat(1u);
v___x_2969_ = lean_nat_add(v_k_2961_, v___x_2968_);
lean_dec(v_k_2961_);
v___x_2975_ = lean_array_get_size(v_g_2967_);
v___x_2976_ = lean_nat_dec_eq(v___x_2975_, v___x_2968_);
if (v___x_2976_ == 0)
{
lean_object* v___x_2977_; lean_object* v_snd_2978_; lean_object* v_key_2979_; 
v___x_2977_ = lean_array_get_borrowed(v___x_2966_, v_g_2967_, v___x_2965_);
v_snd_2978_ = lean_ctor_get(v___x_2977_, 1);
v_key_2979_ = lean_ctor_get(v_snd_2978_, 0);
lean_inc(v_key_2979_);
v___y_2971_ = v_key_2979_;
goto v___jp_2970_;
}
else
{
lean_object* v___x_2980_; lean_object* v_fst_2981_; lean_object* v_snd_2982_; lean_object* v___x_2984_; uint8_t v_isShared_2985_; uint8_t v_isSharedCheck_2991_; 
v___x_2980_ = lean_array_get(v___x_2966_, v_g_2967_, v___x_2965_);
v_fst_2981_ = lean_ctor_get(v___x_2980_, 0);
v_snd_2982_ = lean_ctor_get(v___x_2980_, 1);
v_isSharedCheck_2991_ = !lean_is_exclusive(v___x_2980_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2984_ = v___x_2980_;
v_isShared_2985_ = v_isSharedCheck_2991_;
goto v_resetjp_2983_;
}
else
{
lean_inc(v_snd_2982_);
lean_inc(v_fst_2981_);
lean_dec(v___x_2980_);
v___x_2984_ = lean_box(0);
v_isShared_2985_ = v_isSharedCheck_2991_;
goto v_resetjp_2983_;
}
v_resetjp_2983_:
{
lean_object* v___x_2987_; 
if (v_isShared_2985_ == 0)
{
v___x_2987_ = v___x_2984_;
goto v_reusejp_2986_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v_fst_2981_);
lean_ctor_set(v_reuseFailAlloc_2990_, 1, v_snd_2982_);
v___x_2987_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2986_;
}
v_reusejp_2986_:
{
lean_object* v___x_2988_; 
v___x_2988_ = lean_array_push(v_s_2962_, v___x_2987_);
v_k_2961_ = v___x_2969_;
v_s_2962_ = v___x_2988_;
goto _start;
}
}
}
v___jp_2970_:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; 
lean_inc(v_g_2967_);
lean_inc_ref(v_resolve_2959_);
v___x_2972_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_2959_, v___y_2971_, v_g_2967_);
v___x_2973_ = lean_array_push(v_s_2962_, v___x_2972_);
v_k_2961_ = v___x_2969_;
v_s_2962_ = v___x_2973_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(lean_object* v_resolve_2992_, lean_object* v_cands_2993_, lean_object* v_sorted_2994_, lean_object* v_idx_2995_, lean_object* v_s_2996_){
_start:
{
lean_object* v___x_2997_; uint8_t v___x_2998_; 
v___x_2997_ = lean_array_get_size(v_sorted_2994_);
v___x_2998_ = lean_nat_dec_lt(v_idx_2995_, v___x_2997_);
if (v___x_2998_ == 0)
{
lean_dec(v_idx_2995_);
lean_dec_ref(v_resolve_2992_);
return v_s_2996_;
}
else
{
lean_object* v___x_2999_; uint64_t v_hash_3000_; lean_object* v_idx_3001_; lean_object* v_c_3002_; lean_object* v___x_3003_; lean_object* v_idx_3004_; uint8_t v___x_3005_; 
v___x_2999_ = lean_array_fget_borrowed(v_sorted_2994_, v_idx_2995_);
v_hash_3000_ = lean_ctor_get_uint64(v___x_2999_, sizeof(void*)*2);
v_idx_3001_ = lean_ctor_get(v___x_2999_, 0);
v_c_3002_ = lean_ctor_get(v___x_2999_, 1);
v___x_3003_ = lean_unsigned_to_nat(1u);
v_idx_3004_ = lean_nat_add(v_idx_2995_, v___x_3003_);
lean_dec(v_idx_2995_);
v___x_3005_ = lean_nat_dec_lt(v_idx_3004_, v___x_2997_);
if (v___x_3005_ == 0)
{
lean_object* v___x_3006_; 
lean_inc_ref(v_c_3002_);
lean_inc(v_idx_3001_);
v___x_3006_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2996_, v_idx_3001_, v_c_3002_);
v_idx_2995_ = v_idx_3004_;
v_s_2996_ = v___x_3006_;
goto _start;
}
else
{
lean_object* v___x_3008_; uint64_t v_hash_3009_; uint8_t v___x_3010_; 
v___x_3008_ = lean_array_fget_borrowed(v_sorted_2994_, v_idx_3004_);
v_hash_3009_ = lean_ctor_get_uint64(v___x_3008_, sizeof(void*)*2);
v___x_3010_ = lean_uint64_dec_eq(v_hash_3009_, v_hash_3000_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; 
lean_inc_ref(v_c_3002_);
lean_inc(v_idx_3001_);
v___x_3011_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___lam__0(v_s_2996_, v_idx_3001_, v_c_3002_);
v_idx_2995_ = v_idx_3004_;
v_s_2996_ = v___x_3011_;
goto _start;
}
else
{
lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v_val_3017_; lean_object* v_fst_3018_; lean_object* v_snd_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; 
lean_inc_ref(v_c_3002_);
lean_inc(v_idx_3001_);
v___x_3013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3013_, 0, v_idx_3001_);
lean_ctor_set(v___x_3013_, 1, v_c_3002_);
v___x_3014_ = lean_mk_empty_array_with_capacity(v___x_3003_);
lean_inc_ref(v___x_3014_);
v___x_3015_ = lean_array_push(v___x_3014_, v___x_3013_);
v___x_3016_ = lean_array_push(v___x_3014_, v___x_3015_);
v_val_3017_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_gather___redArg(v_sorted_2994_, v_hash_3000_, v_idx_3004_, v___x_3016_);
v_fst_3018_ = lean_ctor_get(v_val_3017_, 0);
lean_inc(v_fst_3018_);
v_snd_3019_ = lean_ctor_get(v_val_3017_, 1);
lean_inc(v_snd_3019_);
lean_dec_ref(v_val_3017_);
v___x_3020_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_resolve_2992_);
v___x_3021_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_2992_, v_fst_3018_, v___x_3020_, v_s_2996_);
lean_dec(v_fst_3018_);
v_idx_2995_ = v_snd_3019_;
v_s_2996_ = v___x_3021_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(lean_object* v_resolve_3023_, lean_object* v_cands_3024_){
_start:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; size_t v_sz_3027_; size_t v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___y_3034_; lean_object* v___y_3035_; uint8_t v___x_3038_; 
v___x_3025_ = lean_unsigned_to_nat(0u);
v___x_3026_ = ((lean_object*)(l_Lean_instInhabitedImportedTree___redArg___closed__0));
v_sz_3027_ = lean_array_size(v_cands_3024_);
v___x_3028_ = ((size_t)0ULL);
v___x_3029_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__1___redArg(v_cands_3024_, v_sz_3027_, v___x_3028_, v___x_3025_);
v___x_3030_ = lean_mk_empty_array_with_capacity(v___x_3029_);
lean_dec(v___x_3029_);
v___x_3031_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__2___redArg(v_cands_3024_, v_cands_3024_, v_sz_3027_, v___x_3028_, v___x_3030_);
v___x_3032_ = lean_array_get_size(v___x_3031_);
v___x_3038_ = lean_nat_dec_eq(v___x_3032_, v___x_3025_);
if (v___x_3038_ == 0)
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___y_3042_; uint8_t v___x_3044_; 
v___x_3039_ = lean_unsigned_to_nat(1u);
v___x_3040_ = lean_nat_sub(v___x_3032_, v___x_3039_);
v___x_3044_ = lean_nat_dec_le(v___x_3025_, v___x_3040_);
if (v___x_3044_ == 0)
{
lean_inc(v___x_3040_);
v___y_3042_ = v___x_3040_;
goto v___jp_3041_;
}
else
{
v___y_3042_ = v___x_3025_;
goto v___jp_3041_;
}
v___jp_3041_:
{
uint8_t v___x_3043_; 
v___x_3043_ = lean_nat_dec_le(v___y_3042_, v___x_3040_);
if (v___x_3043_ == 0)
{
lean_dec(v___x_3040_);
lean_inc(v___y_3042_);
v___y_3034_ = v___y_3042_;
v___y_3035_ = v___y_3042_;
goto v___jp_3033_;
}
else
{
v___y_3034_ = v___y_3042_;
v___y_3035_ = v___x_3040_;
goto v___jp_3033_;
}
}
}
else
{
lean_object* v___x_3045_; 
v___x_3045_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3023_, v_cands_3024_, v___x_3031_, v___x_3025_, v___x_3026_);
lean_dec_ref(v___x_3031_);
return v___x_3045_;
}
v___jp_3033_:
{
lean_object* v___x_3036_; lean_object* v___x_3037_; 
v___x_3036_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_collectDupsAux_spec__3___redArg(v___x_3032_, v___x_3031_, v___y_3034_, v___y_3035_);
lean_dec(v___y_3035_);
v___x_3037_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3023_, v_cands_3024_, v___x_3036_, v___x_3025_, v___x_3026_);
lean_dec_ref(v___x_3036_);
return v___x_3037_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg___lam__0(lean_object* v_resolve_3046_, lean_object* v_cands_3047_, lean_object* v_x_3048_){
_start:
{
lean_object* v___x_3049_; 
v___x_3049_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3046_, v_cands_3047_);
return v___x_3049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg___boxed(lean_object* v_resolve_3050_, lean_object* v_cands_3051_){
_start:
{
lean_object* v_res_3052_; 
v_res_3052_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3050_, v_cands_3051_);
lean_dec_ref(v_cands_3051_);
return v_res_3052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg___boxed(lean_object* v_resolve_3053_, lean_object* v_cands_3054_, lean_object* v_sorted_3055_, lean_object* v_idx_3056_, lean_object* v_s_3057_){
_start:
{
lean_object* v_res_3058_; 
v_res_3058_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3053_, v_cands_3054_, v_sorted_3055_, v_idx_3056_, v_s_3057_);
lean_dec_ref(v_sorted_3055_);
lean_dec_ref(v_cands_3054_);
return v_res_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg___boxed(lean_object* v_resolve_3059_, lean_object* v_groups_3060_, lean_object* v_k_3061_, lean_object* v_s_3062_){
_start:
{
lean_object* v_res_3063_; 
v_res_3063_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3059_, v_groups_3060_, v_k_3061_, v_s_3062_);
lean_dec_ref(v_groups_3060_);
return v_res_3063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(lean_object* v_00_u03b1_3064_, lean_object* v_resolve_3065_, lean_object* v_cands_3066_){
_start:
{
lean_object* v___x_3067_; 
v___x_3067_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___redArg(v_resolve_3065_, v_cands_3066_);
return v___x_3067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy___boxed(lean_object* v_00_u03b1_3068_, lean_object* v_resolve_3069_, lean_object* v_cands_3070_){
_start:
{
lean_object* v_res_3071_; 
v_res_3071_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy(v_00_u03b1_3068_, v_resolve_3069_, v_cands_3070_);
lean_dec_ref(v_cands_3070_);
return v_res_3071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy(lean_object* v_00_u03b1_3072_, lean_object* v_resolve_3073_, lean_object* v_key_3074_, lean_object* v_cands_3075_){
_start:
{
lean_object* v___x_3076_; 
v___x_3076_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3073_, v_key_3074_, v_cands_3075_);
return v___x_3076_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(lean_object* v_00_u03b1_3077_, lean_object* v_resolve_3078_, lean_object* v_cands_3079_, lean_object* v_sorted_3080_, lean_object* v_idx_3081_, lean_object* v_s_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___redArg(v_resolve_3078_, v_cands_3079_, v_sorted_3080_, v_idx_3081_, v_s_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0___boxed(lean_object* v_00_u03b1_3084_, lean_object* v_resolve_3085_, lean_object* v_cands_3086_, lean_object* v_sorted_3087_, lean_object* v_idx_3088_, lean_object* v_s_3089_){
_start:
{
lean_object* v_res_3090_; 
v_res_3090_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0(v_00_u03b1_3084_, v_resolve_3085_, v_cands_3086_, v_sorted_3087_, v_idx_3088_, v_s_3089_);
lean_dec_ref(v_sorted_3087_);
lean_dec_ref(v_cands_3086_);
return v_res_3090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(lean_object* v_00_u03b1_3091_, lean_object* v_resolve_3092_, lean_object* v_cands_3093_, lean_object* v_groups_3094_, lean_object* v_hgroups_3095_, lean_object* v_k_3096_, lean_object* v_s_3097_){
_start:
{
lean_object* v___x_3098_; 
v___x_3098_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___redArg(v_resolve_3092_, v_groups_3094_, v_k_3096_, v_s_3097_);
return v___x_3098_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3099_, lean_object* v_resolve_3100_, lean_object* v_cands_3101_, lean_object* v_groups_3102_, lean_object* v_hgroups_3103_, lean_object* v_k_3104_, lean_object* v_s_3105_){
_start:
{
lean_object* v_res_3106_; 
v_res_3106_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_flush___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_foldChildGroups_go___at___00__private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy_expandLazy_spec__0_spec__0(v_00_u03b1_3099_, v_resolve_3100_, v_cands_3101_, v_groups_3102_, v_hgroups_3103_, v_k_3104_, v_s_3105_);
lean_dec_ref(v_groups_3102_);
lean_dec_ref(v_cands_3101_);
return v_res_3106_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(lean_object* v_trees_3107_, lean_object* v_resolve_3108_){
_start:
{
lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; 
v___x_3109_ = lean_box(0);
v___x_3110_ = lean_box(0);
v___x_3111_ = l___private_Lean_ConstTrie_0__Lean_ImportedConsts_mergeLazy___redArg(v_resolve_3108_, v___x_3110_, v_trees_3107_);
v___x_3112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3112_, 0, v___x_3109_);
lean_ctor_set(v___x_3112_, 1, v___x_3111_);
return v___x_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_mergeModuleTreesLazy(lean_object* v_00_u03b1_3113_, lean_object* v_trees_3114_, lean_object* v_resolve_3115_){
_start:
{
lean_object* v___x_3116_; 
v___x_3116_ = l_Lean_ImportedConsts_mergeModuleTreesLazy___redArg(v_trees_3114_, v_resolve_3115_);
return v___x_3116_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(lean_object* v_n_3118_, lean_object* v_f_3119_, lean_object* v_a_3120_){
_start:
{
switch(lean_obj_tag(v_a_3120_))
{
case 0:
{
lean_dec_ref(v_f_3119_);
return v_a_3120_;
}
case 1:
{
lean_object* v_key_3121_; lean_object* v_entry_x3f_3122_; lean_object* v_children_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
v_key_3121_ = lean_ctor_get(v_a_3120_, 0);
v_entry_x3f_3122_ = lean_ctor_get(v_a_3120_, 1);
v_children_3123_ = lean_ctor_get(v_a_3120_, 2);
v___x_3124_ = lean_obj_once(&l_Lean_instInhabitedImportedTree___closed__0, &l_Lean_instInhabitedImportedTree___closed__0_once, _init_l_Lean_instInhabitedImportedTree___closed__0);
v___x_3125_ = ((lean_object*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___closed__0));
v___x_3126_ = l___private_Lean_ConstTrie_0__Lean_findChildIdx_x3f___redArg(v___x_3124_, v_children_3123_, v___x_3125_, v_n_3118_);
if (lean_obj_tag(v___x_3126_) == 0)
{
lean_dec_ref(v_f_3119_);
return v_a_3120_;
}
else
{
lean_object* v_val_3127_; lean_object* v___x_3128_; uint8_t v___x_3129_; 
v_val_3127_ = lean_ctor_get(v___x_3126_, 0);
lean_inc(v_val_3127_);
lean_dec_ref_known(v___x_3126_, 1);
v___x_3128_ = lean_array_get_size(v_children_3123_);
v___x_3129_ = lean_nat_dec_lt(v_val_3127_, v___x_3128_);
if (v___x_3129_ == 0)
{
lean_dec(v_val_3127_);
lean_dec_ref(v_f_3119_);
return v_a_3120_;
}
else
{
lean_object* v___x_3131_; uint8_t v_isShared_3132_; uint8_t v_isSharedCheck_3141_; 
lean_inc_ref(v_children_3123_);
lean_inc(v_entry_x3f_3122_);
lean_inc(v_key_3121_);
v_isSharedCheck_3141_ = !lean_is_exclusive(v_a_3120_);
if (v_isSharedCheck_3141_ == 0)
{
lean_object* v_unused_3142_; lean_object* v_unused_3143_; lean_object* v_unused_3144_; 
v_unused_3142_ = lean_ctor_get(v_a_3120_, 2);
lean_dec(v_unused_3142_);
v_unused_3143_ = lean_ctor_get(v_a_3120_, 1);
lean_dec(v_unused_3143_);
v_unused_3144_ = lean_ctor_get(v_a_3120_, 0);
lean_dec(v_unused_3144_);
v___x_3131_ = v_a_3120_;
v_isShared_3132_ = v_isSharedCheck_3141_;
goto v_resetjp_3130_;
}
else
{
lean_dec(v_a_3120_);
v___x_3131_ = lean_box(0);
v_isShared_3132_ = v_isSharedCheck_3141_;
goto v_resetjp_3130_;
}
v_resetjp_3130_:
{
lean_object* v_v_3133_; lean_object* v___x_3134_; lean_object* v_xs_x27_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3139_; 
v_v_3133_ = lean_array_fget(v_children_3123_, v_val_3127_);
v___x_3134_ = lean_box(0);
v_xs_x27_3135_ = lean_array_fset(v_children_3123_, v_val_3127_, v___x_3134_);
v___x_3136_ = lean_apply_1(v_f_3119_, v_v_3133_);
v___x_3137_ = lean_array_fset(v_xs_x27_3135_, v_val_3127_, v___x_3136_);
lean_dec(v_val_3127_);
if (v_isShared_3132_ == 0)
{
lean_ctor_set(v___x_3131_, 2, v___x_3137_);
v___x_3139_ = v___x_3131_;
goto v_reusejp_3138_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_key_3121_);
lean_ctor_set(v_reuseFailAlloc_3140_, 1, v_entry_x3f_3122_);
lean_ctor_set(v_reuseFailAlloc_3140_, 2, v___x_3137_);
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
default: 
{
lean_object* v_key_3145_; lean_object* v_entry_x3f_3146_; lean_object* v_children_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3156_; 
v_key_3145_ = lean_ctor_get(v_a_3120_, 0);
v_entry_x3f_3146_ = lean_ctor_get(v_a_3120_, 1);
v_children_3147_ = lean_ctor_get(v_a_3120_, 2);
v_isSharedCheck_3156_ = !lean_is_exclusive(v_a_3120_);
if (v_isSharedCheck_3156_ == 0)
{
v___x_3149_ = v_a_3120_;
v_isShared_3150_ = v_isSharedCheck_3156_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_children_3147_);
lean_inc(v_entry_x3f_3146_);
lean_inc(v_key_3145_);
lean_dec(v_a_3120_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3156_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v___x_3151_; lean_object* v___x_3153_; 
v___x_3151_ = lean_thunk_get_own(v_children_3147_);
lean_dec_ref(v_children_3147_);
if (v_isShared_3150_ == 0)
{
lean_ctor_set_tag(v___x_3149_, 1);
lean_ctor_set(v___x_3149_, 2, v___x_3151_);
v___x_3153_ = v___x_3149_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v_key_3145_);
lean_ctor_set(v_reuseFailAlloc_3155_, 1, v_entry_x3f_3146_);
lean_ctor_set(v_reuseFailAlloc_3155_, 2, v___x_3151_);
v___x_3153_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
v_a_3120_ = v___x_3153_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg___boxed(lean_object* v_n_3157_, lean_object* v_f_3158_, lean_object* v_a_3159_){
_start:
{
lean_object* v_res_3160_; 
v_res_3160_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3157_, v_f_3158_, v_a_3159_);
lean_dec(v_n_3157_);
return v_res_3160_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(lean_object* v_00_u03b1_3161_, lean_object* v_n_3162_, lean_object* v_f_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v___x_3165_; 
v___x_3165_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___redArg(v_n_3162_, v_f_3163_, v_a_3164_);
return v___x_3165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed(lean_object* v_00_u03b1_3166_, lean_object* v_n_3167_, lean_object* v_f_3168_, lean_object* v_a_3169_){
_start:
{
lean_object* v_res_3170_; 
v_res_3170_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild(v_00_u03b1_3166_, v_n_3167_, v_f_3168_, v_a_3169_);
lean_dec(v_n_3167_);
return v_res_3170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(lean_object* v_t_3171_, lean_object* v_n_3172_, lean_object* v_f_3173_){
_start:
{
if (lean_obj_tag(v_n_3172_) == 0)
{
lean_object* v___x_3174_; 
v___x_3174_ = lean_apply_1(v_f_3173_, v_t_3171_);
return v___x_3174_;
}
else
{
lean_object* v_pre_3175_; lean_object* v___x_3176_; 
v_pre_3175_ = lean_ctor_get(v_n_3172_, 0);
lean_inc(v_pre_3175_);
v___x_3176_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt_modifyChild___boxed), 4, 3);
lean_closure_set(v___x_3176_, 0, lean_box(0));
lean_closure_set(v___x_3176_, 1, v_n_3172_);
lean_closure_set(v___x_3176_, 2, v_f_3173_);
v_n_3172_ = v_pre_3175_;
v_f_3173_ = v___x_3176_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt(lean_object* v_00_u03b1_3178_, lean_object* v_t_3179_, lean_object* v_n_3180_, lean_object* v_f_3181_){
_start:
{
lean_object* v___x_3182_; 
v___x_3182_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_t_3179_, v_n_3180_, v_f_3181_);
return v___x_3182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2(lean_object* v___f_3183_, lean_object* v_____x_3184_){
_start:
{
lean_object* v___x_3185_; lean_object* v___x_3186_; 
v___x_3185_ = lean_box(0);
v___x_3186_ = lean_apply_2(v___f_3183_, v___x_3185_, v_____x_3184_);
return v___x_3186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(lean_object* v_toApplicative_3187_, lean_object* v_children_3188_, lean_object* v_inst_3189_, lean_object* v___f_3190_, lean_object* v_____r_3191_, lean_object* v_s_3192_){
_start:
{
lean_object* v_toPure_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; uint8_t v___x_3197_; 
v_toPure_3193_ = lean_ctor_get(v_toApplicative_3187_, 1);
lean_inc(v_toPure_3193_);
lean_dec_ref(v_toApplicative_3187_);
v___x_3194_ = lean_thunk_get_own(v_children_3188_);
v___x_3195_ = lean_unsigned_to_nat(0u);
v___x_3196_ = lean_array_get_size(v___x_3194_);
v___x_3197_ = lean_nat_dec_lt(v___x_3195_, v___x_3196_);
if (v___x_3197_ == 0)
{
lean_object* v___x_3198_; 
lean_dec(v___x_3194_);
lean_dec(v___f_3190_);
lean_dec_ref(v_inst_3189_);
v___x_3198_ = lean_apply_2(v_toPure_3193_, lean_box(0), v_s_3192_);
return v___x_3198_;
}
else
{
size_t v___x_3199_; size_t v___x_3200_; lean_object* v___x_3201_; 
lean_dec(v_toPure_3193_);
v___x_3199_ = ((size_t)0ULL);
v___x_3200_ = lean_usize_of_nat(v___x_3196_);
v___x_3201_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3189_, v___f_3190_, v___x_3194_, v___x_3199_, v___x_3200_, v_s_3192_);
return v___x_3201_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed(lean_object* v_toApplicative_3202_, lean_object* v_children_3203_, lean_object* v_inst_3204_, lean_object* v___f_3205_, lean_object* v_____r_3206_, lean_object* v_s_3207_){
_start:
{
lean_object* v_res_3208_; 
v_res_3208_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3202_, v_children_3203_, v_inst_3204_, v___f_3205_, v_____r_3206_, v_s_3207_);
lean_dec_ref(v_children_3203_);
return v_res_3208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(lean_object* v_toApplicative_3209_, lean_object* v_children_3210_, lean_object* v_inst_3211_, lean_object* v___f_3212_, lean_object* v_____r_3213_, lean_object* v_s_3214_){
_start:
{
lean_object* v_toPure_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; uint8_t v___x_3218_; 
v_toPure_3215_ = lean_ctor_get(v_toApplicative_3209_, 1);
lean_inc(v_toPure_3215_);
lean_dec_ref(v_toApplicative_3209_);
v___x_3216_ = lean_unsigned_to_nat(0u);
v___x_3217_ = lean_array_get_size(v_children_3210_);
v___x_3218_ = lean_nat_dec_lt(v___x_3216_, v___x_3217_);
if (v___x_3218_ == 0)
{
lean_object* v___x_3219_; 
lean_dec(v___f_3212_);
lean_dec_ref(v_inst_3211_);
lean_dec_ref(v_children_3210_);
v___x_3219_ = lean_apply_2(v_toPure_3215_, lean_box(0), v_s_3214_);
return v___x_3219_;
}
else
{
size_t v___x_3220_; size_t v___x_3221_; lean_object* v___x_3222_; 
lean_dec(v_toPure_3215_);
v___x_3220_ = ((size_t)0ULL);
v___x_3221_ = lean_usize_of_nat(v___x_3217_);
v___x_3222_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_3211_, v___f_3212_, v_children_3210_, v___x_3220_, v___x_3221_, v_s_3214_);
return v___x_3222_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(lean_object* v_inst_3223_, lean_object* v_t_3224_, lean_object* v_f_3225_, lean_object* v_init_3226_){
_start:
{
switch(lean_obj_tag(v_t_3224_))
{
case 0:
{
lean_object* v_tree_3227_; lean_object* v___x_3228_; 
v_tree_3227_ = lean_ctor_get(v_t_3224_, 1);
lean_inc_ref(v_tree_3227_);
lean_dec_ref_known(v_t_3224_, 2);
v___x_3228_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3223_, v_tree_3227_, v_f_3225_, v_init_3226_);
return v___x_3228_;
}
case 1:
{
lean_object* v_toApplicative_3229_; lean_object* v_toBind_3230_; lean_object* v_key_3231_; lean_object* v_entry_x3f_3232_; lean_object* v_children_3233_; lean_object* v___f_3234_; lean_object* v___f_3235_; 
v_toApplicative_3229_ = lean_ctor_get(v_inst_3223_, 0);
lean_inc_ref_n(v_toApplicative_3229_, 2);
v_toBind_3230_ = lean_ctor_get(v_inst_3223_, 1);
v_key_3231_ = lean_ctor_get(v_t_3224_, 0);
lean_inc(v_key_3231_);
v_entry_x3f_3232_ = lean_ctor_get(v_t_3224_, 1);
lean_inc(v_entry_x3f_3232_);
v_children_3233_ = lean_ctor_get(v_t_3224_, 2);
lean_inc_ref_n(v_children_3233_, 2);
lean_dec_ref_known(v_t_3224_, 3);
lean_inc(v_f_3225_);
lean_inc_ref_n(v_inst_3223_, 2);
v___f_3234_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3234_, 0, v_inst_3223_);
lean_closure_set(v___f_3234_, 1, v_f_3225_);
lean_inc_ref(v___f_3234_);
v___f_3235_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3235_, 0, v_toApplicative_3229_);
lean_closure_set(v___f_3235_, 1, v_children_3233_);
lean_closure_set(v___f_3235_, 2, v_inst_3223_);
lean_closure_set(v___f_3235_, 3, v___f_3234_);
if (lean_obj_tag(v_entry_x3f_3232_) == 1)
{
lean_object* v_val_3236_; lean_object* v_fst_3237_; lean_object* v___f_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; 
lean_inc(v_toBind_3230_);
lean_dec_ref(v___f_3234_);
lean_dec_ref(v_children_3233_);
lean_dec_ref(v_toApplicative_3229_);
lean_dec_ref(v_inst_3223_);
v_val_3236_ = lean_ctor_get(v_entry_x3f_3232_, 0);
lean_inc(v_val_3236_);
lean_dec_ref_known(v_entry_x3f_3232_, 1);
v_fst_3237_ = lean_ctor_get(v_val_3236_, 0);
lean_inc(v_fst_3237_);
lean_dec(v_val_3236_);
v___f_3238_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3238_, 0, v___f_3235_);
v___x_3239_ = lean_apply_3(v_f_3225_, v_init_3226_, v_key_3231_, v_fst_3237_);
v___x_3240_ = lean_apply_4(v_toBind_3230_, lean_box(0), lean_box(0), v___x_3239_, v___f_3238_);
return v___x_3240_;
}
else
{
lean_object* v___x_3241_; lean_object* v___x_3242_; 
lean_dec_ref(v___f_3235_);
lean_dec(v_entry_x3f_3232_);
lean_dec(v_key_3231_);
lean_dec(v_f_3225_);
v___x_3241_ = lean_box(0);
v___x_3242_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3229_, v_children_3233_, v_inst_3223_, v___f_3234_, v___x_3241_, v_init_3226_);
return v___x_3242_;
}
}
default: 
{
lean_object* v_toApplicative_3243_; lean_object* v_toBind_3244_; lean_object* v_key_3245_; lean_object* v_entry_x3f_3246_; lean_object* v_children_3247_; lean_object* v___f_3248_; lean_object* v___f_3249_; 
v_toApplicative_3243_ = lean_ctor_get(v_inst_3223_, 0);
lean_inc_ref_n(v_toApplicative_3243_, 2);
v_toBind_3244_ = lean_ctor_get(v_inst_3223_, 1);
v_key_3245_ = lean_ctor_get(v_t_3224_, 0);
lean_inc(v_key_3245_);
v_entry_x3f_3246_ = lean_ctor_get(v_t_3224_, 1);
lean_inc(v_entry_x3f_3246_);
v_children_3247_ = lean_ctor_get(v_t_3224_, 2);
lean_inc_ref_n(v_children_3247_, 2);
lean_dec_ref_known(v_t_3224_, 3);
lean_inc(v_f_3225_);
lean_inc_ref_n(v_inst_3223_, 2);
v___f_3248_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0), 4, 2);
lean_closure_set(v___f_3248_, 0, v_inst_3223_);
lean_closure_set(v___f_3248_, 1, v_f_3225_);
lean_inc_ref(v___f_3248_);
v___f_3249_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3249_, 0, v_toApplicative_3243_);
lean_closure_set(v___f_3249_, 1, v_children_3247_);
lean_closure_set(v___f_3249_, 2, v_inst_3223_);
lean_closure_set(v___f_3249_, 3, v___f_3248_);
if (lean_obj_tag(v_entry_x3f_3246_) == 1)
{
lean_object* v_val_3250_; lean_object* v_fst_3251_; lean_object* v___f_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
lean_inc(v_toBind_3244_);
lean_dec_ref(v___f_3248_);
lean_dec_ref(v_children_3247_);
lean_dec_ref(v_toApplicative_3243_);
lean_dec_ref(v_inst_3223_);
v_val_3250_ = lean_ctor_get(v_entry_x3f_3246_, 0);
lean_inc(v_val_3250_);
lean_dec_ref_known(v_entry_x3f_3246_, 1);
v_fst_3251_ = lean_ctor_get(v_val_3250_, 0);
lean_inc(v_fst_3251_);
lean_dec(v_val_3250_);
v___f_3252_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3252_, 0, v___f_3249_);
v___x_3253_ = lean_apply_3(v_f_3225_, v_init_3226_, v_key_3245_, v_fst_3251_);
v___x_3254_ = lean_apply_4(v_toBind_3244_, lean_box(0), lean_box(0), v___x_3253_, v___f_3252_);
return v___x_3254_;
}
else
{
lean_object* v___x_3255_; lean_object* v___x_3256_; 
lean_dec_ref(v___f_3249_);
lean_dec(v_entry_x3f_3246_);
lean_dec(v_key_3245_);
lean_dec(v_f_3225_);
v___x_3255_ = lean_box(0);
v___x_3256_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3243_, v_children_3247_, v_inst_3223_, v___f_3248_, v___x_3255_, v_init_3226_);
lean_dec_ref(v_children_3247_);
return v___x_3256_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__0(lean_object* v_inst_3257_, lean_object* v_f_3258_, lean_object* v_s_3259_, lean_object* v_c_3260_){
_start:
{
lean_object* v___x_3261_; 
v___x_3261_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3257_, v_c_3260_, v_f_3258_, v_s_3259_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM(lean_object* v_m_3262_, lean_object* v_00_u03b1_3263_, lean_object* v_00_u03c3_3264_, lean_object* v_inst_3265_, lean_object* v_t_3266_, lean_object* v_f_3267_, lean_object* v_init_3268_){
_start:
{
lean_object* v___x_3269_; 
v___x_3269_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3265_, v_t_3266_, v_f_3267_, v_init_3268_);
return v___x_3269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0(lean_object* v_modIdx_3270_, lean_object* v_f_3271_, lean_object* v_s_3272_, lean_object* v_n_3273_, lean_object* v_v_3274_){
_start:
{
lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3275_, 0, v_v_3274_);
lean_ctor_set(v___x_3275_, 1, v_modIdx_3270_);
v___x_3276_ = lean_apply_3(v_f_3271_, v_s_3272_, v_n_3273_, v___x_3275_);
return v___x_3276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(lean_object* v_inst_3277_, lean_object* v_t_3278_, lean_object* v_f_3279_, lean_object* v_init_3280_){
_start:
{
switch(lean_obj_tag(v_t_3278_))
{
case 0:
{
lean_object* v_modIdx_3281_; lean_object* v_tree_3282_; lean_object* v___f_3283_; lean_object* v___x_3284_; 
v_modIdx_3281_ = lean_ctor_get(v_t_3278_, 0);
lean_inc(v_modIdx_3281_);
v_tree_3282_ = lean_ctor_get(v_t_3278_, 1);
lean_inc_ref(v_tree_3282_);
lean_dec_ref_known(v_t_3278_, 2);
v___f_3283_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__0), 5, 2);
lean_closure_set(v___f_3283_, 0, v_modIdx_3281_);
lean_closure_set(v___f_3283_, 1, v_f_3279_);
v___x_3284_ = l_Lean_ConstTrie_foldlM___redArg(v_inst_3277_, v_tree_3282_, v___f_3283_, v_init_3280_);
return v___x_3284_;
}
case 1:
{
lean_object* v_toApplicative_3285_; lean_object* v_toBind_3286_; lean_object* v_key_3287_; lean_object* v_entry_x3f_3288_; lean_object* v_children_3289_; lean_object* v___f_3290_; lean_object* v___f_3291_; 
v_toApplicative_3285_ = lean_ctor_get(v_inst_3277_, 0);
lean_inc_ref_n(v_toApplicative_3285_, 2);
v_toBind_3286_ = lean_ctor_get(v_inst_3277_, 1);
v_key_3287_ = lean_ctor_get(v_t_3278_, 0);
lean_inc(v_key_3287_);
v_entry_x3f_3288_ = lean_ctor_get(v_t_3278_, 1);
lean_inc(v_entry_x3f_3288_);
v_children_3289_ = lean_ctor_get(v_t_3278_, 2);
lean_inc_ref_n(v_children_3289_, 2);
lean_dec_ref_known(v_t_3278_, 3);
lean_inc(v_f_3279_);
lean_inc_ref_n(v_inst_3277_, 2);
v___f_3290_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3290_, 0, v_inst_3277_);
lean_closure_set(v___f_3290_, 1, v_f_3279_);
lean_inc_ref(v___f_3290_);
v___f_3291_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1), 6, 4);
lean_closure_set(v___f_3291_, 0, v_toApplicative_3285_);
lean_closure_set(v___f_3291_, 1, v_children_3289_);
lean_closure_set(v___f_3291_, 2, v_inst_3277_);
lean_closure_set(v___f_3291_, 3, v___f_3290_);
if (lean_obj_tag(v_entry_x3f_3288_) == 1)
{
lean_object* v_val_3292_; lean_object* v___f_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; 
lean_inc(v_toBind_3286_);
lean_dec_ref(v___f_3290_);
lean_dec_ref(v_children_3289_);
lean_dec_ref(v_toApplicative_3285_);
lean_dec_ref(v_inst_3277_);
v_val_3292_ = lean_ctor_get(v_entry_x3f_3288_, 0);
lean_inc(v_val_3292_);
lean_dec_ref_known(v_entry_x3f_3288_, 1);
v___f_3293_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3293_, 0, v___f_3291_);
v___x_3294_ = lean_apply_3(v_f_3279_, v_init_3280_, v_key_3287_, v_val_3292_);
v___x_3295_ = lean_apply_4(v_toBind_3286_, lean_box(0), lean_box(0), v___x_3294_, v___f_3293_);
return v___x_3295_;
}
else
{
lean_object* v___x_3296_; lean_object* v___x_3297_; 
lean_dec_ref(v___f_3291_);
lean_dec(v_entry_x3f_3288_);
lean_dec(v_key_3287_);
lean_dec(v_f_3279_);
v___x_3296_ = lean_box(0);
v___x_3297_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__1(v_toApplicative_3285_, v_children_3289_, v_inst_3277_, v___f_3290_, v___x_3296_, v_init_3280_);
return v___x_3297_;
}
}
default: 
{
lean_object* v_toApplicative_3298_; lean_object* v_toBind_3299_; lean_object* v_key_3300_; lean_object* v_entry_x3f_3301_; lean_object* v_children_3302_; lean_object* v___f_3303_; lean_object* v___f_3304_; 
v_toApplicative_3298_ = lean_ctor_get(v_inst_3277_, 0);
lean_inc_ref_n(v_toApplicative_3298_, 2);
v_toBind_3299_ = lean_ctor_get(v_inst_3277_, 1);
v_key_3300_ = lean_ctor_get(v_t_3278_, 0);
lean_inc(v_key_3300_);
v_entry_x3f_3301_ = lean_ctor_get(v_t_3278_, 1);
lean_inc(v_entry_x3f_3301_);
v_children_3302_ = lean_ctor_get(v_t_3278_, 2);
lean_inc_ref_n(v_children_3302_, 2);
lean_dec_ref_known(v_t_3278_, 3);
lean_inc(v_f_3279_);
lean_inc_ref_n(v_inst_3277_, 2);
v___f_3303_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_3303_, 0, v_inst_3277_);
lean_closure_set(v___f_3303_, 1, v_f_3279_);
lean_inc_ref(v___f_3303_);
v___f_3304_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4___boxed), 6, 4);
lean_closure_set(v___f_3304_, 0, v_toApplicative_3298_);
lean_closure_set(v___f_3304_, 1, v_children_3302_);
lean_closure_set(v___f_3304_, 2, v_inst_3277_);
lean_closure_set(v___f_3304_, 3, v___f_3303_);
if (lean_obj_tag(v_entry_x3f_3301_) == 1)
{
lean_object* v_val_3305_; lean_object* v___f_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; 
lean_inc(v_toBind_3299_);
lean_dec_ref(v___f_3303_);
lean_dec_ref(v_children_3302_);
lean_dec_ref(v_toApplicative_3298_);
lean_dec_ref(v_inst_3277_);
v_val_3305_ = lean_ctor_get(v_entry_x3f_3301_, 0);
lean_inc(v_val_3305_);
lean_dec_ref_known(v_entry_x3f_3301_, 1);
v___f_3306_ = lean_alloc_closure((void*)(l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3306_, 0, v___f_3304_);
v___x_3307_ = lean_apply_3(v_f_3279_, v_init_3280_, v_key_3300_, v_val_3305_);
v___x_3308_ = lean_apply_4(v_toBind_3299_, lean_box(0), lean_box(0), v___x_3307_, v___f_3306_);
return v___x_3308_;
}
else
{
lean_object* v___x_3309_; lean_object* v___x_3310_; 
lean_dec_ref(v___f_3304_);
lean_dec(v_entry_x3f_3301_);
lean_dec(v_key_3300_);
lean_dec(v_f_3279_);
v___x_3309_ = lean_box(0);
v___x_3310_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg___lam__4(v_toApplicative_3298_, v_children_3302_, v_inst_3277_, v___f_3303_, v___x_3309_, v_init_3280_);
lean_dec_ref(v_children_3302_);
return v___x_3310_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg___lam__1(lean_object* v_inst_3311_, lean_object* v_f_3312_, lean_object* v_s_3313_, lean_object* v_c_3314_){
_start:
{
lean_object* v___x_3315_; 
v___x_3315_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3311_, v_c_3314_, v_f_3312_, v_s_3313_);
return v___x_3315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM(lean_object* v_m_3316_, lean_object* v_00_u03b1_3317_, lean_object* v_00_u03c3_3318_, lean_object* v_inst_3319_, lean_object* v_t_3320_, lean_object* v_f_3321_, lean_object* v_init_3322_){
_start:
{
lean_object* v___x_3323_; 
v___x_3323_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3319_, v_t_3320_, v_f_3321_, v_init_3322_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt___redArg(lean_object* v_t_3324_, lean_object* v_n_3325_, lean_object* v_f_3326_){
_start:
{
lean_object* v_tree_3327_; lean_object* v___x_3329_; uint8_t v_isShared_3330_; uint8_t v_isSharedCheck_3336_; 
v_tree_3327_ = lean_ctor_get(v_t_3324_, 1);
v_isSharedCheck_3336_ = !lean_is_exclusive(v_t_3324_);
if (v_isSharedCheck_3336_ == 0)
{
lean_object* v_unused_3337_; 
v_unused_3337_ = lean_ctor_get(v_t_3324_, 0);
lean_dec(v_unused_3337_);
v___x_3329_ = v_t_3324_;
v_isShared_3330_ = v_isSharedCheck_3336_;
goto v_resetjp_3328_;
}
else
{
lean_inc(v_tree_3327_);
lean_dec(v_t_3324_);
v___x_3329_ = lean_box(0);
v_isShared_3330_ = v_isSharedCheck_3336_;
goto v_resetjp_3328_;
}
v_resetjp_3328_:
{
lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3334_; 
v___x_3331_ = lean_box(0);
v___x_3332_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_modifyAt___redArg(v_tree_3327_, v_n_3325_, v_f_3326_);
if (v_isShared_3330_ == 0)
{
lean_ctor_set(v___x_3329_, 1, v___x_3332_);
lean_ctor_set(v___x_3329_, 0, v___x_3331_);
v___x_3334_ = v___x_3329_;
goto v_reusejp_3333_;
}
else
{
lean_object* v_reuseFailAlloc_3335_; 
v_reuseFailAlloc_3335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3335_, 0, v___x_3331_);
lean_ctor_set(v_reuseFailAlloc_3335_, 1, v___x_3332_);
v___x_3334_ = v_reuseFailAlloc_3335_;
goto v_reusejp_3333_;
}
v_reusejp_3333_:
{
return v___x_3334_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_modifyAt(lean_object* v_00_u03b1_3338_, lean_object* v_t_3339_, lean_object* v_n_3340_, lean_object* v_f_3341_){
_start:
{
lean_object* v___x_3342_; 
v___x_3342_ = l_Lean_ImportedConsts_modifyAt___redArg(v_t_3339_, v_n_3340_, v_f_3341_);
return v___x_3342_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___redArg(lean_object* v_inst_3343_, lean_object* v_t_3344_, lean_object* v_f_3345_, lean_object* v_init_3346_){
_start:
{
lean_object* v_tree_3347_; lean_object* v___x_3348_; 
v_tree_3347_ = lean_ctor_get(v_t_3344_, 1);
lean_inc_ref(v_tree_3347_);
lean_dec_ref(v_t_3344_);
v___x_3348_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___redArg(v_inst_3343_, v_tree_3347_, v_f_3345_, v_init_3346_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM(lean_object* v_m_3349_, lean_object* v_00_u03b1_3350_, lean_object* v_00_u03c3_3351_, lean_object* v_inst_3352_, lean_object* v_t_3353_, lean_object* v_f_3354_, lean_object* v_init_3355_){
_start:
{
lean_object* v___x_3356_; 
v___x_3356_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3352_, v_t_3353_, v_f_3354_, v_init_3355_);
return v___x_3356_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3357_, lean_object* v_f_3358_, lean_object* v_init_3359_){
_start:
{
switch(lean_obj_tag(v_t_3357_))
{
case 0:
{
lean_object* v_key_3360_; lean_object* v_val_3361_; lean_object* v___x_3362_; 
v_key_3360_ = lean_ctor_get(v_t_3357_, 0);
lean_inc(v_key_3360_);
v_val_3361_ = lean_ctor_get(v_t_3357_, 1);
lean_inc(v_val_3361_);
lean_dec_ref_known(v_t_3357_, 2);
v___x_3362_ = lean_apply_3(v_f_3358_, v_init_3359_, v_key_3360_, v_val_3361_);
return v___x_3362_;
}
case 1:
{
lean_object* v_children_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; uint8_t v___x_3366_; 
v_children_3363_ = lean_ctor_get(v_t_3357_, 1);
lean_inc_ref(v_children_3363_);
lean_dec_ref_known(v_t_3357_, 2);
v___x_3364_ = lean_unsigned_to_nat(0u);
v___x_3365_ = lean_array_get_size(v_children_3363_);
v___x_3366_ = lean_nat_dec_lt(v___x_3364_, v___x_3365_);
if (v___x_3366_ == 0)
{
lean_dec_ref(v_children_3363_);
lean_dec(v_f_3358_);
return v_init_3359_;
}
else
{
size_t v___x_3367_; size_t v___x_3368_; lean_object* v___x_3369_; 
v___x_3367_ = ((size_t)0ULL);
v___x_3368_ = lean_usize_of_nat(v___x_3365_);
v___x_3369_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3358_, v_children_3363_, v___x_3367_, v___x_3368_, v_init_3359_);
lean_dec_ref(v_children_3363_);
return v___x_3369_;
}
}
default: 
{
lean_object* v_key_3370_; lean_object* v_val_3371_; lean_object* v_children_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; uint8_t v___x_3376_; 
v_key_3370_ = lean_ctor_get(v_t_3357_, 0);
lean_inc(v_key_3370_);
v_val_3371_ = lean_ctor_get(v_t_3357_, 1);
lean_inc(v_val_3371_);
v_children_3372_ = lean_ctor_get(v_t_3357_, 2);
lean_inc_ref(v_children_3372_);
lean_dec_ref_known(v_t_3357_, 3);
lean_inc(v_f_3358_);
v___x_3373_ = lean_apply_3(v_f_3358_, v_init_3359_, v_key_3370_, v_val_3371_);
v___x_3374_ = lean_unsigned_to_nat(0u);
v___x_3375_ = lean_array_get_size(v_children_3372_);
v___x_3376_ = lean_nat_dec_lt(v___x_3374_, v___x_3375_);
if (v___x_3376_ == 0)
{
lean_dec_ref(v_children_3372_);
lean_dec(v_f_3358_);
return v___x_3373_;
}
else
{
size_t v___x_3377_; size_t v___x_3378_; lean_object* v___x_3379_; 
v___x_3377_ = ((size_t)0ULL);
v___x_3378_ = lean_usize_of_nat(v___x_3375_);
v___x_3379_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3358_, v_children_3372_, v___x_3377_, v___x_3378_, v___x_3373_);
lean_dec_ref(v_children_3372_);
return v___x_3379_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_3380_, lean_object* v_as_3381_, size_t v_i_3382_, size_t v_stop_3383_, lean_object* v_b_3384_){
_start:
{
uint8_t v___x_3385_; 
v___x_3385_ = lean_usize_dec_eq(v_i_3382_, v_stop_3383_);
if (v___x_3385_ == 0)
{
lean_object* v___x_3386_; lean_object* v___x_3387_; size_t v___x_3388_; size_t v___x_3389_; 
v___x_3386_ = lean_array_uget_borrowed(v_as_3381_, v_i_3382_);
lean_inc(v_f_3380_);
lean_inc(v___x_3386_);
v___x_3387_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v___x_3386_, v_f_3380_, v_b_3384_);
v___x_3388_ = ((size_t)1ULL);
v___x_3389_ = lean_usize_add(v_i_3382_, v___x_3388_);
v_i_3382_ = v___x_3389_;
v_b_3384_ = v___x_3387_;
goto _start;
}
else
{
lean_dec(v_f_3380_);
return v_b_3384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_3391_, lean_object* v_as_3392_, lean_object* v_i_3393_, lean_object* v_stop_3394_, lean_object* v_b_3395_){
_start:
{
size_t v_i_boxed_3396_; size_t v_stop_boxed_3397_; lean_object* v_res_3398_; 
v_i_boxed_3396_ = lean_unbox_usize(v_i_3393_);
lean_dec(v_i_3393_);
v_stop_boxed_3397_ = lean_unbox_usize(v_stop_3394_);
lean_dec(v_stop_3394_);
v_res_3398_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3391_, v_as_3392_, v_i_boxed_3396_, v_stop_boxed_3397_, v_b_3395_);
lean_dec_ref(v_as_3392_);
return v_res_3398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(lean_object* v_t_3399_, lean_object* v_f_3400_, lean_object* v_init_3401_){
_start:
{
switch(lean_obj_tag(v_t_3399_))
{
case 0:
{
lean_object* v_tree_3402_; lean_object* v___x_3403_; 
v_tree_3402_ = lean_ctor_get(v_t_3399_, 1);
lean_inc_ref(v_tree_3402_);
lean_dec_ref_known(v_t_3399_, 2);
v___x_3403_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_tree_3402_, v_f_3400_, v_init_3401_);
return v___x_3403_;
}
case 1:
{
lean_object* v_key_3404_; lean_object* v_entry_x3f_3405_; lean_object* v_children_3406_; lean_object* v_s_3408_; 
v_key_3404_ = lean_ctor_get(v_t_3399_, 0);
lean_inc(v_key_3404_);
v_entry_x3f_3405_ = lean_ctor_get(v_t_3399_, 1);
lean_inc(v_entry_x3f_3405_);
v_children_3406_ = lean_ctor_get(v_t_3399_, 2);
lean_inc_ref(v_children_3406_);
lean_dec_ref_known(v_t_3399_, 3);
if (lean_obj_tag(v_entry_x3f_3405_) == 1)
{
lean_object* v_val_3415_; lean_object* v_fst_3416_; lean_object* v___x_3417_; 
v_val_3415_ = lean_ctor_get(v_entry_x3f_3405_, 0);
lean_inc(v_val_3415_);
lean_dec_ref_known(v_entry_x3f_3405_, 1);
v_fst_3416_ = lean_ctor_get(v_val_3415_, 0);
lean_inc(v_fst_3416_);
lean_dec(v_val_3415_);
lean_inc(v_f_3400_);
v___x_3417_ = lean_apply_3(v_f_3400_, v_init_3401_, v_key_3404_, v_fst_3416_);
v_s_3408_ = v___x_3417_;
goto v___jp_3407_;
}
else
{
lean_dec(v_entry_x3f_3405_);
lean_dec(v_key_3404_);
v_s_3408_ = v_init_3401_;
goto v___jp_3407_;
}
v___jp_3407_:
{
lean_object* v___x_3409_; lean_object* v___x_3410_; uint8_t v___x_3411_; 
v___x_3409_ = lean_unsigned_to_nat(0u);
v___x_3410_ = lean_array_get_size(v_children_3406_);
v___x_3411_ = lean_nat_dec_lt(v___x_3409_, v___x_3410_);
if (v___x_3411_ == 0)
{
lean_dec_ref(v_children_3406_);
lean_dec(v_f_3400_);
return v_s_3408_;
}
else
{
size_t v___x_3412_; size_t v___x_3413_; lean_object* v___x_3414_; 
v___x_3412_ = ((size_t)0ULL);
v___x_3413_ = lean_usize_of_nat(v___x_3410_);
v___x_3414_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3400_, v_children_3406_, v___x_3412_, v___x_3413_, v_s_3408_);
lean_dec_ref(v_children_3406_);
return v___x_3414_;
}
}
}
default: 
{
lean_object* v_key_3418_; lean_object* v_entry_x3f_3419_; lean_object* v_children_3420_; lean_object* v_s_3422_; 
v_key_3418_ = lean_ctor_get(v_t_3399_, 0);
lean_inc(v_key_3418_);
v_entry_x3f_3419_ = lean_ctor_get(v_t_3399_, 1);
lean_inc(v_entry_x3f_3419_);
v_children_3420_ = lean_ctor_get(v_t_3399_, 2);
lean_inc_ref(v_children_3420_);
lean_dec_ref_known(v_t_3399_, 3);
if (lean_obj_tag(v_entry_x3f_3419_) == 1)
{
lean_object* v_val_3430_; lean_object* v_fst_3431_; lean_object* v___x_3432_; 
v_val_3430_ = lean_ctor_get(v_entry_x3f_3419_, 0);
lean_inc(v_val_3430_);
lean_dec_ref_known(v_entry_x3f_3419_, 1);
v_fst_3431_ = lean_ctor_get(v_val_3430_, 0);
lean_inc(v_fst_3431_);
lean_dec(v_val_3430_);
lean_inc(v_f_3400_);
v___x_3432_ = lean_apply_3(v_f_3400_, v_init_3401_, v_key_3418_, v_fst_3431_);
v_s_3422_ = v___x_3432_;
goto v___jp_3421_;
}
else
{
lean_dec(v_entry_x3f_3419_);
lean_dec(v_key_3418_);
v_s_3422_ = v_init_3401_;
goto v___jp_3421_;
}
v___jp_3421_:
{
lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; uint8_t v___x_3426_; 
v___x_3423_ = lean_thunk_get_own(v_children_3420_);
lean_dec_ref(v_children_3420_);
v___x_3424_ = lean_unsigned_to_nat(0u);
v___x_3425_ = lean_array_get_size(v___x_3423_);
v___x_3426_ = lean_nat_dec_lt(v___x_3424_, v___x_3425_);
if (v___x_3426_ == 0)
{
lean_dec(v___x_3423_);
lean_dec(v_f_3400_);
return v_s_3422_;
}
else
{
size_t v___x_3427_; size_t v___x_3428_; lean_object* v___x_3429_; 
v___x_3427_ = ((size_t)0ULL);
v___x_3428_ = lean_usize_of_nat(v___x_3425_);
v___x_3429_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3400_, v___x_3423_, v___x_3427_, v___x_3428_, v_s_3422_);
lean_dec(v___x_3423_);
return v___x_3429_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(lean_object* v_f_3433_, lean_object* v_as_3434_, size_t v_i_3435_, size_t v_stop_3436_, lean_object* v_b_3437_){
_start:
{
uint8_t v___x_3438_; 
v___x_3438_ = lean_usize_dec_eq(v_i_3435_, v_stop_3436_);
if (v___x_3438_ == 0)
{
lean_object* v___x_3439_; lean_object* v___x_3440_; size_t v___x_3441_; size_t v___x_3442_; 
v___x_3439_ = lean_array_uget_borrowed(v_as_3434_, v_i_3435_);
lean_inc(v_f_3433_);
lean_inc(v___x_3439_);
v___x_3440_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v___x_3439_, v_f_3433_, v_b_3437_);
v___x_3441_ = ((size_t)1ULL);
v___x_3442_ = lean_usize_add(v_i_3435_, v___x_3441_);
v_i_3435_ = v___x_3442_;
v_b_3437_ = v___x_3440_;
goto _start;
}
else
{
lean_dec(v_f_3433_);
return v_b_3437_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_f_3444_, lean_object* v_as_3445_, lean_object* v_i_3446_, lean_object* v_stop_3447_, lean_object* v_b_3448_){
_start:
{
size_t v_i_boxed_3449_; size_t v_stop_boxed_3450_; lean_object* v_res_3451_; 
v_i_boxed_3449_ = lean_unbox_usize(v_i_3446_);
lean_dec(v_i_3446_);
v_stop_boxed_3450_ = lean_unbox_usize(v_stop_3447_);
lean_dec(v_stop_3447_);
v_res_3451_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3444_, v_as_3445_, v_i_boxed_3449_, v_stop_boxed_3450_, v_b_3448_);
lean_dec_ref(v_as_3445_);
return v_res_3451_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(lean_object* v_t_3452_, lean_object* v_f_3453_, lean_object* v_init_3454_){
_start:
{
lean_object* v_tree_3455_; lean_object* v___x_3456_; 
v_tree_3455_ = lean_ctor_get(v_t_3452_, 1);
lean_inc_ref(v_tree_3455_);
lean_dec_ref(v_t_3452_);
v___x_3456_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_tree_3455_, v_f_3453_, v_init_3454_);
return v___x_3456_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl___redArg(lean_object* v_t_3457_, lean_object* v_f_3458_, lean_object* v_init_3459_){
_start:
{
lean_object* v___x_3460_; 
v___x_3460_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3457_, v_f_3458_, v_init_3459_);
return v___x_3460_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldl(lean_object* v_00_u03b1_3461_, lean_object* v_00_u03c3_3462_, lean_object* v_t_3463_, lean_object* v_f_3464_, lean_object* v_init_3465_){
_start:
{
lean_object* v___x_3466_; 
v___x_3466_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3463_, v_f_3464_, v_init_3465_);
return v___x_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0(lean_object* v_00_u03b1_3467_, lean_object* v_00_u03c3_3468_, lean_object* v_t_3469_, lean_object* v_f_3470_, lean_object* v_init_3471_){
_start:
{
lean_object* v___x_3472_; 
v___x_3472_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3469_, v_f_3470_, v_init_3471_);
return v___x_3472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0(lean_object* v_00_u03b1_3473_, lean_object* v_00_u03c3_3474_, lean_object* v_t_3475_, lean_object* v_f_3476_, lean_object* v_init_3477_){
_start:
{
lean_object* v___x_3478_; 
v___x_3478_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___redArg(v_t_3475_, v_f_3476_, v_init_3477_);
return v___x_3478_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3479_, lean_object* v_00_u03c3_3480_, lean_object* v_t_3481_, lean_object* v_f_3482_, lean_object* v_init_3483_){
_start:
{
lean_object* v___x_3484_; 
v___x_3484_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___redArg(v_t_3481_, v_f_3482_, v_init_3483_);
return v___x_3484_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3485_, lean_object* v_00_u03c3_3486_, lean_object* v_f_3487_, lean_object* v_as_3488_, size_t v_i_3489_, size_t v_stop_3490_, lean_object* v_b_3491_){
_start:
{
lean_object* v___x_3492_; 
v___x_3492_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___redArg(v_f_3487_, v_as_3488_, v_i_3489_, v_stop_3490_, v_b_3491_);
return v___x_3492_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3493_, lean_object* v_00_u03c3_3494_, lean_object* v_f_3495_, lean_object* v_as_3496_, lean_object* v_i_3497_, lean_object* v_stop_3498_, lean_object* v_b_3499_){
_start:
{
size_t v_i_boxed_3500_; size_t v_stop_boxed_3501_; lean_object* v_res_3502_; 
v_i_boxed_3500_ = lean_unbox_usize(v_i_3497_);
lean_dec(v_i_3497_);
v_stop_boxed_3501_ = lean_unbox_usize(v_stop_3498_);
lean_dec(v_stop_3498_);
v_res_3502_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2(v_00_u03b1_3493_, v_00_u03c3_3494_, v_f_3495_, v_as_3496_, v_i_boxed_3500_, v_stop_boxed_3501_, v_b_3499_);
lean_dec_ref(v_as_3496_);
return v_res_3502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3503_, lean_object* v_00_u03c3_3504_, lean_object* v_f_3505_, lean_object* v_as_3506_, size_t v_i_3507_, size_t v_stop_3508_, lean_object* v_b_3509_){
_start:
{
lean_object* v___x_3510_; 
v___x_3510_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___redArg(v_f_3505_, v_as_3506_, v_i_3507_, v_stop_3508_, v_b_3509_);
return v___x_3510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3511_, lean_object* v_00_u03c3_3512_, lean_object* v_f_3513_, lean_object* v_as_3514_, lean_object* v_i_3515_, lean_object* v_stop_3516_, lean_object* v_b_3517_){
_start:
{
size_t v_i_boxed_3518_; size_t v_stop_boxed_3519_; lean_object* v_res_3520_; 
v_i_boxed_3518_ = lean_unbox_usize(v_i_3515_);
lean_dec(v_i_3515_);
v_stop_boxed_3519_ = lean_unbox_usize(v_stop_3516_);
lean_dec(v_stop_3516_);
v_res_3520_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3511_, v_00_u03c3_3512_, v_f_3513_, v_as_3514_, v_i_boxed_3518_, v_stop_boxed_3519_, v_b_3517_);
lean_dec_ref(v_as_3514_);
return v_res_3520_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM___redArg(lean_object* v_inst_3521_, lean_object* v_t_3522_, lean_object* v_f_3523_, lean_object* v_init_3524_){
_start:
{
lean_object* v_tree_3525_; lean_object* v___x_3526_; 
v_tree_3525_ = lean_ctor_get(v_t_3522_, 1);
lean_inc_ref(v_tree_3525_);
lean_dec_ref(v_t_3522_);
v___x_3526_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlEntriesM___redArg(v_inst_3521_, v_tree_3525_, v_f_3523_, v_init_3524_);
return v___x_3526_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlEntriesM(lean_object* v_m_3527_, lean_object* v_00_u03b1_3528_, lean_object* v_00_u03c3_3529_, lean_object* v_inst_3530_, lean_object* v_t_3531_, lean_object* v_f_3532_, lean_object* v_init_3533_){
_start:
{
lean_object* v___x_3534_; 
v___x_3534_ = l_Lean_ImportedConsts_foldlEntriesM___redArg(v_inst_3530_, v_t_3531_, v_f_3532_, v_init_3533_);
return v___x_3534_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg___lam__0(lean_object* v_f_3535_, lean_object* v_x_3536_, lean_object* v_n_3537_, lean_object* v_v_3538_){
_start:
{
lean_object* v___x_3539_; 
v___x_3539_ = lean_apply_2(v_f_3535_, v_n_3537_, v_v_3538_);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM___redArg(lean_object* v_inst_3540_, lean_object* v_t_3541_, lean_object* v_f_3542_){
_start:
{
lean_object* v___f_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___f_3543_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_forM___redArg___lam__0), 4, 1);
lean_closure_set(v___f_3543_, 0, v_f_3542_);
v___x_3544_ = lean_box(0);
v___x_3545_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3540_, v_t_3541_, v___f_3543_, v___x_3544_);
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_forM(lean_object* v_m_3546_, lean_object* v_00_u03b1_3547_, lean_object* v_inst_3548_, lean_object* v_t_3549_, lean_object* v_f_3550_){
_start:
{
lean_object* v___x_3551_; 
v___x_3551_ = l_Lean_ImportedConsts_forM___redArg(v_inst_3548_, v_t_3549_, v_f_3550_);
return v___x_3551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(lean_object* v_n_3552_, lean_object* v_x_3553_, lean_object* v_x_3554_){
_start:
{
lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3555_ = lean_unsigned_to_nat(1u);
v___x_3556_ = lean_nat_add(v_n_3552_, v___x_3555_);
return v___x_3556_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_n_3557_, lean_object* v_x_3558_, lean_object* v_x_3559_){
_start:
{
lean_object* v_res_3560_; 
v_res_3560_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_n_3557_, v_x_3558_, v_x_3559_);
lean_dec(v_x_3559_);
lean_dec(v_x_3558_);
lean_dec(v_n_3557_);
return v_res_3560_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_n_3561_, lean_object* v_x_3562_, lean_object* v_x_3563_){
_start:
{
lean_object* v___x_3564_; lean_object* v___x_3565_; 
v___x_3564_ = lean_unsigned_to_nat(1u);
v___x_3565_ = lean_nat_add(v_n_3561_, v___x_3564_);
return v___x_3565_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_n_3566_, lean_object* v_x_3567_, lean_object* v_x_3568_){
_start:
{
lean_object* v_res_3569_; 
v_res_3569_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_n_3566_, v_x_3567_, v_x_3568_);
lean_dec(v_x_3568_);
lean_dec(v_x_3567_);
lean_dec(v_n_3566_);
return v_res_3569_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3570_, lean_object* v_init_3571_){
_start:
{
switch(lean_obj_tag(v_t_3570_))
{
case 0:
{
lean_object* v_key_3572_; lean_object* v_val_3573_; lean_object* v___x_3574_; 
v_key_3572_ = lean_ctor_get(v_t_3570_, 0);
v_val_3573_ = lean_ctor_get(v_t_3570_, 1);
v___x_3574_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3571_, v_key_3572_, v_val_3573_);
lean_dec(v_init_3571_);
return v___x_3574_;
}
case 1:
{
lean_object* v_children_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; uint8_t v___x_3578_; 
v_children_3575_ = lean_ctor_get(v_t_3570_, 1);
v___x_3576_ = lean_unsigned_to_nat(0u);
v___x_3577_ = lean_array_get_size(v_children_3575_);
v___x_3578_ = lean_nat_dec_lt(v___x_3576_, v___x_3577_);
if (v___x_3578_ == 0)
{
return v_init_3571_;
}
else
{
size_t v___x_3579_; size_t v___x_3580_; lean_object* v___x_3581_; 
v___x_3579_ = ((size_t)0ULL);
v___x_3580_ = lean_usize_of_nat(v___x_3577_);
v___x_3581_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3575_, v___x_3579_, v___x_3580_, v_init_3571_);
return v___x_3581_;
}
}
default: 
{
lean_object* v_key_3582_; lean_object* v_val_3583_; lean_object* v_children_3584_; lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; uint8_t v___x_3588_; 
v_key_3582_ = lean_ctor_get(v_t_3570_, 0);
v_val_3583_ = lean_ctor_get(v_t_3570_, 1);
v_children_3584_ = lean_ctor_get(v_t_3570_, 2);
v___x_3585_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3571_, v_key_3582_, v_val_3583_);
lean_dec(v_init_3571_);
v___x_3586_ = lean_unsigned_to_nat(0u);
v___x_3587_ = lean_array_get_size(v_children_3584_);
v___x_3588_ = lean_nat_dec_lt(v___x_3586_, v___x_3587_);
if (v___x_3588_ == 0)
{
return v___x_3585_;
}
else
{
size_t v___x_3589_; size_t v___x_3590_; lean_object* v___x_3591_; 
v___x_3589_ = ((size_t)0ULL);
v___x_3590_ = lean_usize_of_nat(v___x_3587_);
v___x_3591_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3584_, v___x_3589_, v___x_3590_, v___x_3585_);
return v___x_3591_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3592_, size_t v_i_3593_, size_t v_stop_3594_, lean_object* v_b_3595_){
_start:
{
uint8_t v___x_3596_; 
v___x_3596_ = lean_usize_dec_eq(v_i_3593_, v_stop_3594_);
if (v___x_3596_ == 0)
{
lean_object* v___x_3597_; lean_object* v___x_3598_; size_t v___x_3599_; size_t v___x_3600_; 
v___x_3597_ = lean_array_uget_borrowed(v_as_3592_, v_i_3593_);
v___x_3598_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v___x_3597_, v_b_3595_);
v___x_3599_ = ((size_t)1ULL);
v___x_3600_ = lean_usize_add(v_i_3593_, v___x_3599_);
v_i_3593_ = v___x_3600_;
v_b_3595_ = v___x_3598_;
goto _start;
}
else
{
return v_b_3595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3602_, lean_object* v_i_3603_, lean_object* v_stop_3604_, lean_object* v_b_3605_){
_start:
{
size_t v_i_boxed_3606_; size_t v_stop_boxed_3607_; lean_object* v_res_3608_; 
v_i_boxed_3606_ = lean_unbox_usize(v_i_3603_);
lean_dec(v_i_3603_);
v_stop_boxed_3607_ = lean_unbox_usize(v_stop_3604_);
lean_dec(v_stop_3604_);
v_res_3608_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3602_, v_i_boxed_3606_, v_stop_boxed_3607_, v_b_3605_);
lean_dec_ref(v_as_3602_);
return v_res_3608_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_3609_, lean_object* v_init_3610_){
_start:
{
lean_object* v_res_3611_; 
v_res_3611_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3609_, v_init_3610_);
lean_dec_ref(v_t_3609_);
return v_res_3611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(lean_object* v_t_3612_, lean_object* v_init_3613_){
_start:
{
switch(lean_obj_tag(v_t_3612_))
{
case 0:
{
lean_object* v_tree_3614_; lean_object* v___x_3615_; 
v_tree_3614_ = lean_ctor_get(v_t_3612_, 1);
v___x_3615_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_tree_3614_, v_init_3613_);
return v___x_3615_;
}
case 1:
{
lean_object* v_key_3616_; lean_object* v_entry_x3f_3617_; lean_object* v_children_3618_; lean_object* v_s_3620_; 
v_key_3616_ = lean_ctor_get(v_t_3612_, 0);
v_entry_x3f_3617_ = lean_ctor_get(v_t_3612_, 1);
v_children_3618_ = lean_ctor_get(v_t_3612_, 2);
if (lean_obj_tag(v_entry_x3f_3617_) == 1)
{
lean_object* v_val_3627_; lean_object* v_fst_3628_; lean_object* v___x_3629_; 
v_val_3627_ = lean_ctor_get(v_entry_x3f_3617_, 0);
v_fst_3628_ = lean_ctor_get(v_val_3627_, 0);
v___x_3629_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3613_, v_key_3616_, v_fst_3628_);
lean_dec(v_init_3613_);
v_s_3620_ = v___x_3629_;
goto v___jp_3619_;
}
else
{
v_s_3620_ = v_init_3613_;
goto v___jp_3619_;
}
v___jp_3619_:
{
lean_object* v___x_3621_; lean_object* v___x_3622_; uint8_t v___x_3623_; 
v___x_3621_ = lean_unsigned_to_nat(0u);
v___x_3622_ = lean_array_get_size(v_children_3618_);
v___x_3623_ = lean_nat_dec_lt(v___x_3621_, v___x_3622_);
if (v___x_3623_ == 0)
{
return v_s_3620_;
}
else
{
size_t v___x_3624_; size_t v___x_3625_; lean_object* v___x_3626_; 
v___x_3624_ = ((size_t)0ULL);
v___x_3625_ = lean_usize_of_nat(v___x_3622_);
v___x_3626_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_children_3618_, v___x_3624_, v___x_3625_, v_s_3620_);
return v___x_3626_;
}
}
}
default: 
{
lean_object* v_key_3630_; lean_object* v_entry_x3f_3631_; lean_object* v_children_3632_; lean_object* v_s_3634_; 
v_key_3630_ = lean_ctor_get(v_t_3612_, 0);
v_entry_x3f_3631_ = lean_ctor_get(v_t_3612_, 1);
v_children_3632_ = lean_ctor_get(v_t_3612_, 2);
if (lean_obj_tag(v_entry_x3f_3631_) == 1)
{
lean_object* v_val_3642_; lean_object* v_fst_3643_; lean_object* v___x_3644_; 
v_val_3642_ = lean_ctor_get(v_entry_x3f_3631_, 0);
v_fst_3643_ = lean_ctor_get(v_val_3642_, 0);
v___x_3644_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___lam__0(v_init_3613_, v_key_3630_, v_fst_3643_);
lean_dec(v_init_3613_);
v_s_3634_ = v___x_3644_;
goto v___jp_3633_;
}
else
{
v_s_3634_ = v_init_3613_;
goto v___jp_3633_;
}
v___jp_3633_:
{
lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; uint8_t v___x_3638_; 
v___x_3635_ = lean_thunk_get_own(v_children_3632_);
v___x_3636_ = lean_unsigned_to_nat(0u);
v___x_3637_ = lean_array_get_size(v___x_3635_);
v___x_3638_ = lean_nat_dec_lt(v___x_3636_, v___x_3637_);
if (v___x_3638_ == 0)
{
lean_dec(v___x_3635_);
return v_s_3634_;
}
else
{
size_t v___x_3639_; size_t v___x_3640_; lean_object* v___x_3641_; 
v___x_3639_ = ((size_t)0ULL);
v___x_3640_ = lean_usize_of_nat(v___x_3637_);
v___x_3641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v___x_3635_, v___x_3639_, v___x_3640_, v_s_3634_);
lean_dec(v___x_3635_);
return v___x_3641_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3645_, size_t v_i_3646_, size_t v_stop_3647_, lean_object* v_b_3648_){
_start:
{
uint8_t v___x_3649_; 
v___x_3649_ = lean_usize_dec_eq(v_i_3646_, v_stop_3647_);
if (v___x_3649_ == 0)
{
lean_object* v___x_3650_; lean_object* v___x_3651_; size_t v___x_3652_; size_t v___x_3653_; 
v___x_3650_ = lean_array_uget_borrowed(v_as_3645_, v_i_3646_);
v___x_3651_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v___x_3650_, v_b_3648_);
v___x_3652_ = ((size_t)1ULL);
v___x_3653_ = lean_usize_add(v_i_3646_, v___x_3652_);
v_i_3646_ = v___x_3653_;
v_b_3648_ = v___x_3651_;
goto _start;
}
else
{
return v_b_3648_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3655_, lean_object* v_i_3656_, lean_object* v_stop_3657_, lean_object* v_b_3658_){
_start:
{
size_t v_i_boxed_3659_; size_t v_stop_boxed_3660_; lean_object* v_res_3661_; 
v_i_boxed_3659_ = lean_unbox_usize(v_i_3656_);
lean_dec(v_i_3656_);
v_stop_boxed_3660_ = lean_unbox_usize(v_stop_3657_);
lean_dec(v_stop_3657_);
v_res_3661_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3655_, v_i_boxed_3659_, v_stop_boxed_3660_, v_b_3658_);
lean_dec_ref(v_as_3655_);
return v_res_3661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg___boxed(lean_object* v_t_3662_, lean_object* v_init_3663_){
_start:
{
lean_object* v_res_3664_; 
v_res_3664_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3662_, v_init_3663_);
lean_dec_ref(v_t_3662_);
return v_res_3664_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(lean_object* v_t_3665_, lean_object* v_init_3666_){
_start:
{
lean_object* v_tree_3667_; lean_object* v___x_3668_; 
v_tree_3667_ = lean_ctor_get(v_t_3665_, 1);
v___x_3668_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_tree_3667_, v_init_3666_);
return v___x_3668_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg___boxed(lean_object* v_t_3669_, lean_object* v_init_3670_){
_start:
{
lean_object* v_res_3671_; 
v_res_3671_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3669_, v_init_3670_);
lean_dec_ref(v_t_3669_);
return v_res_3671_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg(lean_object* v_t_3672_){
_start:
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
v___x_3673_ = lean_unsigned_to_nat(0u);
v___x_3674_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3672_, v___x_3673_);
return v___x_3674_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___redArg___boxed(lean_object* v_t_3675_){
_start:
{
lean_object* v_res_3676_; 
v_res_3676_ = l_Lean_ImportedConsts_size___redArg(v_t_3675_);
lean_dec_ref(v_t_3675_);
return v_res_3676_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size(lean_object* v_00_u03b1_3677_, lean_object* v_t_3678_){
_start:
{
lean_object* v___x_3679_; 
v___x_3679_ = l_Lean_ImportedConsts_size___redArg(v_t_3678_);
return v___x_3679_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_size___boxed(lean_object* v_00_u03b1_3680_, lean_object* v_t_3681_){
_start:
{
lean_object* v_res_3682_; 
v_res_3682_ = l_Lean_ImportedConsts_size(v_00_u03b1_3680_, v_t_3681_);
lean_dec_ref(v_t_3681_);
return v_res_3682_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(lean_object* v_00_u03b1_3683_, lean_object* v_t_3684_, lean_object* v_init_3685_){
_start:
{
lean_object* v___x_3686_; 
v___x_3686_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___redArg(v_t_3684_, v_init_3685_);
return v___x_3686_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0___boxed(lean_object* v_00_u03b1_3687_, lean_object* v_t_3688_, lean_object* v_init_3689_){
_start:
{
lean_object* v_res_3690_; 
v_res_3690_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0(v_00_u03b1_3687_, v_t_3688_, v_init_3689_);
lean_dec_ref(v_t_3688_);
return v_res_3690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(lean_object* v_00_u03b1_3691_, lean_object* v_t_3692_, lean_object* v_init_3693_){
_start:
{
lean_object* v___x_3694_; 
v___x_3694_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___redArg(v_t_3692_, v_init_3693_);
return v___x_3694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3695_, lean_object* v_t_3696_, lean_object* v_init_3697_){
_start:
{
lean_object* v_res_3698_; 
v_res_3698_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0(v_00_u03b1_3695_, v_t_3696_, v_init_3697_);
lean_dec_ref(v_t_3696_);
return v_res_3698_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3699_, lean_object* v_t_3700_, lean_object* v_init_3701_){
_start:
{
lean_object* v___x_3702_; 
v___x_3702_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___redArg(v_t_3700_, v_init_3701_);
return v___x_3702_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3703_, lean_object* v_t_3704_, lean_object* v_init_3705_){
_start:
{
lean_object* v_res_3706_; 
v_res_3706_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1(v_00_u03b1_3703_, v_t_3704_, v_init_3705_);
lean_dec_ref(v_t_3704_);
return v_res_3706_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3707_, lean_object* v_as_3708_, size_t v_i_3709_, size_t v_stop_3710_, lean_object* v_b_3711_){
_start:
{
lean_object* v___x_3712_; 
v___x_3712_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___redArg(v_as_3708_, v_i_3709_, v_stop_3710_, v_b_3711_);
return v___x_3712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3713_, lean_object* v_as_3714_, lean_object* v_i_3715_, lean_object* v_stop_3716_, lean_object* v_b_3717_){
_start:
{
size_t v_i_boxed_3718_; size_t v_stop_boxed_3719_; lean_object* v_res_3720_; 
v_i_boxed_3718_ = lean_unbox_usize(v_i_3715_);
lean_dec(v_i_3715_);
v_stop_boxed_3719_ = lean_unbox_usize(v_stop_3716_);
lean_dec(v_stop_3716_);
v_res_3720_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__2(v_00_u03b1_3713_, v_as_3714_, v_i_boxed_3718_, v_stop_boxed_3719_, v_b_3717_);
lean_dec_ref(v_as_3714_);
return v_res_3720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3721_, lean_object* v_as_3722_, size_t v_i_3723_, size_t v_stop_3724_, lean_object* v_b_3725_){
_start:
{
lean_object* v___x_3726_; 
v___x_3726_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3722_, v_i_3723_, v_stop_3724_, v_b_3725_);
return v___x_3726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3727_, lean_object* v_as_3728_, lean_object* v_i_3729_, lean_object* v_stop_3730_, lean_object* v_b_3731_){
_start:
{
size_t v_i_boxed_3732_; size_t v_stop_boxed_3733_; lean_object* v_res_3734_; 
v_i_boxed_3732_ = lean_unbox_usize(v_i_3729_);
lean_dec(v_i_3729_);
v_stop_boxed_3733_ = lean_unbox_usize(v_stop_3730_);
lean_dec(v_stop_3730_);
v_res_3734_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_size_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3727_, v_as_3728_, v_i_boxed_3732_, v_stop_boxed_3733_, v_b_3731_);
lean_dec_ref(v_as_3728_);
return v_res_3734_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold___redArg(lean_object* v_t_3735_, lean_object* v_f_3736_, lean_object* v_init_3737_){
_start:
{
lean_object* v___x_3738_; 
v___x_3738_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3735_, v_f_3736_, v_init_3737_);
return v___x_3738_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_fold(lean_object* v_00_u03b1_3739_, lean_object* v_00_u03c3_3740_, lean_object* v_t_3741_, lean_object* v_f_3742_, lean_object* v_init_3743_){
_start:
{
lean_object* v___x_3744_; 
v___x_3744_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___redArg(v_t_3741_, v_f_3742_, v_init_3743_);
return v___x_3744_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM___redArg(lean_object* v_inst_3745_, lean_object* v_t_3746_, lean_object* v_f_3747_, lean_object* v_init_3748_){
_start:
{
lean_object* v___x_3749_; 
v___x_3749_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3745_, v_t_3746_, v_f_3747_, v_init_3748_);
return v___x_3749_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldM(lean_object* v_m_3750_, lean_object* v_00_u03b1_3751_, lean_object* v_00_u03c3_3752_, lean_object* v_inst_3753_, lean_object* v_t_3754_, lean_object* v_f_3755_, lean_object* v_init_3756_){
_start:
{
lean_object* v___x_3757_; 
v___x_3757_ = l_Lean_ImportedConsts_foldlM___redArg(v_inst_3753_, v_t_3754_, v_f_3755_, v_init_3756_);
return v___x_3757_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(lean_object* v_l_3758_, lean_object* v_n_3759_, lean_object* v_v_3760_){
_start:
{
lean_object* v___x_3761_; lean_object* v___x_3762_; 
v___x_3761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3761_, 0, v_n_3759_);
lean_ctor_set(v___x_3761_, 1, v_v_3760_);
v___x_3762_ = lean_array_push(v_l_3758_, v___x_3761_);
return v___x_3762_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(lean_object* v_l_3763_, lean_object* v_n_3764_, lean_object* v_v_3765_){
_start:
{
lean_object* v___x_3766_; lean_object* v___x_3767_; 
v___x_3766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3766_, 0, v_n_3764_);
lean_ctor_set(v___x_3766_, 1, v_v_3765_);
v___x_3767_ = lean_array_push(v_l_3763_, v___x_3766_);
return v___x_3767_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3768_, lean_object* v_init_3769_){
_start:
{
switch(lean_obj_tag(v_t_3768_))
{
case 0:
{
lean_object* v_key_3770_; lean_object* v_val_3771_; lean_object* v___x_3772_; 
v_key_3770_ = lean_ctor_get(v_t_3768_, 0);
lean_inc(v_key_3770_);
v_val_3771_ = lean_ctor_get(v_t_3768_, 1);
lean_inc(v_val_3771_);
lean_dec_ref_known(v_t_3768_, 2);
v___x_3772_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3769_, v_key_3770_, v_val_3771_);
return v___x_3772_;
}
case 1:
{
lean_object* v_children_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; uint8_t v___x_3776_; 
v_children_3773_ = lean_ctor_get(v_t_3768_, 1);
lean_inc_ref(v_children_3773_);
lean_dec_ref_known(v_t_3768_, 2);
v___x_3774_ = lean_unsigned_to_nat(0u);
v___x_3775_ = lean_array_get_size(v_children_3773_);
v___x_3776_ = lean_nat_dec_lt(v___x_3774_, v___x_3775_);
if (v___x_3776_ == 0)
{
lean_dec_ref(v_children_3773_);
return v_init_3769_;
}
else
{
size_t v___x_3777_; size_t v___x_3778_; lean_object* v___x_3779_; 
v___x_3777_ = ((size_t)0ULL);
v___x_3778_ = lean_usize_of_nat(v___x_3775_);
v___x_3779_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3773_, v___x_3777_, v___x_3778_, v_init_3769_);
lean_dec_ref(v_children_3773_);
return v___x_3779_;
}
}
default: 
{
lean_object* v_key_3780_; lean_object* v_val_3781_; lean_object* v_children_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; uint8_t v___x_3786_; 
v_key_3780_ = lean_ctor_get(v_t_3768_, 0);
lean_inc(v_key_3780_);
v_val_3781_ = lean_ctor_get(v_t_3768_, 1);
lean_inc(v_val_3781_);
v_children_3782_ = lean_ctor_get(v_t_3768_, 2);
lean_inc_ref(v_children_3782_);
lean_dec_ref_known(v_t_3768_, 3);
v___x_3783_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg___lam__0(v_init_3769_, v_key_3780_, v_val_3781_);
v___x_3784_ = lean_unsigned_to_nat(0u);
v___x_3785_ = lean_array_get_size(v_children_3782_);
v___x_3786_ = lean_nat_dec_lt(v___x_3784_, v___x_3785_);
if (v___x_3786_ == 0)
{
lean_dec_ref(v_children_3782_);
return v___x_3783_;
}
else
{
size_t v___x_3787_; size_t v___x_3788_; lean_object* v___x_3789_; 
v___x_3787_ = ((size_t)0ULL);
v___x_3788_ = lean_usize_of_nat(v___x_3785_);
v___x_3789_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3782_, v___x_3787_, v___x_3788_, v___x_3783_);
lean_dec_ref(v_children_3782_);
return v___x_3789_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3790_, size_t v_i_3791_, size_t v_stop_3792_, lean_object* v_b_3793_){
_start:
{
uint8_t v___x_3794_; 
v___x_3794_ = lean_usize_dec_eq(v_i_3791_, v_stop_3792_);
if (v___x_3794_ == 0)
{
lean_object* v___x_3795_; lean_object* v___x_3796_; size_t v___x_3797_; size_t v___x_3798_; 
v___x_3795_ = lean_array_uget_borrowed(v_as_3790_, v_i_3791_);
lean_inc(v___x_3795_);
v___x_3796_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v___x_3795_, v_b_3793_);
v___x_3797_ = ((size_t)1ULL);
v___x_3798_ = lean_usize_add(v_i_3791_, v___x_3797_);
v_i_3791_ = v___x_3798_;
v_b_3793_ = v___x_3796_;
goto _start;
}
else
{
return v_b_3793_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3800_, lean_object* v_i_3801_, lean_object* v_stop_3802_, lean_object* v_b_3803_){
_start:
{
size_t v_i_boxed_3804_; size_t v_stop_boxed_3805_; lean_object* v_res_3806_; 
v_i_boxed_3804_ = lean_unbox_usize(v_i_3801_);
lean_dec(v_i_3801_);
v_stop_boxed_3805_ = lean_unbox_usize(v_stop_3802_);
lean_dec(v_stop_3802_);
v_res_3806_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3800_, v_i_boxed_3804_, v_stop_boxed_3805_, v_b_3803_);
lean_dec_ref(v_as_3800_);
return v_res_3806_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(lean_object* v_t_3807_, lean_object* v_init_3808_){
_start:
{
switch(lean_obj_tag(v_t_3807_))
{
case 0:
{
lean_object* v_tree_3809_; lean_object* v___x_3810_; 
v_tree_3809_ = lean_ctor_get(v_t_3807_, 1);
lean_inc_ref(v_tree_3809_);
lean_dec_ref_known(v_t_3807_, 2);
v___x_3810_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_tree_3809_, v_init_3808_);
return v___x_3810_;
}
case 1:
{
lean_object* v_key_3811_; lean_object* v_entry_x3f_3812_; lean_object* v_children_3813_; lean_object* v_s_3815_; 
v_key_3811_ = lean_ctor_get(v_t_3807_, 0);
lean_inc(v_key_3811_);
v_entry_x3f_3812_ = lean_ctor_get(v_t_3807_, 1);
lean_inc(v_entry_x3f_3812_);
v_children_3813_ = lean_ctor_get(v_t_3807_, 2);
lean_inc_ref(v_children_3813_);
lean_dec_ref_known(v_t_3807_, 3);
if (lean_obj_tag(v_entry_x3f_3812_) == 1)
{
lean_object* v_val_3822_; lean_object* v_fst_3823_; lean_object* v___x_3824_; 
v_val_3822_ = lean_ctor_get(v_entry_x3f_3812_, 0);
lean_inc(v_val_3822_);
lean_dec_ref_known(v_entry_x3f_3812_, 1);
v_fst_3823_ = lean_ctor_get(v_val_3822_, 0);
lean_inc(v_fst_3823_);
lean_dec(v_val_3822_);
v___x_3824_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3808_, v_key_3811_, v_fst_3823_);
v_s_3815_ = v___x_3824_;
goto v___jp_3814_;
}
else
{
lean_dec(v_entry_x3f_3812_);
lean_dec(v_key_3811_);
v_s_3815_ = v_init_3808_;
goto v___jp_3814_;
}
v___jp_3814_:
{
lean_object* v___x_3816_; lean_object* v___x_3817_; uint8_t v___x_3818_; 
v___x_3816_ = lean_unsigned_to_nat(0u);
v___x_3817_ = lean_array_get_size(v_children_3813_);
v___x_3818_ = lean_nat_dec_lt(v___x_3816_, v___x_3817_);
if (v___x_3818_ == 0)
{
lean_dec_ref(v_children_3813_);
return v_s_3815_;
}
else
{
size_t v___x_3819_; size_t v___x_3820_; lean_object* v___x_3821_; 
v___x_3819_ = ((size_t)0ULL);
v___x_3820_ = lean_usize_of_nat(v___x_3817_);
v___x_3821_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_children_3813_, v___x_3819_, v___x_3820_, v_s_3815_);
lean_dec_ref(v_children_3813_);
return v___x_3821_;
}
}
}
default: 
{
lean_object* v_key_3825_; lean_object* v_entry_x3f_3826_; lean_object* v_children_3827_; lean_object* v_s_3829_; 
v_key_3825_ = lean_ctor_get(v_t_3807_, 0);
lean_inc(v_key_3825_);
v_entry_x3f_3826_ = lean_ctor_get(v_t_3807_, 1);
lean_inc(v_entry_x3f_3826_);
v_children_3827_ = lean_ctor_get(v_t_3807_, 2);
lean_inc_ref(v_children_3827_);
lean_dec_ref_known(v_t_3807_, 3);
if (lean_obj_tag(v_entry_x3f_3826_) == 1)
{
lean_object* v_val_3837_; lean_object* v_fst_3838_; lean_object* v___x_3839_; 
v_val_3837_ = lean_ctor_get(v_entry_x3f_3826_, 0);
lean_inc(v_val_3837_);
lean_dec_ref_known(v_entry_x3f_3826_, 1);
v_fst_3838_ = lean_ctor_get(v_val_3837_, 0);
lean_inc(v_fst_3838_);
lean_dec(v_val_3837_);
v___x_3839_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg___lam__0(v_init_3808_, v_key_3825_, v_fst_3838_);
v_s_3829_ = v___x_3839_;
goto v___jp_3828_;
}
else
{
lean_dec(v_entry_x3f_3826_);
lean_dec(v_key_3825_);
v_s_3829_ = v_init_3808_;
goto v___jp_3828_;
}
v___jp_3828_:
{
lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; uint8_t v___x_3833_; 
v___x_3830_ = lean_thunk_get_own(v_children_3827_);
lean_dec_ref(v_children_3827_);
v___x_3831_ = lean_unsigned_to_nat(0u);
v___x_3832_ = lean_array_get_size(v___x_3830_);
v___x_3833_ = lean_nat_dec_lt(v___x_3831_, v___x_3832_);
if (v___x_3833_ == 0)
{
lean_dec(v___x_3830_);
return v_s_3829_;
}
else
{
size_t v___x_3834_; size_t v___x_3835_; lean_object* v___x_3836_; 
v___x_3834_ = ((size_t)0ULL);
v___x_3835_ = lean_usize_of_nat(v___x_3832_);
v___x_3836_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v___x_3830_, v___x_3834_, v___x_3835_, v_s_3829_);
lean_dec(v___x_3830_);
return v___x_3836_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3840_, size_t v_i_3841_, size_t v_stop_3842_, lean_object* v_b_3843_){
_start:
{
uint8_t v___x_3844_; 
v___x_3844_ = lean_usize_dec_eq(v_i_3841_, v_stop_3842_);
if (v___x_3844_ == 0)
{
lean_object* v___x_3845_; lean_object* v___x_3846_; size_t v___x_3847_; size_t v___x_3848_; 
v___x_3845_ = lean_array_uget_borrowed(v_as_3840_, v_i_3841_);
lean_inc(v___x_3845_);
v___x_3846_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v___x_3845_, v_b_3843_);
v___x_3847_ = ((size_t)1ULL);
v___x_3848_ = lean_usize_add(v_i_3841_, v___x_3847_);
v_i_3841_ = v___x_3848_;
v_b_3843_ = v___x_3846_;
goto _start;
}
else
{
return v_b_3843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_3850_, lean_object* v_i_3851_, lean_object* v_stop_3852_, lean_object* v_b_3853_){
_start:
{
size_t v_i_boxed_3854_; size_t v_stop_boxed_3855_; lean_object* v_res_3856_; 
v_i_boxed_3854_ = lean_unbox_usize(v_i_3851_);
lean_dec(v_i_3851_);
v_stop_boxed_3855_ = lean_unbox_usize(v_stop_3852_);
lean_dec(v_stop_3852_);
v_res_3856_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3850_, v_i_boxed_3854_, v_stop_boxed_3855_, v_b_3853_);
lean_dec_ref(v_as_3850_);
return v_res_3856_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(lean_object* v_t_3857_, lean_object* v_init_3858_){
_start:
{
lean_object* v_tree_3859_; lean_object* v___x_3860_; 
v_tree_3859_ = lean_ctor_get(v_t_3857_, 1);
lean_inc_ref(v_tree_3859_);
lean_dec_ref(v_t_3857_);
v___x_3860_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_tree_3859_, v_init_3858_);
return v___x_3860_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray___redArg(lean_object* v_t_3863_){
_start:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; 
v___x_3864_ = ((lean_object*)(l_Lean_ImportedConsts_toArray___redArg___closed__0));
v___x_3865_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3863_, v___x_3864_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_toArray(lean_object* v_00_u03b1_3866_, lean_object* v_t_3867_){
_start:
{
lean_object* v___x_3868_; 
v___x_3868_ = l_Lean_ImportedConsts_toArray___redArg(v_t_3867_);
return v___x_3868_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0(lean_object* v_00_u03b1_3869_, lean_object* v_t_3870_, lean_object* v_init_3871_){
_start:
{
lean_object* v___x_3872_; 
v___x_3872_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0___redArg(v_t_3870_, v_init_3871_);
return v___x_3872_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0(lean_object* v_00_u03b1_3873_, lean_object* v_t_3874_, lean_object* v_init_3875_){
_start:
{
lean_object* v___x_3876_; 
v___x_3876_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0___redArg(v_t_3874_, v_init_3875_);
return v___x_3876_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3877_, lean_object* v_t_3878_, lean_object* v_init_3879_){
_start:
{
lean_object* v___x_3880_; 
v___x_3880_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1___redArg(v_t_3878_, v_init_3879_);
return v___x_3880_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_3881_, lean_object* v_as_3882_, size_t v_i_3883_, size_t v_stop_3884_, lean_object* v_b_3885_){
_start:
{
lean_object* v___x_3886_; 
v___x_3886_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___redArg(v_as_3882_, v_i_3883_, v_stop_3884_, v_b_3885_);
return v___x_3886_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_3887_, lean_object* v_as_3888_, lean_object* v_i_3889_, lean_object* v_stop_3890_, lean_object* v_b_3891_){
_start:
{
size_t v_i_boxed_3892_; size_t v_stop_boxed_3893_; lean_object* v_res_3894_; 
v_i_boxed_3892_ = lean_unbox_usize(v_i_3889_);
lean_dec(v_i_3889_);
v_stop_boxed_3893_ = lean_unbox_usize(v_stop_3890_);
lean_dec(v_stop_3890_);
v_res_3894_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__2(v_00_u03b1_3887_, v_as_3888_, v_i_boxed_3892_, v_stop_boxed_3893_, v_b_3891_);
lean_dec_ref(v_as_3888_);
return v_res_3894_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_3895_, lean_object* v_as_3896_, size_t v_i_3897_, size_t v_stop_3898_, lean_object* v_b_3899_){
_start:
{
lean_object* v___x_3900_; 
v___x_3900_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3896_, v_i_3897_, v_stop_3898_, v_b_3899_);
return v___x_3900_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3901_, lean_object* v_as_3902_, lean_object* v_i_3903_, lean_object* v_stop_3904_, lean_object* v_b_3905_){
_start:
{
size_t v_i_boxed_3906_; size_t v_stop_boxed_3907_; lean_object* v_res_3908_; 
v_i_boxed_3906_ = lean_unbox_usize(v_i_3903_);
lean_dec(v_i_3903_);
v_stop_boxed_3907_ = lean_unbox_usize(v_stop_3904_);
lean_dec(v_stop_3904_);
v_res_3908_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_toArray_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_3901_, v_as_3902_, v_i_boxed_3906_, v_stop_boxed_3907_, v_b_3905_);
lean_dec_ref(v_as_3902_);
return v_res_3908_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(lean_object* v_t_3909_, lean_object* v_init_3910_){
_start:
{
switch(lean_obj_tag(v_t_3909_))
{
case 0:
{
lean_object* v_val_3911_; lean_object* v___x_3913_; uint8_t v_isShared_3914_; uint8_t v_isSharedCheck_3918_; 
v_val_3911_ = lean_ctor_get(v_t_3909_, 1);
v_isSharedCheck_3918_ = !lean_is_exclusive(v_t_3909_);
if (v_isSharedCheck_3918_ == 0)
{
lean_object* v_unused_3919_; 
v_unused_3919_ = lean_ctor_get(v_t_3909_, 0);
lean_dec(v_unused_3919_);
v___x_3913_ = v_t_3909_;
v_isShared_3914_ = v_isSharedCheck_3918_;
goto v_resetjp_3912_;
}
else
{
lean_inc(v_val_3911_);
lean_dec(v_t_3909_);
v___x_3913_ = lean_box(0);
v_isShared_3914_ = v_isSharedCheck_3918_;
goto v_resetjp_3912_;
}
v_resetjp_3912_:
{
lean_object* v___x_3916_; 
if (v_isShared_3914_ == 0)
{
lean_ctor_set_tag(v___x_3913_, 1);
lean_ctor_set(v___x_3913_, 1, v_init_3910_);
lean_ctor_set(v___x_3913_, 0, v_val_3911_);
v___x_3916_ = v___x_3913_;
goto v_reusejp_3915_;
}
else
{
lean_object* v_reuseFailAlloc_3917_; 
v_reuseFailAlloc_3917_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3917_, 0, v_val_3911_);
lean_ctor_set(v_reuseFailAlloc_3917_, 1, v_init_3910_);
v___x_3916_ = v_reuseFailAlloc_3917_;
goto v_reusejp_3915_;
}
v_reusejp_3915_:
{
return v___x_3916_;
}
}
}
case 1:
{
lean_object* v_children_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; uint8_t v___x_3923_; 
v_children_3920_ = lean_ctor_get(v_t_3909_, 1);
lean_inc_ref(v_children_3920_);
lean_dec_ref_known(v_t_3909_, 2);
v___x_3921_ = lean_unsigned_to_nat(0u);
v___x_3922_ = lean_array_get_size(v_children_3920_);
v___x_3923_ = lean_nat_dec_lt(v___x_3921_, v___x_3922_);
if (v___x_3923_ == 0)
{
lean_dec_ref(v_children_3920_);
return v_init_3910_;
}
else
{
size_t v___x_3924_; size_t v___x_3925_; lean_object* v___x_3926_; 
v___x_3924_ = ((size_t)0ULL);
v___x_3925_ = lean_usize_of_nat(v___x_3922_);
v___x_3926_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3920_, v___x_3924_, v___x_3925_, v_init_3910_);
lean_dec_ref(v_children_3920_);
return v___x_3926_;
}
}
default: 
{
lean_object* v_val_3927_; lean_object* v_children_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; uint8_t v___x_3932_; 
v_val_3927_ = lean_ctor_get(v_t_3909_, 1);
lean_inc(v_val_3927_);
v_children_3928_ = lean_ctor_get(v_t_3909_, 2);
lean_inc_ref(v_children_3928_);
lean_dec_ref_known(v_t_3909_, 3);
v___x_3929_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3929_, 0, v_val_3927_);
lean_ctor_set(v___x_3929_, 1, v_init_3910_);
v___x_3930_ = lean_unsigned_to_nat(0u);
v___x_3931_ = lean_array_get_size(v_children_3928_);
v___x_3932_ = lean_nat_dec_lt(v___x_3930_, v___x_3931_);
if (v___x_3932_ == 0)
{
lean_dec_ref(v_children_3928_);
return v___x_3929_;
}
else
{
size_t v___x_3933_; size_t v___x_3934_; lean_object* v___x_3935_; 
v___x_3933_ = ((size_t)0ULL);
v___x_3934_ = lean_usize_of_nat(v___x_3931_);
v___x_3935_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_children_3928_, v___x_3933_, v___x_3934_, v___x_3929_);
lean_dec_ref(v_children_3928_);
return v___x_3935_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_as_3936_, size_t v_i_3937_, size_t v_stop_3938_, lean_object* v_b_3939_){
_start:
{
uint8_t v___x_3940_; 
v___x_3940_ = lean_usize_dec_eq(v_i_3937_, v_stop_3938_);
if (v___x_3940_ == 0)
{
lean_object* v___x_3941_; lean_object* v___x_3942_; size_t v___x_3943_; size_t v___x_3944_; 
v___x_3941_ = lean_array_uget_borrowed(v_as_3936_, v_i_3937_);
lean_inc(v___x_3941_);
v___x_3942_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v___x_3941_, v_b_3939_);
v___x_3943_ = ((size_t)1ULL);
v___x_3944_ = lean_usize_add(v_i_3937_, v___x_3943_);
v_i_3937_ = v___x_3944_;
v_b_3939_ = v___x_3942_;
goto _start;
}
else
{
return v_b_3939_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_as_3946_, lean_object* v_i_3947_, lean_object* v_stop_3948_, lean_object* v_b_3949_){
_start:
{
size_t v_i_boxed_3950_; size_t v_stop_boxed_3951_; lean_object* v_res_3952_; 
v_i_boxed_3950_ = lean_unbox_usize(v_i_3947_);
lean_dec(v_i_3947_);
v_stop_boxed_3951_ = lean_unbox_usize(v_stop_3948_);
lean_dec(v_stop_3948_);
v_res_3952_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_3946_, v_i_boxed_3950_, v_stop_boxed_3951_, v_b_3949_);
lean_dec_ref(v_as_3946_);
return v_res_3952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(lean_object* v_t_3953_, lean_object* v_init_3954_){
_start:
{
switch(lean_obj_tag(v_t_3953_))
{
case 0:
{
lean_object* v_tree_3955_; lean_object* v___x_3956_; 
v_tree_3955_ = lean_ctor_get(v_t_3953_, 1);
lean_inc_ref(v_tree_3955_);
lean_dec_ref_known(v_t_3953_, 2);
v___x_3956_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_tree_3955_, v_init_3954_);
return v___x_3956_;
}
case 1:
{
lean_object* v_entry_x3f_3957_; lean_object* v_children_3958_; lean_object* v_s_3960_; 
v_entry_x3f_3957_ = lean_ctor_get(v_t_3953_, 1);
lean_inc(v_entry_x3f_3957_);
v_children_3958_ = lean_ctor_get(v_t_3953_, 2);
lean_inc_ref(v_children_3958_);
lean_dec_ref_known(v_t_3953_, 3);
if (lean_obj_tag(v_entry_x3f_3957_) == 1)
{
lean_object* v_val_3967_; lean_object* v_fst_3968_; lean_object* v___x_3970_; uint8_t v_isShared_3971_; uint8_t v_isSharedCheck_3975_; 
v_val_3967_ = lean_ctor_get(v_entry_x3f_3957_, 0);
lean_inc(v_val_3967_);
lean_dec_ref_known(v_entry_x3f_3957_, 1);
v_fst_3968_ = lean_ctor_get(v_val_3967_, 0);
v_isSharedCheck_3975_ = !lean_is_exclusive(v_val_3967_);
if (v_isSharedCheck_3975_ == 0)
{
lean_object* v_unused_3976_; 
v_unused_3976_ = lean_ctor_get(v_val_3967_, 1);
lean_dec(v_unused_3976_);
v___x_3970_ = v_val_3967_;
v_isShared_3971_ = v_isSharedCheck_3975_;
goto v_resetjp_3969_;
}
else
{
lean_inc(v_fst_3968_);
lean_dec(v_val_3967_);
v___x_3970_ = lean_box(0);
v_isShared_3971_ = v_isSharedCheck_3975_;
goto v_resetjp_3969_;
}
v_resetjp_3969_:
{
lean_object* v___x_3973_; 
if (v_isShared_3971_ == 0)
{
lean_ctor_set_tag(v___x_3970_, 1);
lean_ctor_set(v___x_3970_, 1, v_init_3954_);
v___x_3973_ = v___x_3970_;
goto v_reusejp_3972_;
}
else
{
lean_object* v_reuseFailAlloc_3974_; 
v_reuseFailAlloc_3974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3974_, 0, v_fst_3968_);
lean_ctor_set(v_reuseFailAlloc_3974_, 1, v_init_3954_);
v___x_3973_ = v_reuseFailAlloc_3974_;
goto v_reusejp_3972_;
}
v_reusejp_3972_:
{
v_s_3960_ = v___x_3973_;
goto v___jp_3959_;
}
}
}
else
{
lean_dec(v_entry_x3f_3957_);
v_s_3960_ = v_init_3954_;
goto v___jp_3959_;
}
v___jp_3959_:
{
lean_object* v___x_3961_; lean_object* v___x_3962_; uint8_t v___x_3963_; 
v___x_3961_ = lean_unsigned_to_nat(0u);
v___x_3962_ = lean_array_get_size(v_children_3958_);
v___x_3963_ = lean_nat_dec_lt(v___x_3961_, v___x_3962_);
if (v___x_3963_ == 0)
{
lean_dec_ref(v_children_3958_);
return v_s_3960_;
}
else
{
size_t v___x_3964_; size_t v___x_3965_; lean_object* v___x_3966_; 
v___x_3964_ = ((size_t)0ULL);
v___x_3965_ = lean_usize_of_nat(v___x_3962_);
v___x_3966_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_children_3958_, v___x_3964_, v___x_3965_, v_s_3960_);
lean_dec_ref(v_children_3958_);
return v___x_3966_;
}
}
}
default: 
{
lean_object* v_entry_x3f_3977_; lean_object* v_children_3978_; lean_object* v_s_3980_; 
v_entry_x3f_3977_ = lean_ctor_get(v_t_3953_, 1);
lean_inc(v_entry_x3f_3977_);
v_children_3978_ = lean_ctor_get(v_t_3953_, 2);
lean_inc_ref(v_children_3978_);
lean_dec_ref_known(v_t_3953_, 3);
if (lean_obj_tag(v_entry_x3f_3977_) == 1)
{
lean_object* v_val_3988_; lean_object* v_fst_3989_; lean_object* v___x_3991_; uint8_t v_isShared_3992_; uint8_t v_isSharedCheck_3996_; 
v_val_3988_ = lean_ctor_get(v_entry_x3f_3977_, 0);
lean_inc(v_val_3988_);
lean_dec_ref_known(v_entry_x3f_3977_, 1);
v_fst_3989_ = lean_ctor_get(v_val_3988_, 0);
v_isSharedCheck_3996_ = !lean_is_exclusive(v_val_3988_);
if (v_isSharedCheck_3996_ == 0)
{
lean_object* v_unused_3997_; 
v_unused_3997_ = lean_ctor_get(v_val_3988_, 1);
lean_dec(v_unused_3997_);
v___x_3991_ = v_val_3988_;
v_isShared_3992_ = v_isSharedCheck_3996_;
goto v_resetjp_3990_;
}
else
{
lean_inc(v_fst_3989_);
lean_dec(v_val_3988_);
v___x_3991_ = lean_box(0);
v_isShared_3992_ = v_isSharedCheck_3996_;
goto v_resetjp_3990_;
}
v_resetjp_3990_:
{
lean_object* v___x_3994_; 
if (v_isShared_3992_ == 0)
{
lean_ctor_set_tag(v___x_3991_, 1);
lean_ctor_set(v___x_3991_, 1, v_init_3954_);
v___x_3994_ = v___x_3991_;
goto v_reusejp_3993_;
}
else
{
lean_object* v_reuseFailAlloc_3995_; 
v_reuseFailAlloc_3995_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3995_, 0, v_fst_3989_);
lean_ctor_set(v_reuseFailAlloc_3995_, 1, v_init_3954_);
v___x_3994_ = v_reuseFailAlloc_3995_;
goto v_reusejp_3993_;
}
v_reusejp_3993_:
{
v_s_3980_ = v___x_3994_;
goto v___jp_3979_;
}
}
}
else
{
lean_dec(v_entry_x3f_3977_);
v_s_3980_ = v_init_3954_;
goto v___jp_3979_;
}
v___jp_3979_:
{
lean_object* v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; uint8_t v___x_3984_; 
v___x_3981_ = lean_thunk_get_own(v_children_3978_);
lean_dec_ref(v_children_3978_);
v___x_3982_ = lean_unsigned_to_nat(0u);
v___x_3983_ = lean_array_get_size(v___x_3981_);
v___x_3984_ = lean_nat_dec_lt(v___x_3982_, v___x_3983_);
if (v___x_3984_ == 0)
{
lean_dec(v___x_3981_);
return v_s_3980_;
}
else
{
size_t v___x_3985_; size_t v___x_3986_; lean_object* v___x_3987_; 
v___x_3985_ = ((size_t)0ULL);
v___x_3986_ = lean_usize_of_nat(v___x_3983_);
v___x_3987_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v___x_3981_, v___x_3985_, v___x_3986_, v_s_3980_);
lean_dec(v___x_3981_);
return v___x_3987_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(lean_object* v_as_3998_, size_t v_i_3999_, size_t v_stop_4000_, lean_object* v_b_4001_){
_start:
{
uint8_t v___x_4002_; 
v___x_4002_ = lean_usize_dec_eq(v_i_3999_, v_stop_4000_);
if (v___x_4002_ == 0)
{
lean_object* v___x_4003_; lean_object* v___x_4004_; size_t v___x_4005_; size_t v___x_4006_; 
v___x_4003_ = lean_array_uget_borrowed(v_as_3998_, v_i_3999_);
lean_inc(v___x_4003_);
v___x_4004_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v___x_4003_, v_b_4001_);
v___x_4005_ = ((size_t)1ULL);
v___x_4006_ = lean_usize_add(v_i_3999_, v___x_4005_);
v_i_3999_ = v___x_4006_;
v_b_4001_ = v___x_4004_;
goto _start;
}
else
{
return v_b_4001_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_as_4008_, lean_object* v_i_4009_, lean_object* v_stop_4010_, lean_object* v_b_4011_){
_start:
{
size_t v_i_boxed_4012_; size_t v_stop_boxed_4013_; lean_object* v_res_4014_; 
v_i_boxed_4012_ = lean_unbox_usize(v_i_4009_);
lean_dec(v_i_4009_);
v_stop_boxed_4013_ = lean_unbox_usize(v_stop_4010_);
lean_dec(v_stop_4010_);
v_res_4014_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4008_, v_i_boxed_4012_, v_stop_boxed_4013_, v_b_4011_);
lean_dec_ref(v_as_4008_);
return v_res_4014_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(lean_object* v_t_4015_, lean_object* v_init_4016_){
_start:
{
lean_object* v_tree_4017_; lean_object* v___x_4018_; 
v_tree_4017_ = lean_ctor_get(v_t_4015_, 1);
lean_inc_ref(v_tree_4017_);
lean_dec_ref(v_t_4015_);
v___x_4018_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_tree_4017_, v_init_4016_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values___redArg(lean_object* v_t_4019_){
_start:
{
lean_object* v___x_4020_; lean_object* v___x_4021_; 
v___x_4020_ = lean_box(0);
v___x_4021_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4019_, v___x_4020_);
return v___x_4021_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_values(lean_object* v_00_u03b1_4022_, lean_object* v_t_4023_){
_start:
{
lean_object* v___x_4024_; 
v___x_4024_ = l_Lean_ImportedConsts_values___redArg(v_t_4023_);
return v___x_4024_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0(lean_object* v_00_u03b1_4025_, lean_object* v_t_4026_, lean_object* v_init_4027_){
_start:
{
lean_object* v___x_4028_; 
v___x_4028_ = l_Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0___redArg(v_t_4026_, v_init_4027_);
return v___x_4028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0(lean_object* v_00_u03b1_4029_, lean_object* v_t_4030_, lean_object* v_init_4031_){
_start:
{
lean_object* v___x_4032_; 
v___x_4032_ = l___private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0___redArg(v_t_4030_, v_init_4031_);
return v___x_4032_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4033_, lean_object* v_t_4034_, lean_object* v_init_4035_){
_start:
{
lean_object* v___x_4036_; 
v___x_4036_ = l_Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1___redArg(v_t_4034_, v_init_4035_);
return v___x_4036_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_4037_, lean_object* v_as_4038_, size_t v_i_4039_, size_t v_stop_4040_, lean_object* v_b_4041_){
_start:
{
lean_object* v___x_4042_; 
v___x_4042_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___redArg(v_as_4038_, v_i_4039_, v_stop_4040_, v_b_4041_);
return v___x_4042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_4043_, lean_object* v_as_4044_, lean_object* v_i_4045_, lean_object* v_stop_4046_, lean_object* v_b_4047_){
_start:
{
size_t v_i_boxed_4048_; size_t v_stop_boxed_4049_; lean_object* v_res_4050_; 
v_i_boxed_4048_ = lean_unbox_usize(v_i_4045_);
lean_dec(v_i_4045_);
v_stop_boxed_4049_ = lean_unbox_usize(v_stop_4046_);
lean_dec(v_stop_4046_);
v_res_4050_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__2___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__2(v_00_u03b1_4043_, v_as_4044_, v_i_boxed_4048_, v_stop_boxed_4049_, v_b_4047_);
lean_dec_ref(v_as_4044_);
return v_res_4050_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_4051_, lean_object* v_as_4052_, size_t v_i_4053_, size_t v_stop_4054_, lean_object* v_b_4055_){
_start:
{
lean_object* v___x_4056_; 
v___x_4056_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___redArg(v_as_4052_, v_i_4053_, v_stop_4054_, v_b_4055_);
return v___x_4056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_4057_, lean_object* v_as_4058_, lean_object* v_i_4059_, lean_object* v_stop_4060_, lean_object* v_b_4061_){
_start:
{
size_t v_i_boxed_4062_; size_t v_stop_boxed_4063_; lean_object* v_res_4064_; 
v_i_boxed_4062_ = lean_unbox_usize(v_i_4059_);
lean_dec(v_i_4059_);
v_stop_boxed_4063_ = lean_unbox_usize(v_stop_4060_);
lean_dec(v_stop_4060_);
v_res_4064_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1_spec__2___at___00Lean_ConstTrie_foldlM___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0_spec__1___at___00__private_Lean_ConstTrie_0__Lean_ImportedTree_foldlM___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0_spec__0___at___00Lean_ImportedConsts_foldlM___at___00Lean_ImportedConsts_foldl_spec__0___at___00Lean_ImportedConsts_values_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_4057_, v_as_4058_, v_i_boxed_4062_, v_stop_boxed_4063_, v_b_4061_);
lean_dec_ref(v_as_4058_);
return v_res_4064_;
}
}
static lean_object* _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
v___x_4068_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__2));
v___x_4069_ = lean_unsigned_to_nat(14u);
v___x_4070_ = lean_unsigned_to_nat(22u);
v___x_4071_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__1));
v___x_4072_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__0));
v___x_4073_ = l_mkPanicMessageWithDecl(v___x_4072_, v___x_4071_, v___x_4070_, v___x_4069_, v___x_4068_);
return v___x_4073_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(lean_object* v_inst_4074_, lean_object* v_t_4075_, lean_object* v_n_4076_, lean_object* v_x_4077_){
_start:
{
lean_object* v___x_4078_; 
v___x_4078_ = l_Lean_ImportedConsts_find_x3f___redArg(v_t_4075_, v_n_4076_);
if (lean_obj_tag(v___x_4078_) == 0)
{
lean_object* v___x_4079_; lean_object* v___x_4080_; 
v___x_4079_ = lean_obj_once(&l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3, &l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3_once, _init_l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___closed__3);
v___x_4080_ = l_panic___redArg(v_inst_4074_, v___x_4079_);
return v___x_4080_;
}
else
{
lean_object* v_val_4081_; 
v_val_4081_ = lean_ctor_get(v___x_4078_, 0);
lean_inc(v_val_4081_);
lean_dec_ref_known(v___x_4078_, 1);
return v_val_4081_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed(lean_object* v_inst_4082_, lean_object* v_t_4083_, lean_object* v_n_4084_, lean_object* v_x_4085_){
_start:
{
lean_object* v_res_4086_; 
v_res_4086_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0(v_inst_4082_, v_t_4083_, v_n_4084_, v_x_4085_);
lean_dec(v_inst_4082_);
return v_res_4086_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(lean_object* v_inst_4087_, lean_object* v_xs_4088_, lean_object* v_i_4089_){
_start:
{
lean_object* v___x_4090_; 
v___x_4090_ = l_Lean_ImportedConsts_find_x3f___redArg(v_xs_4088_, v_i_4089_);
if (lean_obj_tag(v___x_4090_) == 0)
{
lean_object* v___x_4091_; 
v___x_4091_ = l_outOfBounds___redArg(v_inst_4087_);
return v___x_4091_;
}
else
{
lean_object* v_val_4092_; 
v_val_4092_ = lean_ctor_get(v___x_4090_, 0);
lean_inc(v_val_4092_);
lean_dec_ref_known(v___x_4090_, 1);
return v_val_4092_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1___boxed(lean_object* v_inst_4093_, lean_object* v_xs_4094_, lean_object* v_i_4095_){
_start:
{
lean_object* v_res_4096_; 
v_res_4096_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__1(v_inst_4093_, v_xs_4094_, v_i_4095_);
lean_dec(v_inst_4093_);
return v_res_4096_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(lean_object* v_inst_4099_){
_start:
{
lean_object* v___f_4100_; lean_object* v___f_4101_; lean_object* v___f_4102_; lean_object* v___x_4103_; 
v___f_4100_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_4100_, 0, v_inst_4099_);
v___f_4101_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__0));
v___f_4102_ = ((lean_object*)(l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg___closed__1));
v___x_4103_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4103_, 0, v___f_4100_);
lean_ctor_set(v___x_4103_, 1, v___f_4101_);
lean_ctor_set(v___x_4103_, 2, v___f_4102_);
return v___x_4103_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited(lean_object* v_00_u03b1_4104_, lean_object* v_inst_4105_){
_start:
{
lean_object* v___x_4106_; 
v___x_4106_ = l_Lean_ImportedConsts_instGetElem_x3fNameTrueOfInhabited___redArg(v_inst_4105_);
return v___x_4106_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0(lean_object* v_f_4107_, lean_object* v_n_4108_, lean_object* v_v_4109_){
_start:
{
lean_object* v___x_4110_; lean_object* v___x_4111_; 
v___x_4110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4110_, 0, v_n_4108_);
lean_ctor_set(v___x_4110_, 1, v_v_4109_);
v___x_4111_ = lean_apply_1(v_f_4107_, v___x_4110_);
return v___x_4111_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1(lean_object* v_inst_4112_, lean_object* v_t_4113_, lean_object* v_f_4114_){
_start:
{
lean_object* v___f_4115_; lean_object* v___x_4116_; 
v___f_4115_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_4115_, 0, v_f_4114_);
v___x_4116_ = l_Lean_ImportedConsts_forM___redArg(v_inst_4112_, v_t_4113_, v___f_4115_);
return v___x_4116_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg(lean_object* v_inst_4117_){
_start:
{
lean_object* v___f_4118_; 
v___f_4118_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4118_, 0, v_inst_4117_);
return v___f_4118_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForMProdNameOfMonad(lean_object* v_m_4119_, lean_object* v_00_u03b1_4120_, lean_object* v_inst_4121_){
_start:
{
lean_object* v___f_4122_; 
v___f_4122_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForMProdNameOfMonad___redArg___lam__1), 3, 1);
lean_closure_set(v___f_4122_, 0, v_inst_4121_);
return v___f_4122_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0(lean_object* v_toPure_4123_, lean_object* v_____do__lift_4124_){
_start:
{
if (lean_obj_tag(v_____do__lift_4124_) == 0)
{
lean_object* v_a_4125_; lean_object* v___x_4126_; 
v_a_4125_ = lean_ctor_get(v_____do__lift_4124_, 0);
lean_inc(v_a_4125_);
lean_dec_ref_known(v_____do__lift_4124_, 1);
v___x_4126_ = lean_apply_2(v_toPure_4123_, lean_box(0), v_a_4125_);
return v___x_4126_;
}
else
{
lean_object* v_a_4127_; lean_object* v_snd_4128_; lean_object* v___x_4129_; 
v_a_4127_ = lean_ctor_get(v_____do__lift_4124_, 0);
lean_inc(v_a_4127_);
lean_dec_ref_known(v_____do__lift_4124_, 1);
v_snd_4128_ = lean_ctor_get(v_a_4127_, 1);
lean_inc(v_snd_4128_);
lean_dec(v_a_4127_);
v___x_4129_ = lean_apply_2(v_toPure_4123_, lean_box(0), v_snd_4128_);
return v___x_4129_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1(lean_object* v_toPure_4130_, lean_object* v_____do__lift_4131_){
_start:
{
if (lean_obj_tag(v_____do__lift_4131_) == 0)
{
lean_object* v_a_4132_; lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4140_; 
v_a_4132_ = lean_ctor_get(v_____do__lift_4131_, 0);
v_isSharedCheck_4140_ = !lean_is_exclusive(v_____do__lift_4131_);
if (v_isSharedCheck_4140_ == 0)
{
v___x_4134_ = v_____do__lift_4131_;
v_isShared_4135_ = v_isSharedCheck_4140_;
goto v_resetjp_4133_;
}
else
{
lean_inc(v_a_4132_);
lean_dec(v_____do__lift_4131_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4140_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4137_; 
if (v_isShared_4135_ == 0)
{
v___x_4137_ = v___x_4134_;
goto v_reusejp_4136_;
}
else
{
lean_object* v_reuseFailAlloc_4139_; 
v_reuseFailAlloc_4139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4139_, 0, v_a_4132_);
v___x_4137_ = v_reuseFailAlloc_4139_;
goto v_reusejp_4136_;
}
v_reusejp_4136_:
{
lean_object* v___x_4138_; 
v___x_4138_ = lean_apply_2(v_toPure_4130_, lean_box(0), v___x_4137_);
return v___x_4138_;
}
}
}
else
{
lean_object* v_a_4141_; lean_object* v___x_4143_; uint8_t v_isShared_4144_; uint8_t v_isSharedCheck_4151_; 
v_a_4141_ = lean_ctor_get(v_____do__lift_4131_, 0);
v_isSharedCheck_4151_ = !lean_is_exclusive(v_____do__lift_4131_);
if (v_isSharedCheck_4151_ == 0)
{
v___x_4143_ = v_____do__lift_4131_;
v_isShared_4144_ = v_isSharedCheck_4151_;
goto v_resetjp_4142_;
}
else
{
lean_inc(v_a_4141_);
lean_dec(v_____do__lift_4131_);
v___x_4143_ = lean_box(0);
v_isShared_4144_ = v_isSharedCheck_4151_;
goto v_resetjp_4142_;
}
v_resetjp_4142_:
{
lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4148_; 
v___x_4145_ = lean_box(0);
v___x_4146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4146_, 0, v___x_4145_);
lean_ctor_set(v___x_4146_, 1, v_a_4141_);
if (v_isShared_4144_ == 0)
{
lean_ctor_set(v___x_4143_, 0, v___x_4146_);
v___x_4148_ = v___x_4143_;
goto v_reusejp_4147_;
}
else
{
lean_object* v_reuseFailAlloc_4150_; 
v_reuseFailAlloc_4150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4150_, 0, v___x_4146_);
v___x_4148_ = v_reuseFailAlloc_4150_;
goto v_reusejp_4147_;
}
v_reusejp_4147_:
{
lean_object* v___x_4149_; 
v___x_4149_ = lean_apply_2(v_toPure_4130_, lean_box(0), v___x_4148_);
return v___x_4149_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2(lean_object* v___y_4152_, lean_object* v_toBind_4153_, lean_object* v___f_4154_, lean_object* v_n_4155_, lean_object* v_v_4156_, lean_object* v___y_4157_){
_start:
{
lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; 
v___x_4158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4158_, 0, v_n_4155_);
lean_ctor_set(v___x_4158_, 1, v_v_4156_);
v___x_4159_ = lean_apply_2(v___y_4152_, v___x_4158_, v___y_4157_);
v___x_4160_ = lean_apply_4(v_toBind_4153_, lean_box(0), lean_box(0), v___x_4159_, v___f_4154_);
return v___x_4160_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3(lean_object* v_inst_4161_, lean_object* v_00_u03b2_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_){
_start:
{
lean_object* v___f_4166_; lean_object* v___f_4167_; lean_object* v___f_4168_; lean_object* v___f_4169_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___f_4176_; lean_object* v___f_4177_; lean_object* v___f_4178_; lean_object* v___f_4179_; lean_object* v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4185_; lean_object* v_toApplicative_4186_; lean_object* v_toBind_4187_; lean_object* v_toPure_4188_; lean_object* v___f_4189_; lean_object* v___f_4190_; lean_object* v___f_4191_; lean_object* v___x_138__overap_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; 
lean_inc_ref_n(v_inst_4161_, 7);
v___f_4166_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_4166_, 0, v_inst_4161_);
v___f_4167_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_4167_, 0, v_inst_4161_);
v___f_4168_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_4168_, 0, v_inst_4161_);
v___f_4169_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_4169_, 0, v_inst_4161_);
v___x_4170_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_4170_, 0, lean_box(0));
lean_closure_set(v___x_4170_, 1, lean_box(0));
lean_closure_set(v___x_4170_, 2, v_inst_4161_);
v___x_4171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4171_, 0, v___x_4170_);
lean_ctor_set(v___x_4171_, 1, v___f_4166_);
v___x_4172_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_4172_, 0, lean_box(0));
lean_closure_set(v___x_4172_, 1, lean_box(0));
lean_closure_set(v___x_4172_, 2, v_inst_4161_);
v___x_4173_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4173_, 0, v___x_4171_);
lean_ctor_set(v___x_4173_, 1, v___x_4172_);
lean_ctor_set(v___x_4173_, 2, v___f_4167_);
lean_ctor_set(v___x_4173_, 3, v___f_4168_);
lean_ctor_set(v___x_4173_, 4, v___f_4169_);
v___x_4174_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_4174_, 0, lean_box(0));
lean_closure_set(v___x_4174_, 1, lean_box(0));
lean_closure_set(v___x_4174_, 2, v_inst_4161_);
v___x_4175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4175_, 0, v___x_4173_);
lean_ctor_set(v___x_4175_, 1, v___x_4174_);
lean_inc_ref_n(v___x_4175_, 6);
v___f_4176_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4176_, 0, v___x_4175_);
v___f_4177_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4177_, 0, v___x_4175_);
v___f_4178_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4178_, 0, v___x_4175_);
v___f_4179_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4179_, 0, v___x_4175_);
v___x_4180_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4180_, 0, lean_box(0));
lean_closure_set(v___x_4180_, 1, lean_box(0));
lean_closure_set(v___x_4180_, 2, v___x_4175_);
v___x_4181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4181_, 0, v___x_4180_);
lean_ctor_set(v___x_4181_, 1, v___f_4176_);
v___x_4182_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4182_, 0, lean_box(0));
lean_closure_set(v___x_4182_, 1, lean_box(0));
lean_closure_set(v___x_4182_, 2, v___x_4175_);
v___x_4183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4183_, 0, v___x_4181_);
lean_ctor_set(v___x_4183_, 1, v___x_4182_);
lean_ctor_set(v___x_4183_, 2, v___f_4177_);
lean_ctor_set(v___x_4183_, 3, v___f_4178_);
lean_ctor_set(v___x_4183_, 4, v___f_4179_);
v___x_4184_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4184_, 0, lean_box(0));
lean_closure_set(v___x_4184_, 1, lean_box(0));
lean_closure_set(v___x_4184_, 2, v___x_4175_);
v___x_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4185_, 0, v___x_4183_);
lean_ctor_set(v___x_4185_, 1, v___x_4184_);
v_toApplicative_4186_ = lean_ctor_get(v_inst_4161_, 0);
lean_inc_ref(v_toApplicative_4186_);
v_toBind_4187_ = lean_ctor_get(v_inst_4161_, 1);
lean_inc_n(v_toBind_4187_, 2);
lean_dec_ref(v_inst_4161_);
v_toPure_4188_ = lean_ctor_get(v_toApplicative_4186_, 1);
lean_inc_n(v_toPure_4188_, 2);
lean_dec_ref(v_toApplicative_4186_);
v___f_4189_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4189_, 0, v_toPure_4188_);
v___f_4190_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4190_, 0, v_toPure_4188_);
v___f_4191_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__2), 6, 3);
lean_closure_set(v___f_4191_, 0, v___y_4165_);
lean_closure_set(v___f_4191_, 1, v_toBind_4187_);
lean_closure_set(v___f_4191_, 2, v___f_4190_);
v___x_138__overap_4192_ = l_Lean_ImportedConsts_forM___redArg(v___x_4185_, v___y_4163_, v___f_4191_);
v___x_4193_ = lean_apply_1(v___x_138__overap_4192_, v___y_4164_);
v___x_4194_ = lean_apply_4(v_toBind_4187_, lean_box(0), lean_box(0), v___x_4193_, v___f_4189_);
return v___x_4194_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg(lean_object* v_inst_4195_){
_start:
{
lean_object* v___f_4196_; 
v___f_4196_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4196_, 0, v_inst_4195_);
return v___f_4196_;
}
}
LEAN_EXPORT lean_object* l_Lean_ImportedConsts_instForInProdNameOfMonad(lean_object* v_m_4197_, lean_object* v_00_u03b1_4198_, lean_object* v_inst_4199_){
_start:
{
lean_object* v___f_4200_; 
v___f_4200_ = lean_alloc_closure((void*)(l_Lean_ImportedConsts_instForInProdNameOfMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_4200_, 0, v_inst_4199_);
return v___f_4200_;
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
